/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tie.Run.Asking
public import QLStatement.P02.Objects
public import QLStatement.P02.Text.One

/-! TRUSTED; no machine here. Paper 2: the trials of Algorithms 7.1, 8.4, 10.9 and 11.4 with the changes of Proposition
A.4, and the algorithms of Theorems A and 10.2. -/

public section

namespace QL.P02

open Real Matrix Common Alg Draw End

variable {n m k : ℕ} {Z I : Type} {O : I → Type}

/-! ## Draws and queries -/

/-- Exact draws and an oracle. -/
abbrev Ideal (n : ℕ) (I : Type) (O : I → Type) : Interface := drawSig n ⊞ askSig I O

/-- A uniform element of `{0, …, a - 1}`. -/
@[expose] def pick (a : ℕ) : Alg (Ideal n I O) ℕ := .ask (S := Ideal n I O) (.inl (.inl a))

/-- A sample from `D_(L(B), s)`, for `s²`. -/
@[expose] def gaussDraw (B : List (QVec n)) (sq : ℚ) : Alg (Ideal n I O) (QVec n) :=
  .ask (S := Ideal n I O) (.inl (.inr (B, sq, 0)))

/-- A query. -/
@[expose] def consult (x : I) : Alg (Ideal n I O) (Option (O x)) := .ask (S := Ideal n I O) (.inr x)

/-- An input for the moduli `q_l`. -/
abbrev Input (n : ℕ) (q : Fin m → ℕ) : Type := ∀ l, Fin n → ZMod (q l)

/-- For each `l`, `k` uniform elements of `ℤ_(q_l)`. -/
@[expose] def pickInput (k : ℕ) (q : Fin m → ℕ) : Alg (Ideal n I O) (Input k q) :=
  (tab fun l => tab fun _ : Fin k => pick (q l)).bind fun w => .pure fun l i => (w l i : ZMod (q l))

/-! ## Algorithm 7.1, with step 3 as a parameter -/

/-- What distinguishes the trials, apart from step 3. -/
structure Scheme (n m : ℕ) (Z : Type) : Type where
  /-- the moduli `q_l` -/
  q : Fin m → ℕ
  /-- the relative widths `r_l` -/
  r : Fin m → ℚ
  /-- the vector `u` that is formed from an answer and the samples -/
  comb : Z → (Fin m → QVec n) → QVec n
  /-- `‖z‖²` -/
  nsq : Z → ℚ
  /-- `Id`, or `Σ_z / ‖z‖²` -/
  sig : Z → QMat n

/-- The samples `y`, `y'` and the outcome of step 3. -/
structure Raw (n m : ℕ) (T : Type) : Type where
  /-- the samples that step 3 works on -/
  y : Fin m → QVec n
  /-- the independent samples -/
  y' : Fin m → QVec n
  /-- the outcome of step 3 -/
  o : T

/-- `(s⁺ / s)²` -/
@[expose] def ratioSq (η rs : ℚ) (B : List (QVec n)) (s : ℚ) : ℚ := max 1 (η ^ 2 * gsMaxSq B / (rs * s) ^ 2)

/-- Step 1: the bit `c` and, if `c = 1`, the `p`-bit uniform variable `t' = j / 2^p`. -/
@[expose] def coinText (p : ℕ) : Alg coinSig (ℕ × ℕ) := do
  let c ← Draw.bits 1
  let j ← (if c = 1 then Draw.bits p else .pure 0)
  Alg.step [7, 1, 1, 1] (c, j)

namespace Scheme

variable (S : Scheme n m Z) (B : List (QVec n))

/-- The basis `q_l⁻¹ B`. -/
@[expose] def fine (l : Fin m) : List (QVec n) := B.map fun v => (S.q l : ℚ)⁻¹ • v

/-- Step 2 at the width `σ`. -/
@[expose]
def drawText (σ : ℚ) : Alg (Ideal n I O) (Fin m → QVec n) := tab fun l => gaussDraw (S.fine B l) ((S.r l * σ) ^ 2)

/-- Steps 2 and 3 at the width `σ`. -/
@[expose]
def rawText (run : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)) (σ : ℚ) : Alg (Ideal n I O) (Raw n m (Option Z)) :=
  (S.drawText B σ).bind fun y => (S.drawText B σ).bind fun y' => (run y).bind fun o => .pure ⟨y, y', o⟩

/-- `X Xᵀ` -/
@[expose] def gram (σ : ℚ) (y : Fin m → QVec n) : QMat n := ∑ l, ((S.r l * σ) ^ 2)⁻¹ • vecMulVec (y l) (y l)

/-- `û ûᵀ`, where `û = u / (σ ‖z‖)` -/
@[expose] def outer (σ : ℚ) (z : Z) (u : QVec n) : QMat n := (σ ^ 2 * S.nsq z)⁻¹ • vecMulVec u u

/-- Step 4: the vector `u`, if `χ = 1` and `𝔟 = 0`. -/
@[expose] def formed (bit : Bool) (w : Raw n m (Option Z)) : Option (QVec n) :=
  w.o.bind fun z => if bit then none else some (S.comb z w.y)

end Scheme

variable [Reals]

/-- Step 1: the width, for `t' = j / 2^p`. -/
@[expose]
noncomputable def widthRat (ρ s : ℚ) (p : ℕ) (x : ℕ × ℕ) : ℚ := if x.1 = 1 then widthApx ρ s (x.2 / 2 ^ p) p else s

namespace Scheme

variable (S : Scheme n m Z) (B : List (QVec n))

/-- Step 4: the matrix `R''` for the outcome `o` of step 3, from `G = X Xᵀ`, `G' = X' X'ᵀ`, `πV = π_V` and `u`. -/
@[expose] noncomputable def matrixFrom (ρ σ : ℚ) (p : ℕ) (bit : Bool) (o : Option Z) (G G' πV : QMat n)
    (u : Option (QVec n)) : QMat n :=
  o.elim 0 fun z =>
    if bit then smulApx _ (h := Reals.wide ρ) (G - G') p
    else (1.6 / n : ℚ) • (smulApx _ (h := Reals.narrow) (S.outer σ z (u.getD 0)) p - πV * S.sig z)

/-- Step 5 with rational numbers; the matrix that is returned is `π_V R''`. -/
@[expose] def truncate (T b s : ℚ) (G G' πV R : QMat n) (u : Option (QVec n)) : QOut n :=
  (if T < G.trace ∨ T < G'.trace then 0 else πV * R, u.filter (normSq · ≤ (b * s) ^ 2))

/-- Steps 4 and 5 at the width `σ`. -/
@[expose] noncomputable def lastSteps {S' : Interface} (T b s ρ σ : ℚ) (p : ℕ) (bit : Bool) (w : Raw n m (Option Z)) :
    Alg S' (QOut n) := do
  let G ← Alg.step [7, 1, 4, 1] (S.gram σ w.y)
  let G' ← Alg.step [7, 1, 4, 2] (S.gram σ w.y')
  let πV ← Alg.step [7, 1, 4, 3] (projL B)
  let u ← Alg.step [7, 1, 4, 4] (S.formed bit w)
  let R ← Alg.step [7, 1, 4, 5] (S.matrixFrom ρ σ p bit w.o G G' πV u)
  Alg.step [7, 1, 5] (truncate T b s G G' πV R u)

/-- Steps 2 to 5 at the width `σ`, with exact draws. -/
@[expose]
noncomputable def atWidth (run : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)) (T b s ρ σ : ℚ) (p : ℕ) (bit : Bool) :
    Alg (Ideal n I O) (QOut n) :=
  (S.rawText B run σ).bind (S.lastSteps B T b s ρ σ p bit)

/-- P02 Algorithm 7.1 with the changes of Proposition A.4; step 3 is the parameter `run`. -/
@[expose]
noncomputable def text [Draw.Reals] (run : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)) (δ b η rs s : ℚ) (p : ℕ) :
    Alg (Ask I O) (QOut n) := do
  let ⟨p⟩ ← Alg.step [7, 1, 0, 1] (UnaryNumber.mk p)
  let ρ ← Alg.step [7, 1, 0, 2] (ratioSq η rs B s)
  let T ← Alg.step [7, 1, 0, 3] (cutoffApx n m δ ρ p)
  let x ← (coinText p).inl
  let σ ← Alg.step [7, 1, 1, 2] (widthRat ρ s p x)
  (S.atWidth B run T b s ρ σ p (x.1 = 1)).subst (withCoins p)

end Scheme

/-! ## Algorithms 11.4, 7.1 and 8.4 -/

section

/-- `u = ∑_l (ζ_l / r_l) y_l` -/
@[expose] def combScheme (n : ℕ) (q : Fin m → ℕ) (r : Fin m → ℚ) : Scheme n m (Fin m → ℤ) where
  q := q
  r := r
  comb c y := ∑ l, (c l : ℚ) • y l
  nsq c := ∑ l, (c l * r l) ^ 2
  sig _ := 1

/-- The `k` coefficients of `y` in the basis `B`, modulo `1`, and the `n - k` entries of `w`. -/
@[expose] noncomputable def formOne {q : ℕ} (B : List (QVec n)) (y : QVec n) (w : Fin (n - B.length) → ZMod q) :
    Fin n → ZMod q := fun i =>
  if h : i.1 < B.length then ((q * coords B y ⟨i, h⟩).num : ZMod q) else w ⟨i - B.length, by omega⟩

/-- Step 3: `𝐚_l` consists of the coefficients of `y_l`, modulo `1`, and of the `n - k` entries of `w_l`. -/
@[expose]
noncomputable def formInput {q : Fin m → ℕ} (B : List (QVec n)) (y : Fin m → QVec n) (w : Input (n - B.length) q) :
    Input n q := fun l => formOne B (y l) (w l)

/-- Step 3 of Algorithm 11.4. -/
@[expose]
noncomputable def combRunText {q : Fin m → ℕ} (t : Input n q → Alg (Ideal n I O) (Option Z)) (B : List (QVec n))
    (y : Fin m → QVec n) : Alg (Ideal n I O) (Option Z) := do
  let w ← pickInput (n - B.length) q
  let a ← Alg.step [7, 1, 3, 1] (formInput B y w)
  t a

variable {q : ℕ}

/-- The instance `(𝐚_i)`. -/
@[expose] def sisMat (a : Input n fun _ : Fin m => q) : Matrix (Fin n) (Fin m) (ZMod q) := of fun i l => a l i

/-- Algorithms with random bits and an oracle for SIS. -/
abbrev SisAsk (n m q : ℕ) : Interface := Ask (SisInst n m q) fun _ => Fin m → ℤ

/-- Algorithms with draws and an oracle for SIS. -/
abbrev SisIdeal (n m q : ℕ) : Interface := Ideal n (SisInst n m q) fun _ => Fin m → ℤ

open Classical in
/-- The query in step 3 of Algorithm 7.1. -/
@[expose]
noncomputable def sisText (bsq : ℕ) (a : Input n fun _ : Fin m => q) : Alg (SisIdeal n m q) (Option (Fin m → ℤ)) :=
  (consult (sisMat a)).bind fun o => Alg.step [7, 1, 3, 2] (o.filter fun z => (SIS n m q √bsq).IsSolution (sisMat a) z)

open Classical in
/-- Step 3 of Algorithm 8.4, given the position `p` and the number `j`. -/
@[expose] noncomputable def unitQuery (bsq : ℕ) (a : Input n fun _ : Fin m => q) (p : Fin m) (j : ℤ) :
    Alg (SisIdeal n m q) (Option (Fin m → ℤ)) := do
  let h ← Alg.step [8, 4, 1, 2] (Int.gcd j q)
  let w ← tab fun _ : Fin n => pick h
  let A ← Alg.step [8, 4, 2] (sisMat (Function.update a p fun i => unitRoot j (a p i) (w i)))
  let o ← consult A
  Alg.step [8, 4, 3] ((o.filter fun z => (SIS n m q √bsq).IsSolution A z ∧ z p = j).map fun z => Function.update z p h)

/-- P02 Algorithm 8.4: the change of step 3. -/
@[expose] noncomputable def unitText [NeZero m] (bsq : ℕ) (a : Input n fun _ : Fin m => q) :
    Alg (SisIdeal n m q) (Option (Fin m → ℤ)) := do
  let p ← pick m
  let c ← pick (2 * bsq.sqrt)
  let x ← Alg.step [8, 4, 1, 1] (Fin.ofNat m p, nonzeroInt bsq.sqrt c)
  unitQuery bsq a x.1 x.2

/-- Theorem 6.6 with the trials `tr`. -/
@[expose]
noncomputable def minimaText (b P κ K η : ℚ) (tr : ∀ _ : (trialSig n).Query, Alg (Ask I O) (QOut n))
    (B : RatMatrix n n) :
    Alg (Ask I O) (Option (Fin n → QVec n)) :=
  ((fromTrials b P κ K η (cols B)).subst (S := trialSig n) tr).bind fun l => .pure (some (toFn l))

/-- Theorem 8.3 with the trials `tr`. -/
@[expose] noncomputable
    def closestText (b P κ K η : ℚ) (tr : ∀ _ : (trialSig (k + 1)).Query, Alg (Ask I O) (QOut (k + 1)))
    (x : RatMatrix k k × QVec k) : Alg (Ask I O) (Option (QVec k)) :=
  ((closest b P κ K η (cols x.1) x.2).subst (S := trialSig (k + 1)) tr).bind fun v => .pure (some v)

end

/-- Proof of Theorem A (a): `ε`, `b`, `η̂` and the parameters `(κ, 2 K)` of the trials of Proposition A.4 are chosen,
and `t` is run with them. The proof stands after Proposition 7.2 and has no number; its marks begin with `[7, 3]`. -/
@[expose] noncomputable def withNumbers {S : Interface} {α : Type} (N n m : ℕ) (ε δ b rs : ℚ)
    (t : (b κ K η : ℚ) → Alg S α) :
    Alg S α := do
  let x ← Alg.step [7, 3, 1] (ε, b)
  let η ← Alg.step [7, 3, 2] (etaApx x.1)
  let y ← Alg.step [7, 3, 3] (0.4 * δ, (2 * trialK N n m δ x.2 η rs : ℚ))
  t x.2 y.1 y.2 η

variable [Draw.Reals]

section
variable {q : Fin m → ℕ}

/-- P02 Algorithm 11.4 with the changes of Proposition A.4, for a procedure that makes at most `l` draws. Algorithms 7.1
and 8.4 are the cases `r = 1`, `t = sisText`, `unitText`. -/
@[expose]
noncomputable def combTrial (r : Fin m → ℚ) (t : Input n q → Alg (Ideal n I O) (Option (Fin m → ℤ))) (δ b η rs : ℚ)
    (l : ℕ) (x : (trialSig n).Query) : Alg (Ask I O) (QOut n) :=
  let p := coinP n m (trialK 1 n m δ b η rs) (l + m * n + 2 * m + 2) δ
  (combScheme n q r).text x.1 (combRunText t x.1) δ b η rs x.2 p

/-- The algorithm of Theorem 6.6 with the trials from the procedure `t`, for `P = 3/2`. -/
@[expose] noncomputable def combMinima (ε : ℚ) (r : Fin m → ℚ) (t : Input n q → Alg (Ideal n I O) (Option (Fin m → ℤ)))
    (δ b rs : ℚ) (l : ℕ) (B : RatMatrix n n) : Alg (Ask I O) (Option (Fin n → QVec n)) :=
  withNumbers 1 n m ε δ b rs fun b κ K η => minimaText b (3 / 2) κ K η (combTrial r t δ b η rs l) B

/-- The algorithm of Theorem 8.3 with the trials from the procedure `t`, for `P = 3/2`. -/
@[expose] noncomputable def combClosest (ε : ℚ) (r : Fin m → ℚ)
    (t : Input (k + 1) q → Alg (Ideal (k + 1) I O) (Option (Fin m → ℤ))) (δ b rs : ℚ) (l : ℕ)
    (x : RatMatrix k k × QVec k) :
    Alg (Ask I O) (Option (QVec k)) :=
  withNumbers 1 (k + 1) m ε δ b rs fun b κ K η => closestText b (3 / 2) κ K η (combTrial r t δ b η rs l) x

end

/-- The algorithm of Theorem A (a). -/
@[expose] noncomputable def thmA₁ (n m q : ℕ) [NeZero q] (bsq : ℕ) (δ : ℚ) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (Fin n → QVec n)) :=
  combMinima (q := fun _ : Fin m => q) (epsPow n m δ cA) 1 (sisText bsq) δ (rootApx (bsq * n)) 1 0 B

/-- The algorithm of Theorem A (b), for `n = k + 1`; the exponent of `ε` is smaller than in (a). -/
@[expose] noncomputable def thmA₂ (k m q : ℕ) [NeZero m] [NeZero q] (bsq : ℕ) (δ : ℚ) (x : RatMatrix k k × QVec k) :
    Alg (SisAsk (k + 1) m q) (Option (QVec k)) :=
  combClosest (q := fun _ : Fin m => q) (epsPow (k + 1) m (unitDelta m bsq δ) cClosest) 1 (unitText bsq)
    (unitDelta m bsq δ) (rootApx (bsq * (k + 1 : ℕ))) 1 (k + 3) x

/-! ## Algorithm 10.9 -/

section
omit [Reals] [Draw.Reals]
variable {N d p q : ℕ}

/-- The matrix of the action on `ℚ^n` of the element of `𝒪` with the coefficient vector `c`. -/
@[expose] def actMat (n : ℕ) (c : Fin N → ℤ) : QMat n := ∑ j, (c j : ℚ) • xMatrix N n ^ (j : ℕ)

/-- Instances of Module-SIS. -/
abbrev MsisInst (N d m q : ℕ) : Type := Fin m → Fin d → Fin N → ZMod q

/-- `‖z‖²` -/
@[expose] def coefSq (z : Fin m → Fin N → ℤ) : ℤ := ∑ i, ∑ j, z i j ^ 2

/-- The matrix `Σ_z`. -/
@[expose] def sigmaMat (n : ℕ) (z : Fin m → Fin N → ℤ) : QMat n := ∑ i, actMat n (z i) * actMat n (conjCoef (z i))

/-- `u = ∑_i z_i y_i` -/
@[expose] def msisScheme (N n m q : ℕ) : Scheme n m (Fin m → Fin N → ℤ) where
  q _ := q
  r _ := 1
  comb z y := ∑ i, actMat n (z i) *ᵥ y i
  nsq z := coefSq z
  sig z := (coefSq z : ℚ)⁻¹ • sigmaMat n z

/-- The coordinates of `g_1, …, g_k'` in the basis `B`. -/
abbrev Frame (N p : ℕ) (B : List (QVec n)) : Type := Fin (B.length / N) → Fin B.length → ZMod p

section
variable {B : List (QVec n)}

/-- The vector `g_i`. -/
@[expose] def Frame.vec (g : Frame N p B) (i : Fin (B.length / N)) : QVec n := (fun j => ((g i j).val : ℚ)) ᵥ* rowsOf B

/-- The matrix whose row `i N + j` holds the coordinates of `x^j g_i`. -/
@[expose] noncomputable def Frame.mat (g : Frame N p B) : Matrix (Fin B.length) (Fin B.length) ℤ := of fun r l =>
  if h : r.1 / N < B.length / N then (coords B ((xMatrix N n ^ (r.1 % N)) *ᵥ g.vec ⟨r.1 / N, h⟩) l).num else 0

/-- The determinant is prime to `p`. -/
@[expose] def Frame.Good (g : Frame N p B) : Prop := IsCoprime g.mat.det p

/-- The matrix of `ι`: it maps the row of `q` times the coordinates in `B` to that of `q` times the coefficients in
`(𝕋_q^𝒪)^k'`. -/
@[expose] noncomputable def Frame.iota (g : Frame N p B) (q : ℕ) : Matrix (Fin B.length) (Fin B.length) (ZMod q) :=
  (g.mat.map (Int.cast : ℤ → ZMod q))⁻¹

end

/-- The coordinate `k N + j` of the coefficient of `x^j` in the entry `k` is less than `n = N d`. -/
theorem index_lt (k : Fin d) (j : Fin N) : k * N + j < N * d :=
  calc k * N + j < (k + 1) * N := by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
    _ ≤ d * N := Nat.mul_le_mul_right N k.2
    _ = N * d := Nat.mul_comm ..

/-- The instance: `ι` is applied to the first `k` entries of each `𝐚_i`. -/
@[expose]
def msisInst (ι : Matrix (Fin k) (Fin k) (ZMod q)) (a : Input (N * d) fun _ : Fin m => q) : MsisInst N d m q :=
  fun l i j =>
    if h : i * N + j < k then ((fun r : Fin k => if h' : r.1 < N * d then a l ⟨r, h'⟩ else 0) ᵥ* ι) ⟨_, h⟩
    else a l ⟨i * N + j, index_lt i j⟩

/-- Exact draws and an oracle for Module-SIS. -/
abbrev MsisIdeal (N d m q : ℕ) : Interface := Ideal (N * d) (MsisInst N d m q) fun _ => Fin m → Fin N → ℤ

/-- Random bits and an oracle for Module-SIS. -/
abbrev MsisAsk (N d m q : ℕ) : Interface := Ask (MsisInst N d m q) fun _ => Fin m → Fin N → ℤ

open Classical in
/-- At most `R` draws of `g`; the family that passes the test is returned with its matrix. -/
@[expose] noncomputable def frameText (p R : ℕ) (B : List (QVec (N * d))) :
    Alg (MsisIdeal N d m q) (Option (Frame N p B × Matrix (Fin B.length) (Fin B.length) ℤ)) :=
  tries R ((pickInput B.length fun _ => p).bind fun g : Frame N p B => (Alg.step [10, 9, 1, 1] g.mat).bind fun M =>
    Alg.step [10, 9, 1, 2] (if IsCoprime M.det p then some (g, M) else none))

open Classical in
/-- The query in step 3. -/
@[expose] noncomputable def msisText (bsq : ℕ) (ι : Matrix (Fin k) (Fin k) (ZMod q))
    (a : Input (N * d) fun _ : Fin m => q) : Alg (MsisIdeal N d m q) (Option (Fin m → Fin N → ℤ)) :=
  (Alg.step [10, 9, 3, 1] (msisInst ι a)).bind fun A => (consult A).bind fun o =>
    Alg.step [10, 9, 3, 2] (o.filter fun z => (ModuleSIS N d m q √bsq).IsSolution A z)

/-- An almost uniform element of `(𝒪_q^e)^m`. -/
@[expose] def padDraw (N e m q p : ℕ) : Alg coinSig (MsisInst N e m q) :=
  tab fun _ => tab fun _ => tab fun _ => Draw.unifMod q p

/-- The oracle for fewer rows. -/
@[expose] def padText (e p : ℕ) (a : MsisInst N d m q) :
    Alg (Ask (MsisInst N (d + e) m q) fun _ => Fin m → Fin N → ℤ) (Option (Fin m → Fin N → ℤ)) :=
  (padDraw N e m q p).coined.bind fun w => (Alg.step [10, 2, 2] fun i => Fin.append (a i) (w i)).bind query

/-- The precision of the appended elements. -/
@[expose] def padP (N e m : ℕ) (δ : ℚ) : ℕ := Nat.clog 2 ⌈2 * (m * (e * N)) / δ⌉₊

end

/-- P02 Algorithm 10.9 with the changes of Proposition A.4; `q` is a power of the prime `p`. -/
@[expose] noncomputable def mtrialCoins (N d m p q bsq : ℕ) (δ b η : ℚ) (x : (trialSig (N * d)).Query) :
    Alg (MsisAsk N d m q) (QOut (N * d)) := do
  let R ← Alg.step [10, 9, 0, 1] (UnaryNumber.mk (triesOf (N * d) m δ))
  let k ← Alg.step [10, 9, 0, 2]
    (UnaryNumber.mk (coinP (N * d) m (trialK N (N * d) m δ b η 1) (msisDraws (N * d) m R.n) δ))
  let o ← (frameText p R.n x.1).subst (withCoins k.n)
  o.elim (.pure (0, none)) fun g => (Alg.step [10, 9, 2] (g.2.map (Int.cast : ℤ → ZMod q))⁻¹).bind fun ι =>
    (msisScheme N (N * d) m q).text x.1 (combRunText (msisText bsq ι) x.1) δ b η 1 x.2 k.n

omit [Reals] [Draw.Reals] in
/-- Proof of Theorem 10.2: the prime `p` is computed from `q`, and `t` is run with it. -/
@[expose] def withPrime {S : Interface} {α : Type} (q : ℕ) (t : ℕ → Alg S α) : Alg S α :=
  (Alg.step [10, 2, 3] (primeOf q)).bind t

variable [∀ h k, (smithTask h k).Method]

/-- Theorem 6.6 for module lattices, with the trials `tr`. -/
@[expose]
noncomputable def minimaTextO (N : ℕ) (X : QMat n) (b P κ K η : ℚ)
    (tr : ∀ _ : (trialSig n).Query, Alg (Ask I O) (QOut n)) (B : RatMatrix n n) :
    Alg (Ask I O) (Option (Fin n → QVec n)) :=
  ((fromTrialsO N X b P κ K η (cols B)).subst (S := trialSig n) tr).bind fun l => .pure (some (toFn l))

/-- The algorithm of Theorem 10.2. -/
@[expose] noncomputable def thmM (N d m q bsq : ℕ) (δ : ℚ) (B : RatMatrix (N * d) (N * d)) :
    Alg (MsisAsk N d m q) (Option (Fin (N * d) → QVec (N * d))) :=
  withPrime q fun p =>
    withNumbers N (N * d) m (epsPow (N * d) m δ cMod) δ (rootApx (bsq * (N * d : ℕ))) 1 fun b κ K η =>
      minimaTextO N (xMatrix N (N * d)) b (3 / 2) κ K η (mtrialCoins N d m p q bsq δ b η) B

/-- Theorem 10.2 with the oracle for fewer rows. -/
@[expose] noncomputable def lowerText (N d e m q bsq : ℕ) (δ : ℚ) (B : RatMatrix (N * d) (N * d)) :
    Alg (MsisAsk N (d + e) m q) (Option (Fin (N * d) → QVec (N * d))) :=
  (Alg.step [10, 2, 1] (UnaryNumber.mk (padP N e m δ))).bind fun p =>
    (thmM N d m q bsq (δ / 2) B).via (fun _ => msisBd N m bsq) (padText e p.n)

end QL.P02
