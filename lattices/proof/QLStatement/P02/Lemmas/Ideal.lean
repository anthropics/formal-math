/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.P02.Lemmas.Notions
public import QLStatement.P02.Text.Tower
public import PaperDetails.Common.Mixtures

/-! TRUSTED. Paper 2, Part 1: the idealized trials, which use real numbers and exact samples and are given by their
distributions; combining procedures. -/

public section

namespace QL.P02

open Euclid Real Submodule MeasureTheory Matrix Common End
open scoped InnerProductSpace

variable {n m : ℕ} {Z Tr T : Type}

/-! ## The steps that Algorithms 7.1, 8.4, 10.9 and 11.4 share -/

/-- `s⁺ = max {s, η̂ ‖B̃‖ / r_*}` -/
@[expose] noncomputable def sPlus (η rs : ℚ) (B : List (QVec n)) (s : ℚ) : ℝ :=
  max s (η * maxGramSchmidtNorm (fam B) / rs)

/-- `Υ = ln (s⁺ / s)` -/
@[expose] noncomputable def ups (η rs : ℚ) (B : List (QVec n)) (s : ℚ) : ℝ := log (sPlus η rs B s / s)

/-- `T = C (m n + ln (n m (Υ + 1) / δ))` -/
@[expose] noncomputable def cutoff (C : ℝ) (n m : ℕ) (δ Υ : ℝ) : ℝ := C * (m * n + log (n * m * (Υ + 1) / δ))

/-- `K = 13 (Υ + 1) T` -/
@[expose] noncomputable def trialBound (C : ℝ) (n m : ℕ) (δ Υ : ℝ) : ℝ := 13 * (Υ + 1) * cutoff C n m δ Υ

/-- The bound of step 5 is within three percent of `T`. -/
structure NearCutoff (C : ℝ) (n m : ℕ) (δ Υ : ℝ) (T : Bool × ℝ → ℝ) : Prop where
  le_C : cT ≤ C
  meas : Measurable T
  lower : ∀ c, c.2 ∈ Set.Icc (0 : ℝ) 1 → cutoff C n m δ Υ / 1.03 ≤ T c
  upper : ∀ c, c.2 ∈ Set.Icc (0 : ℝ) 1 → T c ≤ 1.03 * cutoff C n m δ Υ

/-- The space `ℝⁿ ⊗ ℝ^m` of the matrices `X`. -/
abbrev Pts (n m : ℕ) : Type := Tens (Vec (Fin n)) (Fin m)

/-- Step 1: a uniform bit `𝔟` and a uniform number `t ∈ [0, 1]`. -/
@[expose] noncomputable def coin : Measure (Bool × ℝ) :=
  (PMF.uniformOfFintype Bool).toMeasure.prod (volume.restrict (Set.Icc 0 1))

/-- Step 1: the width `σ`, which is `s` for `𝔟 = 0` and `s e^(t Υ)` for `𝔟 = 1`. -/
@[expose] noncomputable def width (s Υ : ℝ) (c : Bool × ℝ) : ℝ := if c.1 then s * exp (c.2 * Υ) else s

namespace Scheme

variable (S : Scheme n m Z) (B : List (QVec n))

/-- Step 2: `y_l ∼ D_(q_l⁻¹ M, r_l σ)`. -/
@[expose] noncomputable def draw (σ : ℝ) : PMF (Fin m → QVec n) := PMF.pi fun l => Draw.exact (S.fine B l) (S.r l * σ) 0

/-- `σ X`, with the columns `y_l / r_l`. -/
@[expose] noncomputable def tens (y : Fin m → QVec n) : Pts n m :=
  WithLp.toLp 2 fun l => (S.r l : ℝ)⁻¹ • toSpace (y l)

/-- `X`, with the columns `y_l / (r_l σ)`. -/
@[expose] noncomputable def pt (σ : ℝ) (y : Fin m → QVec n) : Pts n m := σ⁻¹ • S.tens y

/-- `û = u / (σ ‖z‖)` -/
@[expose]
noncomputable def uhat (σ : ℝ) (z : Z) (y : Fin m → QVec n) : Vec (Fin n) := (σ * √(S.nsq z))⁻¹ • toSpace (S.comb z y)

/-- Steps 2 and 3 at the width `σ`; `K` gives the outcome or the transcript of step 3. -/
@[expose] noncomputable def raw (K : (Fin m → QVec n) → PMF T) (σ : ℝ) : PMF (Raw n m T) := do
  let y ← S.draw B σ
  let y' ← S.draw B σ
  let o ← K y
  return ⟨y, y', o⟩

/-- Step 4: the matrix `R`. -/
@[expose] noncomputable def matrix (Υ σ : ℝ) (bit : Bool) (w : Raw n m (Option Z)) : Matrix (Fin n) (Fin n) ℝ :=
  match w.o with
  | none => 0
  | some z =>
    if bit then (2 * π * Υ) • ((S.pt σ w.y).mat * (S.pt σ w.y).matᵀ - (S.pt σ w.y').mat * (S.pt σ w.y').matᵀ)
    else (1.6 / n : ℝ) •
      ((2 * π) • vecMulVec (S.uhat σ z w.y).ofLp (S.uhat σ z w.y).ofLp - (projL B * S.sig z).map Rat.cast)

/-- The condition of step 5: `‖X‖² > T` or `‖X'‖² > T`. -/
@[expose] def Large (T σ : ℝ) (w : Raw n m (Option Z)) : Prop := T < ‖S.pt σ w.y‖ ^ 2 ∨ T < ‖S.pt σ w.y'‖ ^ 2

/-- Step 5: the vector `u` is returned if `χ = 1`, `𝔟 = 0` and `‖u‖ ≤ b s`. -/
@[expose] def vector (b s : ℚ) (bit : Bool) (w : Raw n m (Option Z)) : Option (QVec n) :=
  (S.formed bit w).filter (normSq · ≤ (b * s) ^ 2)

open Classical in
/-- Step 5: the output. -/
@[expose] noncomputable def out (b s : ℚ) (Υ T σ : ℝ) (bit : Bool) (w : Raw n m (Option Z)) : TrialOut n :=
  (if S.Large T σ w then 0 else S.matrix B Υ σ bit w, S.vector b s bit w)

/-- Steps 1 to 5; `run` gives the answer if `χ = 1`. The bound in step 5 may depend on `𝔟` and `t` (proof of
Proposition A.4). -/
@[expose] noncomputable def trial (run : (Fin m → QVec n) → PMF (Option Z)) (b s : ℚ) (Υ : ℝ) (T : Bool × ℝ → ℝ) :
    Measure (TrialOut n) :=
  coin.bind fun c => ((S.raw B run (width s Υ c)).map (S.out B b s Υ (T c) (width s Υ c) c.1)).toMeasure

end Scheme

/-! ## Combining procedures, Algorithm 11.4

`𝕋_q^n` is identified with `ℤ_q^n` by division by `q`. The index set is `Fin m`. The output `ζ` is held by the integers
`c_l = ζ_l / r_l`. -/

/-- `ĉ = (c_l r_l)_l` -/
@[expose] noncomputable def hat (r : Fin m → ℚ) (c : Fin m → ℤ) : Vec (Fin m) := toSpace fun l => c l * r l

/-- `a'` is the translate of `a` by `v ⊗ x`. -/
@[expose] def Translate {q : Fin m → ℕ} (r : Fin m → ℚ) (v : Fin n → ℤ) (x : Vec (Fin m)) (a a' : Input n q) : Prop :=
  ∀ l, ∃ k : ℤ, (k : ℝ) = q l * r l * x l ∧ ∀ i, a' l i = a l i + (k * v i : ℤ)

section
variable {q : Fin m → ℕ} [∀ l, NeZero (q l)]

/-- Definition 11.3 without the conditions on the numbers and the last clause of (Periodicity); `per τ` is the basis of
`Π(τ)`. The transcripts are those that are produced on some input. -/
structure Combines (r : Fin m → ℚ) (h δ₀ : ℝ) (K : Input n q → PMF Tr) (res : Tr → Option (Fin m → ℤ))
    (per : Tr → Fin m → Vec (Fin m)) : Prop where
  sound : ∀ a, ∀ τ ∈ (K a).support, ∀ c, res τ = some c → 0 < ‖hat r c‖ ∧ ‖hat r c‖ ≤ h ∧ ∀ i, ∃ z : ℤ, a.eval c i = z
  basis : ∀ a, ∀ τ ∈ (K a).support, res τ ≠ none → LinearIndependent ℝ (per τ) ∧ maxGramSchmidtNorm (per τ) ≤ 1 ∧
    ∀ x ∈ spannedLattice (per τ), ∀ l, ∃ k : ℤ, (k : ℝ) = q l * r l * x l
  inv : ∀ a₀, ∀ τ ∈ (K a₀).support, res τ ≠ none → ∀ a a' v, ∀ x ∈ spannedLattice (per τ), Translate r v x a a' →
    K a' τ = K a τ
  complete : δ₀ ≤ (((uniformLaw (Input n q)).bind K).map res).prob {o | o ≠ none}

/-- P02 Definition 11.3: a combining procedure with parameters `(m, h, ϱ, r_*)` and success probability at least
`δ₀`. -/
structure IsCombining (r : Fin m → ℚ) (h ϱ : ℝ) (rs : ℚ) (δ₀ : ℝ) (K : Input n q → PMF Tr)
    (res : Tr → Option (Fin m → ℤ))
    (per : Tr → Fin m → Vec (Fin m)) : Prop extends Combines r h δ₀ K res per where
  one_le_h : 1 ≤ h
  one_le : 1 ≤ ϱ
  rs_pos : 0 < rs
  rs_le_one : rs ≤ 1
  delta_mem : δ₀ ∈ Set.Ioc 0 1
  le_mul : ∀ l, ϱ ≤ q l * r l
  rs_le : ∀ l, rs ≤ r l
  r_le : ∀ l, r l ≤ 1
  unit : ∀ a, ∀ τ ∈ (K a).support, ∀ c, res τ = some c → ∀ i, ⟪per τ i, hat r c⟫_ℝ ≠ 0 →
    (∀ j < i, ⟪per τ j, hat r c⟫_ℝ = 0) → |⟪per τ i, hat r c⟫_ℝ| = 1

/-- `K` is the distribution of the output of such a procedure; the transcripts lie in a countable set. -/
@[expose] def CombiningLaw (r : Fin m → ℚ) (h ϱ : ℝ) (rs : ℚ) (δ₀ : ℝ) (K : Input n q → PMF (Option (Fin m → ℤ))) :
    Prop :=
  ∃ (Tr : Type) (_ : Countable Tr) (𝒦 : Input n q → PMF Tr) (res per : _),
    IsCombining r h ϱ rs δ₀ 𝒦 res per ∧ K = fun a => (𝒦 a).map res

/-- Step 3, for a procedure `K` that is run on the input `𝐚`. -/
@[expose]
noncomputable def combRun {T : Type} (B : List (QVec n)) (K : Input n q → PMF T) (y : Fin m → QVec n) : PMF T :=
  (uniformLaw (Input (n - B.length) q)).bind fun w => K (formInput B y w)

/-- P02 Algorithm 11.4: a trial from a combining procedure, with the bound `T` in step 5. -/
@[expose] noncomputable def ctrialWith (r : Fin m → ℚ) (K : Input n q → PMF (Option (Fin m → ℤ))) (b η rs : ℚ)
    (B : List (QVec n)) (s : ℚ) (T : Bool × ℝ → ℝ) : Measure (TrialOut n) :=
  (combScheme n q r).trial B (combRun B K) b s (ups η rs B s) T

@[expose, inherit_doc ctrialWith]
noncomputable def ctrial (C : ℝ) (r : Fin m → ℚ) (K : Input n q → PMF (Option (Fin m → ℤ))) (δ₀ : ℝ) (b η rs : ℚ)
    (B : List (QVec n)) (s : ℚ) : Measure (TrialOut n) :=
  ctrialWith r K b η rs B s fun _ => cutoff C n m δ₀ (ups η rs B s)

end

/-! ## Algorithms 7.1, 8.4 and 10.9 -/

/-- Oracles for `SIS_(n,m,q,β)`. -/
abbrev SisOrc (n m q : ℕ) : Type := RandomFunction (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ

/-- Oracles for Module-SIS. -/
abbrev MsisOrc (N d m q : ℕ) : Type := RandomFunction (MsisInst N d m q) fun _ => Fin m → Fin N → ℤ

section
variable {N d p q : ℕ}

open Classical in
/-- The query in step 3 of Algorithm 10.9: the answer if it is a solution. -/
@[expose] noncomputable def msisStep {B : List (QVec (N * d))} (β : ℝ) (𝒪 : MsisOrc N d m q) (g : Frame N p B)
    (a : Input (N * d) fun _ : Fin m => q) : PMF (Option (Fin m → Fin N → ℤ)) :=
  (𝒪 (msisInst (g.iota q) a)).map fun o => o.filter fun z => (ModuleSIS N d m q β).IsSolution (msisInst (g.iota q) a) z

/-- The map `(c_i) ↦ ∑ c_i g_i`, on coefficient vectors `c / q`, is an isomorphism `(𝕋_q^𝒪)^k' → q⁻¹ M / M`. -/
structure Frame.IsIso [NeZero N] {n : ℕ} {B : List (QVec n)} (g : Frame N p B) (q : ℕ) : Prop where
  unit : IsUnit (g.mat.map (Int.cast : ℤ → ZMod q))
  kernel (c : Fin (B.length / N) → Fin N → ℤ) :
    (q : ℚ)⁻¹ • ∑ i, actMat n (c i) *ᵥ g.vec i ∈ listSpan ℤ B ↔ ∀ i j, (q : ℤ) ∣ c i j
  onto : ∀ y ∈ listSpan ℤ B, ∃ c : Fin (B.length / N) → Fin N → ℤ,
    (q : ℚ)⁻¹ • y - (q : ℚ)⁻¹ • ∑ i, actMat n (c i) *ᵥ g.vec i ∈ listSpan ℤ B
  linear (r : Negacyclic ℤ N) (c c' : Fin (B.length / N) → Negacyclic ℤ N) :
    (q : ℚ)⁻¹ • ∑ i, actMat n (r * c i + c' i).coefficients *ᵥ g.vec i =
      actMat n r.coefficients *ᵥ ((q : ℚ)⁻¹ • ∑ i, actMat n (c i).coefficients *ᵥ g.vec i) +
        (q : ℚ)⁻¹ • ∑ i, actMat n (c' i).coefficients *ᵥ g.vec i

/-- The number of draws of `g`, at most `C (n + lg (m / δ))`. -/
@[expose] noncomputable def frameTries (C n m : ℕ) (δ : ℝ) : ℕ := C * (n + Nat.log 2 ⌊m / δ⌋₊)

open Classical in
/-- At most `R` draws of `g`. -/
@[expose]
noncomputable def frameLaw (N p : ℕ) [NeZero p] {n : ℕ} (B : List (QVec n)) (R : ℕ) : PMF (Option (Frame N p B)) :=
  ((uniformLaw (Frame N p B)).map fun g => if g.Good then some g else none).tries R

variable [NeZero q]

/-- P02 Algorithm 10.9: a trial for Module-SIS, with the bound `T` in step 5. In step 4, `û` lies in `V`, so that
`π_V û ûᵀ = û ûᵀ`. -/
@[expose] noncomputable def mtrialWith (p : ℕ) [NeZero p] (R : ℕ) (β : ℝ) (𝒪 : MsisOrc N d m q) (b η : ℚ)
    (B : List (QVec (N * d))) (s : ℚ) (T : Bool × ℝ → ℝ) : Measure (TrialOut (N * d)) :=
  (frameLaw N p B R).mix fun o => o.elim (.dirac (0, none)) fun g =>
    (msisScheme N (N * d) m q).trial B (combRun B (msisStep β 𝒪 g)) b s (ups η 1 B s) T

open Classical in
/-- The query in step 3 of Algorithm 7.1: the answer if it is a solution (`χ = 1`). -/
@[expose]
noncomputable def sisStep (β : ℝ) (𝒪 : SisOrc n m q) (a : Input n fun _ : Fin m => q) : PMF (Option (Fin m → ℤ)) :=
  (𝒪 (sisMat a)).map fun o => o.filter fun z => (SIS n m q β).IsSolution (sisMat a) z

/-- P02 Algorithm 7.1: the steps of `Scheme.trial` for `q_l = q`, `r_l = r_* = 1`. -/
@[expose] noncomputable def strial (C β : ℝ) (𝒪 : SisOrc n m q) (δ : ℝ) (b η : ℚ) (B : List (QVec n)) (s : ℚ) :
    Measure (TrialOut n) :=
  ctrial C 1 (sisStep β 𝒪) δ b η 1 B s

/-- Steps 2 to 5 of Algorithm 7.1; `query 𝐚` is the answer `z` if `χ = 1`, and `none` if `χ = 0`. -/
@[expose]
noncomputable def sisSteps (query : (Input n fun _ : Fin m => q) → PMF (Option (Fin m → ℤ))) (b s : ℚ) (Υ T : ℝ)
    (B : List (QVec n)) (bit : Bool) (σ : ℝ) : PMF (TrialOut n) := do
  let y ← PMF.pi fun _ : Fin m => Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0
  let y' ← PMF.pi fun _ : Fin m => Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0
  let X : Pts n m := WithLp.toLp 2 fun i => σ⁻¹ • toSpace (y i)
  let X' : Pts n m := WithLp.toLp 2 fun i => σ⁻¹ • toSpace (y' i)
  let w ← uniformLaw (Input (n - B.length) fun _ : Fin m => q)
  let o ← query (formInput B y w)
  let R : Matrix (Fin n) (Fin n) ℝ := o.elim 0 fun z =>
    let û := ‖hat 1 z‖⁻¹ • ∑ i, hat 1 z i • X i
    if bit then (2 * π * Υ) • (X.mat * X.matᵀ - X'.mat * X'.matᵀ)
    else (1.6 / n : ℝ) • ((2 * π) • vecMulVec û.ofLp û.ofLp - matR (projL B))
  return (if T < ‖X‖ ^ 2 ∨ T < ‖X'‖ ^ 2 then 0 else R, o.bind fun z =>
    let u := ∑ i, (z i : ℚ) • y i
    if bit = false ∧ ‖toSpace u‖ ≤ b * s then some u else none)

/-- P02 Algorithm 7.1, written out: step 1 and the numbers `s⁺`, `Υ`, `T`. -/
@[expose] noncomputable def sisAlg (query : (Input n fun _ : Fin m => q) → PMF (Option (Fin m → ℤ))) (C δ : ℝ) (b η : ℚ)
    (B : List (QVec n)) (s : ℚ) : Measure (TrialOut n) :=
  let Υ := log (max (s : ℝ) (η * maxGramSchmidtNorm (fam B)) / s)
  let T := C * (m * n + log (n * m * (Υ + 1) / δ))
  coin.bind fun c => (sisSteps query b s Υ T B c.1 (width s Υ c)).toMeasure

variable [NeZero m]

open Classical in
/-- The change of step 3 in Algorithm 8.4, with the position `p` and the entry `j`. -/
@[expose] noncomputable def unitKernel (β : ℝ) (𝒪 : SisOrc n m q) (a : Input n fun _ : Fin m => q) :
    PMF (Fin m × ℤ × Option (Fin m → ℤ)) := do
  let p ← uniformLaw (Fin m)
  let j ← PMF.uniformOnSet ((Finset.Icc (-⌊β⌋) ⌊β⌋).erase 0)
  let h : ℤ := Int.gcd j q
  let ξ ← PMF.uniformOnSet (Finset.univ.filter fun ξ : Fin n → ZMod q => j • ξ = h • a p)
  let A := sisMat (Function.update a p ξ)
  let o ← 𝒪 A
  return (p, j, (o.filter fun z => (SIS n m q β).IsSolution A z ∧ z p = j).map fun z => Function.update z p h)

@[expose, inherit_doc unitKernel]
noncomputable def unitStep (β : ℝ) (𝒪 : SisOrc n m q) (a : Input n fun _ : Fin m => q) : PMF (Option (Fin m → ℤ)) :=
  (unitKernel β 𝒪 a).map (·.2.2)

open Classical in
/-- The change of step 3 in Algorithm 8.4, with the query and the answer of the oracle before the new answer
(`map_unitRecord`). -/
@[expose] noncomputable def unitRecord (β : ℝ) (𝒪 : SisOrc n m q) (a : Input n fun _ : Fin m => q) :
    PMF ((Matrix (Fin n) (Fin m) (ZMod q) × Option (Fin m → ℤ)) × Option (Fin m → ℤ)) := do
  let p ← uniformLaw (Fin m)
  let j ← PMF.uniformOnSet ((Finset.Icc (-⌊β⌋) ⌊β⌋).erase 0)
  let h : ℤ := Int.gcd j q
  let ξ ← PMF.uniformOnSet (Finset.univ.filter fun ξ : Fin n → ZMod q => j • ξ = h • a p)
  let A := sisMat (Function.update a p ξ)
  let o ← 𝒪 A
  return ((A, o), (o.filter fun z => (SIS n m q β).IsSolution A z ∧ z p = j).map fun z => Function.update z p h)

/-- P02 Algorithm 8.4: Algorithm 7.1 with the changed step 3. -/
@[expose] noncomputable def utrial (C β : ℝ) (𝒪 : SisOrc n m q) (δ : ℝ) (b η : ℚ) (B : List (QVec n)) (s : ℚ) :
    Measure (TrialOut n) := ctrial C 1 (unitStep β 𝒪) δ b η 1 B s

end

/-! ## The hypotheses on the numbers -/

/-- The hypotheses that Propositions 7.2, 11.5 and Lemma 8.5 share, apart from the lower bound for `q` or `ϱ`; those of
Proposition 10.10 imply them. `h` is `β` for SIS. -/
structure Params (n m : ℕ) (h ε δ : ℝ) (b P η : ℚ) : Prop where
  two_le : 2 ≤ n
  one_le : 1 ≤ m
  delta_pos : 0 < δ
  delta_le : δ ≤ 1
  eps_pos : 0 < ε
  eps_le : ε ≤ δ / (10 ^ 5 * n ^ 3 * m ^ 2)
  one_le_h : 1 ≤ h
  le_b : h * √n ≤ b
  le_P : √2 ≤ P
  le_eta : integerSmoothing ε ≤ η
  eta_le : η ≤ 2 * integerSmoothing ε

/-- The hypotheses of Proposition 10.10, apart from the lower bound for `q`. -/
structure MsisNumbers (a d m p q : ℕ) (β δ ε : ℝ) (b P η : ℚ) : Prop where
  two_le : 2 ≤ 2 ^ a * d
  one_le : 1 ≤ m
  prime : p.Prime
  pow : ∃ e, 1 ≤ e ∧ q = p ^ e
  one_le_beta : 1 ≤ β
  delta_pos : 0 < δ
  delta_le : δ ≤ 1
  le_b : β * √(2 ^ a * d : ℕ) ≤ b
  le_P : √2 ≤ P
  eps_pos : 0 < ε
  eps_le : ε ≤ (δ / ((2 ^ a * d : ℕ) * m)) ^ cM
  le_eta : integerSmoothing ε ≤ η
  eta_le : η ≤ 2 * integerSmoothing ε

/-- The condition under which the samples of step 2 can be drawn: `x ≥ 2 b √(ln (2 n + 4) / π)`. -/
abbrev Drawable (n : ℕ) (b : ℚ) (x : ℝ) : Prop := 2 * b * √(log (2 * n + 4) / π) ≤ x

/-- At all widths `σ ≥ s`, the discrete Gaussians of step 2 satisfy the condition of Fact 2.3 (e). -/
@[expose] def Scheme.CanDraw (S : Scheme n m Z) (B : List (QVec n)) (s : ℚ) : Prop :=
  ∀ σ : ℝ, s ≤ σ → ∀ l, maxGramSchmidtNorm (fam (S.fine B l)) * √(log (2 * (S.fine B l).length + 4) / π) ≤ S.r l * σ

/-- With exact draws and the oracle `𝒪`, the output of `t` has the law `μ`. -/
@[expose] def IdealLaw {I α : Type} {O : I → Type} (𝒪 : RandomFunction I O) (t : Alg (Ideal n I O) α) (μ : PMF α) :
    Prop :=
  t.Distributed (.fresh (S := Ideal n I O) (Sum.rec Draw.exactLaw 𝒪)) μ

/-- Fact A.1 (c): the choices `l` and at most `k` further ones, the last one first; `κ l` is the law of the next choice
after the choices `l`, which is `none` if the procedure stops. -/
@[expose] noncomputable def choices {α : Type} (κ : List α → PMF (Option α)) : ℕ → List α → PMF (List α)
  | 0, l => .pure l
  | k + 1, l => (κ l).bind fun o => o.elim (.pure l) fun a => choices κ k (a :: l)

end QL.P02
