/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Search
public import QLStatement.P02.Text.Trial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Tie.Guest.Clocked
public import PaperDetails.Common.Letters

/-! TRUSTED. Paper 2, Section 11: the algorithms for small moduli; the clauses which say that programs execute them. -/

public section

namespace QL.P02

open Real Matrix Common Alg End

variable {n m q : ℕ}

/-! ## The parameters of Algorithm 11.8 (Table 11.1) -/

/-- A value that suffices for the constant `C` in the definition of `ϱ₀`. -/
@[expose] def cRho : ℕ := 10

/-- The numbers `β²` and `δ` of Proposition 11.6, for given `n`, `m`, `q`, and the number `ϱ₀`, from which the other
rows of Table 11.1 are formed. -/
structure Tw (n m q : ℕ) : Type where
  bsq : ℕ
  δ : ℚ
  ϱ₀ : ℕ

/-- The hypotheses of Proposition 11.6 on the numbers. -/
structure TowerNumbers (n m q bsq : ℕ) (δ : ℚ) : Prop where
  two_le_n : 2 ≤ n
  two_le_m : 2 ≤ m
  two_le_q : 2 ≤ q
  one_le : 1 ≤ bsq
  lt : bsq < q ^ 2
  pos : 0 < δ
  le_one : δ ≤ 1

namespace Tw

variable (T : Tw n m q)

/-- `ω = 1 - β²/q²` -/
@[expose] def ω : ℚ := 1 - T.bsq / q ^ 2
/-- `δ₁ = δ/(m q)` -/
@[expose] def δ₁ : ℚ := T.δ / (m * q)

/-- The hypotheses of Proposition 11.6, and the first row of P02 Table 11.1; the other rows follow. -/
structure Valid : Prop extends TowerNumbers n m q T.bsq T.δ where
  ϱ₀_eq : T.ϱ₀ = ⌈cRho * √(n * logb 2 n / T.ω)⌉₊

/-- The numbers `β²` and `δ` with their `ϱ₀`. -/
noncomputable abbrev ofNumbers (bsq : ℕ) (δ : ℚ) : Tw n m q :=
  ⟨bsq, δ, ⌈cRho * √(n * logb 2 n / (1 - bsq / q ^ 2 : ℚ))⌉₊⟩

/-- `d`, the least integer `d ≥ 2` with `q^(d-1) ≥ ϱ₀` (`isLeast_d`) -/
@[expose] noncomputable def d : ℕ := max 2 (Nat.clog q T.ϱ₀ + 1)
/-- `ϑ`, the factor by which a level contracts the squared norm -/
@[expose] def ϑ : ℚ := (1 + T.ω / 2) * (1 - T.ω)
/-- `j_*`, the least `j` with `ϑ^j ϱ₀² ≤ 1` (`isLeast_js`) -/
@[expose] noncomputable def js : ℕ := sInf {j | T.ϑ ^ j * T.ϱ₀ ^ 2 ≤ 1}
/-- `R_j`, the bound for the squared norms in the list of level `j` -/
@[expose] noncomputable def R : ℕ → ℚ
  | 0 => T.ϱ₀ ^ 2
  | j + 1 => 1 + T.ϑ * R j
/-- `h²`, the bound for the squared norm of the output -/
@[expose] def hsq : ℚ := 1 + 3 * T.ϑ * q ^ 2 / T.ω
/-- `E_j`, the exponent of `q` at level `j` -/
@[expose] noncomputable def E (j : ℕ) : ℕ := T.d * (T.js + 1 - j)
/-- `g`, the lower bound for the success probability of an attempt -/
@[expose] def g : ℚ := T.δ₁ * T.ω / 6
/-- `a₀`, the number of tuples for a stage other than the last -/
@[expose] noncomputable def a₀ : ℕ := ⌈(Nat.clog 2 (2 * T.d) : ℚ) / T.δ₁⌉₊
/-- `a`, the number of tuples of a batch -/
@[expose] noncomputable def a : ℕ := (T.d - 1) * T.a₀ + 1
/-- `μ`, the number of batches -/
@[expose] noncomputable def μ : ℕ := ⌈8 / T.g * Nat.clog 2 (40 * (T.js + 1))⌉₊
/-- `p`, the length of a list -/
@[expose] noncomputable def p : ℕ := T.a * T.μ * m
/-- `p'`, the number of indices of a level `1 ≤ j ≤ j_*` -/
@[expose] noncomputable def p' : ℕ := ⌈4 * T.p / T.g⌉₊
/-- `p''`, the number of indices of the last level -/
@[expose] def p'' : ℕ := ⌈8 / T.g⌉₊
/-- `m̄`, the number of all indices -/
@[expose] noncomputable def mb : ℕ := T.p + T.js * T.p' + T.p''

/-- The level of an index; `I` is `Fin m̄`, ordered so that the level is nondecreasing. -/
@[expose] noncomputable def level (l : ℕ) : ℕ := if l < T.p then 0 else min ((l - T.p) / T.p' + 1) (T.js + 1)

/-- The indices of level `j`, in increasing order. -/
@[expose] noncomputable def indices (j : ℕ) : List (Fin T.mb) := (List.finRange T.mb).filter fun l => T.level l = j

/-- `q_l` -/
@[expose]
noncomputable def modulus (l : Fin T.mb) : ℕ := if T.level l = 0 then q ^ T.E 0 else q ^ (T.E (T.level l) + T.d)

instance instNeZeroNatModulus [NeZero q] (l : Fin T.mb) : NeZero (T.modulus l) := ⟨by
  unfold modulus
  split <;> exact NeZero.ne _⟩

/-- `r_l` -/
@[expose] noncomputable def width (l : Fin T.mb) : ℚ :=
  if T.level l = 0 then T.ϱ₀ * q / q ^ T.E 0 else if T.level l ≤ T.js then q / q ^ T.E (T.level l) else 1

/-- `r_*` -/
@[expose] noncomputable def rs : ℚ := 1 / q ^ T.E 0

/-- The number of successful attempts that level `j` needs. -/
@[expose] noncomputable def target (j : ℕ) : ℕ := if j ≤ T.js then T.p else 1

/-- A bound for the number of steps (calls and rounds of loops) in a run: the `a m̄` queries, and the other steps. -/
@[expose]
noncomputable def steps : ℕ := 1 + 2 * (T.js + 1) + T.mb * (3 + 2 * T.d) + T.a * T.mb * (4 * m + 4) + T.a * T.mb

end Tw

/-! ## Algorithm 11.8 -/

/-- The element of `ℤ_q` that the rational number `x` with `q x ∈ ℤ` represents. -/
@[expose] def readRat (q : ℕ) (x : ℚ) : ZMod q := (⌊q * Int.fract x⌋ : ℤ)

/-- A representative in `ℚ^n` of `𝐚(c) = ∑_l c_l 𝐚_l ∈ (ℚ/ℤ)^n`. -/
@[expose]
def Input.eval {q : Fin m → ℕ} (a : Input n q) (c : Fin m → ℤ) : QVec n := fun i => ∑ l, (c l : ℚ) * ((a l i).val / q l)

/-- The element `𝐚(c)` of `𝕋_Q^n`, as an element of `ℤ_Q^n`. -/
@[expose] def Input.read {q : Fin m → ℕ} (a : Input n q) (Q : ℕ) (c : Fin m → ℤ) : Fin n → ZMod Q :=
  fun i => readRat Q (a.eval c i)

/-- The answer `z` to `A` is a solution with `⟨φ, z⟩ ≡ 1` and `z_i₀ ≠ 0`. -/
@[expose]
def Hits (bsq : ℕ) (x : Fin m × (Fin m → ZMod q)) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) : Prop :=
  (SIS n m q √bsq).IsSolution A z ∧ (x.2 ⬝ᵥ fun t => (z t : ZMod q)) = 1 ∧ z x.1 ≠ 0

namespace Tw

variable (T : Tw n m q)

/-- `ℤ^I` -/
abbrev ZV : Type := Fin T.mb → ℤ

/-- `q^(-k) y` -/
@[expose] def shrink (k : ℕ) (y : T.ZV) : T.ZV := fun l => y l / q ^ k

/-- `‖ĉ‖²` -/
@[expose] noncomputable def normHat (c : T.ZV) : ℚ := ∑ l, (c l * T.width l) ^ 2

/-- The tuple at the position `s` of the batch number `β` of the list `P`, all counted from `0`. -/
@[expose]
noncomputable def tupleAt (P : List T.ZV) (β s : ℕ) : Fin m → T.ZV := fun t => P.getD ((β * T.a + s) * m + t) 0

/-- The positions of the tuples `(τ, 1), (τ, 2), …` in a batch. -/
@[expose] noncomputable def positions (τ : ℕ) : List ℕ := List.range' ((τ - 1) * T.a₀) (if τ < T.d then T.a₀ else 1)

/-- `ψ_t ς_t` -/
@[expose] noncomputable def coef (τ : ℕ) (ς : Fin m → Bool) (i₀ t : Fin m) : ℤ :=
  if τ = T.d ∧ t = i₀ then 0 else if ς t then 1 else -1

/-- `q^(-(d-τ)) ∑_t ψ_t ς_t z_t y_t` -/
@[expose] noncomputable def gain (τ : ℕ) (y : Fin m → T.ZV) (ς : Fin m → Bool) (i₀ : Fin m) (z : Fin m → ℤ) : T.ZV :=
  ∑ t, (T.coef τ ς i₀ t * z t) • T.shrink (T.d - τ) (y t)

/-- `w_l^(0)` for `l ∈ I_j` -/
@[expose] noncomputable def start (j : ℕ) (l : Fin T.mb) : T.ZV := Pi.single l (q ^ T.E j)

/-- What level `j` keeps of a result `w`: the vector `w/q`, or `w` at the last level. -/
@[expose] noncomputable def kept (j : ℕ) (w : T.ZV) : T.ZV := if j ≤ T.js then T.shrink 1 w else w

/-- The units modulo `q`. -/
@[expose] def units (q : ℕ) : List ℕ := (List.range q).filter fun u => u.gcd q = 1

/-- The signs `ς_t`; `true` stands for `1` and `false` for `-1`. -/
@[expose] def signText (n m q : ℕ) : Alg (SisIdeal n m q) (Fin m → Bool) :=
  (tab fun _ => pick 2).bind fun w => .step [11, 8, 1, 1] fun t => decide (w t = 1)

/-- A uniform member of the list `us` of the units, or a uniform element of `ℤ_q`. -/
@[expose] def entryText (n m q : ℕ) (us : List ℕ) (unit : Bool) : Alg (SisIdeal n m q) (ZMod q) :=
  (pick (if unit then us.length else q)).bind fun u => .pure (if unit then (us.getD u 0 : ℕ) else u)

/-- The pair `(i₀, φ)`. -/
@[expose] def pairText (n m q : ℕ) [NeZero m] (us : List ℕ) : Alg (SisIdeal n m q) (Fin m × (Fin m → ZMod q)) :=
  (pick m).bind fun i => (tab fun t => entryText n m q us (t = Fin.ofNat m i)).bind fun φ =>
    .step [11, 8, 1, 2] (Fin.ofNat m i, φ)

variable [NeZero m] (us : List ℕ) (a : Input n T.modulus)

/-- The instance that consists of the elements `𝐚(ψ_t ς_t y_t + φ_t q^(d-τ) w)`. -/
@[expose]
noncomputable def queryOf (τ : ℕ) (w : T.ZV) (y : Fin m → T.ZV) (ς : Fin m → Bool) (x : Fin m × (Fin m → ZMod q)) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  of fun i t => a.read q (T.coef τ ς x.1 t • y t + ((x.2 t).val * q ^ (T.d - τ) : ℤ) • w) i

open Classical in
/-- An iteration for `τ`, `w` and the tuple `y`; if it succeeds, the vector that replaces `w`. -/
@[expose] noncomputable def iteration (τ : ℕ) (w : T.ZV) (y : Fin m → T.ZV) : Alg (SisIdeal n m q) (Option T.ZV) := do
  let ς ← signText n m q
  let x ← pairText n m q us
  let A ← .step [11, 8, 1, 3] (T.queryOf a τ w y ς x)
  let z ← consult A
  .step [11, 8, 1, 4] ((z.filter (Hits T.bsq x A)).map fun z => w + T.gain τ y ς x.1 z)

/-- Stage `τ` of an attempt with the batch number `β` of `P`: iterations until one succeeds or no tuple is left. -/
@[expose] noncomputable def stageText (P : List T.ZV) (β τ : ℕ) (w : T.ZV) : Alg (SisIdeal n m q) (Option T.ZV) :=
  firstSome (T.positions τ) fun s => do
    let y ← .step [11, 8, 2, 2] (T.tupleAt P β s)
    T.iteration us a τ w y

/-- An attempt for `l ∈ I_j`, where `P` is `𝒫_(j-1)`; its result, if it succeeds. -/
@[expose] noncomputable def attempt (P : List T.ZV) (j : ℕ) (l : Fin T.mb) : Alg (SisIdeal n m q) (Option T.ZV) := do
  let β ← .step [11, 8, 2, 0] (← pick T.μ)
  let r ← forEachUntil (List.range' 1 T.d) (T.start j l) fun τ w => do
    let _ ← .step [11, 8, 2, 1] (τ, w)
    let o ← T.stageText us a P β τ w
    return o.elim (.inr ()) .inl
  .step [11, 8, 2, 3] (r.getLeft?.filter fun w => T.normHat (w - T.start j l) ≤ T.ϑ * q ^ 2 * T.R (j - 1))

/-- Level `j ≥ 1`: attempts for the indices of level `j` until `p` of them (one, at the last level) have succeeded. -/
@[expose] noncomputable def levelText (P : List T.ZV) (j : ℕ) : Alg (SisIdeal n m q) (Option (List T.ZV)) := do
  let r ← forEachUntil (T.indices j) [] fun l Q => do
    let _ ← .step [11, 8, 3, 2] (l, Q)
    let o ← T.attempt us a P j l
    let Q' := Q ++ (o.map (T.kept j)).toList
    return if Q'.length = T.target j then .inr Q' else .inl Q'
  return r.getRight?

/-- P02 Algorithm 11.8. The output is the vector `w` with `ζ = ŵ`; `us` lists the units modulo `q`. -/
@[expose] noncomputable def text : Alg (SisIdeal n m q) (Option T.ZV) := do
  let P₀ : List T.ZV ← .step [11, 8, 0] ((T.indices 0).map fun l => Pi.single l (q ^ (T.E 0 - 1)))
  let r ← forEachUntil (List.range' 1 (T.js + 1)) P₀ fun j P => do
    let _ ← .step [11, 8, 3, 1] (j, P)
    let o ← T.levelText us a P j
    return o.elim (.inr ()) .inl
  .step [11, 8, 4] (r.getLeft?.bind List.head?)

end Tw

/-! ## Proposition 11.6 -/

/-- The numbers of Table 11.1, with `h²` for `h` and the lists `R_0, …, R_(j_*)` and `E_0, …, E_(j_*+1)`, and `m̄`. -/
@[expose] noncomputable def Tw.table (T : Tw n m q) :
    (ℚ × ℚ × ℚ) × (UnaryNumber × UnaryNumber × UnaryNumber) × (UnaryNumber × UnaryNumber × UnaryNumber) ×
      (List ℚ × List ℕ) × UnaryNumber × UnaryNumber × UnaryNumber × UnaryNumber :=
  ((T.ϑ, T.hsq, T.g), (⟨T.ϱ₀⟩, ⟨T.d⟩, ⟨T.js⟩), (⟨T.a₀⟩, ⟨T.a⟩, ⟨T.μ⟩),
    ((List.range (T.js + 1)).map T.R, (List.range (T.js + 2)).map T.E), ⟨T.p⟩, ⟨T.p'⟩, ⟨T.p''⟩, ⟨T.mb⟩)

/-- The number `ϱ₀` is found by the test `2^(i² (q² - β²)) ≥ n^(C² n q²)` for `i = 1, 2, …` -/
@[expose] def Tw.find (T : Tw n m q) : Alg noInterface ℕ :=
  search [11, 6, 0] (fun i => n ^ (cRho ^ 2 * n * q ^ 2) ≤ 2 ^ (i ^ 2 * (q ^ 2 - T.bsq))) 1

/-- The units modulo `q` are listed by Euclid's algorithm: `u` is kept if `x u + y q = 1` for the `x`, `y` returned. -/
@[expose] def Tw.listUnits (q : ℕ) : Alg noInterface (List ℕ) := do
  let l ← mapA (List.range q) fun u => do
    let c ← euclid [11, 6, 3] ![(u : ℤ), q]
    return if c 0 * u + c 1 * q = 1 then [u] else []
  .step [11, 6, 4] l.flatten

/-- The number `ϱ₀`, from it the table, the pairs `(q_l, r_l)` with `r_*` and the bound for the steps, and the list of
the units are computed once; `t` is run with the numbers, `h²`, `r`, `r_*`, the bound and the list. -/
@[expose] noncomputable def Tw.prepared {S : Interface} {α : Type} (T : Tw n m q)
    (t : ∀ T : Tw n m q, ℚ → (Fin T.mb → ℚ) → ℚ → ℕ → List ℕ → Alg S α) : Alg S α := do
  let T : Tw n m q := ⟨T.bsq, T.δ, ← compute T.find⟩
  let x ← .step [11, 6, 1] T.table
  let y ← .step [11, 6, 2] (T.modulus, T.width, T.rs, T.steps)
  let us ← compute (Tw.listUnits q)
  t T x.1.2.1 y.2.1 y.2.2.1 y.2.2.2 us

section
variable {k : ℕ} [Reals] [Draw.Reals]

/-- P02 Proposition 11.6: the algorithm for the filtration by minima. -/
@[expose] noncomputable def Tw.minima [NeZero m] [NeZero q] (T : Tw n m q) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (Fin n → QVec n)) :=
  T.prepared fun T hsq r rs l us =>
    combMinima (epsOf n T.mb (9 / 10)) r (T.text us) (9 / 10) (rootApx (hsq * n)) rs l B

/-- P02 Proposition 11.6: the algorithm for CVP, `n = k + 1`. -/
@[expose] noncomputable def Tw.closest [NeZero m] [NeZero q] (T : Tw (k + 1) m q) (x : RatMatrix k k × QVec k) :
    Alg (SisAsk (k + 1) m q) (Option (QVec k)) :=
  T.prepared fun T hsq r rs l us =>
    combClosest (epsOf (k + 1) T.mb (9 / 10)) r (T.text us) (9 / 10) (rootApx (hsq * (k + 1 : ℕ))) rs l x

end

/-! ## Theorem 11.1: an oracle for each divisor -/

/-- The call `a` returns an element of `{0, …, a - 1}`. -/
@[expose, reducible] def exactSig : Interface := ⟨ℕ, fun _ => ℕ⟩

/-- Coins, an oracle, and exact uniform choices. -/
abbrev Exact (I : Type) (O : I → Type) : Interface := Ask I O ⊞ exactSig

section
variable {I : Type} {O : I → Type}

instance : Coins (Exact I O) := ⟨fun n => .ask (S := Exact I O) (.inl (.inl n))⟩

/-- An exact uniform choice. -/
@[expose] def choose (a : ℕ) : Alg (Exact I O) ℕ := .ask (S := Exact I O) (.inr a)

/-- The choices are made by Fact A.1 (a) with accuracy `2^(-p)`. -/
@[expose] def toBits {α : Type} (p : ℕ) (t : Alg (Exact I O) α) : Alg (Ask I O) α :=
  t.answer (S' := exactSig) fun a => (Draw.unif (max a 1) p).coined

/-- A matrix of uniform numbers in `{0, …, a - 1}`. -/
@[expose] def drawMat (n m a : ℕ) : Alg (Exact I O) (Fin n → Fin m → ℕ) := tab fun _ => tab fun _ => choose a

end

/-- The admitted vectors of Theorem 11.1. -/
@[expose] def smallSet (m bsq binf : ℕ) : Set (Fin m → ℤ) := {z | √(∑ j, z j ^ 2 : ℤ) ≤ √bsq ∧ ∀ j, |z j| ≤ binf}

/-- The solutions with entries of absolute value at most `β_∞` and `gcd(z, q) = c`. -/
@[expose] def typeSet (m q bsq binf c : ℕ) : Set (Fin m → ℤ) := {z | z ∈ smallSet m bsq binf ∧ (content z).gcd q = c}

/-- The oracle for SIS, coins, and exact uniform choices. -/
abbrev SisExact (n m q : ℕ) : Interface := Exact (SisInst n m q) fun _ => Fin m → ℤ

/-- The elements `ξ_i` with `c ξ_i = 𝐛_i` that the numbers `w` select. -/
@[expose] def raise (q c : ℕ) (b : SisInst n m (q / c)) (w : Fin n → Fin m → ℕ) : SisInst n m q :=
  of fun i t => ((b i t).val + q / c * w i t : ℕ)

open Classical in
/-- The answer `z°`, or `⊥`. -/
@[expose]
noncomputable def primitive (bsq binf c : ℕ) (A : SisInst n m q) (o : Option (Fin m → ℤ)) : Option (Fin m → ℤ) :=
  (o.filter fun z => (SISIn n m q (typeSet m q bsq binf c)).IsSolution A z).map fun z j => z j / content z

/-- The oracle for the divisor `c`. -/
@[expose] noncomputable def divText (n m q bsq binf c : ℕ) (b : SisInst n m (q / c)) : Alg (SisExact n m q)
    (Option (Fin m → ℤ)) :=
  (drawMat n m c).bind fun w => (Alg.step [11, 1, 1] (raise q c b w)).bind fun A => (query A).inl.bind fun o =>
    .step [11, 1, 2] (primitive bsq binf c A o)

open Classical in
/-- The number `gcd(z, q)` if the answer `z` is a solution with small entries. -/
@[expose] noncomputable def typeOf (bsq binf : ℕ) (A : SisInst n m q) (o : Option (Fin m → ℤ)) : Option ℕ :=
  (o.filter fun z => (SISIn n m q (smallSet m bsq binf)).IsSolution A z).map fun z => (content z).gcd q

/-- The number `gcd(z, q)` for the answer `z` to a uniform instance. -/
@[expose] noncomputable def probe (n m q bsq binf : ℕ) : Alg (SisExact n m q) (Option ℕ) :=
  (drawMat n m q).bind fun w => (Alg.step [11, 1, 3] (of fun i t => (w i t : ZMod q))).bind fun A =>
    (query A).inl.bind fun o => .step [11, 1, 4] (typeOf bsq binf A o)

/-- The values `c` among the answers to `N` instances. -/
@[expose] noncomputable def divisors (n m q bsq binf N : ℕ) : Alg (SisExact n m q) (List ℕ) :=
  (Alg.step [11, 1, 9] (UnaryNumber.mk N)).bind fun N => (collect N.n fun _ => probe n m q bsq binf).bind fun l =>
    .step [11, 1, 5] ((List.range' 1 binf).filter fun c => c ∣ q ∧ some c ∈ l)

/-- We may assume that `β² ≤ m β_∞²`. -/
@[expose] def cap (m bsq binf : ℕ) : ℕ := min bsq (m * binf ^ 2)

/-- The test for `q ≥ C β √(n lg n)`, with `b = β²`. -/
@[expose] def Large (n q b : ℕ) : Prop := Nat.clog 2 (n ^ (cA ^ 2 * b * n)) ≤ q ^ 2

instance (n q b : ℕ) : Decidable (Large n q b) := Nat.decLe ..

/-- The number `⌈C n / δ⌉` of uniform instances, with `C = 4`. -/
@[expose] def probes (n : ℕ) (δ : ℚ) : ℕ := ⌈4 * n / δ⌉₊

/-- The numbers `β_c²` and `δ / (2 β_∞)` for the divisor `c`. -/
@[expose] noncomputable def divTw (n m q bsq binf : ℕ) (δ : ℚ) (c : ℕ) : Tw n m (q / c) :=
  .ofNumbers (cap m bsq binf / c ^ 2) (δ / (2 * binf))

/-! ## Theorem 11.1: the algorithms -/

/-- The hypotheses of Theorem 11.1 on the numbers. -/
structure SmallNumbers (n m q bsq binf : ℕ) (δ : ℚ) : Prop extends TowerNumbers n m q bsq δ where
  one_le_binf : 1 ≤ binf
  binf_le : binf ^ 2 ≤ bsq

/-- The number `u = ⌈1/δ₁⌉ + ⌈1/ω⌉` in the time bound of Proposition 11.6. A host computes it for the bound at which it
stops its guest; the guest erases it (`TowerBy`). -/
@[expose] def Tw.told {n m q : ℕ} (T : Tw n m q) : ℕ := ⌈1 / (T.δ / (m * q))⌉₊ + ⌈1 / (1 - T.bsq / q ^ 2 : ℚ)⌉₊

/-- The input of a program of Proposition 11.6. -/
@[expose] def Tw.input {n m q : ℕ} {β : Type} (T : Tw n m q) (x : β) : (ℕ × ℕ × ℕ × ℕ × ℚ) × β :=
  ((n, m, q, T.bsq, T.δ), x)

section
variable {β : Type} (γ : Type) [Enc β] [Enc γ] (Q : PolyOracleProgram) (n m q bsq binf : ℕ) (δ : ℚ) (x : β)

/-- The bound of the program `Q` for the steps of the run for `c`. -/
@[expose] noncomputable def runLimit (c : ℕ) : ℕ :=
  Q.time (wordsOf ((divTw n m q bsq binf δ c).input x)).length (divTw n m q bsq binf δ c).told

/-- A bound for the number of uniform choices. -/
@[expose]
noncomputable def smallL : ℕ := probes n δ * (3 + n * (2 + 2 * m)) + 1 + (1 + binf * (1 + (3 + n * (2 + 2 * m)) *
  ((((List.range' 1 binf).filter (· ∣ q)).map (runLimit Q n m q bsq binf δ x)).sum + 1)))

/-- The run of `Q` with the oracle for `c`, stopped when it exceeds the bound. -/
@[expose] noncomputable def runFor (c : ℕ) : Alg (SisExact n m q) (Option γ) :=
  (Q.clocked (fun _ => Fin m → ℤ) γ (divTw n m q bsq binf δ c).told ((divTw n m q bsq binf δ c).input x)).via
    (fun _ => sisBd m (cap m bsq binf / c ^ 2)) (divText n m q bsq binf c)

/-- The outputs of the runs for the values `c` that occur, with exact uniform choices. -/
@[expose] noncomputable def exactRuns : Alg (SisExact n m q) (List γ) := do
  let l ← divisors n m q bsq binf (probes n δ)
  let o ← mapA l fun c => do runFor γ Q n m q bsq binf δ x (← .step [11, 1, 6] c)
  return o.filterMap id

/-- The same with random bits, so many that the outputs agree except with probability `2^(-n-2)`. -/
@[expose] noncomputable def runs : Alg (SisAsk n m q) (List γ) :=
  (Alg.step [11, 1, 10] (UnaryNumber.mk (n + 2 + Nat.clog 2 (smallL Q n m q bsq binf δ x)))).bind fun p =>
    toBits p.n (exactRuns γ Q n m q bsq binf δ x)

end

section
variable [Reals] [Draw.Reals]

open Classical in
/-- P02 Theorem 11.1: the first algorithm; `Q` is the first program of Proposition 11.6. -/
@[expose] noncomputable def small₁ (Q : PolyOracleProgram) (n m q : ℕ) [NeZero m] [NeZero q] (bsq binf : ℕ) (δ : ℚ)
    (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (Fin n → QVec n)) := do
  let large ← .step [11, 1, 0] (decide (Large n q (cap m bsq binf)))
  if large then
    (thmA₁ n m q (cap m bsq binf) δ B).via (fun _ => sisBd m (cap m bsq binf)) query
  else
    let l ← runs (Fin n → QVec n) Q n m q bsq binf δ B
    let S ← .step [11, 1, 7] (cols B ++ (l.flatMap List.ofFn).filter (· ∈ listSpan ℤ (cols B)))
    let v ← compute (greedyText S)
    return some (toFn v)

open Classical in
/-- P02 Theorem 11.1: the second algorithm, `n = k + 1`; `Q` is the second program of Proposition 11.6. -/
@[expose] noncomputable def small₂ (Q : PolyOracleProgram) (k m q : ℕ) [NeZero m] [NeZero q] (bsq binf : ℕ) (δ : ℚ)
    (x : RatMatrix k k × QVec k) : Alg (SisAsk (k + 1) m q) (Option (QVec k)) := do
  let large ← .step [11, 1, 0] (decide (Large (k + 1) q (cap m bsq binf)))
  if large then
    (thmA₂ k m q (cap m bsq binf) δ x).via (fun _ => sisBd m (cap m bsq binf)) query
  else
    let l ← runs (QVec k) Q (k + 1) m q bsq binf δ x
    let S ← .step [11, 1, 11] (l.filter (· ∈ listSpan ℤ (cols x.1)))
    .step [11, 1, 8] (Common.closest x.2 S)

end

/-! ## Corollary 11.2 -/

/-- `x - x'` -/
@[expose] def collDiff (x : (Fin m → Bool) × (Fin m → Bool)) : Fin m → ℤ := fun j => ((x.1 j).toNat : ℤ) - (x.2 j).toNat

/-- P02 Corollary 11.2: the oracle for SIS in the proof. -/
@[expose] def collText (A : SisInst n m q) :
    Alg (Ask (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool)) (Option (Fin m → ℤ)) :=
  (query A).bind fun o => .step [11, 2, 1] (o.map collDiff)

/-- A bound for the size of two vectors of `m` bits. -/
@[expose] def collBd (m : ℕ) : ℕ := 2 * (3 * (m * m) + 1 + m * 2)

/-! ## The programs execute these texts -/

/-- `P₁` and `P₂` erase the number `u`, execute the algorithms of Proposition 11.6 and keep their bounds for the steps,
for every oracle. -/
@[expose] def TowerBy [Reals] [Draw.Reals] (P₁ P₂ : PolyOracleProgram) : Prop :=
  P₁.Untold ∧ P₂.Untold ∧ ∀ (n m q : ℕ) [NeZero m] [NeZero q],
  (∀ (T : Tw n m q) (B : RatMatrix n n), T.Valid → HasIndependentColumns B → P₁.Halts T.told (T.input B) ∧
    P₁.Executes T.told (T.input B) (fun _ => sisBd m T.bsq) (T.minima B)) ∧
  ∀ (T : Tw (n + 1) m q) (x : RatMatrix n n × QVec n), T.Valid → HasIndependentColumns x.1 →
    P₂.Halts T.told (T.input x) ∧ P₂.Executes T.told (T.input x) (fun _ => sisBd m T.bsq) (T.closest x)

/-- The programs of P02 Proposition 11.6. -/
@[expose] def ExecutesTower (P₁ P₂ : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals), TowerBy P₁ P₂

/-- The programs of P02 Theorem 11.1; they run the programs `Q₁`, `Q₂` of Proposition 11.6 up to their time bounds. -/
@[expose] def ExecutesSmall (P₁ P₂ Q₁ Q₂ : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals), TowerBy Q₁ Q₂ ∧
  ∀ (n m q bsq binf : ℕ) [NeZero m] [NeZero q] (δ : ℚ),
    (SmallNumbers n m q bsq binf δ →
      ∀ B, HasIndependentColumns B → P₁.Executes (m + binf + ⌈1 / δ⌉₊) ((n, m, q, bsq, binf, δ), B)
      (fun _ => sisBd m bsq) (small₁ Q₁ n m q bsq binf δ B)) ∧
    (SmallNumbers (n + 1) m q bsq binf δ → ∀ x : RatMatrix n n × QVec n, HasIndependentColumns x.1 →
      P₂.Executes (m + binf + ⌈1 / δ⌉₊)
      ((n + 1, m, q, bsq, binf, δ), x) (fun _ => sisBd m bsq) (small₂ Q₂ n m q bsq binf δ x))

/-- The programs of P02 Corollary 11.2: those of Theorem 11.1 for `β² = m` and `β_∞ = 1`, with the differences of the
collisions as answers. -/
@[expose] def ExecutesCollisions (P₁ P₂ Q₁ Q₂ : PolyOracleProgram) : Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals), TowerBy Q₁ Q₂ ∧ ∀ (n m q : ℕ) [NeZero m] [NeZero q] (δ : ℚ),
    (SmallNumbers n m q m 1 δ →
      ∀ B, HasIndependentColumns B → P₁.Executes (m + ⌈1 / δ⌉₊) ((n, m, q, δ), B) (fun _ => collBd m)
      ((small₁ Q₁ n m q m 1 δ B).via (fun _ => sisBd m m) collText)) ∧
    (SmallNumbers (n + 1) m q m 1 δ → ∀ x : RatMatrix n n × QVec n, HasIndependentColumns x.1 →
      P₂.Executes (m + ⌈1 / δ⌉₊)
      ((n + 1, m, q, δ), x) (fun _ => collBd m) ((small₂ Q₂ n m q m 1 δ x).via (fun _ => sisBd m m) collText))

end QL.P02
