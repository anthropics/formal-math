/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import PaperDetails.P04.States
public import PaperDetails.Common.Probability
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Paper 4, Sections 2, 3 and 5.1, with real numbers and exact samples: the hybrid distributions, the distinguisher and
the estimates of acceptance probabilities. That bases and Gram matrices give the printed distribution `ℛ_j(𝚲, Ω)` and
the printed number `a_j(𝚲, H)` is proved in `QL/P04/Printed/Family.lean` (`Bases.hybrid_eq`, `Bases.accept_eq`). -/

@[expose] public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MatrixOrder

/-! ## Gaussians and Wishart matrices -/

/-- A Gaussian matrix of width 1. -/
noncomputable def gaussMat (ρ ι : Type) [Fintype ρ] [Fintype ι] : Measure (Matrix ρ ι ℝ) :=
  (Measure.pi fun _ : ρ × ι => Common.realGaussian 1).map Matrix.ofPairs

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definition 2.7: the distribution `𝒲_R(H)` of `Zᵀ Z`, with `Z = G H^(1/2)` for a Gaussian matrix
`G` of width 1. -/
noncomputable def wishartLaw (R : ℕ) (H : Matrix ι ι ℝ) : Measure (Matrix ι ι ℝ) :=
  (gaussMat (Fin R) ι).map fun G => (G * CFC.sqrt H)ᵀ * (G * CFC.sqrt H)

open Classical in
/-- The Haar measure of the closed group `𝒦` of the vectors whose coordinates outside `s` are integers. -/
noncomputable def haar (s : Set ι) : Measure (ι → ℝ) :=
  Measure.pi fun a => if a ∈ s then volume else (Measure.count : Measure ℤ).map (↑)

/-- The squared distance, in the norm given by `G`, of the basis vector `a` from the span of the basis vectors in
`s`. -/
noncomputable def distSq (G : Matrix ι ι ℝ) (s : Set ι) (a : ι) : ℝ :=
  ⨅ u : {u : ι → ℝ // ∀ b ∉ s, u b = 0}, quad G (Pi.single a 1 + u.1)

/-- The Gaussian distribution `D_(𝒦,√Σ)` on this group: its density is proportional to `ρ_√Σ`. -/
noncomputable def dgauss (s : Set ι) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (haar s).tilted fun y => -π * quad S⁻¹ y

end

/-! ## Definition 3.5: queries and answers -/

/-- A sample whose last entry lies in `ℤ_q`. -/
abbrev Pair (ι : Type) (q : ℕ) : Type := (ι → ZMod q) × ZMod q

/-- The block of a coordinate of a sample. -/
def blk {k n : ℕ} : (Fin k × Fin n) ⊕ Unit → ℕ := Sum.elim (fun p => p.1) fun _ => k

namespace Par

variable (P : Par)

/-- A query: a list of `m` samples whose last entries lie in `ℤ_q`. -/
abbrev Query : Type := Fin P.m → Pair (Fin P.k × Fin P.n) P.q

/-- The places of the `m_*` samples: `r_*` lists of `m` samples for each number `c`. -/
abbrev Place : Type := Fin (P.cs + 1) × Fin P.rs × Fin P.m

/-- The calls to the oracle: on the lists for `c`, and on uniform queries (`none`). -/
abbrev Call : Type := Option (Fin (P.cs + 1)) × Fin P.rs

/-- The fraction `μ̂_c` (`μ̂_u` for `none`) of the accepted queries. -/
def frac (β : P.Call → Bool) (c : Option (Fin (P.cs + 1))) : ℚ := (Finset.univ.filter fun r => β (c, r)).card / P.rs

/-- Step 4, for the fractions `μ`. -/
def Differ (μ : Option (Fin (P.cs + 1)) → ℚ) : Prop := ∃ c, 1 / (2 * P.p : ℚ) ≤ |μ (some c) - μ none|

/-- The same, for the answers `β`. -/
def Accepts (β : P.Call → Bool) : Prop := P.Differ (P.frac β)

/-- The queries to the oracle, as they are written. -/
abbrev Asked : Type := Common.Samples (ZMod P.q) (ZMod P.q) P.m (P.k * P.n)

/-- A query as a matrix and a vector. -/
def write (x : P.Query) : P.Asked := (.of fun l j => (x l).1 (finProdFinEquiv.symm j), fun l => (x l).2)

end Par

/-! ## Definition 3.1 -/

section
variable {k n q : ℕ} {ι : Type}

/-- The indices in block `i`. -/
abbrev Fam.At (F : Fam n ι) (i : ℕ) : Type := {a // F.lev a = i}

instance [NeZero q] : Fact (0 < (q : ℝ)) := ⟨Nat.cast_pos.2 (NeZero.pos q)⟩

/-- Definition 3.1 (b): a sample `(a_0, …, a_(k-1), b)`; `a (i, r)` is the value of `a_i` at the
basis vector `v_r`. -/
abbrev Sample (k n q : ℕ) : Type := (Fin k × Fin n → ZMod q) × AddCircle (q : ℝ)

variable [NeZero q]

/-- The inclusion `ℤ_q ⊂ ℝ/qℤ`. -/
noncomputable def incl (z : ZMod q) : AddCircle (q : ℝ) := ((z.val : ℝ) : AddCircle (q : ℝ))

/-- Rounding to the nearest integer, `ℝ/qℤ → ℤ_q`. -/
noncomputable def rd (b : AddCircle (q : ℝ)) : ZMod q := (round (AddCircle.equivIco (q : ℝ) 0 b).1 : ℤ)

variable [Fintype ι] [DecidableEq ι]

/-- The blocks whose restrictions to the sublattices `Λ_i` are `v ↦ ⟨y_i, v⟩ mod q`. -/
def Fam.blocks (k q : ℕ) (F : Fam n ι) (y : ι → ℝ) : Set (Fin k × Fin n → ZMod q) :=
  {a | ∀ (i : Fin k) b, F.lev b = i → ∑ r, a (i, r) * (F.u b r : ZMod q) = (round (y b) : ℤ)}

/-- The last entry: `y_k mod q` (block `k` has one index), or uniform if block `k` is uniform. -/
noncomputable def Fam.last (k q : ℕ) [NeZero q] (F : Fam n ι) (y : ι → ℝ) : Measure (AddCircle (q : ℝ)) :=
  if ∃ a, F.lev a = k then .dirac (∑ a with F.lev a = k, y a : ℝ) else AddCircle.haarAddCircle

/-- The distribution of the sample, given `y`. -/
noncomputable def Fam.given (k q : ℕ) [NeZero q] (F : Fam n ι) (y : ι → ℝ) : Measure (Sample k n q) :=
  (uniformOn (F.blocks k q y)).prod (F.last k q y)

/-- Definition 3.1 (b): the hybrid distribution `ℛ_j(𝚲, Ω)`; the vector `y` is given by its values `⟨y_i, v⟩` on the
bases. For an empty family this is `ℛ_(k+1)`. -/
noncomputable def hybrid (k q : ℕ) [NeZero q] (F : Fam n ι) (Ω : Matrix ι ι ℝ) : Measure (Sample k n q) :=
  (dgauss {a | F.lev a = k} Ω).bind (F.given k q)

/-- Definition 3.1 (c): the group `𝒰`. -/
def Tri (k n q : ℕ) : Set (Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :=
  {E | ∀ a b, blk b ≤ blk a → E a b = (1 : Matrix _ _ (ZMod q)) a b}

/-- The product of a sample with a matrix in `𝒰`. -/
noncomputable def act (ϱ : Sample k n q) (E : Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :
    Sample k n q := (ϱ.1 ᵥ* E.toBlocks₁₁, ϱ.2 + incl (ϱ.1 ⬝ᵥ fun a => E (.inl a) (.inr ())))

/-- The distribution of a list of samples after re-randomization. -/
noncomputable def rerand {ρ : Type} (μ : Measure (ρ → Sample k n q)) : Measure (ρ → Sample k n q) :=
  (μ.prod (uniformOn (Tri k n q))).map fun x l => act (x.1 l) x.2

/-- `rd` is applied to the last entry. -/
noncomputable def rdLast (ϱ : Sample k n q) : Pair (Fin k × Fin n) q := (ϱ.1, rd ϱ.2)

end

/-! ## Definitions 3.5 and 3.8 -/

/-- Definition 1.1 (d): a stateless oracle accepts the query `x` with probability `O.pr x`. -/
structure Oracle (Q : Type) : Type where
  pr : Q → ℝ
  nonneg : ∀ x, 0 ≤ pr x
  le_one : ∀ x, pr x ≤ 1

namespace Par

variable (P : Par)

/-- The stateless oracle that accepts if `𝒪` answers `some true`. -/
noncomputable def oracle (𝒪 : Common.RandomFunction P.Asked fun _ => Bool) : Oracle P.Query :=
  ⟨fun x => (𝒪 (P.write x)).prob {some true}, fun _ => ENNReal.toReal_nonneg, fun _ =>
    ENNReal.toReal_mono ENNReal.one_ne_top ((PMF.toOuterMeasure_apply_singleton ..).trans_le (PMF.coe_le_one ..))⟩

/-- Samples for these numbers. -/
abbrev Sample : Type := P04.Sample P.k P.n P.q

/-- Step 2 of Definition 3.5: the distribution of the query that is formed from the list `l` for `c`. -/
noncomputable def queryLaw (c : ℕ) (l : Fin P.m → P.Sample) : Measure P.Query :=
  (rerand ((Measure.pi fun _ : Fin P.m => Common.realGaussian (P.α * P.q * √(c / P.cs))).map fun g j =>
    ((l j).1, (l j).2 + (g j : ℝ)))).map fun ϱ j => rdLast (ϱ j)

/-- Step 3: the probability that the oracle accepts at a call. -/
noncomputable def callPr (O : Oracle P.Query) (ϱ : P.Place → P.Sample) : P.Call → ℝ
  | (some c, r) => ∫ x, O.pr x ∂P.queryLaw c fun j => ϱ (c, r, j)
  | (none, _) => ∫ x, O.pr x ∂uniformOn Set.univ

/-- Definition 3.5: the probability that the distinguisher accepts the samples `ϱ`. The queries are
formed independently of each other, and the oracle is stateless; so the answers are independent. -/
noncomputable def distinguish (O : Oracle P.Query) (ϱ : P.Place → P.Sample) : ℝ :=
  (PMF.pi fun t => PMF.bernoulliReal (P.callPr O ϱ t)).prob {β | P.Accepts β}

/-- `acc(ℛ)` -/
noncomputable def acc (O : Oracle P.Query) (R : Measure P.Sample) : ℝ := ∫ ϱ, P.distinguish O ϱ ∂Measure.pi fun _ => R

end Par

/-- Definition 3.8: `a_j(𝚲, H)`, from bases and the Gram matrix; for an empty family this is `a_(k+1)`. -/
noncomputable def Par.accept (P : Par) (O : Oracle P.Query) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Fam P.n ι) (H : Matrix ι ι ℝ) : ℝ := ∫ Ω, P.acc O (hybrid P.k P.q F Ω) ∂wishartLaw P.R H

/-! ## Definitions 5.1 and 5.3 -/

/-- The fraction of successes in `N` independent repetitions that succeed with probability `x`. -/
noncomputable def fraction (N : ℕ) (x : ℝ) : PMF ℚ :=
  ((PMF.bernoulliReal x).samples N).map fun outcomes => outcomes.count true / N

namespace Par

variable (P : Par) (O : Oracle P.Query) {ι : Type} [Fintype ι] [DecidableEq ι] (F : Fam P.n ι) (H : Matrix ι ι ℝ)

/-- The condition of Definition 5.1, for `H`, on the basis of `Λ_i`, in the coordinates of Appendix A.2. -/
def AdmAt (i : ℕ) : Prop :=
  ∀ a : F.At i, P.low i ≤ √(distSq (sch (Subtype.val : F.At i → ι) H) {b | F.pos b < F.pos a} a)

/-- All bases satisfy the condition of Definition 5.1 for `H`. -/
def Adm : Prop := ∀ i < P.k, P.AdmAt F H i

/-- The hypothesis of Lemma 5.2 on `Ω`. -/
def Kept (Ω : Matrix ι ι ℝ) : Prop := Ω.PosDef ∧ ∀ i < P.k,
  (P.n / (2 * π)) • sch (Subtype.val : F.At i → ι) H ≤ sch (Subtype.val : F.At i → ι) Ω

open Classical in
/-- The probability that a repetition in Definition 5.3 counts as accepted, if the samples have the distribution
`ℛ Ω`. -/
noncomputable def repetition (ℛ : Matrix ι ι ℝ → Measure P.Sample) : ℝ :=
  ∫ Ω, if P.Kept F H Ω then P.acc O (ℛ Ω) else 0 ∂wishartLaw P.R H

/-- Definition 5.3: the distribution of the estimate of `a_j(𝚲, H)`, the fraction in `ε⁻³` repetitions. -/
noncomputable def estimateLaw (x : Scale ℝ P.n) : PMF ℚ :=
  fraction (2 ^ (3 * P.lg)) (P.repetition O x.F (re x.H) (hybrid P.k P.q x.F))

end Par

end QL.P04
