/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Mean
public import QLStatement.Cited.Text.LWE.BLPRS13Exact
public import QLStatement.P04.Text.Estimate
public import PaperDetails.P04.Reductions

/-! TRUSTED; no machine here. Paper 4 in the model with real numbers, beyond `PaperDetails/P04/`: further notions of
Sections 2 and 3, and Theorems 6.3 and 7.15 with the samples drawn by the algorithm of Fact 2.2. -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open BLPRS (Exact.sample Exact.steps Exact.answer Exact.Takes Exact.outcome)
open scoped MatrixOrder ENNReal Matrix.Norms.L2Operator

/-! ## Section 2 -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The function `ρ_√Σ`. -/
@[expose] noncomputable def rhoM (S : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ := exp (-π * quad S⁻¹ y)

end

/-! ## Section 3 -/

section
variable {k n q : ℕ} {ι : Type}

open Classical in
/-- The vectors of each block `i < k` are a basis of a primitive sublattice: there are homomorphisms `w a : Λ → ℤ` that
are dual to them. Block `k` has at most one vector. -/
structure Fam.Valid (k : ℕ) (F : Fam n ι) : Prop where
  lev_le : ∀ a, F.lev a ≤ k
  top : ∀ a b, F.lev a = k → F.lev b = k → a = b
  inj : ∀ a b, F.lev a = F.lev b → F.pos a = F.pos b → a = b
  primitive : ∃ w : ι → Fin n → ℤ, ∀ a b, F.lev a = F.lev b → F.lev a < k → w a ⬝ᵥ F.u b = if a = b then 1 else 0

/-- The uniform distribution `ℛ_(k+1)` on the set of all samples. -/
@[expose] noncomputable def uniformSample (k n q : ℕ) [NeZero q] : Measure (Sample k n q) :=
  (uniformOn Set.univ).prod AddCircle.haarAddCircle

/-- `ℛ_k(Ω)` for a number `Ω`. -/
@[expose] noncomputable def topHybrid (k n q : ℕ) [NeZero q] (Ω : ℝ) : Measure (Sample k n q) :=
  hybrid k q (⟨fun _ => k, fun _ => 0, fun _ => 0⟩ : Fam n Unit) (.of fun _ _ => Ω)

/-- P04 Definition 1.1, part (c): `m` LWE samples with errors of width `w = α q`. -/
@[expose] noncomputable def lwe (ι : Type) [Fintype ι] (m q : ℕ) [NeZero q] (w : ℝ) : Measure (Fin m → Pair ι q) :=
  ((uniformOn (Set.univ : Set (ι → ZMod q))).prod
    (Measure.pi fun _ : Fin m => (uniformOn (Set.univ : Set (ι → ZMod q))).prod (Common.realGaussian w))).map
      fun x l => ((x.2 l).1, (x.2 l).1 ⬝ᵥ x.1 + (round (x.2 l).2 : ℤ))

end

/-- The advantage on `LWE_(n',m,q,α)`, `n' = |ι|`, `w = α q`. -/
@[expose]
noncomputable def Oracle.adv {ι : Type} [Fintype ι] {m q : ℕ} [NeZero q] (O : Oracle (Fin m → Pair ι q)) (w : ℝ) : ℝ :=
  |∫ x, O.pr x ∂lwe ι m q w - ∫ x, O.pr x ∂uniformOn Set.univ|

namespace Par

variable (P : Par)

/-- The oracle has advantage at least `1/p`. -/
@[expose] def Good (O : Oracle P.Query) : Prop := 1 / (P.p : ℝ) ≤ O.adv (P.α * P.q)

end Par

/-! ## Definitions 5.1 and 5.3 -/

section
variable (k : ℕ) {n r : ℕ} (F : Fam n (Fin r)) (Ω : Matrix (Fin r) (Fin r) ℝ)

/-- `Ω'⁻¹`, with the basis of Lemma 5.2. -/
noncomputable abbrev Fam.lowerInv : Matrix (Fin (F.order k).length) (Fin (F.order k).length) ℝ :=
  (Ω.submatrix (F.order k).get (F.order k).get)⁻¹

/-- The text after Definition 5.3: `y'` is drawn by the algorithm of Fact 2.2, applied to the lattice `Ω'^(-1/2) 𝒦'` and
the basis of Lemma 5.2; the output is multiplied by `Ω'^(1/2)`. -/
@[expose] noncomputable def Fam.lowerText :
    Alg (Exact.steps (EuclideanSpace ℝ (Fin (F.order k).length))) (Fin (F.order k).length → ℝ) :=
  let R := CFC.sqrt (F.lowerInv k Ω)
  (Exact.sample (fun l => .toLp 2 (R l)) 1 0).bind fun v => .pure (v.ofLp ᵥ* R⁻¹)

/-- The distribution of the vector `y` that is drawn: given `y'`, the entry `y_k` is Gaussian. -/
@[expose] noncomputable def Fam.drawn : Measure (Fin r → ℝ) :=
  ((Exact.outcome (F.lowerText k Ω)).prod (Common.realGaussian 1)).map fun p b =>
    if h : (F.order k).idxOf b < (F.order k).length then p.1 ⟨_, h⟩
    else (fun l => Ω b ((F.order k).get l)) ⬝ᵥ F.lowerInv k Ω *ᵥ p.1 + √(Ω⁻¹ b b)⁻¹ * p.2

end

namespace Par

variable (P : Par) (O : Oracle P.Query) {r : ℕ} (F : Fam P.n (Fin r)) (H : Matrix (Fin r) (Fin r) ℝ)

/-- P04 Definition 5.3: the distribution of the estimate, the fraction in `ε⁻³` repetitions. The samples are drawn as
the text after the definition says; see `Par.Ok.samples_drawn`. -/
@[expose] noncomputable def estLaw : PMF ℚ :=
  fraction (2 ^ (3 * P.lg)) (P.repetition O F H fun Ω => (F.drawn P.k Ω).bind (F.given P.k P.q))

@[inherit_doc estLaw] noncomputable abbrev drawnLaw (x : Scale ℝ P.n) : PMF ℚ := P.estLaw O x.F (re x.H)

end Par

/-! ## Theorems 6.3 and 7.15 -/

/-- No assumption. P04 Theorem 6.3, with (a) and (b). -/
@[expose]
def FineTheorem : Prop := ∀ [Enc ℝ] (P : Par) (O : Oracle P.Query), P.FirstReduction (P.drawnLaw O) (P.Good O)

/-- No assumption. P04 Theorem 7.15. -/
@[expose]
def CoarseTheorem : Prop := ∀ [Enc ℝ] (P : Par) (O : Oracle P.Query), P.SecondReduction (P.drawnLaw O) (P.Good O)

end QL.P04
