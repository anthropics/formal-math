/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Lists
import QL.Prob.Pmf.Enum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import QL.Comb.Enum
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.List.Sigma
public import Mathlib.Data.Nat.Size

/-! # A call for every element of an index type -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {β ι : Type} {ans : AllowedAnswers S} {L : Laws S} {ok : S.Query → Prop}
  [Enumeration ι] {f : ι → Alg S β}

theorem length_of_out_mapA {y} (h : (mapA Enumeration.list f).Out ans y) : y.length = Enumeration.card ι :=
  (out_mapA h).length_eq.symm

variable [DecidableEq ι]

private theorem at_idx {P : ι → β → Prop} {y} (h : List.Forall₂ P Enumeration.list y) (i) (hi) :
    P i (y[(Enumeration.list : List ι).idxOf i]'hi) := by
  simpa using h.get (List.idxOf_lt_length_of_mem (Enumeration.complete i)) hi

theorem out_tab {y} (h : (tab f).Out ans y) (i) : (f i).Out ans (y i) := by
  obtain ⟨l, o, h⟩ := h
  simp only [dite_eq_left (length_of_out_mapA o)] at h
  exact h ▸ at_idx (out_mapA o) i _

theorem Sure.tab {P : ι → β → Prop} (h : ∀ i, (f i).Sure ans (P i)) : (tab f).Sure ans fun y => ∀ i, P i (y i) :=
  fun _ o i => h i _ (out_tab o i)

theorem Asks.tab (h : ∀ i, (f i).Asks ans ok) : (tab f).Asks ans ok :=
  (Asks.mapA fun i _ => h i).bind fun _ o => by rw [dite_eq_left (length_of_out_mapA o)]; exact .pure

theorem Abides.tab {P : ι → β → Prop} (h : ∀ i, (f i).Abides ans ok (P i)) :
    (tab f).Abides ans ok fun y => ∀ i, P i (y i) := ⟨.tab fun i => (h i).sure, .tab fun i => (h i).asks⟩

variable [Fintype ι] {κ : ι → PMF β}

section
variable {B : Type} [CommSemiring B] [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B]
  {p : S.Query → B} {τ r N : B}

theorem Spends.tab {P : ι → β → Prop} (h : ∀ i, Spends ans ok L p τ (f i) r (P i))
    (hN : Fintype.card ι ≤ N := by count_rounds) :
    Spends ans ok L p τ (tab f) (N * (r + τ) + τ) fun y => ∀ i, P i (y i) :=
  (Spends.mapA (fun i _ => h i) (Enumeration.card_eq ι ▸ hN :)).finish fun l all => by
    rw [dite_eq_left (show l.length = Enumeration.card ι from all.length_eq.symm)]
    exact .pure fun i => at_idx all i _

end

theorem prob_tab {P : ι → β → Prop} {r : ι → ℝ≥0∞} (h : ∀ i, (f i).prob L (¬P i ·) ≤ r i) :
    ((tab f).prob L fun y => ¬∀ i, P i (y i)) ≤ ∑ i, r i := by
  refine (prob_bind_le (r' := 0) (prob_mapA (P := P) (r := r) fun i _ => h i) fun l o hl => ?_).trans_eq ?_
  · rw [dite_eq_left (length_of_out_mapA o)]
    simpa using fun i => at_idx (not_not.1 hl) i _
  · rw [add_zero, ← List.sum_toFinset _ Enumeration.nodup, Enumeration.toFinset_list]

/-- The expectation at the end of `tab`, for lists of independent samples. -/
private theorem tsum_mapM (κ : ι → PMF β) (g : (ι → β) → ℝ≥0∞) :
    ∑' l, ((Enumeration.list : List ι).mapM κ : PMF (List β)) l * (if h : l.length = Enumeration.card ι then
      pure fun i => l[(Enumeration.list : List ι).idxOf i]'(h ▸ List.idxOf_lt_length_of_mem (Enumeration.complete i))
      else stuck : Alg S (ι → β)).wp (L.fn 0) 0 g = ∑' x, PMF.pi κ x * g x := by
  rw [PMF.mapM_eq_map_pi, PMF.tsum_map_mul]
  refine tsum_congr fun x => ?_
  rw [dite_eq_left (by simp [Enumeration.card]), wp_pure]
  simp

theorem Law.tab (h : ∀ i, (f i).Dist L (κ i)) : (tab f).Dist L (.pi κ) := fun g =>
  (Law.mapA (fun i _ => h i) _).trans (tsum_mapM κ g)

end QL.Alg
