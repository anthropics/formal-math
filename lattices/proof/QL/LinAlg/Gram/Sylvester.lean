/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Minors
public import QL.LinAlg.Field.Greedy
import QL.LinAlg.Gram.Definite
import QL.LinAlg.Span.Basic

/-! # Definiteness by leading principal minors, also on a complement of the kernel (P01 Lemma C.4 (a)) -/

public section

namespace QL

open Module Matrix

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem gsSq_pos_of_det_lead : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) F},
    (∀ k : Fin n, 0 < (lead G (Nat.succ_le_of_lt k.2)).det) → ∀ i, 0 < gsSq G i
  | 0, _, _, i => i.elim0
  | n + 1, G, h, i => by
    have h0 : 0 < G 0 0 :=
      (det_fin_one (lead G (Nat.succ_le_of_lt (0 : Fin (n + 1)).2))).subst (motive := (0 < ·)) (h 0)
    refine Fin.cases h0 (fun i => gsSq_pos_of_det_lead (G := schur G) (fun k => ?_) i) i
    exact (mul_pos_iff_of_pos_left h0).1
      ((h k.succ).trans_eq (det_eq_mul_det_schur (lead G (Nat.succ_le_of_lt k.succ.2)) h0.ne'))

variable [StarRing F] [TrivialStar F] {ι : Type}

/-- Sylvester's criterion. -/
theorem posDef_iff_det_lead {n : ℕ} {G : Matrix (Fin n) (Fin n) F} :
    G.PosDef ↔ G.IsSymm ∧ ∀ k : Fin n, 0 < (lead G (Nat.succ_le_of_lt k.2)).det :=
  ⟨fun h => ⟨h.isSymm, fun _ => det_lead_pos h _⟩, fun h =>
    posDef_of_gsSq_pos h.1 (gsSq_pos_of_det_lead h.2)⟩

theorem posDef_iff_minors [Enumeration ι] {G : Matrix ι ι F} : G.PosDef ↔ G.IsSymm ∧ ∀ j : Fin (Enumeration.card ι),
    0 < (lead (G.submatrix (Enumeration.equiv ι) (Enumeration.equiv ι)) j.is_lt).det :=
  (posDef_submatrix_equiv _).symm.trans (posDef_iff_det_lead.trans (and_congr_left'
    ⟨fun h => by simpa using h.submatrix (Enumeration.equiv ι).symm, fun h => h.submatrix _⟩))

/-! ## Semidefinite forms -/

variable [Fintype ι] {A : Matrix ι ι F} {n : ℕ} {b : Fin n → ι → F}

/-- P01, proof of Lemma C.4 (a), second sentence: a symmetric form is semidefinite if and only if the Gram matrix of its
restriction to a complement of its kernel has positive leading principal minors. -/
theorem posSemidef_iff_det_lead (hA : A.IsSymm) (hb : LinearIndependent F b)
    (hc : IsCompl (LinearMap.ker A.mulVecLin) (Submodule.span F (Set.range b))) :
    A.PosSemidef ↔ ∀ k : Fin n, 0 < (lead (gramOn A.bilin b) (Nat.succ_le_of_lt k.2)).det :=
  (hA.posSemidef_iff_posDef_gramOn hb hc).trans
    (posDef_iff_det_lead.trans (and_iff_right (.ext fun _ _ => hA.bilin_comm ..)))

/-- P01, proof of Lemma C.4 (a), second sentence: … and positive definite if and only if, moreover, its kernel is
zero. -/
theorem posDef_iff_det_lead_and_ker (hA : A.IsSymm) (hb : LinearIndependent F b)
    (hc : IsCompl (LinearMap.ker A.mulVecLin) (Submodule.span F (Set.range b))) :
    A.PosDef ↔ (∀ k : Fin n, 0 <
      (lead (gramOn A.bilin b) (Nat.succ_le_of_lt k.2)).det) ∧ LinearMap.ker A.mulVecLin = ⊥ :=
  posDef_iff_ker.trans (and_congr_left' (posSemidef_iff_det_lead hA hb hc))

omit [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] in
/-- A complement of the kernel of a symmetric form: the unit vectors at a maximal independent family of rows. -/
theorem isCompl_ker_indepRows [DecidableEq ι] [Enumeration ι] (hA : A.IsSymm) : IsCompl (LinearMap.ker A.mulVecLin)
    (Submodule.span F (Set.range fun i : indepRows F A.row => (Pi.single i.1 1 : ι → F))) := by
  have images : A.mulVecLin ∘ (fun i : indepRows F A.row => Pi.single i.1 1) = fun i => A.row i.1 :=
    funext fun i => (mulVec_single_one ..).trans (by rw [← row_transpose, hA.eq])
  refine ⟨(Submodule.range_ker_disjoint (images ▸ (linearIndepOn_indepRows A.row).linearIndependent)).symm,
    codisjoint_iff.2 ((congrArg (· ⊔ _) (top_inf_eq _)).symm.trans (Submodule.inf_ker_sup_eq le_top ?_))⟩
  rw [Submodule.map_top, range_mulVecLin, ← row_transpose, hA.eq, ← span_indepRows, Set.image_eq_range,
    Submodule.map_span_range]
  exact (congrArg (Submodule.span F <| Set.range ·) images).ge

/-- P01, proof of C.4 (a): the test for this complement, on which the Gram matrix is a submatrix of `A`. -/
theorem posSemidef_iff_submatrix [DecidableEq ι] [Enumeration ι] : A.PosSemidef ↔ A.IsSymm ∧
    (A.submatrix (fun i : indepRows F A.row => i.1) fun i : indepRows F A.row => i.1).PosDef := by
  have key (hA : A.IsSymm) := hA.posSemidef_iff_posDef_gramOn
    ((Pi.linearIndependent_single_one ι F).comp _ Subtype.val_injective) (isCompl_ker_indepRows hA)
  have e : gramOn A.bilin ((fun i => Pi.single i 1) ∘ fun i : indepRows F A.row => i.1) = A.submatrix (·.1) (·.1) :=
    congrArg (submatrix · _ _) (gramOn_bilin_single A)
  exact ⟨fun h => ⟨h.isSymm, e ▸ (key h.isSymm).1 h⟩, fun h => (key h.1).2 (e ▸ h.2)⟩

end QL
