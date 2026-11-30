/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Input.Entries
public import QL.Data.Algebra.RealSubfield
import QL.Data.Matrix.Basic
import QL.LinAlg.Positive.Complex
import QL.LinAlg.Positive.NormLe
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QL.P01.Data.Input.Basic
import QL.Lattice.Hermitian.Metric.Basic
import QL.LinAlg.Field.Proj

/-! # The absolute value `|x|` of Definition C.2: the estimates in the proofs of Lemmas C.5 and C.6 (d) -/

public section

namespace QL

open Matrix
open scoped MatrixOrder

section

variable {E : Type} [Field E] {ι κ : Type} {x y : ι → E} {T F : Matrix ι ι E} {Y Z a : ℝ}

theorem PlaceLe.mono (h : PlaceLe x Y) (h' : Y ≤ Z) : PlaceLe x Z := fun v i => (h v i).trans h'

theorem PlaceLe.add (h : PlaceLe x Y) (h' : PlaceLe y Z) : PlaceLe (x + y) (Y + Z) := fun v i => by
  rw [Pi.add_apply, map_add]
  exact (abs_add_le _ _).trans (add_le_add (h v i) (h' v i))

theorem PlaceLe.mulVec [Fintype ι] {A : Matrix κ ι E} (hA : PlaceLe (Function.uncurry A) Z) (h : PlaceLe x Y) :
    PlaceLe (A *ᵥ x) (Fintype.card ι * (Z * Y)) := fun v k => by
  rw [Matrix.mulVec, dotProduct, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Z * Y) fun i _ => ?_).trans_eq (by simp))
  rw [map_mul, abs_mul]
  exact mul_le_mul (hA v (k, i)) (h v i) (abs_nonneg _) ((abs_nonneg _).trans (hA v (k, i)))

/-- Lemma C.5, proof: `|x| ≤ 2^poly Y + |c|`, by a left inverse `L'` of `L`. -/
theorem placeLe_of_left_inverse [Fintype ι] [Fintype κ] [DecidableEq ι] {L : Matrix κ ι E} {L' : Matrix ι κ E}
    (hL : L' * L = 1) {a : ℝ} (ha : PlaceLe (Function.uncurry L') a) {c : ι → E} (hc : PlaceLe c Z)
    (h : PlaceLe (L *ᵥ (x - c)) Y) : PlaceLe x (Fintype.card κ * (a * Y) + Z) := by
  simpa [mulVec_mulVec, hL] using (ha.mulVec h).add hc

/-- The entries of `F` with `±F ≤ Y T`. -/
theorem placeLe_of_abs_le [Finite ι] (ha : PlaceLe (Function.uncurry T) a) (hY : 0 ≤ Y)
    (h : ∀ v : Place E, F.map v ≤ Y • T.map v ∧ -F.map v ≤ Y • T.map v) : PlaceLe (Function.uncurry F) (Y * a) := by
  classical
  cases nonempty_fintype ι
  intro v ⟨i, j⟩
  have key {P : Matrix ι ι ℝ} (hP : P.PosSemidef) : |2 * P i j| ≤ P i i + P j j := by
    have sum := Matrix.PosSemidef.quad_nonneg hP (Pi.single i 1 + Pi.single j 1)
    have difference := Matrix.PosSemidef.quad_nonneg hP (Pi.single i 1 - Pi.single j 1)
    simp [quad_apply, mulVec_add, mulVec_sub, hP.isSymm.apply i j] at sum difference
    grind
  have upper := key (le_iff.1 (h v).1)
  have lower := key (le_iff.1 (h v).2)
  have diagonal (i) : Y * v (T i i) ≤ Y * a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha v (i, i))) hY
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at upper lower
  change |v (F i j)| ≤ _
  grind [diagonal i, diagonal j]

/-- The entries of `F` with `0 ≤ F ≤ Y T`. -/
theorem placeLe_of_le [Finite ι] (ha : PlaceLe (Function.uncurry T) a) (hY : 0 ≤ Y)
    (h0 : ∀ v : Place E, (F.map v).PosSemidef) (h : ∀ v : Place E, F.map v ≤ Y • T.map v) :
    PlaceLe (Function.uncurry F) (Y * a) :=
  placeLe_of_abs_le ha hY fun v => ⟨h v, (neg_le_self (h0 v).nonneg).trans (h v)⟩

variable [Fintype ι]

/-- Lemma C.6 (d), proof: `|x|² ≤ rk M |H⁻¹| Y²` for a vector; `a` is `|H⁻¹|` or an upper bound. -/
theorem sq_le_of_vector [DecidableEq ι] (hT : TotPos T) (ha : PlaceLe (Function.uncurry (T⁻¹ : Matrix ι ι E)) a)
    (h : ∀ v : Place E, √(v (x ⬝ᵥ T *ᵥ x)) ≤ Y) (v : Place E) (i) : v (x i) ^ 2 ≤ Fintype.card ι * a * Y ^ 2 := by
  have h0 : 0 ≤ a := (abs_nonneg _).trans (ha v (i, i))
  have inv : (T.map v)⁻¹ i i ≤ a :=
    (congrFun₂ (inv_map_ringHom v T) i i).trans_le ((le_abs_self _).trans (ha v (i, i)))
  calc _ ≤ (T.map v)⁻¹ i i * quad (T.map v) (atPlace v x) := coord_sq_le (hT v) (atPlace v x) i
    _ ≤ a * Y ^ 2 := mul_le_mul inv ((map_form v x T x).symm.trans_le (Real.sqrt_le_iff.1 (h v)).2)
        (Matrix.PosSemidef.quad_nonneg (hT v).posSemidef _) h0
    _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨i⟩))

/-- Lemma C.6 (d), proof: `|x|² ≤ |H| Y²` for a functional. -/
theorem sq_le_of_functional [DecidableEq ι] (ha : PlaceLe (Function.uncurry T) a) (hY : 0 ≤ Y)
    (h : ∀ (v : Place E) (y : ι → ℝ), |atPlace v x ⬝ᵥ y| ≤ Y * √(y ⬝ᵥ T.map v *ᵥ y)) (v : Place E) (i) :
    v (x i) ^ 2 ≤ a * Y ^ 2 := by
  have value : |v (x i)| ≤ Y * √(v (T i i)) := by simpa using h v (Pi.single i 1)
  have bound : |v (x i)| ≤ Y * √a := value.trans (by gcongr; exact (le_abs_self _).trans (ha v (i, i)))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) bound 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt ((abs_nonneg _).trans (ha v (i, i))), mul_comm]

/-- Lemma C.6 (d), proof: `|x| ≤ |H| Y` for a bilinear form. -/
theorem placeLe_of_normLe (ha : PlaceLe (Function.uncurry T) a) (hY : 0 ≤ Y)
    (h : ∀ v : Place E, NormLe (T.map v) (F.map v) Y) : PlaceLe (Function.uncurry F) (Y * a) := by
  classical
  intro v ⟨i, j⟩
  have diagonal (i) : v (T i i) ≤ a := (le_abs_self _).trans (ha v (i, i))
  calc |v (F i j)| ≤ Y * √(v (T i i)) * √(v (T j j)) := by
        simpa [bilin_apply, quad_apply] using h v (Pi.single i 1) (Pi.single j 1)
    _ ≤ Y * √a * √a := by gcongr <;> apply diagonal
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt ((abs_nonneg _).trans (ha v (i, i)))]

/-- A form `0 ≤ F ≤ Y T` has norm at most `Y`. -/
theorem normLe_of_le {T F : Matrix ι ι ℝ} (hT : T.PosDef) (h0 : F.PosSemidef) (h : F ≤ Y • T) : NormLe T F Y :=
  (normLe_iff hT h0.isSymm).2 ⟨h, (neg_le_self h0.nonneg).trans h⟩

end

variable {k : ℕ} {ι κ : Type}

section
variable [Fintype ι] {x : ι → EN k} {Y : ℝ}

theorem placeAbs_le_iff (h : 0 ≤ Y) : placeAbs x ≤ Y ↔ PlaceLe x Y := (pi_norm_le_iff_of_nonneg h).trans Prod.forall

theorem placeAbs_nonneg (x : ι → EN k) : 0 ≤ placeAbs x := norm_nonneg _

theorem placeLe_placeAbs (x : ι → EN k) : PlaceLe x (placeAbs x) := (placeAbs_le_iff (placeAbs_nonneg x)).1 le_rfl

end

theorem HtOn.abs_le {m : ℕ} {S : EN k → Prop} {x : EN k} (h : HtOn m S) (hx : S x) (v : Place (EN k)) :
    |v x| ≤ 2 ^ m :=
  have ⟨_, _, _, tame⟩ := h
  house_le_iff_place.1 (mod_cast (tame x hx).nrm) v

theorem Ht.placeLe {m : ℕ} {A : Matrix ι κ (EN k)} (h : Ht m A) : PlaceLe (Function.uncurry A) (2 ^ m) := fun v p =>
  HtOn.abs_le h ⟨p.1, p.2, rfl⟩ v

theorem htOn_theta : HtOn 1 fun x : EN k => ∃ j : Fin (2 ^ k), x = theta k j :=
  ⟨1, one_pos, one_le_two, fun _ ⟨j, e⟩ => e ▸ tame_theta j⟩

theorem Ht.trace {R : Type} [CommRing R] [Enc R] [Height R] [Fintype ι] {m : ℕ} {A : Matrix ι ι R} (h : Ht m A) :
    HtOn (Fintype.card ι + m) (· = A.trace) :=
  (HtOn.sum h _).mono fun _ e => ⟨Finset.univ.toList.map fun j => A j j, by simpa using Nat.lt_two_pow_self.le,
    List.forall_mem_map.2 fun j _ => ⟨j, j, rfl⟩, by simp [e, Matrix.trace]⟩

theorem HtOn.tr {m : ℕ} {S : EN k → Prop} (h : HtOn m S) : HtOn (m + 1) fun q : ℚ => ∃ x, S x ∧ q = tr x :=
  h.coord_slack.mono fun _ ⟨x, hx, e⟩ => ⟨x, _, hx, e.trans (tr_eq_coord x)⟩

/-- The height of the inverse of a matrix, by Cramer's rule. -/
theorem Ht.en_inv [Fintype ι] [DecidableEq ι] {m r : ℕ} {A : Matrix ι ι (EN k)} (h : Ht m A) (hr : Fintype.card ι ≤ r) :
    Ht (4 * 2 ^ k * (r * (m + r))) A⁻¹ := by
  have det : HtOn _ (· = A.det) := HtOn.mono h.det fun _ e => ⟨(), (), e⟩
  have inv : Ht _ (A.det⁻¹ • A.adjugate) := (det.en_inv.mul h.adjugate_le).ht fun j l => ⟨_, _, rfl, ⟨j, l, rfl⟩, rfl⟩
  rw [inv_def, Ring.inverse_eq_inv']
  refine inv.mono ?_
  have minors : Fintype.card ι * (m + Fintype.card ι) ≤ r * (m + r) := by gcongr
  grw [minors]
  nlinarith [Nat.le_mul_of_pos_left (r * (m + r)) k.two_pow_pos]

section
variable [Fintype ι] [DecidableEq ι] {m : ℕ} {A : Matrix κ ι (EN k)}

omit [DecidableEq ι] in
/-- The height of the projector onto the span of the rows. -/
theorem Ht.projOf_span [Enumeration κ] (h : Ht m A) (cols : Fintype.card ι ≤ m) :
    Ht (16 * 2 ^ k * (Fintype.card ι * m) + 4 * m) (projOf (Submodule.span (EN k) (Set.range A.row))) := by
  classical
  have few : Fintype.card (indepRows (EN k) A) ≤ Fintype.card ι :=
    ((Fintype.card_coe _).trans (card_indepRows _)).trans_le ((Submodule.finrank_le _).trans_eq (by simp))
  have rows : Ht m (A.submatrix (Subtype.val : indepRows (EN k) A → κ) id) := h.sub fun j l => ⟨j, l, rfl⟩
  have inv := (rows.mul rows.transpose).en_inv few
  rw [QL.projOf_span]
  refine ((rows.transpose.mul inv).mul rows).mono ?_
  have : Fintype.card ι * (m + m + Fintype.card ι + Fintype.card ι) ≤ Fintype.card ι * (4 * m) := by gcongr; omega
  nlinarith [k.two_pow_pos]

/-- The height of the left inverse `(Aᵀ A)⁻¹ Aᵀ` of an injective matrix. -/
theorem Ht.pinv [Fintype κ] (h : Ht m A) (rows : Fintype.card κ ≤ 2 ^ m) (inj : Function.Injective A.mulVec) :
    Ht (4 * 2 ^ k * (Fintype.card ι * (m + m + m + Fintype.card ι)) + m + Fintype.card ι) (pinv A) := by
  have ker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 inj
  rw [QL.pinv, ker, projOf_bot, add_zero]
  exact ((h.transpose.mul_of_le h rows).en_inv le_rfl).mul h.transpose

/-- The height of the pseudo-inverse of any matrix. -/
theorem Ht.pinv' [Fintype κ] [Enumeration κ] (h : Ht m A) (rows : Fintype.card κ ≤ 2 ^ m) (cols : Fintype.card ι ≤ m) :
    Ht (4 * 2 ^ k * (Fintype.card ι * (16 * 2 ^ k * (Fintype.card ι * m) + 8 * m + 2)) + 2 * m) (QL.pinv A) := by
  have gram := (h.transpose.mul_of_le h rows).add (h.projOf_span cols).one_sub
  rw [QL.pinv, projOf_ker]
  refine ((gram.en_inv le_rfl).mul h.transpose).mono ?_
  rw [add_assoc]
  exact add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
end

variable [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ]

theorem placeLe_leafCount (x : ι → EN k) : PlaceLe x (2 ^ leafCount x) := fun v i => (HtOn.values x).abs_le ⟨i, rfl⟩ v

theorem placeLe_uncurry_leafCount (A : Matrix ι κ (EN k)) : PlaceLe (Function.uncurry A) (2 ^ leafCount A) :=
  (Ht.of_leafCount A).placeLe

end QL
