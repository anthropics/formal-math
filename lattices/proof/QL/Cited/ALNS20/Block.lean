/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.ALNS20
public import QL.Cited.GN08.Poly
import QL.Algo.Lattice.Basis.Poly
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Matrix.Denominator
import QL.Algo.Lattice.Rat.Reduce
import QL.Data.ZModule.Vectors
import QL.LinAlg.Matrix.Sizes

/-! # [ALNS20, Section 2.3]: SVP-reduction and DSVP-reduction of a projected block

`vol G j` is the square of `vol(B_[1,j])`. -/

public section

namespace QL.DBKZ

open Matrix Finset Slide Common Alg

variable {m n k a κ : ℕ}

/-- Size reduction. -/
@[expose] def sizeCols (C : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ := C * (sizeRed (gram C))ᵀ

/-- The output of `updateText`. -/
@[expose] def update (C : Matrix (Fin m) (Fin n) ℤ) (a : ℕ) (W : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  sizeCols (C * (emb n a W)ᵀ)

/-- `C` is a basis of the lattice with the basis `B`. -/
@[expose] def Same (B C : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ C = B * Uᵀ

/-! ## The Gram matrix of a block -/

theorem colGram_mul {l : ℕ} (B : RatMatrix m n) (T : RatMatrix n l) : colGram (B * T) = Tᵀ * colGram B * T := by
  simp only [colGram, transpose_mul, Matrix.mul_assoc]

theorem gram_mul (C : Matrix (Fin m) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) ℤ) :
    gram (C * Nᵀ) = rowsGram (gram C) N := by
  rw [rowsGram_eq]
  exact (congrArg colGram (Matrix.map_mul (f := Int.castRingHom ℚ))).trans (colGram_mul ..)

private theorem transpose_mul_shift (B : RatMatrix m n) (h : k + a ≤ n) :
    (B * ratM (shift n k a))ᵀ = Bᵀ.submatrix (fun j => (j.addNat a).castLE h) id :=
  (transpose_mul ..).trans (transpose_shift_mul h _)

theorem colGram_blockVec {B : RatMatrix m n} (hG : (colGram B).PosDef) (h : k + a ≤ n) :
    colGram (blockVec B a k) = block (colGram B) a k := by
  have ha : a + 0 ≤ n := by omega
  have rows {l} (C : RatMatrix m l) : colGram C = gramQ 1 Cᵀ := gramQ_one.symm
  have head : (colGram (B * ratM (shift n a 0))).PosDef := by
    rw [rows, transpose_mul_shift B ha, gramQ_one]
    exact posDef_lead hG ha
  rw [rows B] at hG ⊢
  rw [block_gramQ hG h, ← transpose_mul_shift B h, show Bᵀ.submatrix (Fin.castLE _) id = _ from
      (transpose_mul_shift B ha).symm,
    ← gramQ_sub_eq_schurComplement isSymm_one (rows _ ▸ head.isUnit_det), ← rows, rows, blockVec]
  have cast {l b} : ((shift n l b).map (↑) : RatMatrix n l) = ratM (shift n l b) := rfl
  simp only [cast, transpose_sub, transpose_mul (_ * _), transpose_mul _⁻¹, transpose_mul _ᵀ, head.inv.isSymm.eq,
    transpose_transpose, Matrix.mul_one]

theorem posDef_colGram_blockVec {B : RatMatrix m n} (hG : (colGram B).PosDef) (h : k + a ≤ n) :
    (colGram (blockVec B a k)).PosDef :=
  (colGram_blockVec hG h).symm ▸ posDef_block hG a k

/-! ## The changes of basis in one block -/

section
variable {S : Interface} {ans : AllowedAnswers S} {P : RatMatrix (κ + 1) (κ + 1)} {z : Fin (κ + 1) → ℤ} {M R : ℚ}
  {W : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ}

private theorem gsSq_eq_distSq (hP : P.PosDef) (hW : W.det ≠ 0) (i) :
    gsSq (rowsGram P W) i = distSq P (listSpan ℤ ((List.ofFn W.row).take i)) (W i) :=
  listSpan_take W.row i ▸ (dite_eq_left i.2).symm.trans (gs_eq_distSq hP hW i)

private theorem mem_of_distSq_eq_zero (hP : P.PosDef) (zero : distSq P (listSpan ℤ []) z = 0) : z ∈ listSpan ℤ [] := by
  simpa using mem_flagAt_of_distSq hP (B := 1) (a := 0) (by simp) (Nat.zero_le _) (by simpa using zero)

/-- The input of ProjectedLLL. -/
private theorem insertable (hP : P.PosDef) (ne : z ≠ 0) (shorter : quadZ P z < P 0 0) (low : ∀ j, gsSq P j ≤ M)
    (diag : ∀ j, P j j ≤ R) :
    Insertable P ⊤ [] M R (quadZ P z) (z :: List.ofFn (1 : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ).row) := by
  have near := distSq_le_quadZ hP (listSpan ℤ []) z
  have units : Each (distSq P · · ≤ M) ⊥ (List.ofFn (1 : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ).row) :=
    each_iff.2 fun i hi => by
      rw [bot_sup_eq, List.getElem_ofFn]
      exact (gsSq_eq_distSq hP (W := 1) (by simp) ⟨i, by simpa using hi⟩).ge.trans ((rowsGram_one P).symm ▸ low _)
  refine ⟨trivial, ?_, ⟨?_, ?_⟩, ?_, nofun, List.forall_mem_cons.2 ⟨shorter.le.trans (diag 0), ?_⟩⟩
  · have all := (flag_row_eq_top_iff (B := (1 : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ))).2 (by simp)
    rw [← listSpan_take, List.take_of_length_le (by simp)] at all
    rw [listSpan_cons, all, sup_top_eq, sup_top_eq]
  · exact (distSq_le_quadZ hP ..).trans (shorter.le.trans (low 0))
  · exact units.mono (fun le near => (distSq_anti hP le).trans near) bot_le
  · rintro _ ⟨⟩
    exact ⟨fun zero => ne (by simpa using mem_of_distSq_eq_zero hP zero), near⟩
  · exact List.forall_mem_ofFn_iff.2 fun i =>
      (rowsGram_apply_self (Q := P) 1 i).ge.trans ((rowsGram_one P).symm ▸ diag i)

variable (P z M W) in
/-- The basis `W` of the block begins with a vector that is at most as long as `z`; if `M` bounds `‖B^*‖²`, then it
bounds `‖C^*‖²`. -/
structure Shortened : Prop where
  unit : IsUnit W.det
  first : rowsGram P W 0 0 ≤ quadZ P z
  low : ∀ i, gsSq (rowsGram P W) i ≤ M
  short : W = 1 ∨ ∀ i, rowsGram P W i i ≤ (κ + 2 : ℕ) * M

/-- The output of ProjectedLLL, stored as rows. -/
private theorem shortened_of_inserted (hP : P.PosDef) {l} (out : Inserted P ⊤ [] M (quadZ P z) l)
    (hW : W = of fun i : Fin (κ + 1) => l.getD i 0) : Shortened P z M W := by
  have len : l.length = κ + 1 := by rw [← out.free.finrank_listSpan hP, out.span, finrank_top, Module.finrank_fin_fun]
  have rows : List.ofFn W.row = l := by
    subst hW
    refine List.ext_getElem (by simp [len]) fun i hi hi' => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hi'
  subst rows
  have unit : IsUnit W.det := flag_row_eq_top_iff.1 (by rw [← listSpan_take, List.take_of_length_le len.le, out.span])
  obtain ⟨v, split, short, first⟩ := out.new
  obtain rfl : List.ofFn W.row = v := split
  refine ⟨unit, ?_, fun i => ?_, .inr fun i => ?_⟩
  · exact (gsSq_eq_distSq hP unit.ne_zero 0).trans_le (first _ (by simp [List.ofFn_succ]; rfl))
  · have low := each_iff.1 out.low i (by simpa using i.2)
    rw [bot_sup_eq, List.getElem_ofFn] at low
    exact (gsSq_eq_distSq hP unit.ne_zero i).trans_le low
  · exact (rowsGram_apply_self ..).trans_le ((List.forall_mem_ofFn_iff.1 short i).trans_eq (by push_cast; ring))

private theorem Shortened.of_smul {c : ℚ} (pos : 0 < c) (h : Shortened (c • P) z (c * M) W) : Shortened P z M W := by
  have scaled : rowsGram (c • P) W = c • rowsGram P W := by simp [rowsGram_eq]
  obtain ⟨unit, first, low, short⟩ := h
  rw [scaled] at first low short
  refine ⟨unit, ?_, fun i => ?_, short.imp_right fun short i => ?_⟩
  · exact le_of_mul_le_mul_left (first.trans_eq (congrFun (map_smul quad c P) _)) pos
  · exact le_of_mul_le_mul_left ((gsSq_smul pos.ne' ..).ge.trans (low i)) pos
  · exact le_of_mul_le_mul_left ((short i).trans_eq (mul_left_comm ..)) pos

theorem gsSq_le_two_pow (hP : P.PosDef) (j) : gsSq P j ≤ 2 ^ leafCount P :=
  (gsSq_le_diag hP j).trans (RatLat.diag_le_two_pow _ j)

private theorem quadZ_smul_lt {c : ℚ} (pos : 0 < c) (shorter : quadZ P z < P 0 0) : quadZ (c • P) z < (c • P) 0 0 :=
  (congrFun (map_smul quad c P) _).trans_lt (mul_lt_mul_of_pos_left shorter pos)

theorem sure_insertText (hP : P.PosDef) (ne : z ≠ 0) (low : ∀ j, gsSq P j ≤ M) :
    (insertText P z).Sure ans (Shortened P z M) := by
  refine .step_bind (.ite (fun test => .step_bind ?_) fun test => .pure ?_)
  · have den_pos : (0 : ℚ) < P.den := mod_cast P.den_pos
    have cleared : (ratM P.num).PosDef := posDef_map_num hP
    have integral := one_le_detSq cleared
    have cast : P.num.map (↑) = (P.den : ℚ) • P := P.map_num
    rw [ratM, map_num] at cleared integral
    rw [cast]
    have scaled (j) : gsSq ((P.den : ℚ) • P) j ≤ P.den * M := by
      rw [gsSq_smul den_pos.ne']
      gcongr
      exact low j
    have input := insertable cleared ne (quadZ_smul_lt den_pos (of_decide_eq_true test)) scaled fun j =>
      (cleared.posSemidef.diag_le_trace j).trans (le_max_right (((κ + 1 : ℕ) + 1) * (P.den * M)) _)
    exact (sure_projectedLLL cleared integral (le_max_left ..) (fun _ _ => mem_of_distSq_eq_zero cleared) input).bind
      fun _ out => .step ((shortened_of_inserted cleared out rfl).of_smul den_pos)
  · have same := rowsGram_one P
    exact ⟨by simp, same.symm ▸ not_lt.1 (by simpa using test), same.symm ▸ low, .inl rfl⟩

instance : NoCalls (insertText P z : Alg S _) := by walk !

variable (P z W) in
/-- The basis `W` of the block is LLL-reduced, and its reversed dual basis begins with a vector that is at most as long
as `z`; the length is `1 / ‖b_k^*‖`. -/
structure DualShortened : Prop where
  unit : IsUnit W.det
  last : (gsSq (rowsGram P W) (.last κ))⁻¹ ≤ quadZ (P⁻¹.submatrix Fin.rev Fin.rev) z
  lll : IsLLL (rowsGram P W)

private theorem sure_merges (z : Fin k → ℤ) :
    (forEach (mergeOrder k) (z, 1) merge).Sure ans (Merged z (supNorm z) (mergeOrder k)) :=
  .forEach (Merged z (supNorm z)) (merged_start (natAbs_le_supNorm z)) fun _ _ _ _ split h => h.step split

/-- `‖b_k^*‖` does not decrease during the LLL-reduction. -/
theorem sure_dualInsertText (hP : P.PosDef) (ne : z ≠ 0) : (dualInsertText P z).Sure ans (DualShortened P z) := by
  refine (sure_merges z).bind fun s merged => .step_bind ?_
  have unit := isUnit_det_rev merged.unit
  have before := posDef_rowsGram hP unit.ne_zero
  refine (sure_lllText before).bind ?_
  rintro _ rfl
  obtain ⟨unit', lll⟩ := lllRat_spec before
  refine .step ⟨?_, ?_, ?_⟩
  · exact det_mul (lllRat _) _ ▸ unit'.mul unit
  · rw [rowsGram_mul]
    exact (inv_anti₀ (gsSq_pos before _) (gsSq_last_le_lllRat before)).trans (merged.inv_last ne hP)
  · rwa [rowsGram_mul]

instance : NoCalls (dualInsertText P z : Alg S _) := by walk !

/-- The Gram-Schmidt norms of an LLL-reduced basis of the block. -/
theorem gsSq_block_le_of_isLLL (hP : P.PosDef) (unit : IsUnit W.det)
    (lll : IsLLL (rowsGram P W)) (h : ∀ j, gsSq P j ≤ M) (i) : gsSq (rowsGram P W) i ≤ 2 ^ κ * M := by
  have pos := posDef_rowsGram hP unit.ne_zero
  have last : gsSq (rowsGram P W) (.last κ) ≤ M := gsSq_last_le hP h unit
  generalize rowsGram P W = R at pos lll last ⊢
  calc gsSq R i ≤ 2 ^ (κ - i : ℕ) * gsSq R (.last κ) := by simpa using lll.gsSq_le pos i.le_last
    _ ≤ 2 ^ κ * M := by
      gcongr
      exacts [one_le_two, Nat.sub_le ..]

end

/-! ## Bases of the same lattice -/

variable {B C D : Matrix (Fin m) (Fin n) ℤ} {W : Matrix (Fin k) (Fin k) ℤ} {M : ℚ}

namespace Same

theorem refl : Same C C := ⟨1, by simp, by simp⟩

theorem trans (h : Same B C) (h' : Same C D) : Same B D := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨V, hV, rfl⟩ := h'
  exact ⟨V * U, det_mul V U ▸ hV.mul hU, by rw [transpose_mul, Matrix.mul_assoc]⟩

theorem posDef (h : Same B C) (hB : (gram B).PosDef) : (gram C).PosDef := by
  obtain ⟨U, hU, rfl⟩ := h
  exact gram_mul B U ▸ posDef_rowsGram hB hU.ne_zero

theorem det_gram (h : Same B C) : (gram C).det = (gram B).det := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [gram_mul, det_rowsGram hU]

theorem emb (h : k + a ≤ n) (hW : IsUnit W.det) : Same C (C * (emb n a W)ᵀ) := ⟨_, (det_emb h).symm ▸ hW, rfl⟩

end Same

theorem same_sizeCols : Same C (sizeCols C) := ⟨_, by simp [det_sizeRed], rfl⟩

theorem same_update (h : k + a ≤ n) (hW : IsUnit W.det) : Same C (update C a W) := (Same.emb h hW).trans same_sizeCols

theorem sure_updateText {S : Interface} {ans : AllowedAnswers S} {line : ℕ} :
    (updateText line C a W).Sure ans (· = update C a W) :=
  .step_bind (sure_sizeRedText.bind fun _ e => .step (e ▸ rfl))

instance {S : Interface} {line : ℕ} : NoCalls (updateText line C a W : Alg S _) := by walk !

/-! ## The effect on the whole basis -/

section
variable (hC : (gram C).PosDef)
include hC

theorem one_le_vol_gram (h : k ≤ n) : 1 ≤ vol (gram C) k := by
  have integral : gram C = (Cᵀ * C).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_mul]
    rfl
  rw [← det_lead_eq hC h]
  rw [integral] at hC ⊢
  exact one_le_det_lead hC h

theorem gs_sizeCols (j : ℕ) : gs (gram (sizeCols C)) j = gs (gram C) j := by
  unfold gs
  split_ifs
  exacts [gram_mul C _ ▸ gsSq_sizeRed (gsSq_ne_zero hC) _, rfl]

theorem diag_sizeCols_le (h : ∀ j < n, gs (gram C) j ≤ M) (i) : gram (sizeCols C) i i ≤ n * M := by
  have pos : (gram (sizeCols C)).PosDef := same_sizeCols.posDef hC
  have reduced : IsSizeReduced (gram (sizeCols C)) :=
    gram_mul C _ ▸ isSizeReduced_sizeRed (gsSq_ne_zero hC)
  have short (j : Fin n) : gsSq (gram (sizeCols C)) j ≤ M := by
    simpa [gs] using (gs_sizeCols hC j).trans_le (h j j.2)
  exact reduced.diag_le_mul pos short i

variable (h : k + a ≤ n) (hW : IsUnit W.det)
include h hW

private theorem gs_update_eq (j : ℕ) : gs (gram (update C a W)) j = gs (rowsGram (gram C) (emb n a W)) j := by
  rw [update, gs_sizeCols ((Same.emb h hW).posDef hC), gram_mul]

theorem vol_update_of_notMem {j : ℕ} (hj : j ≤ n) (hj' : j ≤ a ∨ k + a ≤ j) :
    vol (gram (update C a W)) j = vol (gram C) j :=
  (prod_congr rfl fun i _ => gs_update_eq hC h hW i).trans (vol_emb hC h hW hj hj')

theorem gs_update_of_notMem {j : ℕ} (hj : j < n) (hj' : j < a ∨ k + a ≤ j) :
    gs (gram (update C a W)) j = gs (gram C) j := by
  have next : vol (gram (update C a W)) (j + 1) = vol (gram C) (j + 1) := vol_update_of_notMem hC h hW hj (by omega)
  rw [vol_succ, vol_succ, vol_update_of_notMem hC h hW hj.le (by omega)] at next
  exact mul_left_cancel₀ (vol_pos hC j).ne' next

theorem gs_update (i : Fin k) : gs (gram (update C a W)) (a + i) = gsSq (rowsGram (block (gram C) a k) W) i := by
  rw [gs_update_eq hC h hW, ← block_emb hC h hW,
    gsSq_block (posDef_rowsGram hC ((det_emb h).symm ▸ hW.ne_zero)) h]

/-- With size reduction, the squared norms of the basis vectors are at most `n` times a bound for the `‖b_j^*‖²`. -/
theorem diag_update_le (outside : ∀ j < n, gs (gram C) j ≤ M)
    (inside : ∀ i, gsSq (rowsGram (block (gram C) a k) W) i ≤ M) (i) : gram (update C a W) i i ≤ n * M := by
  have changed : (gram (C * (emb n a W)ᵀ)).PosDef := (Same.emb h hW).posDef hC
  refine diag_sizeCols_le changed (fun j hj => ?_) i
  rw [← gs_sizeCols changed, ← update]
  by_cases out : j < a ∨ k + a ≤ j
  · exact (gs_update_of_notMem hC h hW hj out).trans_le (outside j hj)
  · obtain ⟨l, rfl⟩ : ∃ l, j = a + l := Nat.exists_eq_add_of_le (by omega)
    exact (gs_update hC h hW ⟨l, by omega⟩).trans_le (inside _)

end

/-! ## Running times -/

variable {Γ : Ctx} {m n k a κ : Γ.ι → ℕ} {C : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}

private theorem low_shift : Low Γ fun i => shift (n i) (k i) (a i) :=
  .of_int (.const 0) fun _ _ _ => by rw [shift, of_apply]; split <;> simp

@[poly] theorem low_blockVec {B : ∀ i, RatMatrix (m i) (n i)} (hB : Low Γ B) (hm : PolyU Γ m)
    (hn : PolyU Γ n) (ha : PolyU Γ a) : Low Γ fun i => blockVec (B i) (a i) (k i) :=
  have columns {k a : Γ.ι → ℕ} : Low Γ fun i => B i * ((shift (n i) (k i) (a i)).map (↑) : RatMatrix (n i) (k i)) :=
    hB.mul low_shift.intCast (PolyEnum.fin hn).card_bd
  have head := columns (k := a) (a := fun _ => 0)
  have rows := (PolyEnum.fin hm).card_bd
  have count := (PolyEnum.fin ha).card_bd
  columns.matrix_sub (head.mul (((head.transpose.mul head rows).inv count).mul
    (head.transpose.mul columns rows) count) count)

@[poly] theorem poly_blockVec {B : ∀ i, RatMatrix (m i) (n i)} (hn : PolyU Γ n) (hB : Poly Γ B) (ha : PolyU Γ a)
    (hk : PolyU Γ k) (hm : Known hB.enum_of_matrix := by poly) (low : Known (Low.of_poly hB) := by poly) :
    Poly Γ fun i => blockVec (B i) (a i) (k i) :=
  (low_blockVec low (PolyEnum.un hm) hn ha).resize (.const 1) hm (.fin hk) (by poly [blockVec, shift])

derive_poly gram

/-- After size reduction the columns are not much longer than before. -/
private theorem small_sizeCols (hm : PolyU Γ m) (hn : PolyU Γ n) (hG : Poly Γ fun i => gram (C i))
    (hp : ∀ i, (gram (C i)).PosDef) : Small Γ _ fun i D => D = sizeCols (C i) := by
  have size := hG.leafCount
  exact (Small.shortCols (.fin hm) (.fin hn) (by poly)).mono fun i _ e =>
    e ▸ diag_sizeCols_le (hp i) fun _ => gs_le_of_diag_le (hp i) (RatLat.diag_le_two_pow _)

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}

theorem feas_updateText {line : ℕ} {W : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ} (hm : PolyU Γ m) (hn : PolyU Γ n)
    (hC : Poly Γ C) (ha : Poly Γ a) (hW : Poly Γ W) (hp : ∀ i, (gram (C i)).PosDef)
    (ok : ∀ i, k i + a i ≤ n i ∧ IsUnit (W i).det) : Feas Γ ans fun i => updateText line (C i) (a i) (W i) := by
  have changed i : (gram (C i * (emb (n i) (a i) (W i))ᵀ)).PosDef := (Same.emb (ok i).1 (ok i).2).posDef (hp i)
  unfold updateText
  keep applied : Poly Γ fun i => C i * (emb (n i) (a i) (W i))ᵀ := by poly
  have hG := gram.poly applied hn
  refine .resize_sure (.bind (feas_sizeRedText hG fun i => gsSq_ne_zero (changed i)) (.step _ (by poly)))
    (small_sizeCols hm hn hG changed) fun _ => sure_sizeRedText.bind fun _ e => .step (e ▸ rfl)

variable {P : ∀ i, RatMatrix (κ i + 1) (κ i + 1)} {z : ∀ i, Fin (κ i + 1) → ℤ} (hκ : PolyU Γ κ) (hP : Poly Γ P)
  (hp : ∀ i, (P i).PosDef)
include hκ hP hp

/-- A matrix whose rows are short for `P` is small. -/
private theorem small_rows : Small Γ (fun i => Matrix (Fin (κ i + 1)) (Fin (κ i + 1)) ℤ) fun i W =>
    ∀ l, rowsGram (P i) W l l ≤ (κ i + 2 : ℕ) * (2 ^ κ i * 2 ^ leafCount (P i)) :=
  have size := hP.leafCount
  ((Low.inv_of_poly hP).small_rows hp (by poly) (.fin hκ.un_succ) (.fin hκ.un_succ)).mono fun _ _ short l =>
    (rowsGram_apply_self ..).ge.trans (short l)

variable (hz : Poly Γ z) (ne : ∀ i, z i ≠ 0)
include hz ne

/-- ProjectedLLL on an integral form. -/
private theorem feas_prepended (integral : ∀ i (N : Submodule ℤ (Fin (κ i + 1) → ℤ)), 1 ≤ RatLat.detSq (P i) N)
    (shorter : ∀ i, quadZ (P i) (z i) < P i 0 0) : Feas Γ ans fun i =>
      projectedLLL (P i) [] (z i :: List.ofFn (1 : Matrix (Fin (κ i + 1)) (Fin (κ i + 1)) ℤ).row) := by
  have places := PolyEnum.fin hκ.un_succ
  have diag i j : P i j j ≤ (P i).trace + 1 :=
    ((hp i).posSemidef.diag_le_trace j).trans (le_add_of_nonneg_right zero_le_one)
  have one i : 1 ≤ (P i).trace + 1 := le_add_of_nonneg_left (hp i).posSemidef.trace_nonneg
  have input i := insertable (hp i) (ne i) (shorter i)
    (fun j => (gsSq_le_diag (hp i) j).trans (diag i j)) fun j => (diag i j).trans
      (le_mul_of_one_le_left (a := ((κ i + 1 : ℕ) + 1 : ℚ)) (zero_le_one.trans (one i)) (by simp; positivity))
  exact feas_projectedLLL places hP hp integral one (fun _ => le_rfl) (fun i _ _ => mem_of_distSq_eq_zero (hp i)) input
    .nil (by poly) (by poly) (by poly) ((hκ.bd.add (.const 2)).of_le fun _ => by simp)

theorem feas_insertText : Feas Γ ans fun i => insertText (P i) (z i) := by
  have one : Poly Γ fun i => (1 : Matrix (Fin (κ i + 1)) (Fin (κ i + 1)) ℤ) := by poly
  refine .resize_sure ?_ (one.small.or (small_rows hκ hP hp)) fun i =>
    (sure_insertText (hp i) (ne i) (gsSq_le_two_pow (hp i))).mono fun W h => h.short.imp_right fun short l => ?_
  · refine .step_share (by poly) fun shorter => .ite shorter.eq_true
      (.step_share hP.matrix_num.weaken⁺ fun hG => .bind ?_ (.step _ (by poly))) (.pure (by poly))
    refine feas_prepended (by poly) hG.matrix_intCast (fun _ => posDef_map_num (hp _)) (by poly) (fun _ => ne _)
      (fun _ => one_le_detSq (posDef_map_num (hp _))) fun p => ?_
    exact (P _).map_num.symm.subst (motive := fun Q => quadZ Q _ < Q 0 0)
      (quadZ_smul_lt (mod_cast (P _).den_pos) (of_decide_eq_true p.1.2))
  · grw [short l, ← one_le_pow₀ one_le_two (n := κ i), one_mul]

theorem feas_dualInsertText : Feas Γ ans fun i => dualInsertText (P i) (z i) := by
  have places := PolyEnum.fin hκ.un_succ
  refine .resize_sure (.bind (feas_merges hz (by poly [supNorm]) fun i => natAbs_le_supNorm (z i)) ?_)
    (small_rows hκ hP hp)
    fun i => (sure_dualInsertText (hp i) (ne i)).mono fun W h l => ?_
  · enter s hs merged
    have before i := posDef_rowsGram (hp i) (isUnit_det_rev (sure_merges _ _ (merged i)).unit).ne_zero
    keep reversed : Poly Γ fun i => (s i).2.submatrix Fin.rev Fin.rev := by poly
    exact .bind (feas_lllText (hP.rowsGram reversed) before) (.step _ (by poly))
  · have after := posDef_rowsGram (hp i) h.unit.ne_zero
    refine (h.lll.size.diag_le_mul after
      (gsSq_block_le_of_isLLL (hp i) h.unit h.lll (gsSq_le_two_pow (hp i))) l).trans ?_
    gcongr
    omega

end QL.DBKZ
