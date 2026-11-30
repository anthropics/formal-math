/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.MV13.Slide
public import QL.LinAlg.Gram.Schur
public import QL.LinAlg.Form.Integer
public import QL.Algo.Lattice.LLL
public import QL.Data.Matrix.Low
import QL.Lattice.Euclid.Integer.Columns
public import QL.LinAlg.Matrix.Select
import QL.Analysis.Operator.Form
import QL.LinAlg.Gram.Reversed

/-! # Projected blocks of a basis, on Gram matrices

`block G a m` is the Gram matrix of the vectors `a, …, a + m - 1`, projected orthogonally to the first `a` vectors. -/

public section

namespace QL.Slide

open Matrix Finset

variable {n m a k : ℕ}

/-- The projected block `B_[a+1, a+m]`. -/
@[expose] noncomputable def block (G : Matrix (Fin n) (Fin n) ℚ) (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  if h : m + a ≤ n then sch (·.addNat a) (lead G h) else 1

/-- `‖b_j*‖²`, indices from `0`. -/
@[expose] def gs (G : Matrix (Fin n) (Fin n) ℚ) (j : ℕ) : ℚ := if h : j < n then gsSq G ⟨j, h⟩ else 1

/-- The Gram determinant of the first `j` basis vectors. -/
@[expose] def vol (G : Matrix (Fin n) (Fin n) ℚ) (j : ℕ) : ℚ := ∏ i ∈ range j, gs G i

variable {G : Matrix (Fin n) (Fin n) ℚ}

theorem posDef_lead (hG : G.PosDef) (h : k ≤ n) : (lead G h).PosDef := hG.submatrix (Fin.castLE_injective h)

theorem posDef_block (hG : G.PosDef) (a m : ℕ) : (block G a m).PosDef := by
  unfold block
  split_ifs with h
  exacts [posDef_sch (fun _ _ => (Fin.addNat_inj _).1) (posDef_lead hG h), .one]

theorem block_eq_flatOf (hG : G.PosDef) (h : m + a ≤ n) :
    block G a m = schurComplement ((lead G h).submatrix (finSplit a m) (finSplit a m)) :=
  (dite_eq_left h).trans (sch_addNat (posDef_lead hG h))

/-- The block of a Gram matrix: the rows `a, …, a + m - 1` against the first `a` rows. -/
theorem block_gramQ {ι : Type} [Fintype ι] {Q : Matrix ι ι ℚ} {V : Matrix (Fin n) ι ℚ} (pos : (gramQ Q V).PosDef)
    (h : m + a ≤ n) : block (gramQ Q V) a m =
      schurComplement (gramQ Q (fromRows (V.submatrix (Fin.castLE ((Nat.le_add_left a m).trans h)) id)
        (V.submatrix (fun i => (i.addNat a).castLE h) id))) := by
  rw [block_eq_flatOf pos h]
  congr 1
  ext (i | i) (j | j) <;> simp only [lead, submatrix_apply, finSplit_inr, gramQ_apply] <;> rfl

theorem gsSq_block (hG : G.PosDef) (h : m + a ≤ n) (i : Fin m) : gsSq (block G a m) i = gs G (a + i) := by
  rw [block, dite_eq_left h, gsSq_sch_addNat (posDef_lead hG h), gsSq_lead, gs, dite_eq_left (by omega)]
  exact congrArg _ (Fin.ext (by simp [add_comm]))

section
variable {B : Matrix (Fin n) (Fin n) ℤ}

theorem gso_b : (gso G B).b = B := rfl

/-- The GSO of a projected block consists of the inner matrices. -/
theorem innerMu_gso (pos : (rowsGram G B).PosDef) : innerMu (gso G B) a m = (ldlU (block (rowsGram G B) a m))ᵀ := by
  ext i j
  unfold innerMu block
  split_ifs with h
  · simp [gso, ldlU_eq, gsMu_sch_addNat (posDef_lead pos h), gsMu_lead, one_apply, Fin.ext_iff, eq_comm]
  · simp [ldlU_eq, gsMu_one, one_apply, eq_comm]

theorem innerSq_gso (pos : (rowsGram G B).PosDef) : innerSq (gso G B) a m = gsSq (block (rowsGram G B) a m) := by
  ext i
  unfold innerSq block
  split_ifs with h
  · simp [gso, gsSq_sch_addNat (posDef_lead pos h), gsSq_lead]
  · simp [gsSq_one]

theorem inner_form (pos : (rowsGram G B).PosDef) :
    innerMu (gso G B) a m * diagonal (innerSq (gso G B) a m) * (innerMu (gso G B) a m)ᵀ =
      block (rowsGram G B) a m :=
  have inside := posDef_block pos a m
  innerMu_gso pos ▸ innerSq_gso pos ▸ (eq_ldlU inside.isSymm (gsSq_ne_zero inside)).symm

theorem getD_gso (j : ℕ) : (List.ofFn (gso G B).B).getD j 1 = gs (rowsGram G B) j := by
  unfold gs
  split_ifs with h <;> simp [gso, h]

/-- What the LLL algorithm has kept is the GSO of the new basis. -/
theorem gso_of_valid {r : LLL.Data n ℚ} (h : LLL.Valid (rowsGram G B) r) :
    ({ r with b := r.b * B } : LLL.Data n ℚ) = gso G (r.b * B) := by
  rw [gso, rowsGram_mul]
  congr
  · ext i j
    rcases lt_trichotomy j i with lt | rfl | lt
    · simp [lt.ne', h.gsMu_eq lt]
    · simp [h.diag, gsMu_eq_zero _ le_rfl]
    · simp [lt.ne, h.upper i j lt, gsMu_eq_zero _ lt.le]
  · exact (funext h.gsSq_eq).symm

end

@[sign] theorem gs_pos (hG : G.PosDef) (j : ℕ) : 0 < gs G j := by
  unfold gs
  split_ifs
  exacts [gsSq_pos hG _, one_pos]

@[sign] theorem vol_pos (hG : G.PosDef) (j : ℕ) : 0 < vol G j := prod_pos fun i _ => gs_pos hG i

theorem vol_succ (j : ℕ) : vol G (j + 1) = vol G j * gs G j := prod_range_succ _ _

theorem det_lead_eq (hG : G.PosDef) (h : k ≤ n) : (lead G h).det = vol G k := by
  rw [det_lead (gsSq_ne_zero hG), vol, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => by rw [gs, dite_eq_left (i.2.trans_le h)]; rfl

theorem vol_self (hG : G.PosDef) : vol G n = G.det := (det_lead_eq hG le_rfl).symm

theorem gs_le_of_diag_le (hG : G.PosDef) {M : ℚ} (h : ∀ j, G j j ≤ M) {j : ℕ} (hj : j < n) : gs G j ≤ M := by
  rw [gs, dite_eq_left hj]
  exact (gsSq_le_diag hG _).trans (h _)

theorem vol_add (hG : G.PosDef) (h : m + a ≤ n) : vol G (a + m) = vol G a * (block G a m).det := by
  rw [det_eq_prod_gsSq (gsSq_ne_zero (posDef_block hG a m)), vol, prod_range_add,
    ← Fin.prod_univ_eq_prod_range (fun i => gs G (a + i))]
  simp only [gsSq_block hG h, vol]

private theorem le_of_notMem_range (h : k ≤ n) {l : Fin n} (hl : l ∉ Set.range (Fin.castLE h)) : k ≤ l :=
  not_lt.1 fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem lead_mulVec (h : k ≤ n) {y : Fin n → ℚ} (hy : ∀ l : Fin n, k ≤ l → y l = 0) :
    (lead G h *ᵥ fun i => y (i.castLE h)) = fun i => (G *ᵥ y) (i.castLE h) :=
  Matrix.submatrix_mulVec_comp (Fin.castLE_injective h) G fun l hl => hy l (le_of_notMem_range h hl)

theorem bilin_lead (h : k ≤ n) {x y : Fin n → ℚ} (hx : ∀ l : Fin n, k ≤ l → x l = 0)
    (hy : ∀ l : Fin n, k ≤ l → y l = 0) :
    (lead G h).bilin (fun i => x (i.castLE h)) (fun i => y (i.castLE h)) = G.bilin x y :=
  Matrix.bilin_submatrix (Fin.castLE_injective h) G (fun l hl => hx l (le_of_notMem_range h hl))
    fun l hl => hy l (le_of_notMem_range h hl)

theorem lead_conj (h : k ≤ n) {N : Matrix (Fin n) (Fin n) ℚ} (hN : ∀ i l : Fin n, (i : ℕ) < k → k ≤ l → N i l = 0) :
    lead (N * G * Nᵀ) h = lead N h * lead G h * (lead N h)ᵀ := by
  ext i j
  rw [conj_apply, lead, submatrix_apply, conj_apply, ← bilin_lead h (fun l => hN _ l i.2) fun l => hN _ l j.2]
  rfl

/-- Projection does not increase the norm. -/
theorem quad_block_le (hG : G.PosDef) (h : m + a ≤ n) {x : Fin n → ℚ} (hx : ∀ l : Fin n, m + a ≤ l → x l = 0) :
    quad (block G a m) (fun i => x ((i.addNat a).castLE h)) ≤ quad G x := by
  rw [block, dite_eq_left h, ← bilin_self G, ← bilin_lead h hx hx]
  exact quad_sch_le (fun _ _ => (Fin.addNat_inj _).1) (posDef_lead hG h) fun i => x (i.castLE h)

theorem quad_rev (u : Fin n → ℚ) : quad (G.submatrix Fin.rev Fin.rev) u = quad G (u ∘ Fin.rev) :=
  Fintype.sum_equiv Fin.revPerm _ _ fun i => congrArg₂ _ (by simp) (Fintype.sum_equiv Fin.revPerm _ _ (by simp))

/-- The Gram matrix of the dual basis. -/
theorem inv_rowsGram {N : Matrix (Fin n) (Fin n) ℤ} (hN : IsUnit N.det) : (rowsGram G N)⁻¹ = rowsGram G⁻¹ N⁻¹ᵀ := by
  have cast_inv : (ratM N)⁻¹ = ratM N⁻¹ :=
    inv_eq_right_inv (by simp only [← Matrix.map_mul, mul_nonsing_inv _ hN]; exact Matrix.map_one _ rfl rfl)
  rw [rowsGram_eq, rowsGram_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, cast_inv,
    ← Matrix.mul_assoc]
  rfl

/-- `1 / ‖b_n*‖²` is the squared norm of the last vector of the dual basis. -/
theorem inv_last {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hG : G.PosDef) :
    G⁻¹ (.last n) (.last n) = (gsSq G (.last n))⁻¹ := by
  have h := quad_inv_eq_sum hG (Pi.single (.last n) 1)
  have e (i) : gsDual G (Pi.single (.last n) 1) i = (Pi.single (.last n) 1 : Fin (n + 1) → ℚ) i :=
    gsDual_eq_of_zero G fun j hj => Pi.single_eq_of_ne (hj.trans_le (Fin.le_last i)).ne _
  simpa [quad_apply, e, Pi.single_apply, ite_div] using h

/-- The last Gram-Schmidt vector of any basis is no longer than the longest one of the given basis. -/
theorem gsSq_last_le {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hG : G.PosDef) {M : ℚ} (h : ∀ j, gsSq G j ≤ M)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hN : IsUnit N.det) : gsSq (rowsGram G N) (.last n) ≤ M := by
  have new := posDef_rowsGram hG hN.ne_zero
  have dual_ne : N⁻¹ᵀ (.last n) ≠ 0 := fun zero =>
    (isUnit_nonsing_inv_det _ hN).ne_zero (det_eq_zero_of_column_eq_zero _ (congrFun zero))
  obtain ⟨j, le⟩ : ∃ j, (gsSq G j)⁻¹ ≤ quadZ G⁻¹ (N⁻¹ᵀ (.last n)) := exists_inv_gsSq_le_quad_inv hG dual_ne
  rw [← rowsGram_apply_self, ← inv_rowsGram hN, inv_last new, inv_le_inv₀ (gsSq_pos hG j) (gsSq_pos new _)] at le
  exact le.trans (h j)

/-- Minkowski's theorem: `γ_m ≤ m`. -/
theorem exists_quadZ_pow_le (hG : G.PosDef) (hn : 1 ≤ n) : ∃ z ≠ 0, quadZ G z ^ n ≤ n ^ n * G.det := by
  obtain ⟨z, h0, hz⟩ := Euclid.exists_int_quad_le hn (Matrix.posDef_map_ratCast_iff.2 hG)
  refine ⟨z, h0, ?_⟩
  have value : (fun i => (z i : ℝ)) ⬝ᵥ G.map (Rat.castHom ℝ) *ᵥ (fun i => (z i : ℝ)) = quadZ G z :=
    quad_map (Rat.castHom ℝ) G (ratV z)
  rw [value, div_pow, div_le_iff₀' (by positivity), det_map_ringHom, eq_ratCast] at hz
  exact_mod_cast hz

/-- Minkowski's theorem for a lattice without vectors shorter than `√(g / c)`. -/
theorem pow_le_mul_det (hG : G.PosDef) (hn : 1 ≤ n) {g c : ℚ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (h : ∀ z ≠ 0, g ≤ c * quadZ G z) : g ^ n ≤ (c * n) ^ n * G.det := by
  obtain ⟨z, ne, short⟩ := exists_quadZ_pow_le hG hn
  refine (pow_le_pow_left₀ hg (h z ne) _).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  gcongr

/-! ## A change of basis that follows the flag -/

section
variable {A : Matrix (Fin n) (Fin n) ℤ}

/-- The first `k` rows of `A` are combinations of the first `k` basis vectors. -/
@[expose] def KeepsSpan (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop := ∀ i j : Fin n, (i : ℕ) < k → k ≤ j → A i j = 0

/-- The coefficients of the rows `a, …, a + m - 1` on the basis vectors with these numbers. -/
@[expose] def middle (A : Matrix (Fin n) (Fin n) ℤ) (h : m + a ≤ n) : Matrix (Fin m) (Fin m) ℤ :=
  A.submatrix (fun i => (i.addNat a).castLE h) fun i => (i.addNat a).castLE h

private theorem KeepsSpan.split {A : Matrix (Fin (m + a)) (Fin (m + a)) ℤ} (keep : KeepsSpan A a) : ∃ Y,
    A.submatrix (finSplit a m) (finSplit a m) = fromBlocks (lead A (Nat.le_add_left a m)) 0 Y (middle A le_rfl) := by
  refine ⟨(A.submatrix (finSplit a m) (finSplit a m)).toBlocks₂₁, ?_⟩
  ext (i | i) (j | j)
  exacts [rfl, keep _ _ i.2 (by simp [finSplit_inr]), rfl, by simp [finSplit_inr, middle]]

private theorem KeepsSpan.isUnit {A : Matrix (Fin (m + a)) (Fin (m + a)) ℤ} (keep : KeepsSpan A a)
    (unit : IsUnit A.det) : IsUnit (lead A (Nat.le_add_left a m)).det ∧ IsUnit (middle A le_rfl).det := by
  obtain ⟨Y, split⟩ := keep.split
  rwa [← det_submatrix_equiv_self (finSplit a m), split, det_fromBlocks_zero₁₂, IsUnit.mul_iff] at unit

theorem KeepsSpan.isUnit_lead (keep : KeepsSpan A a) (unit : IsUnit A.det) (h : a ≤ n) : IsUnit (lead A h).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (keep.isUnit unit).1

theorem KeepsSpan.lead_rowsGram (keep : KeepsSpan A a) (G : Matrix (Fin n) (Fin n) ℚ) (h : a ≤ n) :
    lead (rowsGram G A) h = rowsGram (lead G h) (lead A h) := by
  rw [rowsGram_eq, rowsGram_eq]
  exact lead_conj h fun i l hi hl => by simp [keep i l hi hl]

theorem KeepsSpan.vol_rowsGram (keep : KeepsSpan A a) (hG : G.PosDef) (unit : IsUnit A.det) (h : a ≤ n) :
    vol (rowsGram G A) a = vol G a := by
  rw [← det_lead_eq hG h, ← det_lead_eq (posDef_rowsGram hG unit.ne_zero) h, keep.lead_rowsGram,
    det_rowsGram (keep.isUnit_lead unit h)]

/-- A basis that follows the flag at both ends of a block gives a basis of the block ([Ben18, Fact 2.16], twice, as in
the proof of [Ben18, Theorem 3.4]). -/
theorem block_rowsGram (pos : G.PosDef) (unit : IsUnit A.det) (h : m + a ≤ n) (left : KeepsSpan A a)
    (right : KeepsSpan A (m + a)) :
    IsUnit (middle A h).det ∧ block (rowsGram G A) a m = rowsGram (block G a m) (middle A h) := by
  have keep : KeepsSpan (lead A h) a := fun i j => left (i.castLE h) (j.castLE h)
  obtain ⟨front, inside⟩ := keep.isUnit (right.isUnit_lead unit h)
  obtain ⟨Y, split⟩ := keep.split
  refine ⟨inside, ?_⟩
  rw [block_eq_flatOf (posDef_rowsGram pos unit.ne_zero) h, block_eq_flatOf pos h, right.lead_rowsGram, rowsGram_eq,
    rowsGram_eq, ← submatrix_mul_equiv _ _ _ (finSplit a m), ← submatrix_mul_equiv _ _ _ (finSplit a m),
    ← transpose_submatrix,
    submatrix_map, split, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  exact schurComplement_conj (Ω := (lead G h).submatrix (finSplit a m) (finSplit a m))
    (posDef_lead (posDef_lead pos h) (Nat.le_add_left a m)).isUnit_det
    ((det_map_ne_zero Int.cast_injective).2 front.ne_zero).isUnit ..

end

/-! ## A change of basis inside a block -/

theorem transpose_shift_mul {l : ℕ} (h : m + a ≤ n) (A : Matrix (Fin n) (Fin l) ℚ) :
    (ratM (shift n m a))ᵀ * A = A.submatrix (fun j => (j.addNat a).castLE h) id := by
  ext j i
  have off (l : Fin n) (hl : l ≠ (j.addNat a).castLE h) : (l : ℕ) ≠ j + a := fun e => hl (Fin.ext e)
  rw [mul_apply, sum_eq_single_of_mem _ (mem_univ ((j.addNat a).castLE h)) fun l _ hl => by simp [shift, off l hl]]
  simp [shift]

variable {U : Matrix (Fin m) (Fin m) ℤ}

theorem lead_emb (h : k ≤ n) : lead (emb n a U) h = emb k a U := by
  ext i j
  simp only [lead, emb, submatrix_apply, Matrix.add_apply, one_apply, Fin.castLE_inj]
  rfl

theorem emb_apply {i j : Fin n} (h : ((i : ℕ) < a ∨ m + a ≤ i) ∨ (j : ℕ) < a ∨ m + a ≤ j) :
    emb n a U i j = if i = j then 1 else 0 := by
  have e {i : Fin n} (h : (i : ℕ) < a ∨ m + a ≤ i) (l : Fin m) : shift n m a i l = 0 := ite_eq_right (by omega)
  rcases h with h | h <;> simp [emb, one_apply, mul_apply, e h]

theorem det_emb (h : m + a ≤ n) : (emb n a U).det = U.det := by
  have e : (shift n m a)ᵀ * shift n m a = 1 := by
    ext i j
    rw [mul_apply, sum_eq_single ((i.addNat a).castLE h) fun l _ hl => by
      simp [shift, show (l : ℕ) ≠ i + a from fun e => hl (Fin.ext e)], one_apply]
    · simp [shift, Fin.ext_iff]
    · simp
  rw [emb, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, e, Matrix.mul_one, add_sub_cancel]

private theorem emb_submatrix : (emb (m + a) a U).submatrix (·.addNat a) (·.addNat a) = U := by
  have e : (shift (m + a) m a).submatrix (fun i : Fin m => i.addNat a) id = 1 := by
    ext i j
    simp [shift, one_apply, Fin.ext_iff]
  have : (emb (m + a) a U).submatrix (·.addNat a) (·.addNat a) = 1 + (shift (m + a) m a).submatrix
      (fun i : Fin m => i.addNat a) id * (U - 1) *
        ((shift (m + a) m a).submatrix (fun i : Fin m => i.addNat a) id)ᵀ := by
    ext i j
    simp only [emb, submatrix_apply, Matrix.add_apply, one_apply, Fin.addNat_inj]
    rfl
  rw [this, e]
  simp

theorem middle_emb (h : m + a ≤ n) : middle (emb n a U) h = U :=
  Matrix.ext fun i j => (congrFun₂ (lead_emb h) _ _).trans (congrFun₂ emb_submatrix i j)

theorem natAbs_emb_le (h : m + a ≤ n) {K : ℕ} (one : 1 ≤ K) (hU : ∀ i j, (U i j).natAbs ≤ K) (i j : Fin n) :
    (emb n a U i j).natAbs ≤ K := by
  by_cases out : ((i : ℕ) < a ∨ m + a ≤ i) ∨ (j : ℕ) < a ∨ m + a ≤ j
  · rw [emb_apply out]
    split <;> simp [one]
  · have inside (l : Fin n) (hl : a ≤ l ∧ l < m + a) : ∃ l' : Fin m, l = (l'.addNat a).castLE h :=
      ⟨⟨l - a, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨i, rfl⟩ := inside i (by omega)
    obtain ⟨j, rfl⟩ := inside j (by omega)
    exact (congrArg _ (congrFun₂ (middle_emb h) i j)).trans_le (hU i j)

theorem keepsSpan_emb (hk : k ≤ a ∨ m + a ≤ k) : KeepsSpan (emb n a U) k := fun i l hi hl => by
  rw [emb_apply (by omega), ite_eq_right (by rintro rfl; omega)]

/-- A change of basis inside a block keeps the determinants at the places outside the block and at its ends. -/
theorem vol_emb (hG : G.PosDef) (h : m + a ≤ n) (hU : IsUnit U.det) (hk : k ≤ n) (hk' : k ≤ a ∨ m + a ≤ k) :
    vol (rowsGram G (emb n a U)) k = vol G k :=
  (keepsSpan_emb hk').vol_rowsGram hG ((det_emb h).symm ▸ hU) hk

theorem block_emb (hG : G.PosDef) (h : m + a ≤ n) (hU : IsUnit U.det) :
    block (rowsGram G (emb n a U)) a m = rowsGram (block G a m) U :=
  (block_rowsGram hG ((det_emb h).symm ▸ hU) h (keepsSpan_emb (.inl le_rfl)) (keepsSpan_emb (.inr le_rfl))).2.trans
    (by rw [middle_emb])

/-! ## The LLL algorithm increases no determinant -/

variable {G : Matrix (Fin n) (Fin n) ℤ}

theorem vol_lllBasis_le (hG : (ratM G).PosDef) (h : k ≤ n) :
    vol (rowsGram (ratM G) (lllBasis G)) k ≤ vol (ratM G) k := by
  rw [← det_lead_eq hG h, ← det_lead_eq (posDef_rowsGram hG (lllBasis_spec hG).1.ne_zero) h]
  exact det_lead_lllBasis_le hG h

theorem vol_lllRat_le {P : Matrix (Fin n) (Fin n) ℚ} (hP : P.PosDef) (h : k ≤ n) :
    vol (rowsGram P (lllRat P)) k ≤ vol P k := by
  rw [← det_lead_eq hP h, ← det_lead_eq (posDef_rowsGram hP (lllRat_spec hP).1.ne_zero) h]
  exact det_lead_lllRat_le hP h

/-- `‖b_n*‖` never decreases during the LLL reduction. -/
theorem gsSq_last_le_lllRat {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hP : P.PosDef) :
    gsSq P (.last n) ≤ gsSq (rowsGram P (lllRat P)) (.last n) := by
  have unit := (lllRat_spec hP).1
  have red := posDef_rowsGram hP unit.ne_zero
  have split {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hQ : Q.PosDef) : Q.det = vol Q n * gsSq Q (.last n) := by
    rw [← vol_self hQ, vol_succ, gs, dite_eq_left n.lt_succ_self]
    rfl
  refine le_of_mul_le_mul_left ?_ (vol_pos hP n)
  calc vol P n * gsSq P (.last n) = vol (rowsGram P (lllRat P)) n * gsSq (rowsGram P (lllRat P)) (.last n) := by
        rw [← split hP, ← split red, det_rowsGram unit]
    _ ≤ vol P n * gsSq (rowsGram P (lllRat P)) (.last n) :=
        mul_le_mul_of_nonneg_right (vol_lllRat_le hP n.le_succ) (gsSq_pos red _).le

theorem one_le_vol (hG : (ratM G).PosDef) {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (h : k ≤ n) : 1 ≤ vol (rowsGram (ratM G) B) k := by
  have pos := posDef_rowsGram hG hB
  rw [← det_lead_eq pos h]
  rw [rowsGram_intCast] at pos ⊢
  exact one_le_det_lead pos h

/-- The answers of an SVP oracle. -/
@[expose] def Shortest : AllowedAnswers formSig := fun q x => x ≠ 0 ∧ ∀ z ≠ 0, quadZ q.2 x ≤ quadZ q.2 z

end QL.Slide
