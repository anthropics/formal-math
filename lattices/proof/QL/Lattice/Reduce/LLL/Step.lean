/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Reduce.LLL.Potential
public import QL.LinAlg.Gram.Definite
public import QLStatement.Base.Routines.Reduce
import QL.Analysis.Operator.Form

/-! # The steps of the algorithm [LLL82, (1.15), (1.22)] keep the data valid -/

public section

namespace QL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K} {p k l : Fin d}

private theorem updateRow_add {R : Type} [CommRing R] (M : Matrix (Fin d) (Fin d) R) (c : R) :
    M.updateRow k (M k + c • M l) = transvection k l c * M := by
  ext i j
  rcases eq_or_ne i k with rfl | ne
  · simp
  · simp [updateRow_ne ne, transvection_mul_apply_of_ne _ _ _ _ ne]

private theorem sum_split (ne : p ≠ k) (f : Fin d → K) : ∑ l, f l = f p + f k + ∑ l ∈ (univ.erase p).erase k, f l := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨ne.symm, mem_univ _⟩), add_sum_erase _ _ (mem_univ _)]

theorem rowsGram_exchange :
    rowsGram Γ (s.exchange p k).b = (rowsGram Γ s.b).submatrix (Equiv.swap p k) (Equiv.swap p k) := by
  rfl

variable [LinearOrder K]

/-- The `b_i` are a basis, and (1.2), (1.3) hold: `b_i = ∑_j μ_ij b_j^*` with orthogonal `b_j^*` of squared norms
`B_j`. -/
@[sign] structure Valid (Γ : Matrix (Fin d) (Fin d) K) (s : Data d K) : Prop where
  unit : IsUnit s.b.det
  upper : ∀ i j, i < j → s.μ i j = 0
  diag : ∀ i, s.μ i i = 1
  pos : ∀ i, 0 < s.B i
  gram : rowsGram Γ s.b = s.μ * diagonal s.B * s.μᵀ

namespace Valid

theorem gram_apply (h : Valid Γ s) (i j) : rowsGram Γ s.b i j = ∑ l, s.μ i l * s.B l * s.μ j l := by
  rw [h.gram, mul_apply]
  simp only [mul_diagonal, transpose_apply]

theorem gsSq_eq (h : Valid Γ s) (i) : gsSq (rowsGram Γ s.b) i = s.B i :=
  h.gram ▸ congrFun (gsSq_ldl ⟨h.upper, h.diag⟩ fun i => (h.pos i).ne') i

@[sign] theorem gsSq_pos (h : Valid Γ s) (i) : 0 < gsSq (rowsGram Γ s.b) i := h.gsSq_eq i ▸ h.pos i

theorem gsMu_eq (h : Valid Γ s) {i j} (lt : j < i) : gsMu (rowsGram Γ s.b) i j = s.μ i j :=
  h.gram ▸ gsMu_ldl ⟨h.upper, h.diag⟩ (fun i => (h.pos i).ne') lt

theorem posDef [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] (h : Valid Γ s) : (rowsGram Γ s.b).PosDef :=
  posDef_of_gsSq_pos (h.gram ▸ (isSymm_diagonal _).conj _) h.gsSq_pos

end Valid

variable (Γ) in
/-- The data after the initialization. -/
@[expose] def start : Data d K := ⟨1, 1 + of (gsMu Γ), gsSq Γ⟩

theorem valid_start [StarRing K] [TrivialStar K] (hΓ : Γ.PosDef) : Valid Γ (start Γ) where
  unit := by simp [start]
  upper i j lt := by simp [start, lt.ne, gsMu_eq_zero Γ lt.le]
  diag i := by simp [start, gsMu_eq_zero Γ le_rfl]
  pos := gsSq_pos hΓ
  gram := by simpa [start, rowsGram_eq, ldlU_eq] using! eq_ldlU hΓ.isHermitian.isSymm (gsSq_ne_zero hΓ)

theorem Valid.short_iff {n : ℕ} {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {s} (h : Valid Γ s) {i : Fin n} :
    s.Short i.castSucc i.succ ↔ ViolatesLovasz (rowsGram Γ s.b) i := by
  rw [ViolatesLovasz, h.gsSq_eq, h.gsSq_eq, h.gsMu_eq i.castSucc_lt_succ, Data.Short]

/-- `D` only changes if some `b_i^*` is changed. -/
theorem Valid.pot_congr {t} (h : Valid Γ s) (h' : Valid Γ t) (e : t.B = s.B) :
    pot (rowsGram Γ t.b) = pot (rowsGram Γ s.b) :=
  QL.pot_congr (fun i => (h.gsSq_pos i).ne') fun i => by rw [h.gsSq_eq, h'.gsSq_eq, e]

variable [IsStrictOrderedRing K] in
/-- (1.22) -/
theorem Valid.exchange (h : Valid Γ s) (next : (k : ℕ) = p + 1) : Valid Γ (s.exchange p k) := by
  have lt : p < k := Fin.lt_def.2 (by omega)
  have new_pos : 0 < s.B k + s.μ k p ^ 2 * s.B p := by positivity
  refine ⟨?_, fun i j ij => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · simpa [Data.exchange, det_permute] using h.unit
  · have upper := h.upper
    have diag := h.diag
    simp only [Data.exchange, of_apply, submatrix_apply, id, Equiv.swap_apply_def]
    grind
  · have upper := h.upper
    have diag := h.diag
    simp only [Data.exchange, of_apply, submatrix_apply, id, Equiv.swap_apply_def]
    grind
  · have := h.pos k
    simp only [Data.exchange]
    split_ifs
    exacts [new_pos, by positivity, h.pos i]
  · ext i j
    rw [rowsGram_exchange, submatrix_apply, h.gram_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    rw [sum_split lt.ne, sum_split lt.ne]
    congr 1
    · simp only [Data.exchange, of_apply, submatrix_apply, id, lt.ne', ite_true, ite_false]
      have ne := new_pos.ne'
      generalize e : s.B k + s.μ k p ^ 2 * s.B p = B at ne ⊢
      field_simp
      rw [← e]
      ring
    · refine sum_congr rfl fun l hl => ?_
      simp only [mem_erase] at hl
      simp [Data.exchange, hl.1, hl.2.1]

variable [FloorRing K]

@[simp] theorem Data.reduce_B : (s.reduce k l).B = s.B := by
  unfold Data.reduce
  split <;> rfl

theorem Data.reduce_b_of_ne {i} (h : i ≠ k) : (s.reduce k l).b i = s.b i := by
  unfold Data.reduce
  split <;> simp [updateRow_ne h]

theorem Data.reduce_μ_of_ne {i} (h : i ≠ k) : (s.reduce k l).μ i = s.μ i := by
  unfold Data.reduce
  split <;> simp [updateRow_ne h]

omit [LinearOrder K] [FloorRing K] in
private theorem map_transvection (r : ℤ) :
    (transvection k l r).map (Int.cast : ℤ → K) = transvection k l (r : K) := by
  ext i j
  simp [transvection, one_apply, single_apply, apply_ite (Int.cast : ℤ → K)]

/-- Step (*) multiplies the vectors `b_i` and the rows of `μ` by the same integral matrix. -/
theorem Data.reduce_eq (s : Data d K) (k l) :
    ∃ r : ℤ, s.reduce k l = ⟨transvection k l r * s.b, (transvection k l r).map (↑) * s.μ, s.B⟩ := by
  unfold Data.reduce
  split_ifs
  · exact ⟨-round (s.μ k l), by simp only [← updateRow_add, map_transvection, Int.cast_neg, neg_smul, sub_eq_add_neg]⟩
  · exact ⟨0, by simp⟩

omit [FloorRing K] in
/-- An integer multiple of `b_l` is added to a later `b_k`, and the same multiple of row `l` of `μ` to row `k`. -/
theorem Valid.addRow (h : Valid Γ s) (lt : l < k) (r : ℤ) :
    Valid Γ ⟨s.b.updateRow k (s.b k + r • s.b l), s.μ.updateRow k (s.μ k + (r : K) • s.μ l), s.B⟩ := by
  refine ⟨?_, fun i j ij => ?_, fun i => ?_, h.pos, ?_⟩
  · simpa only [updateRow_add, det_mul, det_transvection_of_ne _ _ lt.ne', one_mul] using h.unit
  · rcases eq_or_ne i k with rfl | ne
    · simp [h.upper _ _ ij, h.upper _ _ (lt.trans ij)]
    · simp [updateRow_ne ne, h.upper _ _ ij]
  · rcases eq_or_ne i k with rfl | ne
    · simp [h.diag, h.upper _ _ lt]
    · simp [updateRow_ne ne, h.diag]
  · simp only [updateRow_add]
    rw [rowsGram_mul, h.gram]
    simp only [rowsGram_eq, Int.coe_castRingHom, map_transvection, transpose_mul, Matrix.mul_assoc]

theorem Valid.reduce (h : Valid Γ s) (lt : l < k) : Valid Γ (s.reduce k l) := by
  unfold Data.reduce
  split_ifs
  · simpa only [Int.cast_neg, neg_smul, ← sub_eq_add_neg] using h.addRow lt (-round (s.μ k l))
  · exact h

theorem Valid.reduce_μ_of_lt (h : Valid Γ s) {j} (lt : l < j) : (s.reduce k l).μ k j = s.μ k j := by
  unfold Data.reduce
  split_ifs <;> simp [h.upper _ _ lt]

/-- Step (*) for the members `l` of a list in turn. -/
abbrev Data.sweep (s : Data d K) (k : Fin d) (v : List (Fin d)) : Data d K := v.foldl (·.reduce k) s

theorem below_succ {m : ℕ} (h : m < d) : below d (m + 1) = ⟨m, h⟩ :: below d m := by
  simp [below, List.take_succ_eq_append_getElem (show m < (List.finRange d).length by simpa)]

theorem lt_of_mem_below {m : ℕ} (h : l ∈ below d m) : (l : ℕ) < m := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 h)
  simp only [List.length_take, lt_min_iff] at hi
  simpa using hi.1

theorem length_below_le {m : ℕ} : (below d m).length ≤ m := by simp [below]

theorem Data.sweep_B (v) : (s.sweep k v).B = s.B := by induction v generalizing s <;> simp [*]

theorem Data.sweep_of_ne {i} (h : i ≠ k) (v) : (s.sweep k v).b i = s.b i ∧ (s.sweep k v).μ i = s.μ i := by
  induction v generalizing s <;> simp [Data.reduce_b_of_ne h, Data.reduce_μ_of_ne h, *]

theorem Valid.sweep (h : Valid Γ s) {v} (hv : ∀ l ∈ v, l < k) : Valid Γ (s.sweep k v) := by
  induction v generalizing s with
  | nil => exact h
  | cons l v ih => exact ih (h.reduce (hv _ (.head _))) fun _ m => hv _ (.tail _ m)

end QL.LLL
