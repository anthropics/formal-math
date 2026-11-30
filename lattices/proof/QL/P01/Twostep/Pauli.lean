/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Twostep
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family

/-! # Tensor products of `2 × 2` matrices, the group `E` and `𝖩` (Definition 41.4, Lemma 41.5 (d))

Coordinates of `ℚ^n`, `n = 2^l`, are indexed by `Idx l = 𝔽₂^l`. The elements of `E` are the `± σ_x^a σ_z^c`; there are
`2n²` of them, and they span all matrices. -/

public section

namespace QL.BW

open Matrix

variable {l : ℕ} {R : Type} [CommRing R]

private theorem tensorMatrixOfFamily_update_one (i : Fin l) (X : Matrix (Fin 2) (Fin 2) R) (u v : Idx l) :
    tensorMatrixOfFamily (Function.update 1 i X) u v =
      X (u i) (v i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) R) (u j) (v j) := by
  rw [tensorMatrixOfFamily, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.one_apply]

/-- `X ↦ 1 ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ 1`, with `X` in the place `i`. -/
@[expose] def slot (i : Fin l) : Matrix (Fin 2) (Fin 2) R →ₐ[R] Matrix (Idx l) (Idx l) R :=
  .ofLinearMap
    { toFun X := tensorMatrixOfFamily (Function.update 1 i X)
      map_add' X Y := by ext; simp [tensorMatrixOfFamily_update_one, add_mul]
      map_smul' c X := by ext; simp [tensorMatrixOfFamily_update_one, mul_assoc] }
    (by simpa [Pi.one_def] using tensorMatrixOfFamily_one)
    (fun X Y => by simp only [LinearMap.coe_mk, AddHom.coe_mk, tensorMatrixOfFamily_mul, ← Pi.mul_def,
      ← Function.update_mul, mul_one])

theorem slot_apply (i : Fin l) (X : Matrix (Fin 2) (Fin 2) R) :
    slot i X = tensorMatrixOfFamily (Function.update 1 i X) := rfl

theorem transpose_slot (i : Fin l) (X : Matrix (Fin 2) (Fin 2) R) : (slot i X)ᵀ = slot i Xᵀ := by
  rw [slot_apply, slot_apply, tensorMatrixOfFamily_transpose]
  congr 1
  ext1 j
  rw [Function.update_apply, Function.update_apply, apply_ite transpose, Pi.one_apply, transpose_one]

/-- A submonoid that contains the factors `1 ⊗ ⋯ ⊗ A_i ⊗ ⋯ ⊗ 1` contains `A_1 ⊗ ⋯ ⊗ A_l`. -/
theorem tensorMatrixOfFamily_mem {P : Submonoid (Matrix (Idx l) (Idx l) R)} {A : Fin l → Matrix (Fin 2) (Fin 2) R}
    (h : ∀ i, slot i (A i) ∈ P) : tensorMatrixOfFamily A ∈ P := by
  let φ : (Fin l → Matrix (Fin 2) (Fin 2) R) →* Matrix (Idx l) (Idx l) R :=
    ⟨⟨tensorMatrixOfFamily, tensorMatrixOfFamily_one⟩, fun A B => (tensorMatrixOfFamily_mul A B).symm⟩
  exact Submonoid.pi_mem_of_mulSingle_mem (H := P.comap φ) A h

theorem slot_mul_self {σ : Matrix (Fin 2) (Fin 2) ℚ} (hσ : σ ∈ ({σx, σz} : Set _)) (i : Fin l) :
    slot i σ * slot i σ = 1 := by
  rw [← map_mul, ← map_one (slot i)]
  congr 1
  rcases hσ with rfl | rfl <;> simp [σx, σz, one_fin_two]

variable (l) in
/-- The matrices of the elements of `E`. -/
private abbrev pauliMatrices : Submonoid (Matrix (Idx l) (Idx l) ℚ) := (pauli l).toSubmonoid.map (Units.coeHom _)

private theorem slot_mem {σ : Matrix (Fin 2) (Fin 2) ℚ} (hσ : σ ∈ ({σx, σz} : Set _)) (i : Fin l) :
    slot i σ ∈ pauliMatrices l :=
  ⟨⟨_, _, slot_mul_self hσ i, slot_mul_self hσ i⟩, Subgroup.subset_closure ⟨i, σ, hσ, rfl⟩, rfl⟩

/-- Induction over `E`; the generators are involutions. -/
theorem pauli_induction {P : Submonoid (Matrix (Idx l) (Idx l) ℚ)}
    (h : ∀ i, ∀ σ ∈ ({σx, σz} : Set _), slot i σ ∈ P) {e : GL (Idx l) ℚ} (he : e ∈ pauli l) : e.val ∈ P := by
  induction he using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨i, σ, hσ, val_eq⟩ := hg
    exact val_eq ▸ h i σ hσ
  | inv_mem g hg =>
    obtain ⟨i, σ, hσ, val_eq⟩ := hg
    have inv_eq : g⁻¹.val = slot i σ := Units.inv_eq_of_mul_eq_one_right (val_eq ▸ slot_mul_self hσ i)
    exact inv_eq ▸ h i σ hσ
  | one => exact one_mem P
  | mul _ _ _ _ ih ih' => exact mul_mem ih ih'

section

variable (hl : 1 ≤ l)
include hl

theorem J_eq : J l = slot ⟨0, hl⟩ (σx * σz) := by
  rw [slot_apply, J]
  congr 1
  ext1 i
  simp [Function.update_apply, Fin.ext_iff]

omit hl in
/-- PAPER. In Definition 41.4: `𝖩² = -1`. -/
theorem J_mul_J (hl : 1 ≤ l) : J l * J l = -1 := by
  rw [J_eq hl, ← map_mul, ← map_one (slot ⟨0, hl⟩), ← map_neg]
  congr 1
  simp [σx, σz, one_fin_two]

theorem transpose_J : (J l)ᵀ = -J l := by
  rw [J_eq hl, ← map_neg, transpose_slot]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [σx, σz]

theorem J_mem : ∃ e ∈ pauli l, e.val = J l := by
  rw [J_eq hl, map_mul]
  exact mul_mem (slot_mem (by simp) _) (slot_mem (by simp) _)

end

/-- The matrix `σ_x^a σ_z^c`. -/
@[expose] def xz (a c : Idx l) : Matrix (Idx l) (Idx l) ℚ :=
  tensorMatrixOfFamily fun i => σx ^ (a i : ℕ) * σz ^ (c i : ℕ)

theorem xz_mem (a c : Idx l) : ∃ e ∈ pauli l, e.val = xz a c := by
  refine tensorMatrixOfFamily_mem (P := pauliMatrices l) fun i => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_mem (pow_mem (slot_mem (by simp) _) _) (pow_mem (slot_mem (by simp) _) _)

/-- `σ_x^a σ_z^c 𝖾_v = (-1)^(c·v) 𝖾_(v+a)` -/
theorem xz_apply (a c u v : Idx l) : xz a c u v = if u = v + a then (-1) ^ ∑ i, (c i : ℕ) * v i else 0 := by
  have factor (a c u v : Fin 2) :
      (σx ^ (a : ℕ) * σz ^ (c : ℕ)) u v = if u = v + a then (-1) ^ ((c : ℕ) * v) else 0 := by
    fin_cases a <;> fin_cases c <;> fin_cases u <;> fin_cases v <;> simp [σx, σz]
  simp [xz, tensorMatrixOfFamily, factor, Fintype.prod_ite_zero, funext_iff, Finset.prod_pow_eq_pow_sum]

theorem xz_mul (a c a' c' : Idx l) :
    xz a c * xz a' c' = ((-1 : ℚ) ^ ∑ i, (c i : ℕ) * a' i) • xz (a + a') (c + c') := by
  have factor (a c a' c' : Fin 2) : σx ^ (a : ℕ) * σz ^ (c : ℕ) * (σx ^ (a' : ℕ) * σz ^ (c' : ℕ)) =
      (-1 : ℚ) ^ ((c : ℕ) * a') • (σx ^ ((a + a' : Fin 2) : ℕ) * σz ^ ((c + c' : Fin 2) : ℕ)) := by
    fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;> simp [σx, σz, one_fin_two]
  rw [xz, xz, tensorMatrixOfFamily_mul]
  ext u v
  simp [xz, tensorMatrixOfFamily, factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem slot_eq_xz (i : Fin l) (a c : Fin 2) :
    slot i (σx ^ (a : ℕ) * σz ^ (c : ℕ)) = xz (Pi.single i a) (Pi.single i c) := by
  rw [slot_apply, xz]
  congr 1
  ext1 j
  simp only [Function.update_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The `± σ_x^a σ_z^c` are closed under products. -/
private def signedXZ (l : ℕ) : Submonoid (Matrix (Idx l) (Idx l) ℚ) where
  carrier := {g | ∃ (k : ℕ) (a c : Idx l), g = (-1 : ℚ) ^ k • xz a c}
  mul_mem' := by
    rintro _ _ ⟨k, a, c, rfl⟩ ⟨k', a', c', rfl⟩
    exact ⟨_, _, _, by rw [smul_mul_smul_comm, xz_mul, smul_smul, ← pow_add, ← pow_add]⟩
  one_mem' := ⟨0, 0, 0, by simp [xz, tensorMatrixOfFamily_one]⟩

private theorem mem_signedXZ {e : GL (Idx l) ℚ} (he : e ∈ pauli l) : e.val ∈ signedXZ l := by
  refine pauli_induction ?_ he
  rintro i _ (rfl | rfl)
  · exact ⟨0, _, _, by simpa using slot_eq_xz i 1 0⟩
  · exact ⟨0, _, _, by simpa using slot_eq_xz i 0 1⟩

/-- The elements of `E` are the `± σ_x^a σ_z^c`. -/
theorem mem_image_pauli (hl : 1 ≤ l) {g : Matrix (Idx l) (Idx l) ℚ} :
    (∃ e ∈ pauli l, e.val = g) ↔ ∃ a c, g = xz a c ∨ g = -xz a c := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, a, c, val_eq⟩ := mem_signedXZ he
    refine ⟨a, c, ?_⟩
    rcases neg_one_pow_eq_or ℚ k with sign | sign <;> simp [val_eq, sign]
  · rintro ⟨a, c, rfl | rfl⟩
    · exact xz_mem a c
    · obtain ⟨j, hj, j_eq⟩ := J_mem hl
      obtain ⟨e, he, e_eq⟩ := xz_mem a c
      exact ⟨j * j * e, mul_mem (mul_mem hj hj) he, by simp [j_eq, e_eq, J_mul_J hl]⟩

theorem mem_pauli (hl : 1 ≤ l) {e : GL (Idx l) ℚ} : e ∈ pauli l ↔ ∃ a c, e.val = xz a c ∨ e.val = -xz a c := by
  rw [← mem_image_pauli hl]
  simp [Units.val_inj]

/-- The matrix of the signs `(-1)^(c·v)` is invertible. -/
private theorem isUnit_signMatrix : IsUnit (of fun v c : Idx l => (-1 : ℚ) ^ ∑ i, (c i : ℕ) * v i) := by
  have eq_tensorMatrixOfFamily :
      (of fun v c : Idx l => (-1 : ℚ) ^ ∑ i, (c i : ℕ) * v i) = tensorMatrixOfFamily fun _ => !![1, 1; 1, -1] := by
    ext v c
    simp only [tensorMatrixOfFamily, of_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    generalize v i = x, c i = y
    fin_cases x <;> fin_cases y <;> simp
  exact eq_tensorMatrixOfFamily ▸
    (Pi.isUnit_iff.2 fun _ => (isUnit_iff_isUnit_det _).2 (by norm_num)).map (tensorMatrixHom ℚ fun _ => Fin 2)

/-- Proof of 41.5 (d): the `n²` matrices `σ_x^a σ_z^c` are linearly independent. -/
theorem linearIndependent_xz : LinearIndependent ℚ fun p : Idx l × Idx l => xz p.1 p.2 := by
  refine Fintype.linearIndependent_iff.2 fun g hg ⟨a, c⟩ => ?_
  have entry_eq_zero (v : Idx l) : ∑ c : Idx l, (-1 : ℚ) ^ (∑ i, (c i : ℕ) * v i) * g (a, c) = 0 := by
    simpa [Matrix.sum_apply, xz_apply, Fintype.sum_prod_type, Finset.sum_ite_eq, mul_comm] using congrFun₂ hg (v + a) v
  have coeff_eq_zero : (fun c => g (a, c)) = 0 :=
    mulVec_injective_of_isUnit isUnit_signMatrix ((funext entry_eq_zero).trans (mulVec_zero _).symm)
  exact congrFun coeff_eq_zero c

private theorem card_pauli (hl : 1 ≤ l) : Nat.card (pauli l) = 2 * (2 ^ l) ^ 2 := by
  let signed (p : ℤˣ × Idx l × Idx l) := (p.1 : ℚ) • xz p.2.1 p.2.2
  have injective : Function.Injective signed := fun ⟨s, p⟩ ⟨s', p'⟩ h => by
    obtain rfl := linearIndependent_xz.eq_of_smul_apply_eq_smul_apply _ _ p p' (by simp) h
    simpa [Units.val_inj] using linearIndependent_xz.smul_left_injective p h
  have image_eq : Units.val '' (pauli l : Set (GL (Idx l) ℚ)) = Set.range signed := by
    ext g
    refine (mem_image_pauli hl).trans ⟨?_, ?_⟩
    · rintro ⟨a, c, rfl | rfl⟩
      · exact ⟨(1, a, c), by simp [signed]⟩
      · exact ⟨(-1, a, c), by simp [signed]⟩
    · rintro ⟨⟨s, a, c⟩, rfl⟩
      refine ⟨a, c, ?_⟩
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signed]
  rw [← SetLike.coe_sort_coe, ← Nat.card_image_of_injective Units.val_injective, image_eq,
    Nat.card_range_of_injective injective]
  simp [sq]

private theorem span_pauli : Submodule.span ℚ (Units.val '' (pauli l : Set (GL (Idx l) ℚ))) = ⊤ := by
  rw [eq_top_iff, ← linearIndependent_xz.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])]
  refine Submodule.span_mono ?_
  rintro _ ⟨p, rfl⟩
  exact xz_mem p.1 p.2

/-- PAPER. Part (d) of Lemma 41.5. -/
theorem bw_span (hl : 1 ≤ l) : Nat.card (pauli l) = 2 * (2 ^ l) ^ 2 ∧
    Submodule.span ℚ (Units.val '' (pauli l : Set (GL (Idx l) ℚ))) = ⊤ := ⟨card_pauli hl, span_pauli⟩

end QL.BW
