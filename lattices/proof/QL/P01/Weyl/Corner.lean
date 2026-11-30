/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Rep
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! # Gaussian elimination; semi-invariants are monomials in the corner minors (end of the proof of Lemma 21.4 (b))

The columns are numbered in the reverse order: the minors `D_c` become the corner minors (up to sign), the pivots lie on
the diagonal, and the column operations add multiples of columns to later columns. Pivots are numbered from `0`. -/

namespace QL

open MvPolynomial Matrix Finset

variable {F : Type*} [Field F] {p q c : ℕ}

/-- The top left `c × c` corner of `u`, entries beyond `p` or `q` being 0. -/
@[expose] public def cornerMat {R : Type*} [Zero R] (u : Matrix (Fin p) (Fin q) R) (c : ℕ) : Matrix (Fin c) (Fin c) R :=
  of fun i j => if h : i.1 < p ∧ j.1 < q then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The corner minor, the determinant of the top left `c × c` corner of the matrix of variables. -/
@[expose] public noncomputable def corner (F : Type*) [Field F] (p q c : ℕ) : MvPolynomial (Fin p × Fin q) F :=
  (cornerMat (mvPolynomialX _ _ F) c).det

variable (F p q) in
/-- The product of the corner minors `corner (k + 1) ^ e k`, over `k < min p q`. -/
@[expose] public noncomputable def cornerMon (e : ℕ → ℕ) : MvPolynomial (Fin p × Fin q) F :=
  ∏ k ∈ range (min p q), corner F p q (k + 1) ^ e k

variable (p q) in
/-- The matrix with the entries `d_i` in the positions of the pivots and `0` elsewhere. -/
@[expose] public def pivMat (d : ℕ → F) : Matrix (Fin p) (Fin q) F := of fun i j => if i.1 = j.1 then d i else 0

public theorem ev_corner (u : Matrix (Fin p) (Fin q) F) (c : ℕ) : ev u (corner F p q c) = (cornerMat u c).det := by
  rw [corner, RingHom.map_det]
  congr 1
  ext i j
  simp only [cornerMat, RingHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp [ev]

/-- Proof of 21.4 (b): `P` is invariant under the row and column operations, and diagonal matrices multiply it by a
character. -/
public structure SemiInv (P : MvPolynomial (Fin p × Fin q) F) (α : Fin p → ℕ) : Prop where
  left (a : Matrix (Fin p) (Fin p) F) (u : Matrix (Fin p) (Fin q) F) : LowerUni a → ev (a * u) P = ev u P
  right (b : Matrix (Fin q) (Fin q) F) (u : Matrix (Fin p) (Fin q) F) : UpperUni b → ev (u * b) P = ev u P
  tor (s : Fin p → F) (u : Matrix (Fin p) (Fin q) F) : (∀ i, s i ≠ 0) →
    ev (diagonal s * u) P = (∏ i, s i ^ α i) * ev u P

/-! ## The row and column operations preserve the `D_c` -/

theorem cornerMat_transpose (u : Matrix (Fin p) (Fin q) F) : cornerMat uᵀ c = (cornerMat u c)ᵀ := by
  ext i j
  simp only [cornerMat, of_apply, transpose_apply]
  by_cases hi : i.1 < q <;> by_cases hj : j.1 < p <;> simp [hi, hj]

theorem det_corner_left (hc : c ≤ p) {a : Matrix (Fin p) (Fin p) F} (ha : LowerUni a) (u : Matrix (Fin p) (Fin q) F) :
    (cornerMat (a * u) c).det = (cornerMat u c).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have e : cornerMat (a * u) c = a.submatrix (Fin.castAdd k) (Fin.castAdd k) * cornerMat u c := by
    ext i j
    have hi (i : Fin c) : i.1 < c + k := by omega
    by_cases hj : j.1 < q
    · simp only [cornerMat, of_apply, mul_apply, hi, hj, and_self, dite_true, Fin.sum_univ_add, submatrix_apply]
      rw [sum_eq_zero (f := fun x : Fin k => _ * _) fun x _ => by
        rw [ha.2 _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; omega), zero_mul], add_zero]
      rfl
    · simp [cornerMat, mul_apply, hj]
  rw [e, det_mul, det_of_isLowerTriangular (a.submatrix _ _) fun i j h => ha.2 _ _ h]
  simp [ha.1]

/-- Proof of 21.4 (b): the row and column operations preserve the `D_c`. -/
theorem det_corner_ops (hc : c ≤ min p q) {a : Matrix (Fin p) (Fin p) F} {b : Matrix (Fin q) (Fin q) F}
    (ha : LowerUni a) (hb : UpperUni b) (u : Matrix (Fin p) (Fin q) F) :
    (cornerMat (a * u * b) c).det = (cornerMat u c).det := by
  rw [← det_transpose, ← cornerMat_transpose, transpose_mul, det_corner_left (hc.trans (min_le_right ..)) hb,
    cornerMat_transpose, det_transpose, det_corner_left (hc.trans (min_le_left ..)) ha]

/-! ## Gaussian elimination -/

public theorem LowerUni.one : LowerUni (1 : Matrix (Fin p) (Fin p) F) := ⟨one_apply_eq, fun _ _ h => one_apply_ne h.ne⟩

theorem LowerUni.mul {a a' : Matrix (Fin p) (Fin p) F} (ha : LowerUni a) (ha' : LowerUni a') : LowerUni (a * a') := by
  refine ⟨fun i => ?_, fun _ _ h => BlockTriangular.mul (b := OrderDual.toDual) ha.2 ha'.2 h⟩
  rw [mul_apply, sum_eq_single i (fun k _ hk => ?_) (by simp), ha.1, ha'.1, mul_one]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [ha'.2 _ _ h, mul_zero]
  · rw [ha.2 _ _ h, zero_mul]

/-- The block diagonal matrix with `x` at `(0, 0)` and `w` below and to the right of it. -/
private def bd {R : Type*} [Zero R] (x : R) (w : Matrix (Fin p) (Fin q) R) : Matrix (Fin (p + 1)) (Fin (q + 1)) R :=
  of (Fin.cases (Fin.cases x fun _ => 0) fun i => Fin.cases 0 fun j => w i j)

private theorem bd_mul {r : ℕ} (x y : F) (w : Matrix (Fin p) (Fin q) F) (w' : Matrix (Fin q) (Fin r) F) :
    bd x w * bd y w' = bd (x * y) (w * w') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [bd, mul_apply, Fin.sum_univ_succ]

private theorem lowerUni_bd {n : ℕ} {a : Matrix (Fin n) (Fin n) F} (h : LowerUni a) : LowerUni (bd 1 a) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp [bd, h.1]
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [bd]
    exact h.2 i j

private theorem bd_transpose {n : ℕ} (x : F) (a : Matrix (Fin n) (Fin n) F) : (bd x a)ᵀ = bd x aᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [bd]

theorem det_corner_bd (x : F) (w : Matrix (Fin p) (Fin q) F) :
    (cornerMat (bd x w) (c + 1)).det = x * (cornerMat w c).det := by
  have e : cornerMat (bd x w) (c + 1) = bd x (cornerMat w c) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [bd, cornerMat, -Fin.succ_mk]
    all_goals exact dite_eq_right_iff.2 fun _ => rfl
  rw [e, det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun i _ => by simp [bd]]
  simp only [bd, of_apply, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl

/-- The identity matrix with the first column replaced by `x`. -/
private def firstCol {n : ℕ} (x : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  of fun i k => if k = 0 then x i else if i = k then 1 else 0

private theorem lowerUni_firstCol {n : ℕ} {x : Fin (n + 1) → F} (hx : x 0 = 1) : LowerUni (firstCol x) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · by_cases hi : i = 0 <;> simp [firstCol, hi, hx]
  · simp [firstCol, h.ne, show j ≠ 0 from h.ne_bot]

/-- One step: the first row and column are cleared, and the Schur complement of the first entry remains. -/
private theorem exists_eq_mul_bd (u : Matrix (Fin (p + 1)) (Fin (q + 1)) F) (h0 : u 0 0 ≠ 0) :
    ∃ (a : Matrix _ (Fin (p + 1)) F) (b : Matrix (Fin (q + 1)) _ F) (w : Matrix (Fin p) (Fin q) F),
      LowerUni a ∧ UpperUni b ∧ u = a * bd (u 0 0) w * b := by
  refine ⟨firstCol fun i => u i 0 / u 0 0, (firstCol fun j => u 0 j / u 0 0)ᵀ,
    of fun i j => u i.succ j.succ - u i.succ 0 * u 0 j.succ / u 0 0, lowerUni_firstCol (div_self h0),
    lowerUni_firstCol (x := fun j => u 0 j / u 0 0) (div_self h0), ?_⟩
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [firstCol, bd, mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm] <;> field_simp
  ring

/-- Proof of 21.4 (b): if `D_c(w) ≠ 0` for all `c`, Gaussian elimination transforms `w` into a matrix with entries
`d_i ≠ 0` in the positions of the pivots and `0` elsewhere. -/
public theorem exists_pivMat (u : Matrix (Fin p) (Fin q) F) (hu : ∀ c ≤ min p q, (cornerMat u c).det ≠ 0) :
    ∃ (a : Matrix _ _ F) (b : Matrix _ _ F) (d : ℕ → F), LowerUni a ∧ UpperUni b ∧ (∀ i, d i ≠ 0) ∧
      u = a * pivMat p q d * b := by
  have one {n : ℕ} : UpperUni (1 : Matrix (Fin n) (Fin n) F) := by simpa [UpperUni] using LowerUni.one
  induction p generalizing q with
  | zero => exact ⟨1, 1, 1, .one, one, fun _ => one_ne_zero, Subsingleton.elim ..⟩
  | succ p ih =>
    cases q with
    | zero => exact ⟨1, 1, 1, .one, one, fun _ => one_ne_zero, Subsingleton.elim ..⟩
    | succ q =>
      have h0 : u 0 0 ≠ 0 := by simpa [cornerMat] using hu 1 (by omega)
      obtain ⟨a, b, w, ha, hb, e⟩ := exists_eq_mul_bd u h0
      obtain ⟨a', b', d, ha', hb', hd, e'⟩ := ih w fun c hc h => hu (c + 1) (by omega) (by
        rw [e, det_corner_ops (by omega) ha hb, det_corner_bd, h, mul_zero])
      refine ⟨a * bd 1 a', bd 1 b' * b, fun i => Nat.casesOn i (u 0 0) d, ha.mul (lowerUni_bd ha'), ?_,
        fun i => Nat.casesOn i h0 hd, e.trans ?_⟩
      · rw [UpperUni, transpose_mul, bd_transpose]
        exact LowerUni.mul hb (lowerUni_bd hb')
      · have : pivMat (p + 1) (q + 1) (fun i => Nat.casesOn i (u 0 0) d) = bd (u 0 0) (pivMat p q d) := by
          ext i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [bd, pivMat]
        rw [e', this, Matrix.mul_assoc a (bd 1 a'), bd_mul, ← Matrix.mul_assoc _ _ b,
          Matrix.mul_assoc a _ (bd 1 b'), bd_mul, one_mul, mul_one]

/-- Proof of 21.4 (b): then `D_c = ± d_1 ⋯ d_c`. -/
theorem det_corner_pivMat (hc : c ≤ min p q) (d : ℕ → F) : (cornerMat (pivMat p q d) c).det = ∏ i ∈ range c, d i := by
  have e : cornerMat (pivMat p q d) c = diagonal fun i : Fin c => d i := by
    ext i j
    have hi : i.1 < p ∧ j.1 < q := by omega
    simp [cornerMat, pivMat, hi, diagonal_apply, Fin.ext_iff]
  rw [e, det_diagonal, Fin.prod_univ_eq_prod_range]

/-! ## One orbit of the diagonal matrices -/

variable {P : MvPolynomial (Fin p × Fin q) F} {α : Fin p → ℕ}

variable (q α) in
/-- The exponents `a_1, …, a_r₀` and `a_(r₀+1) = 0` of the proof of 21.4 (b). -/
@[expose] public def pivExp (i : ℕ) : ℕ := if h : i < min p q then α ⟨i, h.trans_le (min_le_left p q)⟩ else 0

/-- Proof of 21.4 (b): these matrices form one orbit of the diagonal matrices, so `Q₀` is a monomial on them. -/
theorem SemiInv.ev_pivMat (h : SemiInv P α) {d : ℕ → F} (hd : ∀ i, d i ≠ 0) :
    ev (pivMat p q d) P = ev (pivMat p q 1) P * ∏ i ∈ range (min p q), d i ^ pivExp q α i := by
  have e : pivMat p q d = diagonal (fun i : Fin p => if i.1 < q then d i else 1) * pivMat p q 1 := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [pivMat, h]
  have out (i) (hi : i ∉ range (min p q)) : d i ^ pivExp q α i = 1 := by
    rw [pivExp, dite_eq_right (by simpa using hi), pow_zero]
  rw [e, h.tor _ _ fun i => by split_ifs <;> simp [hd], mul_comm,
    prod_subset (range_mono (min_le_left p q)) fun i _ => out i,
    ← Fin.prod_univ_eq_prod_range fun i => d i ^ pivExp q α i]
  exact congrArg _ (prod_congr rfl fun i _ => by by_cases hi : i.1 < q <;> simp [hi, pivExp])

theorem prod_zpow_sub {d : ℕ → F} (hd : ∀ i, d i ≠ 0) (a : ℕ → ℤ) (r : ℕ) :
    (∏ c ∈ range r, (∏ i ∈ range (c + 1), d i) ^ (a c - a (c + 1))) * (∏ i ∈ range r, d i) ^ a r =
      ∏ i ∈ range r, d i ^ a i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, mul_assoc, ← zpow_add₀ (prod_ne_zero_iff.2 fun i _ => hd i), sub_add_cancel, prod_range_succ,
      mul_zpow, ← mul_assoc, ih, prod_range_succ]

/-- Proof of 21.4 (b): where no `D_c` vanishes, `Q₀ = ± x ∏ D_c ^ (a_c - a_(c+1))`. -/
theorem SemiInv.ev_eq (h : SemiInv P α) {u : Matrix (Fin p) (Fin q) F} (hu : ∀ c ≤ min p q, ev u (corner F p q c) ≠ 0) :
    ev u P = ev (pivMat p q 1) P *
      ∏ c ∈ range (min p q), ev u (corner F p q (c + 1)) ^ (pivExp q α c - pivExp q α (c + 1) : ℤ) := by
  simp only [ev_corner] at hu ⊢
  obtain ⟨s, t, d, hs, ht, hd, rfl⟩ := exists_pivMat u hu
  have e := prod_zpow_sub hd (pivExp q α ·) (min p q)
  rw [pivExp, dite_eq_right (lt_irrefl _)] at e
  simp only [Nat.cast_zero, zpow_zero, mul_one, zpow_natCast] at e
  rw [h.right t _ ht, h.left s _ hs, h.ev_pivMat hd, ← e]
  exact congrArg _ (prod_congr rfl fun c hc => by
    rw [det_corner_ops (mem_range.1 hc) hs ht, det_corner_pivMat (mem_range.1 hc)])

/-! ## The `D_c` are irreducible, of different degrees -/

section Irreducible

variable {τ : Type*} {n : ℕ}

theorem det_mem_supported {x : τ} {v : Fin n → Fin n → τ} (hv : ∀ i j, v i j ≠ x) :
    (of fun i j => (X (v i j) : MvPolynomial τ F)).det ∈ supported F {x}ᶜ := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => X_mem_supported.2 (hv _ _))

/-- The determinant of a matrix of distinct variables is `M X + R`, for the first entry `X` and its minor `M`. -/
theorem exists_det_eq {v : Fin (n + 1) → Fin (n + 1) → τ} (hv : Function.Injective v.uncurry) :
    ∃ M R : MvPolynomial τ F, M = (of fun i j : Fin n => X (v i.succ j.succ)).det ∧ v 0 0 ∉ M.vars ∧ v 0 0 ∉ R.vars ∧
      (of fun i j => X (v i j)).det = M * X (v 0 0) + R := by
  have hne {i j} (h : (i, j) ≠ (0, 0)) : v i j ≠ v 0 0 := fun e => h (hv e)
  have not_mem {P : MvPolynomial τ F} (hP : P ∈ supported F {v 0 0}ᶜ) : v 0 0 ∉ P.vars :=
    fun h => mem_supported.1 hP h rfl
  refine ⟨_, ∑ j : Fin n, (-1) ^ (j.1 + 1) * X (v 0 j.succ) * (of fun i k => X (v i.succ (j.succ.succAbove k))).det,
    rfl, not_mem (det_mem_supported fun i j => hne (by simp)), not_mem (sum_mem fun j _ => ?_), ?_⟩
  · have sign : (-1 : MvPolynomial τ F) ^ (j.1 + 1) ∈ supported F {v 0 0}ᶜ := pow_mem (neg_mem (one_mem _)) _
    exact mul_mem (mul_mem sign (X_mem_supported.2 (hne (by simp)))) (det_mem_supported fun i k => hne (by simp))
  · rw [det_succ_row_zero, Fin.sum_univ_succ, mul_comm]
    simp
    rfl

private theorem injective_succ {v : Fin (n + 1) → Fin (n + 1) → τ} (hv : Function.Injective v.uncurry) :
    Function.Injective (Function.uncurry fun i j : Fin n => v i.succ j.succ) := fun x y e => by
  simpa [Prod.ext_iff] using hv (a₁ := (x.1.succ, x.2.succ)) (a₂ := (y.1.succ, y.2.succ)) e

/-- It is irreducible, as `M` does not divide `R`. -/
theorem irreducible_det {v : Fin (n + 1) → Fin (n + 1) → τ} (hv : Function.Injective v.uncurry) :
    Irreducible (of fun i j => (X (v i j) : MvPolynomial τ F)).det := by
  induction n with
  | zero => simpa using (X_prime (i := v 0 0)).irreducible
  | succ n ih =>
    have hM := ih (injective_succ hv)
    obtain ⟨_, R, rfl, h₁, h₂, e⟩ := exists_det_eq (F := F) hv
    suffices not_dvd : ¬(of fun i j : Fin (n + 1) => (X (v i.succ j.succ) : MvPolynomial τ F)).det ∣ R from
      e ▸ irreducible_mul_X_add _ _ _ hM.ne_zero h₁ h₂ (hM.isRelPrime_iff_not_dvd.2 not_dvd)
    intro h
    let A := (Equiv.swap (0 : Fin (n + 2)) 1).permMatrix F
    let z := eval (Function.extend v.uncurry (fun x => A x.1 x.2) 0)
    have hz (i j) : z (X (v i j)) = A i j := (eval_X _).trans (hv.extend_apply _ _ (i, j))
    have h' := map_dvd z (e ▸ dvd_add (dvd_mul_right ..) h)
    rw [RingHom.map_det, RingHom.map_det, det_eq_zero_of_row_eq_zero 0 fun j => by
      simp [hz, A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, (Fin.succ_ne_zero j).symm], zero_dvd_iff,
      show z.mapMatrix (of fun i j => X (v i j)) = A from Matrix.ext hz, det_permutation,
      Equiv.Perm.sign_swap (by simp)] at h'
    simp at h'

/-- It has degree one in the first entry. -/
theorem degreeOf_det {v : Fin (n + 1) → Fin (n + 1) → τ} (hv : Function.Injective v.uncurry) :
    degreeOf (v 0 0) (of fun i j => (X (v i j) : MvPolynomial τ F)).det = 1 := by
  obtain ⟨M, R, hM, h₁, h₂, e⟩ := exists_det_eq (F := F) hv
  rw [mem_vars_iff_degreeOf_ne_zero, not_not] at h₁ h₂
  have h0 : M ≠ 0 := by
    cases n with
    | zero => simp [hM]
    | succ n => exact hM ▸ (irreducible_det (injective_succ hv)).ne_zero
  have h₃ := (degreeOf_mul_X_eq_degreeOf_add_one_iff (v 0 0) M).2 h0
  rw [e, degreeOf_add_eq_of_degreeOf_lt (by omega), h₃, h₁]

/-- A determinant of variables is homogeneous. -/
public theorem isHomogeneous_det (v : Fin n → Fin n → τ) :
    (of fun i j => (X (v i j) : MvPolynomial τ F)).det.IsHomogeneous n := by
  rw [det_apply']
  refine .sum _ _ _ fun σ _ => ?_
  simpa using (IsHomogeneous.prod (univ : Finset (Fin n)) _ (fun _ => 1) fun i _ => isHomogeneous_X F _).C_mul
    (Equiv.Perm.sign σ : ℤ)

end Irreducible

/-- `D_c` is a determinant of distinct variables, with the variable at `(0, 0)` as its first entry. -/
private theorem exists_corner_eq (hc : c < min p q) : ∃ v : Fin (c + 1) → Fin (c + 1) → Fin p × Fin q,
    Function.Injective v.uncurry ∧ (v 0 0).1.1 = 0 ∧ (v 0 0).2.1 = 0 ∧
      corner F p q (c + 1) = (of fun i j => X (v i j)).det := by
  refine ⟨fun i j => (i.castLE (by omega), j.castLE (by omega)), fun x y e => ?_, rfl, rfl, ?_⟩
  · simpa [Prod.ext_iff, Function.uncurry] using e
  · exact congrArg det (Matrix.ext fun i j => dite_eq_left ⟨by omega, by omega⟩)

/-- Proof of 21.4 (b): the `D_c` are irreducible polynomials. -/
theorem irreducible_corner (hc : c < min p q) : Irreducible (corner F p q (c + 1)) :=
  let ⟨_, hv, _, _, e⟩ := exists_corner_eq (F := F) hc
  e ▸ irreducible_det hv

/-- Proof of 21.4 (b): `D_c` has degree `c`. -/
theorem totalDegree_corner (hc : c < min p q) : (corner F p q (c + 1)).totalDegree = c + 1 :=
  let ⟨v, _, _, _, e⟩ := exists_corner_eq (F := F) hc
  (e ▸ isHomogeneous_det v :).totalDegree (irreducible_corner hc).ne_zero

/-- Proof of 21.4 (b): every `D_c` has degree one in the first entry, so `D_λ` has degree `λ_1`. -/
public theorem degreeOf_cornerMon (hp : 0 < p) (hq : 0 < q) (e : ℕ → ℕ) :
    degreeOf (⟨0, hp⟩, ⟨0, hq⟩) (cornerMon F p q e) = ∑ k ∈ range (min p q), e k := by
  have h0 {k} (h : k ∈ range (min p q)) := (irreducible_corner (F := F) (mem_range.1 h)).ne_zero
  rw [cornerMon, degreeOf_prod_eq _ _ fun k h => pow_ne_zero _ (h0 h)]
  refine sum_congr rfl fun k h => ?_
  obtain ⟨v, hv, h₁, h₂, e⟩ := exists_corner_eq (F := F) (mem_range.1 h)
  have first : (⟨0, hp⟩, ⟨0, hq⟩) = v 0 0 := Prod.ext (Fin.ext h₁.symm) (Fin.ext h₂.symm)
  rw [degreeOf_pow_eq _ _ _ (h0 h), e, first, degreeOf_det hv, mul_one]

theorem eq_of_corner_dvd {k : ℕ} (hc : c < min p q) (hk : k < min p q)
    (h : corner F p q (c + 1) ∣ corner F p q (k + 1)) : c = k := by
  have h' := ((irreducible_corner hc).associated_of_dvd (irreducible_corner hk) h).symm.dvd
  have h1 := totalDegree_le_of_dvd_of_isDomain h (irreducible_corner hk).ne_zero
  have h2 := totalDegree_le_of_dvd_of_isDomain h' (irreducible_corner hc).ne_zero
  rw [totalDegree_corner hc, totalDegree_corner hk] at h1 h2
  omega

public theorem cornerMon_ne_zero (e : ℕ → ℕ) : cornerMon F p q e ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hc => pow_ne_zero _ (irreducible_corner (mem_range.1 hc)).ne_zero

/-- Where the product of the `D_c` does not vanish, no `D_c` vanishes. -/
public theorem ev_corner_ne_zero {u : Matrix (Fin p) (Fin q) F} (h : ev u (cornerMon F p q 1) ≠ 0) (hc : c ≤ min p q) :
    ev u (corner F p q c) ≠ 0 := by
  cases c with
  | zero => simp [ev_corner]
  | succ c =>
    rw [cornerMon, map_prod, prod_ne_zero_iff] at h
    simpa using h c (mem_range.2 hc)

/-- Proof of 21.4 (b): as `Q₀ ≠ 0` is a polynomial, no exponent is negative, and `Q₀ = ± x D_λ` for the partition
`λ = (a_1, …, a_r₀)`. -/
public theorem SemiInv.eq_cornerMon [Infinite F] (h : SemiInv P α) (hP : P ≠ 0) :
    Antitone (pivExp q α) ∧
      P = C (ev (pivMat p q 1) P) * cornerMon F p q fun c => pivExp q α c - pivExp q α (c + 1) := by
  set a := pivExp q α
  set x := ev (pivMat p q 1) P
  have hD {c : ℕ} (hc : c ∈ range (min p q)) := irreducible_corner (F := F) (mem_range.1 hc)
  have key : (P * cornerMon F p q fun c => a (c + 1) - a c) = C x * cornerMon F p q fun c => a c - a (c + 1) := by
    refine eq_of_eval_eq_of_ne_zero (cornerMon_ne_zero 1) fun z hz => ?_
    change ev (of z.curry) _ ≠ 0 at hz
    change ev (of z.curry) _ = ev (of z.curry) _
    rw [map_mul, map_mul, ev_C, h.ev_eq fun _ => ev_corner_ne_zero hz, cornerMon, cornerMon, map_prod, map_prod,
      mul_assoc, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun c hc => ?_)
    rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ev_corner_ne_zero hz (mem_range.1 hc))]
    exact congrArg _ (by simp only [a]; omega)
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, C_0, zero_mul] at key
    exact mul_ne_zero hP (cornerMon_ne_zero _) key
  have hle (c) (hc : c < min p q) : a (c + 1) ≤ a c := by
    by_contra! hlt
    have hp := (hD (mem_range.2 hc)).prime
    have h1 : corner F p q (c + 1) ∣ C x * cornerMon F p q fun c => a c - a (c + 1) :=
      key ▸ ((dvd_pow_self _ (show a (c + 1) - a c ≠ 0 by omega)).trans
        (dvd_prod_of_mem (fun c => corner F p q (c + 1) ^ (a (c + 1) - a c)) (mem_range.2 hc))).mul_left _
    rw [((IsUnit.mk0 x hx0).map C).dvd_mul_left] at h1
    obtain ⟨k, hk, h2⟩ := (hp.dvd_finsetProd_iff _).1 h1
    obtain rfl := eq_of_corner_dvd hc (mem_range.1 hk) (hp.dvd_of_dvd_pow h2)
    exact hp.not_dvd_one (by simpa only [Nat.sub_eq_zero_of_le hlt.le, pow_zero] using h2)
  refine ⟨antitone_nat_of_succ_le fun c => (lt_or_ge c _).elim (hle c) fun hc =>
    (dite_eq_right (by omega)).trans_le (Nat.zero_le _), ?_⟩
  rw [← key, cornerMon, prod_eq_one fun c hc => by rw [Nat.sub_eq_zero_of_le (hle c (mem_range.1 hc)), pow_zero],
    mul_one]

end QL
