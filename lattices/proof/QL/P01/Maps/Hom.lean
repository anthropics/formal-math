/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Flag
import QL.P01.Weyl.Product
import QL.P01.Shape.Basic
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Irreducible
public import QLStatement.P01.Lemmas.Three.Row
import QL.P01.Weyl.Full
import QL.P01.Square.Alpha
import QL.P01.Square.Theorem
public import QLStatement.P01.Lemmas.Descent.Chart
import QL.LinAlg.Tensor.Two
public import QL.LinAlg.Field.Pinv
import QL.P01.Shape.Alpha
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Standard

/-! # The proof of Lemma D.1, Steps 1 and 3: the maps `R_α` as solutions of systems of linear equations -/

public section

namespace QL

open Matrix Shape Finset Square Weyl

open scoped Kronecker

/-! ## The matrices `1 + ε_ab`, `a ≠ b`, generate a Zariski dense subgroup of the special linear group -/

section Transvection

variable {δ : ℕ} {F : Type*} [Field F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Rep δ ι} {ρ' : Rep δ κ}

private theorem comm_mul {A : Matrix κ ι F} {γ γ' : Matrix (Fin δ) (Fin δ) F} (h : A * ρ.mat γ = ρ'.mat γ * A)
    (h' : A * ρ.mat γ' = ρ'.mat γ' * A) : A * ρ.mat (γ * γ') = ρ'.mat (γ * γ') * A := by
  rw [Rep.mat_mul, Rep.mat_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- A map that commutes with `1 + ε_ab` commutes with all `1 + t ε_ab`, in which its powers are Zariski dense. -/
private theorem comm_transvection [CharZero F] {A : Matrix κ ι F} {a b : Fin δ} (hab : a ≠ b)
    (h : A * ρ.mat (transvection a b (1 : F)) = ρ'.mat (transvection a b (1 : F)) * A) (t : F) :
    A * ρ.mat (transvection a b t) = ρ'.mat (transvection a b t) * A := by
  have hn (n : ℕ) : A * ρ.mat (transvection a b (n : F)) = ρ'.mat (transvection a b (n : F)) * A := by
    induction n with
    | zero => simp [Rep.mat_one]
    | succ n ih => simpa [transvection_mul_transvection_same a b hab] using comm_mul ih h
  have e (s : F) : transvection a b s = (transvection a b Polynomial.X).map (Polynomial.evalRingHom s) := by
    ext i j
    simp [transvection, one_apply, single_apply, apply_ite (Polynomial.eval s)]
  have e' (s : F) : A = (A.map Polynomial.C).map (Polynomial.evalRingHom s) := by
    ext
    simp
  have key : A.map Polynomial.C * ρ.mat (transvection a b Polynomial.X) =
      ρ'.mat (transvection a b Polynomial.X) * A.map Polynomial.C := by
    refine Matrix.ext fun j i => Polynomial.eq_of_infinite_eval_eq _ _ <|
      (Set.infinite_range_of_injective (Nat.cast_injective (R := F))).mono ?_
    rintro _ ⟨n, rfl⟩
    have h' := hn n
    rw [e, e' n, Rep.mat_map, Rep.mat_map, ← Matrix.map_mul, ← Matrix.map_mul] at h'
    exact congrFun (congrFun h' j) i
  rw [e, e' t, Rep.mat_map, Rep.mat_map, ← Matrix.map_mul, ← Matrix.map_mul, key]

/-- The matrix `diag(.., 2, .., 1/2, ..)` is a product of transvections. -/
private theorem diagonal_eq_prod [CharZero F] {a b : Fin δ} (hab : a ≠ b) :
    diagonal (Pi.mulSingle a 2 * Pi.mulSingle b 2⁻¹) =
      transvection b a (-2⁻¹ : F) * transvection a b 1 * transvection b a 1 * transvection a b (-2⁻¹) := by
  ext i j
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [transvection, mul_add, add_mul, diagonal_apply, one_apply, single_apply, Pi.mulSingle_apply, eq_comm] <;>
    norm_num

/-- If scalar matrices act on both spaces by the same scalars `z ^ d`, a map that commutes with the matrices
`1 + ε_ab`, `a ≠ b`, is equivariant. -/
theorem isEquivariant_iff_transvection [CharZero F] {d : ℕ} (hρ : ∀ i, ∑ a, ρ.wt i a = d)
    (hρ' : ∀ j, ∑ a, ρ'.wt j a = d) {A : Matrix κ ι F} : IsEquivariant ρ ρ' A ↔
      ∀ a b, a ≠ b → A * ρ.mat (transvection a b (1 : F)) = ρ'.mat (transvection a b (1 : F)) * A := by
  refine ⟨fun h a b hab => h _ ((isUnit_iff_isUnit_det _).2 (by simp [det_transvection_of_ne a b hab])),
    fun h γ _ => ?_⟩
  have ht {a b : Fin δ} (hab : a ≠ b) := comm_transvection hab (h a b hab)
  have hw {j : κ} {i : ι} (h0 : A j i ≠ 0) : ρ'.wt j = ρ.wt i := by
    have h2 (a b : Fin δ) : ρ.wt i a + ρ'.wt j b = ρ.wt i b + ρ'.wt j a := by
      rcases eq_or_ne a b with rfl | hab
      · rfl
      have h' := comm_mul (comm_mul (comm_mul (ht hab.symm (-2⁻¹)) (ht hab 1)) (ht hab.symm 1)) (ht hab (-2⁻¹))
      rw [← diagonal_eq_prod hab, Rep.mat_diagonal, Rep.mat_diagonal] at h'
      have h'' := congrFun (congrFun h' j) i
      rw [mul_diagonal, diagonal_mul, mul_comm, mul_left_inj' h0] at h''
      simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib] at h''
      simp [Pi.mulSingle_apply] at h''
      field_simp at h''
      rw [← pow_add, ← pow_add] at h''
      exact Nat.pow_right_injective le_rfl (by exact_mod_cast h'')
    ext a
    have h3 := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => h2 a b
    simp only [Finset.sum_add_distrib, hρ, hρ', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    exact mul_left_cancel₀ a.pos.ne' (by omega)
  refine diagonal_transvection_induction (fun γ => A * ρ.mat γ = ρ'.mat γ * A) γ (fun z _ => ?_)
    (fun t => ht t.hij t.c) fun _ _ => comm_mul
  ext j i
  rw [Rep.mat_diagonal, Rep.mat_diagonal, mul_diagonal, diagonal_mul, mul_comm]
  by_cases h0 : A j i = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [hw h0]

end Transvection

variable {δ g m l : ℕ} {ν ν' lam : Shape δ}

namespace Maps

/-! ## Step 1, first paragraph: the elements of `𝒜(ν,ν)` column by column -/

section Segment

variable {i : ℕ} (h : i ≤ ν.cols)

private theorem pwt_segment {P : Tab ν} {A : Segment ν h} (e : ∀ j, A j = P (j.castLE h)) {n : ℕ} (hn : n ≤ i) :
    A.pwt n = P.pwt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [A.pwt_succ ⟨n, hn⟩, P.pwt_succ ⟨n, hn.trans h⟩, e, ih (by omega)]
    rfl

/-- Proof of D.1, Step 1: an initial segment of a `ν`-dominant tableau of shape `ν` is `ν`-dominant. -/
theorem dominant_segment {P : Tab ν} (hP : Word.Dominant ν P) :
    Word.Dominant ν (fun j => P (j.castLE h) : Segment ν h) :=
  ⟨fun _ _ e => hP.1 _ _ e, fun n hn => pwt_segment h (fun _ => rfl) hn ▸ hP.2 n (hn.trans h)⟩

/-- Proof of D.1, Step 1: a `ν`-dominant segment can be extended by the sets `P_j = [c_j]`. -/
theorem dominant_extend {A : Segment ν h} (hA : A.Dominant ν) : Word.Dominant ν (extendTop h A) := by
  refine ⟨semistandard_extend h hA.1, fun n hn => ?_⟩
  induction n with
  | zero => simpa using ν.antitone
  | succ n ih =>
    rcases le_or_gt (n + 1) i with hi | hi
    · exact pwt_segment h (P := extendTop h A) (A := A) (fun j => by simp [extendTop]) hi ▸ hA.2 _ hi
    have head : (extendTop h A ⟨n, hn⟩).1 = (head (ν.len_le ⟨n, hn⟩)).1 := by
      rw [extendTop, dite_eq_right (Nat.le_of_lt_succ hi).not_gt]
      rfl
    rw [Word.pwt_succ _ ⟨n, hn⟩, head, ← add_assoc]
    refine (ih (by omega)).add fun a b hab => ?_
    simp only [indicatorVector, mem_head]
    split_ifs <;> omega

/-- Proof of D.1, Step 1: there are at most `dim V_ν` segments of each length, by Theorem 20.16 (a); for the next set
there are at most `2^δ` possibilities (`Weyl.card_col_le`). -/
theorem card_segment_le : Fintype.card {A : Segment ν h // A.Dominant ν} ≤ dimV ν := by
  refine (Fintype.card_le_of_injective (fun A => (⟨_, dominant_extend h A.2⟩ : Path ν ν)) fun A B e =>
    Subtype.ext (funext fun j => ?_)).trans (Path.card_le ν ν)
  simpa [extendTop] using congrFun (congrArg Path.tab e) (j.castLE h)

end Segment

/-! ## Step 1, second paragraph: the space `𝓜_λ` -/

/-- The entries of a map `V_ν ⊗ V_ν' → V_λ`, as a vector. -/
@[expose] noncomputable def ssVec (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) : SST lam × SST ν × SST ν' → ℚ :=
  fun p => ssMap A p.1 p.2

/-- The equations `A ρ(γ) = ρ_λ(γ) A`. -/
@[expose] noncomputable def homEq (ν ν' lam : Shape δ) (γ : Matrix (Fin δ) (Fin δ) ℚ) :
    Matrix (SST lam × SST ν × SST ν') (SST lam × SST ν × SST ν') ℚ :=
  (1 : Matrix (SST lam) (SST lam) ℚ) ⊗ₖ (ssMat ν γ ⊗ₖ ssMat ν' γ)ᵀ -
    ssMat lam γ ⊗ₖ (1 : Matrix (SST ν × SST ν') (SST ν × SST ν') ℚ)

/-- The solutions of the equations `A γ = γ A` for the matrices `γ = 1 + ε_ab`, `a ≠ b`. -/
@[expose] noncomputable def ssHom (ν ν' lam : Shape δ) : Submodule ℚ (SST lam × SST ν × SST ν' → ℚ) :=
  ⨅ p : {p : Fin δ × Fin δ // p.1 ≠ p.2}, LinearMap.ker (homEq ν ν' lam (transvection p.1.1 p.1.2 1)).mulVecLin

/-- Proof of D.1, second sentence, for the largest system: these equations have at most `𝗋³` rows and at most `𝗋² ≤
𝗋³` columns. -/
theorem card_homEq_le (hl : 1 ≤ ν.cols) (h : lam.cols ≤ 2 * ν.cols) :
    Fintype.card ((Fin δ × Fin δ) × SST lam × SST ν × SST ν) ≤ ((1 + ν.cols) ^ δ ^ 2) ^ 3 ∧
      Fintype.card (SST lam × SST ν × SST ν) ≤ ((1 + ν.cols) ^ δ ^ 2) ^ 2 := by
  have cols : Fintype.card (SST lam × SST ν × SST ν) ≤ ((1 + ν.cols) ^ δ ^ 2) ^ 2 := by
    simp only [Fintype.card_prod, ← dimV_eq_card, sq (_ ^ _)]
    exact Nat.mul_le_mul (dimV_le_pow h) (sq (dimV ν) ▸ dimV_sq_le_pow ν)
  refine ⟨?_, cols⟩
  rw [Fintype.card_prod, pow_succ' _ 2, Fintype.card_prod, Fintype.card_fin, ← sq]
  exact Nat.mul_le_mul (sq_le_pow hl) cols

private theorem homEq_mulVec (γ : Matrix (Fin δ) (Fin δ) ℚ) (B : Matrix (SST lam) (SST ν × SST ν') ℚ) :
    homEq ν ν' lam γ *ᵥ vec Bᵀ = 0 ↔ B * (ssMat ν γ ⊗ₖ ssMat ν' γ) = ssMat lam γ * B := by
  rw [homEq, sub_mulVec, sub_eq_zero, kronecker_mulVec_vec, kronecker_mulVec_vec, vec_inj, transpose_one,
    Matrix.mul_one, Matrix.one_mul, ← transpose_mul, ← transpose_mul, transpose_inj]

/-- The coordinates `x_Q` of the projection to `V_ν`. -/
private noncomputable def zM (ν : Shape δ) : Matrix (SST ν) (Tab ν) ℚ := (ssForm ν 1)⁻¹ * (yM ν ℚ)ᵀ

private theorem yM_mul_zM : yM ν ℚ * zM ν = pr ν := by rw [pr_eq, zM, Matrix.mul_assoc]

private theorem zM_mul_yM : zM ν * yM ν ℚ = 1 := by
  rw [zM, Matrix.mul_assoc, ← nonsing_inv_mul _ (isUnit_det_ssForm_one (ν := ν)), ssForm, wordMat_one, Matrix.mul_one]

private theorem zM_mul_pr : zM ν * pr ν = zM ν := by
  rw [← yM_mul_zM, ← Matrix.mul_assoc, zM_mul_yM, Matrix.one_mul]

private theorem zM_mul_wordMat (γ : Matrix (Fin δ) (Fin δ) ℚ) : zM ν * wordMat ν.len γ = ssMat ν γ * zM ν := by
  have e := (isEquivariant_pr ν).mul_mat γ
  rw [mat_wordRep] at e
  rw [← zM_mul_pr, Matrix.mul_assoc, e, zM_mul_pr, ← yM_mul_zM, ← Matrix.mul_assoc (wordMat _ γ), ← yM_mul_ssMat,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, zM_mul_yM, Matrix.one_mul]

private theorem zM_mul_transpose : zM ν * (zM ν)ᵀ = (ssForm ν 1)⁻¹ := by
  rw [zM.eq_1 ν, Matrix.mul_assoc, ← transpose_mul, ← zM, zM_mul_yM, transpose_one, Matrix.mul_one]

private theorem eq_ssMap {A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ} (h : A ∈ PairHom ν ν' lam) :
    A = yM lam ℚ * ssMap A * (zM ν ⊗ₖ zM ν') := by
  rw [yM_mul_ssMap h, Matrix.mul_assoc, ← mul_kronecker_mul, yM_mul_zM, yM_mul_zM, ← projOf_VV, h.2.1]

/-- Proof of D.1, Step 1: `𝓜_λ` is the space of solutions. -/
theorem mem_ssHom (h : lam.size = ν.size + ν'.size) {x : SST lam × SST ν × SST ν' → ℚ} :
    x ∈ ssHom ν ν' lam ↔ ∃ A ∈ PairHom ν ν' lam, ssVec A = x := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (SST lam) (SST ν × SST ν') ℚ, vec Bᵀ = x := ⟨of fun a b => x (a, b), rfl⟩
  simp only [ssHom, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, homEq_mulVec]
  refine ⟨fun hB => ⟨yM lam ℚ * B * (zM ν ⊗ₖ zM ν'), ⟨?_, ?_, ?_⟩, ?_⟩, fun ⟨A, hA, e⟩ p => ?_⟩
  · refine (isEquivariant_iff_transvection (fun p => (dom_wt_pairRep p).sum_eq.trans
      ((Shape.size_add ν ν').trans h.symm)) fun Q => (Tab.dom_wt Q).sum_eq).2 fun a b hab => ?_
    rw [Rep.mat_kron, mat_wordRep, mat_wordRep, mat_wordRep, Matrix.mul_assoc, ← mul_kronecker_mul, zM_mul_wordMat,
      zM_mul_wordMat, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ B, hB ⟨(a, b), hab⟩, ← Matrix.mul_assoc,
      yM_mul_ssMat]
    simp only [Matrix.mul_assoc]
  · rw [projOf_VV, Matrix.mul_assoc, ← mul_kronecker_mul, zM_mul_pr, zM_mul_pr]
  · exact projOf_mul_eq_iff.2 fun _ => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact yMat_mulVec_mem _
  · refine congrArg (fun M => vec Mᵀ) (?_ : ssMap _ = B)
    rw [ssMap, Matrix.mul_assoc, ← mul_kronecker_mul, zM_mul_yM, zM_mul_yM, one_kronecker_one, Matrix.mul_one]
    exact (congrArg (· * B) yM_submatrix).trans B.one_mul
  · obtain rfl : ssMap A = B := transpose_injective (vec_inj.1 e)
    exact ssMap_mul_ssMat hA _

variable (ν ν' lam) in
/-- The matrix of `(A, A') ↦ Tr(A A'*)`. -/
@[expose] noncomputable def homGram : Matrix (SST lam × SST ν × SST ν') (SST lam × SST ν × SST ν') ℚ :=
  ssForm lam 1 ⊗ₖ ((ssForm ν 1)⁻¹ ⊗ₖ (ssForm ν' 1)⁻¹)

/-- Proof of D.1, Step 1: the inner product `Tr(A A'*) / dim V_λ`. -/
theorem homInner_eq {A A' : Matrix (Tab lam) (Tab ν × Tab ν') ℚ} (h : A ∈ PairHom ν ν' lam)
    (h' : A' ∈ PairHom ν ν' lam) :
    homInner A A' = ssVec A ⬝ᵥ homGram ν ν' lam *ᵥ ssVec A' / dimV lam := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 (dimV_pos lam).ne'), ← HomTo.trace_mul_transpose h h', homGram]
  refine .trans ?_ (congrArg _ (kronecker_mulVec_vec _ (ssMap A')ᵀ _)).symm
  refine .trans ?_ (vec_dotProduct_vec (ssMap A)ᵀ _).symm
  rw [← zM_mul_transpose, ← zM_mul_transpose, mul_kronecker_mul, kroneckerMap_transpose, ← ssForm_transpose,
    transpose_one, ssForm, wordMat_one]
  conv_lhs => rw [eq_ssMap h, eq_ssMap h', Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_one]

end Maps

/-! ## Step 1, second paragraph: the conditions of Lemma 20.15 (b) -/

namespace Path

open Maps

variable (α : Path ν ν')

/-- `𝓜_(⊏ α)`. -/
@[expose] noncomputable def ssBelow : Submodule ℚ (SST α.shape × SST ν × SST ν' → ℚ) :=
  ssHom ν ν' α.shape ⊓ α.tauZero fun Q => α.tab.key ≤ Q.1.key

/-- The homogeneous conditions of Lemma 20.15 (b), with `y_Q` in the place of `b_Q`. -/
@[expose] noncomputable def ssLine : Submodule ℚ (SST α.shape × SST ν × SST ν' → ℚ) :=
  ssHom ν ν' α.shape ⊓ LinearMap.ker (projOf α.ssBelow * homGram ν ν' α.shape).mulVecLin ⊓
    α.tauZero fun Q => α.tab.key < Q.1.key

theorem size_shape : α.shape.size = ν.size + ν'.size := α.shape_le.sum_eq.trans (Shape.size_add ν ν')

private theorem tauB_eq_sum (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) (Q : Tab ν') :
    tauB A Q = ∑ Q' : SST ν', ssMap A (ssTop lam) (ssTop ν, Q') * bVec Q Q'.1 := by
  rw [tauB, tauTop, ← yMat_mulVec_coord (bVec_mem_VW Q), ← yM_col_ssTop (ν := ν), ← mulVec_single_one,
    ← kronecker_mulVec_tensorOfTwo, mulVec_mulVec, hw, dotProduct_single_one]
  simp [mulVec, dotProduct, tensorOfTwo, Fintype.sum_prod_type, Pi.single_apply, ssMap, ssTop]

/-- The change from the `y_Q` to the `b_Q` is unitriangular. -/
private theorem tauB_eq {A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ} {Q : SST ν'}
    (h : ∀ Q' : SST ν', Q'.1.wt = Q.1.wt → Q.1.key < Q'.1.key → ssMap A (ssTop lam) (ssTop ν, Q') = 0) :
    tauB A Q.1 = ssMap A (ssTop lam) (ssTop ν, Q) := by
  refine (tauB_eq_sum ..).trans ((Fintype.sum_eq_single Q fun Q' hne => mul_eq_zero.2
    (or_iff_not_imp_right.2 fun h0 => ?_)).trans (by rw [bVec_self Q.2, Int.cast_one, mul_one]))
  have hp := prec_of_bVec_ne_zero Q.2 (Int.cast_ne_zero.1 h0)
  exact h Q' hp.1.symm (hp.key_le.lt_of_ne fun e => hne (Subtype.ext (Word.key_injective e)).symm)

private theorem ssVec_mem_tauZero {p : SST ν' → Prop} {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ} :
    ssVec A ∈ α.tauZero p ↔ ∀ Q : SST ν', Q.1.wt = α.tab.wt → p Q → ssMap A (ssTop _) (ssTop ν, Q) = 0 := by
  classical
  simp [tauZero, funext_iff, mulVec, dotProduct, ite_and, ssVec]

private theorem ssVec_mem_tauZero_iff {p : SST ν' → Prop} (hp : ∀ Q Q', p Q → Q.1.key < Q'.1.key → p Q')
    {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ} :
    ssVec A ∈ α.tauZero p ↔ ∀ Q : SST ν', Q.1.wt = α.tab.wt → p Q → tauB A Q.1 = 0 := by
  rw [ssVec_mem_tauZero]
  refine ⟨fun h Q hw hQ => (tauB_eq fun Q' hw' hlt => h Q' (hw'.trans hw) (hp _ _ hQ hlt)).trans (h Q hw hQ),
    fun h Q hw hQ => by_contra fun h0 => ?_⟩
  obtain ⟨Q, ⟨hw, hQ, h0⟩, hmax⟩ := Set.exists_max_image {Q : SST ν' | Q.1.wt = α.tab.wt ∧ p Q ∧
    ssMap A (ssTop _) (ssTop ν, Q) ≠ 0} (·.1.key) (Set.toFinite _) ⟨Q, hw, hQ, h0⟩
  exact h0 ((tauB_eq fun Q' hw' hlt => by_contra fun h' =>
    (hmax Q' ⟨hw'.trans hw, hp _ _ hQ hlt, h'⟩).not_gt hlt).symm.trans (h Q hw hQ))

theorem mem_ssBelow {x : SST α.shape × SST ν × SST ν' → ℚ} :
    x ∈ α.ssBelow ↔ ∃ A ∈ homBelow ν α.shape α.tab, ssVec A = x := by
  have e {A} := α.ssVec_mem_tauZero_iff (A := A) (p := fun Q => α.tab.key ≤ Q.1.key) fun _ _ h h' => h.trans h'.le
  rw [ssBelow, Submodule.mem_inf, mem_ssHom α.size_shape]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨A, hA, rfl⟩, h⟩
    exact ⟨A, ⟨hA, fun Q hQ hw => e.1 h ⟨Q, hQ⟩ (add_left_cancel hw)⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, hA.1, rfl⟩, e.2 fun Q hw => hA.2 Q.1 Q.2 (congrArg (⇑ν + ·) hw)⟩

private theorem ssVec_mem_ker {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ} (hA : A ∈ PairHom ν ν' α.shape) :
    ssVec A ∈ LinearMap.ker (projOf α.ssBelow * homGram ν ν' α.shape).mulVecLin ↔
      ∀ B ∈ homBelow ν α.shape α.tab, homInner B A = 0 := by
  rw [mulVecLin_mul, LinearMap.ker_comp, Submodule.mem_comap, ker_projOf, Submodule.mem_perp]
  simp only [mem_ssBelow, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun B hB => ?_
  rw [homInner_eq hB.1 hA, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 (dimV_pos _).ne'), mulVecLin_apply]

/-- Proof of D.1, Step 1: by Lemma 20.15 (b), with `y_Q` in the place of `b_Q`, the matrix of `R_α` is the only solution
of the homogeneous equations `ssLine` with `τ_A(y_P) = 1`. -/
theorem eq_ssVec_R_iff {x} :
    x = ssVec α.R ↔ x ∈ α.ssLine ∧ x (ssTop _, ssTop _, α.sst) = 1 := by
  have e {A} := α.ssVec_mem_tauZero_iff (A := A) (p := fun Q => α.tab.key < Q.1.key) fun _ _ => lt_trans
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨hR, ho, h1, h0⟩ := α.eq_R_iff.1 rfl
    have hz := e.2 fun Q => h0 Q.1 Q.2
    exact ⟨⟨⟨(mem_ssHom α.size_shape).2 ⟨_, hR, rfl⟩, (α.ssVec_mem_ker hR).2 fun B hB =>
      (dotProduct_comm ..).trans (ho B hB)⟩, hz⟩, (tauB_eq (Q := α.sst) (α.ssVec_mem_tauZero.1 hz)).symm.trans h1⟩
  · rintro ⟨⟨⟨hy, hk⟩, hz⟩, h1⟩
    obtain ⟨A, hA, rfl⟩ := (mem_ssHom α.size_shape).1 hy
    rw [α.eq_R_iff.2 ⟨hA, fun B hB => (dotProduct_comm ..).trans ((α.ssVec_mem_ker hA).1 hk B hB),
      (tauB_eq (Q := α.sst) (α.ssVec_mem_tauZero.1 hz)).trans h1, fun Q hQ => e.1 hz ⟨Q, hQ⟩⟩]

end Path

namespace Maps

/-! ## Step 1, last sentence -/

section Inverse

variable {𝒜 : Type} {μ : 𝒜 → Shape δ} (R : ∀ α, Matrix (Tab (μ α)) (Tab ν × Tab ν) ℚ)

/-- The matrix of `x ↦ (R_α x)_α`. -/
@[expose] noncomputable def allR : Matrix (Σ α, SST (μ α)) (SST ν × SST ν) ℚ := of fun q => ssMap (R q.1) q.2

/-- The matrices of the maps `F ↦ [F]_α`, side by side. -/
@[expose] noncomputable def allComp : Matrix (SST ν × SST ν) (Σ α, SST (μ α)) ℚ := of fun p q => compMat (R q.1) p q.2

variable {R} [LinearOrder 𝒜] {π : ∀ α, Matrix (Tab (μ α)) (Tab ν × Tab ν) ℤ} (h : DecompHyp ν ν μ R π)
include h

theorem allComp_mul_allR [Fintype 𝒜] : allComp R * allR R = 1 := by
  rw [← sum_ssAdj_mul_ssR (E := ℚ) h]
  ext p p'
  simp [mul_apply, Fintype.sum_sigma, Matrix.sum_apply, allR, allComp, compMat, pieceNorm, mul_sum, mul_assoc]

theorem allR_mul_allComp : allR R * allComp R = 1 := by
  ext ⟨α, Q⟩ ⟨β, Q'⟩
  have e : (allR R * allComp R) ⟨α, Q⟩ ⟨β, Q'⟩ =
      (pieceNorm R β)⁻¹ * (ssR ℚ (R α) * (ssAdj (R β)).map Rat.cast : Matrix _ _ ℚ) Q Q' := by
    simp [mul_apply, allR, allComp, compMat, pieceNorm, mul_sum, mul_left_comm]
  rw [e]
  obtain rfl | hne := eq_or_ne α β
  · rw [ssR_mul_ssAdj h]
    simp [(h.pieceNorm_pos α).ne', one_apply]
  · rw [ssR_mul_ssAdj_of_ne h hne]
    simp [hne]

theorem injective_allR [Fintype 𝒜] : Function.Injective (allR R).mulVec :=
  Function.LeftInverse.injective (g := (allComp R).mulVec) fun x => by
    rw [mulVec_mulVec, allComp_mul_allR h, one_mulVec]

/-- Proof of D.1, Step 1, last sentence: the maps `F ↦ [F]_α` are given by the inverse of `x ↦ (R_α x)_α`. -/
theorem pinv_allR [Fintype 𝒜] : pinv (allR R) = allComp R := by
  rw [← Matrix.mul_one (pinv _), ← allR_mul_allComp h, ← Matrix.mul_assoc, pinv_mul_eq_one (injective_allR h),
    Matrix.one_mul]

end Inverse

/-! ## Step 3 -/

/-- Proof of D.1, Step 3: there are at most `(1 + m)^δ₀` partitions in `𝒜_m`. -/
theorem card_alpha_le (hg : g ∈ Set.Ioo 0 δ) : Fintype.card (Alpha hg m) ≤ (1 + m) ^ delta0 δ := by
  have : #(Fintype.piFinset fun _ : Fin (delta0 δ) => range (1 + m)) = (1 + m) ^ delta0 δ := by simp
  rw [← this]
  have zero (α : Alpha hg m) {a : ℕ} (ha : delta0 δ ≤ a) : α.sh.row a = 0 :=
    Shape.row_eq_zero_of_le α.row_min (min_le_delta0.trans ha)
  refine card_le_card_of_injOn (fun α a => α.sh.row a) (fun α _ => ?_) fun α _ β _ h =>
    Alpha.ext (Shape.ext_row fun a _ => ?_)
  · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
    exact fun a => ((α.sh.row_le_cols a).trans α.cols_le).trans_lt (by omega)
  · rcases lt_or_ge a (delta0 δ) with ha | ha
    exacts [congrFun h ⟨a, ha⟩, (zero α ha).trans (zero β ha).symm]

/-- Proof of D.1, Step 3: `(1 + m)^δ₀ ≤ 𝗋`. -/
theorem pow_delta0_le : (1 + m) ^ delta0 δ ≤ (1 + m) ^ δ ^ 2 :=
  Nat.pow_le_pow_right (by omega) ((Nat.div_le_self ..).trans (Nat.le_self_pow two_ne_zero δ))

/-- Proof of D.1, Step 3: as the shapes `ν(α)` are distinct, the equivariant maps `V_m ⊗ V_m → V_ν(α)` are the multiples
of `R_α`. -/
theorem mem_pairHom_iff {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) {A} :
    A ∈ PairHom (m • ω δ g) (m • ω δ g) α.nu ↔ ∃ z : ℚ, z • α.R = A := by
  rw [PairHom, α.hom_eq_span, Submodule.mem_span_singleton]

open Classical in
/-- PAPER. Proof of Lemma D.1, Step 3: `u` has entries `1` in the positions `(g + i, g + 1 - i)`, and `0` elsewhere. -/
theorem anti_apply (b : Fin l) (a : Fin g) : anti l g b a =
    if ∃ i ∈ Icc 1 (min g l), g + b.1 + 1 = g + i ∧ a.1 + 1 = g + 1 - i then 1 else 0 := by
  rw [anti, of_apply]
  congr 1
  refine propext ⟨fun h => ⟨b.1 + 1, by simp; omega, by omega, by omega⟩, fun ⟨i, hi, h⟩ => ?_⟩
  have := mem_Icc.1 hi
  omega

/-- Proof of D.1, Step 3: `D_α(u) = ±1`. -/
theorem Dsh_anti (lam : Shape δ) : Dsh lam (anti l g) = 1 ∨ Dsh lam (anti l g) = -1 := by
  rw [← sq_eq_one_iff, Dsh, ← prod_pow]
  exact prod_eq_one fun c hc => by rw [← pow_mul, mul_comm, pow_mul, anti, D_anti (mem_Icc.1 hc).2, one_pow]

section Chart

variable {hg : g ∈ Set.Ioo 0 (g + l)} (α : Alpha hg m)

/-- Proof of D.1, Step 3: the semistandard coordinate of `A(e_[g]^m ⊗ ξ(u)^m)` at the tableau `Q` with `e_Q =
𝗉_ν(α)`. -/
@[expose] noncomputable def topCoord (A : Matrix (Tab α.nu) (Tab (m • ω (g + l) g) × Tab (m • ω (g + l) g)) ℚ) : ℚ :=
  ((ssCoord α.nu).map Int.cast *ᵥ A *ᵥ tensorOfTwo (hw _ ℚ) (xiPow hg m (anti l g))) (ssTop α.nu)

private theorem topCoord_R : topCoord α α.R = Dsh α.sh (anti l g) := by
  have e := chart_exchange α 0 (anti l g)
  rw [sub_zero, xiPow_eq_wordVal 0, gam_zero, wordVal_one_eq_hw, dotProduct_comm] at e
  rw [topCoord, ssCoord_mulVec, ← e, show α.sigma ℚ = α.Rᵀ *ᵥ hw _ ℚ from rfl, hw.eq_1 α.nu, mulVec_single_one]
  rfl

/-- Proof of D.1, Step 3: by Lemma 21.4 (a), `R_α` is the only equivariant map `A : V_m ⊗ V_m → V_ν(α)` for which that
coordinate is `D_α(u)`. -/
theorem eq_R_iff {A} : A = α.R ↔
    A ∈ PairHom (m • ω (g + l) g) (m • ω (g + l) g) α.nu ∧ topCoord α A = Dsh α.sh (anti l g) := by
  refine ⟨fun e => e ▸ ⟨α.R_mem, topCoord_R α⟩, fun ⟨hA, e⟩ => ?_⟩
  obtain ⟨z, rfl⟩ := (mem_pairHom_iff α).1 hA
  have h0 : Dsh α.sh (anti l g) ≠ 0 := (Dsh_anti α.sh).elim (· ▸ one_ne_zero) (· ▸ neg_ne_zero.2 one_ne_zero)
  rw [topCoord, smul_mulVec, mulVec_smul, Pi.smul_apply, ← topCoord, topCoord_R, smul_eq_mul, mul_eq_right₀ h0] at e
  rw [e, one_smul]

end Chart

private theorem antiGam_eq {l : ℕ} : antiGam (g + l) g = Square.gam (anti l g) := by
  ext b a
  induction b using Fin.addCases <;> induction a using Fin.addCases <;>
    simp [Square.gam, antiGam, anti, one_apply, Fin.ext_iff]
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

/-- Proof of D.1, Step 3: the functional that maps `A` to the semistandard coordinate of `A(e_[g]^m ⊗ ξ(u)^m)` at the
tableau `Q` with `e_Q = 𝗉_λ`. -/
@[expose] noncomputable def topFun (g : ℕ) (ν lam : Shape δ) : SST lam × SST ν × SST ν → ℚ :=
  tensorOfTwo (Pi.single (ssTop lam) 1) (tensorOfTwo (ssVal ν 1) (ssVal ν (antiGam δ g)))

/-- Proof of D.1, Step 3, with Step 1: the matrix of `R_α` in the bases `(y_Q)` is the only solution of the equations
`A γ = γ A` for the matrices `1 + ε_ab` and one further linear equation. -/
theorem eq_ssVec_R_iff {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) {x} : x = ssVec α.R ↔
    x ∈ ssHom (m • ω δ g) (m • ω δ g) α.nu ∧ topFun g _ _ ⬝ᵥ x = Dsh α.sh (anti (δ - g) g) := by
  have size : α.nu.size = (m • ω δ g).size + (m • ω δ g).size := by
    rw [Alpha.nu, size_nuOf hg.2 α.mem, size_smul, size_ω hg.2.le]
    ring
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  have coord (A) : topFun g _ _ ⬝ᵥ ssVec A = topCoord α A := by
    rw [topCoord, ssCoord_mulVec, xiPow_eq_wordVal, ← yM_mulVec_ssVal, ← wordVal_one_eq_hw, ← yM_mulVec_ssVal,
      ← kronecker_mulVec_tensorOfTwo, mulVec_mulVec, topFun, antiGam_eq, dotProduct_comm]
    simp [dotProduct, tensorOfTwo, Fintype.sum_prod_type (α₁ := SST α.nu), Pi.single_apply (ssTop α.nu)]
    rfl
  rw [mem_ssHom size, Nat.add_sub_cancel_left]
  refine ⟨fun h => h ▸ ⟨⟨_, α.R_mem, rfl⟩, (coord _).trans (topCoord_R α)⟩, ?_⟩
  rintro ⟨⟨A, hA, rfl⟩, h⟩
  rw [(eq_R_iff α).2 ⟨hA, (coord A).symm.trans h⟩]

end Maps

end QL
