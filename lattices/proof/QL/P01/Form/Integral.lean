/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Positive.Complex
import QL.LinAlg.Positive.NormLe
public import QL.Lattice.Hermitian.Degree.Laws
import QL.LinAlg.Field.Rank
import QL.LinAlg.Tensor.Exterior
import QL.LinAlg.Tensor.Two
public import QLStatement.Base.Number.Forms
public import QL.LinAlg.Positive.Relative
import QL.NumberField.Place.Span
import QL.Lattice.Hermitian.Filtration.Canonical
import QL.Lattice.Hermitian.Product.Two

/-! # Totally positive definite integral forms (Definition 15.8, Lemma 15.9) -/

public section

namespace QL

open Matrix NumberField
open scoped MatrixOrder Kronecker

variable {E : Type} [Field E] {ι κ : Type}

/-! ## The order of forms over `E` -/

section TotLe

variable {F G H F' G' : Matrix ι ι E}

theorem TotLe.refl (F : Matrix ι ι E) : TotLe F F := fun _ => le_rfl

theorem TotLe.trans (h : TotLe F G) (h' : TotLe G H) : TotLe F H := fun v => (h v).trans (h' v)

theorem TotLe.add (h : TotLe F G) (h' : TotLe F' G') : TotLe (F + F') (G + G') := fun v => by
  simpa only [Matrix.map_add _ (map_add v)] using add_le_add (h v) (h' v)

theorem map_ratCast_smul [CharZero E] (v : Place E) (a : ℚ) (F : Matrix ι κ E) :
    ((a : E) • F).map v = (a : ℝ) • F.map v := by
  ext; simp

theorem totLe_smul_iff [CharZero E] {a : ℚ} : TotLe F ((a : E) • G) ↔ ∀ v : Place E, F.map v ≤ (a : ℝ) • G.map v := by
  simp only [TotLe, map_ratCast_smul]

theorem smul_totLe_iff [CharZero E] {a : ℚ} : TotLe ((a : E) • F) G ↔ ∀ v : Place E, (a : ℝ) • F.map v ≤ G.map v := by
  simp only [TotLe, map_ratCast_smul]

theorem TotLe.smul [CharZero E] {a : ℚ} (h : TotLe F G) (ha : 0 ≤ a) :
    TotLe ((a : E) • F) ((a : E) • G) := fun v => by
  simpa only [map_ratCast_smul, le_iff, smul_sub] using (le_iff.1 (h v)).smul (Rat.cast_nonneg (K := ℝ).2 ha)

theorem AbsLe.smul [CharZero E] {a : ℚ} (h : AbsLe F G) (ha : 0 ≤ a) : AbsLe ((a : E) • F) ((a : E) • G) :=
  ⟨h.1.smul ha, smul_neg (a : E) F ▸ h.2.smul ha⟩

/-- The multiples of a metric increase with the factor. -/
theorem TotPos.smul_mono [CharZero E] (h : TotPos F) {a b : ℚ} (le : a ≤ b) : TotLe ((a : E) • F) ((b : E) • F) :=
  fun v => by
    simpa only [map_ratCast_smul, le_iff, sub_smul] using
      (h v).posSemidef.smul (sub_nonneg.2 (Rat.cast_le (K := ℝ).2 le))

theorem TotLe.isSymm_of_nonneg (h : TotLe 0 F) (v : Place E) : F.IsSymm :=
  .ext fun i j => v.injective (by simpa using (le_iff.1 (h v)).isHermitian.apply i j)

theorem TotLe.totPos (h : TotLe F G) (hF : TotPos F) : TotPos G := fun v => (hF v).of_le (h v)

variable [Fintype ι]

theorem TotLe.pull [Fintype κ] (h : TotLe F G) (A : Matrix ι κ E) : TotLe (Aᵀ * F * A) (Aᵀ * G * A) := fun v => by
  simpa only [Matrix.map_mul, transpose_map, transpose_transpose] using conj_mono (h v) (A.map v)ᵀ

/-- For a symmetric form over `E`, `±F ≤ ρ T` says `‖F‖_v ≤ ρ` for all `v`. -/
theorem absLe_iff_normLe [CharZero E] {T : Matrix ι ι E} (hT : TotPos T) (hF : F.IsSymm) {ρ : ℚ} :
    AbsLe F ((ρ : E) • T) ↔ ∀ v : Place E, NormLe (T.map v) (F.map v) ρ := by
  simp only [AbsLe, totLe_smul_iff, ← forall_and]
  exact forall_congr' fun v => by rw [normLe_iff (hT v) (hF.map v), Matrix.map_neg _ (map_neg v)]

theorem HermitianLattice.leAt_iff_le (M : HermitianLattice E ι) [M.Full] {v : Place E} {F G : Matrix ι ι ℝ}
    (hF : F.IsSymm) (hG : G.IsSymm) :
    M.IsAtMostAt v F G ↔ F ≤ G := M.isAtMostAt_iff_posSemidef (hG.sub hF)

theorem HermitianLattice.le_iff_totLe (M : HermitianLattice E ι) [M.Full] (hF : F.IsSymm) (hG : G.IsSymm) :
    M.Le F G ↔ TotLe F G :=
  forall_congr' fun v => M.leAt_iff_le (hF.map v) (hG.map v)

end TotLe

/-! ## Real forms on the range of a matrix -/

section Real

variable [Fintype ι] [Fintype κ] {δ r : ℕ}

theorem form_pull {R : Type} [CommRing R] (A : Matrix ι κ R) (F : Matrix ι ι R) (x y : κ → R) :
    x ⬝ᵥ (Aᵀ * F * A) *ᵥ y = A *ᵥ x ⬝ᵥ F *ᵥ A *ᵥ y := (sesq_mulVec (.id R) F A x y).symm

theorem kronecker_pull {R σ τ : Type} [CommRing R] (A : Matrix ι σ R) (A' : Matrix κ τ R) (F : Matrix ι ι R)
    (F' : Matrix κ κ R) : (A ⊗ₖ A')ᵀ * F ⊗ₖ F' * A ⊗ₖ A' = (Aᵀ * F * A) ⊗ₖ (A'ᵀ * F' * A') := by
  rw [mul_kronecker_mul, mul_kronecker_mul, ← kroneckerMap_transpose]

/-- Every form is bounded by a multiple of a positive definite one. -/
private theorem exists_form_le {H : Matrix ι ι ℝ} (hH : H.PosDef) (F : Matrix ι ι ℝ) :
    ∃ c : ℝ, ∀ x, x ⬝ᵥ F *ᵥ x ≤ c * x ⬝ᵥ H *ᵥ x := by
  classical
  obtain ⟨P, a, d⟩ := exists_simDiag hH (isHermitian_add_transpose_self F)
  obtain ⟨c, hc⟩ := Finite.exists_le a
  refine ⟨c / 2, fun x => ?_⟩
  have := quad_mono ((d.le_smul_iff c).2 hc) x
  rw [quad_apply, quad_apply, add_mulVec, dotProduct_add, conjTranspose_eq_transpose_of_trivial, mulVec_transpose,
    dotProduct_comm _ (x ᵥ* F), ← dotProduct_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  linarith

/-- Proof of 15.9 (b): the eigenvalues of `F ⊗ F'` relative to `G ⊗ G'` are the products of the eigenvalues. -/
private theorem SimDiag.kron [DecidableEq ι] [DecidableEq κ] {G F P : Matrix ι ι ℝ} {G' F' P' : Matrix κ κ ℝ} {a a'}
    (d : SimDiag G F P a) (d' : SimDiag G' F' P' a') :
    SimDiag (G ⊗ₖ G') (F ⊗ₖ F') (P ⊗ₖ P') fun q => a q.1 * a' q.2 :=
  ⟨.of_orthonormal ((kronecker_pull ..).trans
      ((congrArg₂ (· ⊗ₖ ·) d.orthonormal d'.orthonormal).trans one_kronecker_one)),
    (kronecker_pull ..).trans ((congrArg₂ (· ⊗ₖ ·) d.diagonal d'.diagonal).trans (diagonal_kronecker_diagonal ..))⟩

theorem compound_pull {R : Type} [CommRing R] (g : ℕ) (A : Matrix (Fin δ) (Fin r) R) (F : Matrix (Fin δ) (Fin δ) R) :
    compound g (Aᵀ * F * A) = (compound g A)ᵀ * compound g F * compound g A := by
  rw [compound_mul, compound_mul, compound_transpose]

/-- Proof of 15.9 (b): the eigenvalues of `∧^g F` relative to `∧^g G` are products of `g` eigenvalues. -/
private theorem SimDiag.wedge {G F P : Matrix (Fin δ) (Fin δ) ℝ} {a} (d : SimDiag G F P a) (g : ℕ) :
    SimDiag (compound g G) (compound g F) (compound g P) fun S => ∏ i ∈ S.1, a i :=
  ⟨.of_orthonormal ((compound_pull ..).symm.trans ((congrArg _ d.orthonormal).trans compound_one)),
    (compound_pull ..).symm.trans ((congrArg _ d.diagonal).trans (compound_diagonal ..))⟩

private theorem SimDiag.posDef_iff_pos [DecidableEq ι] {G F P : Matrix ι ι ℝ} {a} (d : SimDiag G F P a) :
    F.PosDef ↔ ∀ i, 0 < a i := by
  simpa using d.posDef_iff 0 (-1)

end Real

namespace HermitianLattice

variable [Fintype ι] [Fintype κ] {M : HermitianLattice E ι} {M' : HermitianLattice E κ} {φ : Matrix ι ι E}
  {φ' : Matrix κ κ E}

section Range

variable {v : Place E} {F G : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}

theorem IsAtMostAt.pull_le (h : M.IsAtMostAt v F G) (hF : F.IsSymm) (hG : G.IsSymm)
    (hB : LinearMap.range B.mulVecLin ≤ M.fiber v) :
    Bᵀ * F * B ≤ Bᵀ * G * B :=
  le_of_quad (hF.conj Bᵀ) (hG.conj Bᵀ) fun y => by
    simpa only [quad_conj] using! h _ (hB ⟨y, rfl⟩)

theorem leAt_of_pull_le (hB : M.fiber v ≤ LinearMap.range B.mulVecLin) (h : Bᵀ * F * B ≤ Bᵀ * G * B) :
    M.IsAtMostAt v F G := fun x hx => by
  obtain ⟨y, rfl⟩ := hB hx
  simpa only [quad_conj] using! quad_mono h y

theorem pos_of_posDef_pull (hB : M.fiber v ≤ LinearMap.range B.mulVecLin) (h : (Bᵀ * F * B).PosDef) :
    ∀ x ∈ M.fiber v, x ≠ 0 → 0 < x ⬝ᵥ F *ᵥ x := fun x hx h0 => by
  obtain ⟨y, rfl⟩ := hB hx
  simpa only [form_pull, mulVecLin_apply, star_trivial] using h.dotProduct_mulVec_pos (x := y) fun e => h0 (by simp [e])

theorem IsIntegralForm.posDef_pull (h : M.IsIntegralForm φ) (hi : Function.Injective B.mulVec)
    (hB : LinearMap.range B.mulVecLin ≤ M.fiber v) : (Bᵀ * φ.map v * B).PosDef :=
  posDef_iff_quad.2 ⟨(h.symm.map v).conj Bᵀ, fun y hy => by
    rw [quad_conj]
    exact h.pos v _ (hB ⟨y, rfl⟩) fun e => hy (hi (e.trans (mulVec_zero B).symm))⟩

theorem IsAtMostAt.smul_mono {x y : ℝ} (h : M.IsAtMostAt v F (x • M.metric.gram v)) (hxy : x ≤ y) :
    M.IsAtMostAt v F (y • M.metric.gram v) :=
  fun z hz => (h z hz).trans (quad_mono (smul_le_smul_of_nonneg_right hxy (M.metric.posDef v).posSemidef.nonneg) z)

/-- A bound for a form that is positive at a vector of `M_v` is positive. -/
theorem IsAtMostAt.pos {x : ℝ} (h : M.IsAtMostAt v F (x • M.metric.gram v)) {z : ι → ℝ} (hz : z ∈ M.fiber v)
    (hF : 0 < z ⬝ᵥ F *ᵥ z) :
    0 < x := by
  have := hF.trans_le (h z hz)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_left this (by simpa using (M.metric.posDef v).posSemidef.dotProduct_mulVec_nonneg z)

end Range

/-- It is enough to test integrality on generators. -/
theorem oValued_of_span {s : Set (ι → E)} (hs : M.carrierModule = Submodule.span (𝓞 E) s)
    (h : ∀ x ∈ s, ∀ y ∈ s, IsIntegral ℤ (x ⬝ᵥ φ *ᵥ y)) : M.HasIntegralValues φ := fun x hx y hy => by
  have key {x} (hx : x ∈ M.carrierModule) {u} (hu : ∀ x ∈ s, IsIntegral ℤ (x ⬝ᵥ u)) : IsIntegral ℤ (x ⬝ᵥ u) := by
    rw [hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hu x hx
    | zero => simpa using isIntegral_zero
    | add x y _ _ hx hy => exact add_dotProduct x y u ▸ hx.add hy
    | smul c x _ hx => rw [smul_dotProduct, Algebra.smul_def]; exact IsIntegral.mul c.2 hx
  refine key hx fun x hx => ?_
  rw [dotProduct_mulVec, dotProduct_comm]
  exact key hy fun y hy => by rw [dotProduct_comm, ← dotProduct_mulVec]; exact h x hx y hy

/-- The infimum in Definition 15.8 is attained. -/
theorem leAt_opNorm [NumberField E] (M : HermitianLattice E ι) (φ : Matrix ι ι E) (v : Place E) :
    M.IsAtMostAt v (φ.map v) (M.formOperatorNorm φ • M.metric.gram v) := by
  set S := {x : ℝ | 0 ≤ x ∧ ∀ v : Place E, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)}
  refine (show sInf S ∈ S from ?_).2 v
  choose c hc using fun v : Place E => exists_form_le (M.metric.posDef v) (φ.map v)
  obtain ⟨C, hC⟩ := Finite.exists_le c
  refine IsClosed.csInf_mem ?_ ⟨max C 0, le_max_right ..,
    fun v => IsAtMostAt.smul_mono (fun x _ => ?_) ((hC v).trans (le_max_left ..))⟩ ⟨0, fun _ hx => hx.1⟩
  · simp only [S, IsAtMostAt, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Ici.inter <| isClosed_iInter fun v =>
      isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · simpa [smul_mulVec] using hc v x

theorem opNorm_nonneg : 0 ≤ M.formOperatorNorm φ := Real.sInf_nonneg fun _ hx => hx.1

theorem opNorm_le {x : ℝ} (hx : 0 ≤ x) (h : ∀ v : Place E, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)) :
    M.formOperatorNorm φ ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1⟩ ⟨hx, h⟩

theorem IsIntegralForm.totPos [M.Full] (h : M.IsIntegralForm φ) : TotPos φ := fun v =>
  posDef_iff_quad.2 ⟨h.symm.map v, fun x => h.pos v x ((M.fiber_eq_top v).ge trivial)⟩

theorem isIntegralForm_iff [NumberField E] [IsTotallyReal E] [M.Full] :
    M.IsIntegralForm φ ↔ TotPos φ ∧ M.HasIntegralValues φ :=
  ⟨fun h => ⟨h.totPos, h.val⟩, fun h => ⟨h.1.isSymm, h.2, fun v x _ => (posDef_iff_quad.1 (h.1 v)).2 x⟩⟩

/-! ## Forms on a lattice and forms in coordinates of its span -/

section Pull

variable {A : Matrix ι κ E} {hA : Function.Injective A.mulVec} (range_eq : LinearMap.range A.mulVecLin = M.span)
include range_eq

omit [Fintype ι] in
private theorem exists_mulVec_eq {v : Place E} {x : ι → ℝ} (hx : x ∈ M.fiber v) : ∃ y, A.map v *ᵥ y = x := by
  refine (Submodule.span_le.2 ?_ : M.fiber v ≤ LinearMap.range (A.map v).mulVecLin) hx
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, rfl⟩ := range_eq.ge (Submodule.subset_span hx)
  exact ⟨_, (atPlace_mulVec v A y).symm⟩

theorem leAt_pull_iff [NumberField E] {v : Place E} {c : ℝ} :
    (M.pull A hA).IsAtMostAt v ((Aᵀ * φ * A).map v) (c • (M.pull A hA).metric.gram v) ↔
      M.IsAtMostAt v (φ.map v) (c • M.metric.gram v) := by
  have := M.full_pull hA range_eq.le
  have forms (y : κ → ℝ) : y ⬝ᵥ (Aᵀ * φ * A).map v *ᵥ y ≤ y ⬝ᵥ (c • (M.pull A hA).metric.gram v) *ᵥ y ↔
      A.map v *ᵥ y ⬝ᵥ φ.map v *ᵥ A.map v *ᵥ y ≤ A.map v *ᵥ y ⬝ᵥ (c • M.metric.gram v) *ᵥ A.map v *ᵥ y := by
    rw [← form_pull, ← form_pull, Matrix.mul_smul, Matrix.smul_mul, ← transpose_map, ← Matrix.map_mul,
      ← Matrix.map_mul]
    rfl
  refine ⟨fun h x hx => ?_, fun h y _ => (forms y).2 (h _ (map_mulVec_mem_spanAt range_eq.le v y))⟩
  obtain ⟨y, rfl⟩ := exists_mulVec_eq range_eq hx
  exact (forms y).1 (h y ((fiber_eq_top _ v).ge trivial))

/-- An integral form in coordinates of `M_E` comes from an integral form on `M`. -/
theorem exists_pull_eq [NumberField E] {ψ : Matrix κ κ E} (h : (M.pull A hA).IsIntegralForm ψ) :
    ∃ φ, M.IsIntegralForm φ ∧ Aᵀ * φ * A = ψ := by
  classical
  have := M.full_pull hA range_eq.le
  obtain ⟨P, inverse⟩ := exists_mul_eq_one_of_col (mulVec_injective_iff.1 hA)
  have pull_eq : Aᵀ * (Pᵀ * ψ * P) * A = ψ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, inverse, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, inverse,
      transpose_one, Matrix.one_mul]
  refine ⟨Pᵀ * ψ * P, ⟨h.symm.conj Pᵀ, fun x hx y hy => ?_, fun v x hx h0 => ?_⟩, pull_eq⟩
  · obtain ⟨x, rfl⟩ := range_eq.ge (Submodule.subset_span hx)
    obtain ⟨y, rfl⟩ := range_eq.ge (Submodule.subset_span hy)
    simpa only [mulVecLin_apply, ← form_pull, pull_eq] using h.val x hx y hy
  · obtain ⟨y, rfl⟩ := exists_mulVec_eq range_eq hx
    rw [← form_pull, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, pull_eq]
    exact h.pos v y ((fiber_eq_top _ v).ge trivial) fun e => h0 (by simp [e])

end Pull

namespace IsIntegralForm

theorem withMetric (h : M.IsIntegralForm φ) (h' : Metric E ι) : (M.withMetric h').IsIntegralForm φ :=
  ⟨h.symm, h.val, h.pos⟩

theorem opNorm_pos [NumberField E] [IsTotallyReal E] (h : M.IsIntegralForm φ) (hM : M.carrierModule ≠ ⊥) :
    0 < M.formOperatorNorm φ := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
  have hv : atPlace v x ∈ M.fiber v := Submodule.subset_span ⟨x, hx, rfl⟩
  exact (M.leAt_opNorm φ v).pos hv (h.pos v _ hv (by simpa))

/-- Lemma 15.9 (b): the restriction of an integral form to a sublattice is an integral form. -/
theorem sub [NumberField E] (h : M.IsIntegralForm φ) {Y : Submodule (𝓞 E) (ι → E)} (hY : Y ≤ M.carrierModule) :
    (M.sublattice Y hY).IsIntegralForm φ :=
  ⟨h.symm, fun x hx y hy => h.val x (hY hx) y (hY hy), fun v x hx => h.pos v x (spanAt_mono hY v hx)⟩

/-- Lemma 15.9 (b), restriction in other coordinates: `A` is injective and maps `M'` into `M`. -/
theorem pull (h : M.IsIntegralForm φ) {A : Matrix ι κ E} (hA : Function.Injective A.mulVec)
    (hM : ∀ x ∈ M'.carrierModule, A *ᵥ x ∈ M.carrierModule) : M'.IsIntegralForm (Aᵀ * φ * A) := by
  refine ⟨h.symm.conj Aᵀ, fun x hx y hy => form_pull A φ x y ▸ h.val _ (hM x hx) _ (hM y hy),
    fun v x hx h0 => ?_⟩
  have : M'.fiber v ≤ (M.fiber v).comap (A.map v).mulVecLin := Submodule.span_le.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨_, hM y hy, atPlace_mulVec v A y⟩
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, form_pull]
  exact h.pos v _ (this hx) fun e => h0 (injective_map_mulVec v hA (e.trans (mulVec_zero _).symm))

/-- Proof of 15.9 (a): in coordinates of `Y_E` the map `f(y) = φ(y, ·)` is the matrix `φ`; it maps `Y` into `Y^∨`. -/
private theorem mapMat_le_dualMod (h : M.IsIntegralForm φ) :
    imageUnder φ M.carrierModule ≤ dualModule M.carrierModule := by
  rintro _ ⟨y, hy, rfl⟩ x hx
  exact dotProduct_comm x _ ▸ h.val x hx y hy

/-- Proof of 15.9 (a): the norm of `f` at `v` is the largest eigenvalue of `φ_v` relative to `h_v`, hence at most
`exp(Ω_v)`; take a basis in which `h_v` is `1` and `φ_v` is diagonal. -/
private theorem opLe [DecidableEq ι] [M.Full] (h : M.IsIntegralForm φ) {c : Place E → ℝ} (h0 : ∀ v, 0 ≤ c v)
    (hc : ∀ v : Place E, M.IsAtMostAt v (φ.map v) (c v • M.metric.gram v)) : M.OpLe φ M.metric.dualMetric c :=
  fun v x _ => by
  have hs := h.symm.map v
  obtain ⟨P, a, d⟩ := exists_simDiag (M.metric.posDef v) (h.totPos v).isHermitian
  have ha := (d.le_smul_iff _).1 ((M.leAt_iff_le hs ((M.metric.posDef v).isSymm.smul _)).1 (hc v))
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ d.orthonormal) x
  have e₁ : P *ᵥ y ⬝ᵥ M.metric.gram v *ᵥ P *ᵥ y = ∑ i, y i ^ 2 := by
    rw [← form_pull, show Pᵀ * _ * P = 1 from d.orthonormal, one_mulVec]
    simp [dotProduct, sq]
  have e₂ : φ.map v *ᵥ P *ᵥ y ⬝ᵥ (M.metric.gram v)⁻¹ *ᵥ φ.map v *ᵥ P *ᵥ y = ∑ i, (a i * y i) ^ 2 := by
    rw [d.inv_eq, ← mulVec_mulVec, dotProduct_mulVec _ P, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
      mulVec_mulVec, mulVec_mulVec, d.diagonal]
    simp [dotProduct, sq, mulVec_diagonal]
  rw [Metric.normOver_real, Metric.normOver_real, Metric.gram_dualMetric_real, e₁, ← Real.sqrt_sq (h0 v),
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (e₂.trans_le (Finset.sum_le_sum fun i _ => ?_))
  rw [mul_pow]
  gcongr
  exacts [d.nonneg (h.totPos v).posSemidef i, ha i]

section Slope

variable [NumberField E] [IsTotallyReal E]

/-- Proof of 15.9 (a): `f` is injective, as `φ` is positive definite. -/
private theorem eq_zero_of_mulVec (h : M.IsIntegralForm φ) :
    ∀ y ∈ M.carrierModule, φ *ᵥ y = 0 → y = 0 := fun y hy e => by
  obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
  by_contra h0
  have := h.pos v (atPlace v y) (Submodule.subset_span ⟨y, hy, rfl⟩) (by simpa)
  simp [← atPlace_mulVec, e] at this

/-- Proof of 15.9 (a) for `Y` in coordinates of `Y_E`, multiplied by the rank: (Images), (Index) and (Duality) of
Lemma 10.5 give `μ(Y) ≤ μ(f(Y)) + mean Ω ≤ μ(Y^∨) + mean Ω = -μ(Y) + mean Ω`. -/
private theorem two_mul_deg_le_of_full [M.Full] (h : M.IsIntegralForm φ) {Ω : Place E → ℝ}
    (hΩ : ∀ v : Place E, M.IsAtMostAt v (φ.map v) (Real.exp (Ω v) • M.metric.gram v)) :
    2 * M.deg ≤ M.rank * mean Ω := by
  classical
  have inj := h.eq_zero_of_mulVec
  have ker : M.intersection (LinearMap.ker φ.mulVecLin) = ⊥ := eq_bot_iff.2 fun y hy => inj y hy.1 hy.2
  have hr := rk_imageUnder inj
  have images := (M.deg_sub_le_deg_imageUnder (fun v => Real.exp_pos (Ω v))
    (h.opLe (fun v => (Real.exp_pos _).le) hΩ)).2
  have finite_index : M.metric.dualMetric.degree (imageUnder φ M.carrierModule) ≤ M.dual.deg :=
    M.metric.dualMetric.deg_le_of_rk_eq M.dual.finitelyGenerated h.mapMat_le_dualMod
      (hr.trans (M.rk_eq_card.trans M.dual.rk_eq_card.symm))
  simp only [ker, Metric.deg_bot, hr, Real.log_exp] at images
  have display :=
    calc M.deg ≤ M.metric.dualMetric.degree (imageUnder φ M.carrierModule) + M.rank * mean Ω := by linarith
      _ ≤ M.dual.deg + M.rank * mean Ω := by gcongr
      _ = -M.deg + M.rank * mean Ω := by rw [M.deg_dual]
  linarith

/-- Lemma 15.9 (a) for the degree and any metric `h'`, by the map `f : Y → Y^∨`, `f(y) = φ(y, ·)`. -/
theorem two_mul_deg_le (h : M.IsIntegralForm φ) {Ω : Place E → ℝ}
    (hΩ : ∀ v : Place E, M.IsAtMostAt v (φ.map v) (Real.exp (Ω v) • M.metric.gram v)) :
    2 * M.deg ≤ M.rank * mean Ω := by
  have := (h.pull (M' := M.coords) (subMat_injective M.span) fun _ hx => hx).two_mul_deg_le_of_full (Ω := Ω)
    fun v => (leAt_pull_iff (range_subMat M.span)).2 (hΩ v)
  have hr : M.coords.rank = M.rank := M.coords.rk_fin
  exact (congrArg (2 * ·) M.deg_coords).ge.trans (this.trans_eq (congrArg (fun r : ℕ => r * mean Ω) hr))

/-- Lemma 15.9 (a): `2 μ(Y) ≤ mean Ω` if `φ_v ≤ exp(Ω_v) h_v` on `Y_v`. -/
theorem two_mul_mu_le (h : M.IsIntegralForm φ) {Y : Submodule (𝓞 E) (ι → E)} (hY : Y ≤ M.carrierModule) (h0 : Y ≠ ⊥)
    {Ω : Place E → ℝ}
    (hΩ : ∀ v : Place E, (M.sublattice Y hY).IsAtMostAt v (φ.map v) (Real.exp (Ω v) • M.metric.gram v)) :
    2 * M.metric.submoduleSlope Y ≤ mean Ω := by
  have hr : (0 : ℝ) < QL.moduleRank Y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt moduleRank_eq_zero_iff.1 h0))
  rw [Metric.submoduleSlope, ← mul_div_assoc, div_le_iff₀' hr]
  exact (h.sub hY).two_mul_deg_le hΩ

/-- Lemma 15.9 (a): `deg_φ Y ≤ 0`, where `h'` is a metric that agrees with `φ` on `Y`. -/
theorem deg_nonpos (h : M.IsIntegralForm φ) {Y : Submodule (𝓞 E) (ι → E)} (hY : Y ≤ M.carrierModule) {h' : Metric E ι}
    (hφ : ∀ v : Place E, ∀ x ∈ (M.sublattice Y hY).fiber v, x ⬝ᵥ h'.gram v *ᵥ x = x ⬝ᵥ φ.map v *ᵥ x) :
    h'.degree Y ≤ 0 := by
  have := ((h.sub hY).withMetric h').two_mul_deg_le (Ω := fun _ => 0) fun v x hx => by
    rw [Real.exp_zero, one_smul]
    exact (hφ v x hx).ge
  rw [mean_const, mul_zero] at this
  exact nonpos_of_mul_nonpos_right this two_pos

/-- Lemma 15.9 (a): `deg_φ Y ≤ 0`, for a lattice of full rank. -/
theorem deg_ofE_nonpos [M.Full] (h : M.IsIntegralForm φ) {Y : Submodule (𝓞 E) (ι → E)} (hY : Y ≤ M.carrierModule) :
    (Metric.ofE φ h.totPos).degree Y ≤ 0 := h.deg_nonpos hY fun _ _ _ => rfl

/-- Lemma 15.9 (a): `2 μ_max(M) ≤ log |φ|_h`. -/
theorem muMax_le (h : M.IsIntegralForm φ) : M.muMax ≤ (Real.log (M.formOperatorNorm φ) / 2 : ℝ) := by
  refine M.degree.muMaxOn_le_iff.2 fun W hW _ => ?_
  have h0 : W.1 ≠ ⊥ := mt Sat.eq_bot_iff.2 hW.ne'
  have := h.two_mul_mu_le W.2.le h0 (Ω := fun _ => Real.log (M.formOperatorNorm φ)) fun v x hx => by
    rw [Real.exp_log (h.opNorm_pos (ne_bot_of_le_ne_bot h0 W.2.le))]
    exact M.leAt_opNorm φ v x (spanAt_mono W.2.le v hx)
  rw [mean_const] at this
  rw [degree_slope_bot]
  linarith

end Slope

/-- The eigenvalues of `φ_v` relative to `h_v` on `M_v`, in a basis `B` of `M_v`: they are positive, and at most `x` if
`φ_v ≤ x h_v`. -/
private theorem exists_eigenvalues (h : M.IsIntegralForm φ) (v : Place E) :
    ∃ (r : ℕ) (B : Matrix ι (Fin r) ℝ) (P : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ),
      SimDiag (Bᵀ * M.metric.gram v * B) (Bᵀ * φ.map v * B) P a ∧ LinearMap.range B.mulVecLin = M.fiber v ∧
        (∀ i, 0 < a i) ∧ ∀ x : ℝ, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v) → ∀ i, a i ≤ x := by
  let B := subMat (M.fiber v)
  have hi := subMat_injective (M.fiber v)
  have hB := range_subMat (M.fiber v)
  have hφ := h.posDef_pull hi hB.le
  obtain ⟨P, a, d⟩ := exists_simDiag (A := Bᵀ * M.metric.gram v * B)
    ((M.metric.posDef v).conjTranspose_mul_mul_same hi) hφ.isHermitian
  refine ⟨_, B, P, a, d, hB, d.posDef_iff_pos.1 hφ, fun x hx => (d.le_smul_iff x).1 ?_⟩
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using
    hx.pull_le (h.symm.map v) ((M.metric.posDef v).isSymm.smul x) hB.le

variable [DecidableEq ι] [DecidableEq κ]

section
omit [DecidableEq ι] [DecidableEq κ]

private theorem real_tensor_le {v : Place E} {r r' : ℕ} {B : Matrix ι (Fin r) ℝ} {B' : Matrix κ (Fin r') ℝ}
    (hB : LinearMap.range B.mulVecLin = M.fiber v) (hB' : LinearMap.range B'.mulVecLin = M'.fiber v) :
    (M.tensor M').fiber v ≤ LinearMap.range (B ⊗ₖ B').mulVecLin :=
  (spanAt_tensorSpan M.carrierModule M'.carrierModule v).trans_le
    (by simpa only [hB, hB'] using (tensorSpan_range B B').le)

/-- Lemma 15.9 (b): `φ ⊗ φ'` is an integral form on `M ⊗ M'`. -/
theorem tensor (h : M.IsIntegralForm φ) (h' : M'.IsIntegralForm φ') : (M.tensor M').IsIntegralForm (φ ⊗ₖ φ') := by
  refine ⟨by ext; simp [h.symm.apply, h'.symm.apply], oValued_of_span rfl ?_, fun v => ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact (sesq_kronecker_tensorOfTwo (.id E) φ φ' x x' y y').symm.subst (motive := IsIntegral ℤ)
      ((h.val x hx x' hx').mul (h'.val y hy y' hy'))
  · obtain ⟨r, B, P, a, d, hB, hd, -⟩ := h.exists_eigenvalues v
    obtain ⟨r', B', P', a', d', hB', hd', -⟩ := h'.exists_eigenvalues v
    refine pos_of_posDef_pull (B := B ⊗ₖ B') (real_tensor_le hB hB') ?_
    rw [kronecker_map, kronecker_pull]
    exact (d.kron d').posDef_iff_pos.2 fun q => mul_pos (hd q.1) (hd' q.2)

/-- Lemma 15.9 (b): the bound for `φ ⊗ φ'`, place by place. -/
theorem leAt_tensor (h : M.IsIntegralForm φ) (h' : M'.IsIntegralForm φ') {v : Place E} {x x' : ℝ}
    (hx : M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)) (hx' : M'.IsAtMostAt v (φ'.map v) (x' • M'.metric.gram v)) :
    (M.tensor M').IsAtMostAt v ((φ ⊗ₖ φ').map v) ((x * x') • (M.tensor M').metric.gram v) := by
  obtain ⟨r, B, P, a, d, hB, hd, le⟩ := h.exists_eigenvalues v
  obtain ⟨r', B', P', a', d', hB', hd', le'⟩ := h'.exists_eigenvalues v
  refine leAt_of_pull_le (B := B ⊗ₖ B') (real_tensor_le hB hB') ?_
  rw [kronecker_map, show (M.tensor M').metric.gram v = M.metric.gram v ⊗ₖ M'.metric.gram v from rfl, Matrix.mul_smul,
    Matrix.smul_mul, kronecker_pull, kronecker_pull]
  exact ((d.kron d').le_smul_iff _).2 fun q =>
    mul_le_mul (le x hx q.1) (le' x' hx' q.2) (hd' q.2).le ((hd q.1).le.trans (le x hx q.1))

/-- Lemma 15.9 (b): `|φ ⊗ φ'| ≤ |φ| |φ'|`. -/
theorem opNorm_tensor_le [NumberField E] (h : M.IsIntegralForm φ) (h' : M'.IsIntegralForm φ') :
    (M.tensor M').formOperatorNorm (φ ⊗ₖ φ') ≤ M.formOperatorNorm φ * M'.formOperatorNorm φ' :=
  opNorm_le (mul_nonneg opNorm_nonneg opNorm_nonneg) fun v =>
    h.leAt_tensor h' (M.leAt_opNorm φ v) (M'.leAt_opNorm φ' v)

end

variable {δ : ℕ} {M : HermitianLattice E (Fin δ)} {φ : Matrix (Fin δ) (Fin δ) E}

private theorem real_wedge_le (g : ℕ) {v : Place E} {r : ℕ} {B : Matrix (Fin δ) (Fin r) ℝ}
    (hB : LinearMap.range B.mulVecLin = M.fiber v) : (M.wedge g).fiber v ≤ LinearMap.range (compound g B).mulVecLin :=
  (spanAt_exteriorPowerModule M.carrierModule v).trans_le (by simpa only [hB] using! (wedgeSpan_range (g := g) B).le)

/-- Lemma 15.9 (b): `∧^g φ` is an integral form on `∧^g M`. -/
theorem wedge (h : M.IsIntegralForm φ) (g : ℕ) : (M.wedge g).IsIntegralForm (compound g φ) := by
  refine ⟨by rw [IsSymm, ← compound_transpose, h.symm.eq], oValued_of_span rfl ?_, fun v => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (bilin_compound_wedge φ x y).symm.subst (motive := IsIntegral ℤ)
      (IsIntegral.det fun r s => h.val _ (hx r) _ (hy s))
  · obtain ⟨r, B, P, a, d, hB, hd, -⟩ := h.exists_eigenvalues v
    refine pos_of_posDef_pull (real_wedge_le g hB) ?_
    rw [← compound_map, ← compound_pull]
    exact (d.wedge g).posDef_iff_pos.2 fun S => Finset.prod_pos fun i _ => hd _

/-- Lemma 15.9 (b): the bound for `∧^g φ`, place by place. -/
theorem leAt_wedge (h : M.IsIntegralForm φ) (g : ℕ) {v : Place E} {x : ℝ}
    (hx : M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)) :
    (M.wedge g).IsAtMostAt v ((compound g φ).map v) (x ^ g • (M.wedge g).metric.gram v) := by
  obtain ⟨r, B, P, a, d, hB, hd, le⟩ := h.exists_eigenvalues v
  refine leAt_of_pull_le (real_wedge_le g hB) ?_
  rw [← compound_map, show (M.wedge g).metric.gram v = compound g (M.metric.gram v) from rfl, Matrix.mul_smul,
    Matrix.smul_mul, ← compound_pull, ← compound_pull]
  exact ((d.wedge g).le_smul_iff _).2 fun S =>
    (Finset.prod_le_prod₀ (fun i _ => (hd _).le) fun i _ => le x hx _).trans_eq (by rw [Finset.prod_const, S.2])

/-- Lemma 15.9 (b): `|∧^g φ| ≤ |φ|^g`. -/
theorem opNorm_wedge_le [NumberField E] (h : M.IsIntegralForm φ) (g : ℕ) :
    (M.wedge g).formOperatorNorm (compound g φ) ≤ M.formOperatorNorm φ ^ g :=
  opNorm_le (pow_nonneg opNorm_nonneg g) fun v => h.leAt_wedge g (M.leAt_opNorm φ v)

end IsIntegralForm

end HermitianLattice

end QL
