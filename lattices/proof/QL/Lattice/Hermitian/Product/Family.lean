/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Product.Two
public import QL.Lattice.Hermitian.OperatorNorm
public import QL.Lattice.Hermitian.Constructions
public import QLStatement.Base.Number.Extension
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Positive.Tensor
import QL.NumberField.Ideal.Basic
import QL.NumberField.Place.Span
import QL.LinAlg.Field.Rank

/-! # Tensor products of finite families of lattices -/

public section

namespace QL

open NumberField Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {J : Type} [Fintype J] {σ τ : J → Type}

/-! ## Modules -/

section Module

variable {X : ∀ i, Submodule (𝓞 E) (σ i → E)} {𝔟 : ∀ i, τ i → FractionalIdealOf E} {e : ∀ i, τ i → σ i → E}

theorem tensorSpanOfFamily_eq_iSup (h : ∀ i, X i = ⨆ k, idealLine (𝔟 i k) (e i k)) :
    tensorSpanOfFamily X = ⨆ k : ∀ i, τ i, idealLine (∏ i, 𝔟 i (k i)) (tensorOfFamily fun i => e i (k i)) := by
  refine le_antisymm (multiSpan_le.2 fun x hx => tensorOfFamily_mem_of_span (fun y hy => ?_)
    fun i => ((h i).trans (Submodule.iSup_eq_span _)).le (hx i)) (iSup_le fun k => idealLine_prod_le fun a ha => ?_)
  · choose k a ha e using fun i => Set.mem_iUnion.1 (hy i)
    obtain rfl := funext e
    exact Submodule.mem_iSup_of_mem k
      ⟨_, FractionalIdeal.prod_mem_prod fun i _ => ha i, (tensorOfFamily.map_smul_univ _ _).symm⟩
  · exact tensorOfFamily.map_smul_univ a _ ▸ mem_multiSpan fun i =>
      (h i).ge (Submodule.mem_iSup_of_mem (k i) ⟨_, ha i, rfl⟩)

theorem tensorSpanOfFamily_idealLine (𝔟 : J → FractionalIdealOf E) (x : ∀ i, σ i → E) :
    (tensorSpanOfFamily fun i => idealLine (𝔟 i) (x i)) = idealLine (∏ i, 𝔟 i) (tensorOfFamily x) :=
  (tensorSpanOfFamily_eq_iSup (𝔟 := fun i (_ : Unit) => 𝔟 i) (e := fun i _ => x i) fun _ => iSup_const.symm).trans
    iSup_const

variable [NumberField E] [∀ i, Fintype (σ i)]

theorem IsPseudoBasis.pi [DecidableEq J] [∀ i, Fintype (τ i)] (b : ∀ i, IsPseudoBasis (X i) (𝔟 i) (e i)) :
    IsPseudoBasis (tensorSpanOfFamily X) (fun k : ∀ i, τ i => ∏ i, 𝔟 i (k i)) fun k =>
      tensorOfFamily fun i => e i (k i) := by
  classical
  choose L hL using fun i => exists_mul_eq_one_of_col (A := (of (e i))ᵀ) (b i).indep
  have inj : Function.Injective (tensorMatrixOfFamily fun i => (of (e i))ᵀ).mulVec :=
    .of_comp (f := (tensorMatrixOfFamily L).mulVec) fun x y h => by
    simpa only [Function.comp, mulVec_mulVec, tensorMatrixOfFamily_mul, hL, tensorMatrixOfFamily_one, one_mulVec] using
      h
  exact ⟨fun k => Finset.prod_ne_zero_iff.2 fun i _ => (b i).ne _, mulVec_injective_iff.1 inj,
    tensorSpanOfFamily_eq_iSup fun i => (b i).eq⟩

theorem rk_tensorSpanOfFamily [DecidableEq J] (hX : ∀ i, (X i).FG) :
    moduleRank (tensorSpanOfFamily X) = ∏ i, moduleRank (X i) := by
  choose 𝔞 e b using fun i => exists_isPseudoBasis (hX i)
  simp [(IsPseudoBasis.pi b).rk_eq]

end Module

/-! ## Lattices -/

theorem atPlace_tensorOfFamily (v : Place E 𝕜) (x : ∀ j, σ j → E) :
    atPlace v (tensorOfFamily x) = tensorOfFamily fun j => atPlace v (x j) :=
  comp_tensorOfFamily v x

variable [∀ j, Fintype (σ j)]

/-- The tensor power `M^(⊗ m)`. -/
noncomputable abbrev HermitianLattice.tpow {ι : Type} [Fintype ι] (M : HermitianLattice E ι 𝕜) (m : ℕ) :
    HermitianLattice E (Fin m → ι) 𝕜 :=
  .pi fun _ : Fin m => M

instance [DecidableEq J] (M : ∀ j, HermitianLattice E (σ j) 𝕜) [∀ j, (M j).Full] : (HermitianLattice.pi M).Full :=
  ⟨(span_tensorSpanOfFamily E _).trans ((congrArg _ (funext fun j => HermitianLattice.Full.span_eq (M := (M j)))).trans
    tensorSpanOfFamily_top)⟩

theorem HermitianLattice.extend_pi (M : ∀ j, HermitianLattice E (σ j) 𝕜) (E' : Type) [Field E'] [Algebra E E'] :
    (HermitianLattice.pi M).extend E' = .pi fun j => (M j).extend E' := by
  have e (x : ∀ j, σ j → E) :
      (fun a => algebraMap E E' (tensorOfFamily x a)) = tensorOfFamily fun j i => algebraMap E E' (x j i) :=
    funext fun _ => map_prod ..
  refine HermitianLattice.ext
    (le_antisymm (Submodule.span_le.2 ?_) (multiSpan_le.2 fun x hx =>
      tensorOfFamily_mem_of_span (fun y hy => ?_) hx))
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    refine (multiSpan_le (P :=
      ((tensorSpanOfFamily fun j => extendMod E' (M j).carrierModule).restrictScalars (𝓞 E)).comap
      ((Pi.algebraMap _ E E').restrictScalars (𝓞 E)))).2 (fun y hy => ?_) hx
    change (fun a => algebraMap E E' (tensorOfFamily y a)) ∈
      tensorSpanOfFamily fun j => extendMod E' (M j).carrierModule
    rw [e]
    exact mem_multiSpan fun j => Submodule.subset_span ⟨_, hy j, rfl⟩
  · choose z hz e' using hy
    obtain rfl := funext e'
    exact Submodule.subset_span ⟨_, mem_multiSpan hz, e z⟩

theorem Metric.form_pi [DecidableEq J] (h : ∀ j, Metric E (σ j) 𝕜) (v : Place E 𝕜) (x y : ∀ j, σ j → 𝕜) :
    (Metric.pi h).form v (tensorOfFamily x) (tensorOfFamily y) = ∏ j, (h j).form v (x j) (y j) := by
  rw [form_eq, show star (tensorOfFamily y) = tensorOfFamily fun j => star (y j) from funext fun _ => star_prod ..,
    Metric.pi, tensorMatrixOfFamily_mulVec_tensorOfFamily, tensorOfFamily_dotProduct]
  rfl

theorem Metric.squaredNormOver_pi [DecidableEq J] (h : ∀ j, Metric E (σ j) 𝕜) (v : Place E 𝕜) (x : ∀ j, σ j → 𝕜) :
    (Metric.pi h).squaredNormOver v (tensorOfFamily x) = ∏ j, (h j).squaredNormOver v (x j) :=
  RCLike.ofReal_injective (K := 𝕜) (by simp only [RCLike.ofReal_prod, coe_squaredNormOver, form_pi])

theorem Metric.dualMetric_pi [DecidableEq J] [∀ j, DecidableEq (σ j)] (h : ∀ j, Metric E (σ j) 𝕜) :
    (Metric.pi h).dualMetric = .pi fun j => (h j).dualMetric :=
  Metric.ext (funext fun v => congrArg transpose (inv_eq_right_inv (B := tensorMatrixOfFamily fun j => ((h j).gram v)⁻¹)
    ((tensorMatrixOfFamily_mul ..).trans
      (by simp only [fun j => mul_nonsing_inv _ ((h j).posDef v).det_pos.ne'.isUnit, tensorMatrixOfFamily_one]))))

variable [DecidableEq J] [∀ j, Fintype (τ j)] {M : ∀ j, HermitianLattice E (σ j) 𝕜}

theorem HermitianLattice.MapsTo.pi {M' : ∀ j, HermitianLattice E (τ j) 𝕜} {A : ∀ j, Matrix (τ j) (σ j) E}
    (h : ∀ j, (M j).MapsTo (A j) (M' j)) :
    (HermitianLattice.pi M).MapsTo (tensorMatrixOfFamily A) (.pi M') := fun _ => tensorMatrixOfFamily_mulVec_mem h

/-- The norm of a tensor product of maps is at most the product of the norms. -/
theorem HermitianLattice.OpLe.pi [NumberField E] {h' : ∀ j, Metric E (τ j) 𝕜} {A : ∀ j, Matrix (τ j) (σ j) E}
    {c : J → Place E 𝕜 → ℝ} (hc : ∀ j v, 0 ≤ c j v) (h : ∀ j, (M j).OpLe (A j) (h' j) (c j)) :
    (HermitianLattice.pi M).OpLe (tensorMatrixOfFamily A) (.pi h') fun v => ∏ j, c j v := by
  classical
  refine (opLe_iff _ fun v => Finset.prod_nonneg fun j _ => hc j v).2 fun v x hx => ?_
  choose P hP using fun j => ((M j).fiber v).exists_matrix_proj
  have fixed : tensorMatrixOfFamily P *ᵥ atPlace v x = atPlace v x := by
    refine (Submodule.span_le (p := LinearMap.eqLocus (tensorMatrixOfFamily P).mulVecLin .id)).2 ?_
      ((spanAt_span _ v).le (Submodule.subset_span ⟨x, hx, rfl⟩))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (atPlace_tensorOfFamily v z) ((tensorMatrixOfFamily_mulVec_tensorOfFamily P _).trans
      (congrArg tensorOfFamily (funext fun i => (hP i).map_id _ (Submodule.subset_span ⟨_, hz i, rfl⟩))))
  have pull_form {α β : Type} [Fintype α] [Fintype β] (G : Matrix β β 𝕜) (B : Matrix β α 𝕜) (y : α → 𝕜) :
      star y ⬝ᵥ (Bᴴ * G * B) *ᵥ y = star (B *ᵥ y) ⬝ᵥ G *ᵥ B *ᵥ y := by
    simp only [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have nonneg := (le_iff.1 (tensorMatrixOfFamily_mono
    (fun j => ((h' j).posDef v).posSemidef.conjTranspose_mul_mul_same ((A j).map v * P j))
    fun j => (M j).metric.conj_le_smul (P := P j) (c := c j v ^ 2) fun y => ?_)).re_dotProduct_nonneg (atPlace v x)
  · have factor_out : (tensorMatrixOfFamily fun j => c j v ^ 2 • ((P j)ᴴ * (M j).metric.gram v * P j)) =
        ((∏ j, c j v) ^ 2 : ℝ) •
          ((tensorMatrixOfFamily P)ᴴ * (HermitianLattice.pi M).metric.gram v * tensorMatrixOfFamily P) := by
      rw [tensorMatrixOfFamily_conjTranspose, HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily_mul,
        tensorMatrixOfFamily_mul]
      ext; simp [tensorMatrixOfFamily, Finset.prod_mul_distrib, Finset.prod_pow, RCLike.real_smul_eq_coe_mul]
    rw [factor_out, ← tensorMatrixOfFamily_mul, ← tensorMatrixOfFamily_mul, ← tensorMatrixOfFamily_conjTranspose,
      ← tensorMatrixOfFamily_mul, ← tensorMatrixOfFamily_map, sub_mulVec,
      dotProduct_sub, smul_mulVec, dotProduct_smul, pull_form, pull_form, ← mulVec_mulVec, fixed,
      ← atPlace_mulVec] at nonneg
    rw [map_sub, sub_nonneg] at nonneg
    exact nonneg.trans_eq (RCLike.smul_re ..)
  · rw [← mulVec_mulVec]
    exact ((M j).opLe_iff_fiber (hc j)).1 (h j) v _ ((hP j).map_mem y)

/-- A tensor product of saturated submodules is saturated. -/
theorem HermitianLattice.isSat_pi [NumberField E] (W : ∀ j, (M j).Saturated) :
    (HermitianLattice.pi M).IsSaturated (tensorSpanOfFamily fun j => (W j).1) := by
  choose P maps fixes using fun j => (W j).exists_proj
  exact ⟨multiSpan_mono fun j => (W j).2.le, fun x hx hs =>
    tensorMatrixOfFamily_mulVec_eq_self fixes ((span_tensorSpanOfFamily E _).le hs) ▸ tensorMatrixOfFamily_mulVec_mem
      maps hx⟩

namespace HermitianLattice

/-- The first factor split off. -/
theorem reindex_pi_succ {n : ℕ} {σ : Fin (n + 1) → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    (M : ∀ j, HermitianLattice E (σ j) 𝕜) :
    ((M 0).tensor (.pi fun j : Fin n => M j.succ)).reindex (Fin.consEquiv σ) = .pi M := by
  refine HermitianLattice.ext
    (Submodule.ext fun y => (mem_reindex _).trans
      (mem_tensorSpanOfFamily_succ (X := fun j => (M j).carrierModule)).symm) ?_
  exact Metric.ext (funext fun v => Matrix.ext fun a b =>
    (Fin.prod_univ_succ fun j => (M j).metric.gram v (a j) (b j)).symm)

omit [DecidableEq J] in
/-- The factors in another order. -/
theorem reindex_pi_congr {I : Type} [Fintype I] (e : I ≃ J) (M : ∀ j, HermitianLattice E (σ j) 𝕜) :
    (HermitianLattice.pi fun i => M (e i)).reindex (e.piCongrLeft σ) = .pi M := by
  refine HermitianLattice.ext
    (Submodule.ext fun y => (mem_reindex _).trans (mem_tensorSpanOfFamily_congr (X := fun j => (M j).carrierModule)
      e).symm) ?_
  exact Metric.ext (funext fun v => Matrix.ext fun a b => e.prod_comp fun j => (M j).metric.gram v (a j) (b j))

variable [NumberField E]

/-- The empty tensor product is `𝓞`. -/
theorem pi_of_isEmpty [IsEmpty J] [∀ j, DecidableEq (σ j)] (M : ∀ j, HermitianLattice E (σ j) 𝕜) :
    HermitianLattice.pi M = free .std := by
  have b : IsPseudoBasis (HermitianLattice.pi M).carrierModule _ _ :=
    .pi (τ := fun _ => Unit) (𝔟 := isEmptyElim) (e := isEmptyElim) isEmptyElim
  refine HermitianLattice.ext (b.eq.trans (Submodule.ext fun x => ?_))
    (Metric.ext (funext fun v => Matrix.ext fun a b => ?_))
  · simp [free, ofIdeals, mem_directSumOfIdeals, mem_idealLine, tensorOfFamily, funext_iff, Unique.forall_iff]
  · simp [HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily, free, ofIdeals, Metric.std, Subsingleton.elim a b]

/-- Induction on the number of factors of a tensor product. -/
theorem pi_induction [∀ j, DecidableEq (σ j)]
    {P : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], HermitianLattice E ι 𝕜 → ℝ → Prop}
    (reindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
      {M : HermitianLattice E ι 𝕜} {t}, P M t → P (M.reindex e) t)
    (free : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι], P (free .std : HermitianLattice E ι 𝕜) 0)
    (tensor : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {M : HermitianLattice E ι 𝕜}
      {M' : HermitianLattice E κ 𝕜} {t t'}, P M t → P M' t' → P (M.tensor M') (t + t'))
    {t : J → ℝ} (h : ∀ j, P (M j) (t j)) : P (HermitianLattice.pi M) (∑ j, t j) := by
  have fin (n) {σ : Fin n → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)] {M : ∀ j, HermitianLattice E (σ j) 𝕜}
      {t : Fin n → ℝ} (h : ∀ j, P (M j) (t j)) : P (HermitianLattice.pi M) (∑ j, t j) := by
    induction n with
    | zero =>
      rw [pi_of_isEmpty, Fin.sum_univ_zero]
      exact free
    | succ n ih =>
      rw [← reindex_pi_succ, Fin.sum_univ_succ]
      exact reindex _ (tensor (h 0) (ih fun j => h j.succ))
  rw [← reindex_pi_congr (Fintype.equivFin J).symm, ← (Fintype.equivFin J).symm.sum_comp]
  exact reindex _ (fin _ fun i => h _)

end HermitianLattice

end QL
