/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Trace.Forms
import QL.Gauss.Form.Basic
public import QL.Prob.Pmf.Pi
import QL.LinAlg.Positive.Factor
public import QLStatement.Base.Lattice.Form
import QL.NumberField.Real.Span
import QL.LinAlg.Matrix.Inverse

/-! # The space `V` with `⟨·,·⟩_ω` and `‖·‖_V`; random coefficients (Section 29.4): the statement, coordinates -/

public section

namespace QL.NumberFields

open Module Real Matrix
open scoped RealInnerProductSpace

variable {K : Type} [Field K] [NumberField K] {ω : Conjugation K → RealAlgebra K}

section
variable (ω) (c : Conjugation K) (Λ : Submodule ℤ K) (s : ℝ)

/-- `D_(Λ^*,s,u)` with respect to `⟨·,·⟩_c`. -/
@[expose] noncomputable def lawAt (u : RealAlgebra K) : PMF (RealAlgebra K) :=
  (gaussianLaw fun y : dualAt ω c Λ => innAt ω c (y - u) (y - u) / s ^ 2).map (↑)

/-- `ρ_(1/s)(Λ ∖ 0)` with respect to `⟨·,·⟩_c`. -/
@[expose]
noncomputable def massAt : ℝ := gaussianSum fun x : {x : Λ // x ≠ 0} => s ^ 2 * innAt ω c (ι₀ (x.1 : K)) (ι₀ (x.1 : K))

end

/-- The property of the constant `C₂` in Lemma 29.11, for the field `K`. -/
@[expose] def Deviation (K : Type) [Field K] [NumberField K] (C₂ : ℝ) : Prop :=
  ∀ ω : Conjugation K → RealAlgebra K,
    IsOmega ω → ∀ s : ℝ, 0 < s → ∀ (Λ : Conjugation K → Submodule ℤ K) (u : Conjugation K → RealAlgebra K),
    (∀ c : Conjugation K, c.IsLattice (Λ c)) → InV u → ∑ c, massAt ω c (Λ c) s ≤ 1 / 100 →
    15 / 16 ≤ (PMF.pi fun c => lawAt ω c (Λ c) s (u c)).prob {y | ∀ x,
      |form (fun c => iota ω c (y c)) x x - form (fun c => iota ω c (u c)) x x| ≤
        C₂ * s * √(conjugationCount K + logb 2 (2 * finrank ℚ K)) * ‖x‖ ^ 2}

/-- A lattice in `K^c` has a basis. -/
theorem Conjugation.IsLattice.exists_basis {c : Conjugation K} {Λ : Submodule ℤ K} (h : c.IsLattice Λ) :
    ∃ (m : ℕ) (e : Fin m → K), LinearIndependent ℚ e ∧ Submodule.span ℚ (Set.range e) = c.fix.toSubmodule ∧
      Submodule.span ℤ (Set.range e) = Λ := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 h.fg
  let b := Module.finBasis ℤ Λ
  have e : Submodule.span ℤ (Set.range (Λ.subtype ∘ b)) = Λ := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  exact ⟨_, _, (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' Λ.subtype Λ.ker_subtype),
    by rw [← Submodule.span_span_of_tower ℤ, e, h.span], e⟩

/-- `V` as a Euclidean space, with the inner product `⟨·,·⟩_ω` that induces `‖·‖_ω`. -/
@[expose] def VAt (_ : IsOmega ω) : Type := ∀ c : Conjugation K, c.fixR

namespace VAt

variable {h : IsOmega ω}

noncomputable instance : AddCommGroup (VAt h) := inferInstanceAs (AddCommGroup (∀ c : Conjugation K, c.fixR))

noncomputable instance : Module ℝ (VAt h) := inferInstanceAs (Module ℝ (∀ c : Conjugation K, c.fixR))

instance : FiniteDimensional ℝ (VAt h) := inferInstanceAs (FiniteDimensional ℝ (∀ c : Conjugation K, c.fixR))

/-- The family `(y_c)_c`. -/
@[expose] noncomputable def val : VAt h →ₗ[ℝ] Conjugation K → RealAlgebra K := .pi fun c => c.fixR.subtype ∘ₗ .proj c

theorem inV (y : VAt h) : InV y.val := fun c => (y c).2

theorem val_injective : Function.Injective (val (h := h)) := fun _ _ e => funext fun c => Subtype.ext (congrFun e c)

theorem exists_val (h : IsOmega ω) {y} (hy : InV y) : ∃ v : VAt h, v.val = y := ⟨fun c => ⟨_, hy c⟩, rfl⟩

variable [GaloisOverReal K]

/-- The inner product `⟨y, z⟩_ω = ∑_c ⟨y_c, z_c⟩_c`. -/
@[expose, instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ (VAt h) where
  inner y z := ∑ c, innAt ω c (y.val c) (z.val c)
  conj_inner_symm y z := Finset.sum_congr rfl fun c _ => innAt_comm c h.inV _ _
  re_inner_nonneg y := Finset.sum_nonneg fun c _ => h.innAt_nonneg c _
  add_left x y z := by simp [Finset.sum_add_distrib]
  smul_left x y r := by simp [Finset.mul_sum]
  definite y hy := by
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => h.innAt_nonneg c _).1 hy
    exact val_injective (funext fun c => by_contra fun h0 => (h.innAt_pos c h0).ne' (each c (Finset.mem_univ _)))

noncomputable instance : NormedAddCommGroup (VAt h) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ core

noncomputable instance : InnerProductSpace ℝ (VAt h) := .ofCore core.toCore

noncomputable instance : MeasurableSpace (VAt h) := borel _

instance : BorelSpace (VAt h) := ⟨rfl⟩

theorem inner_eq (y z : VAt h) : ⟪y, z⟫ = ∑ c, innAt ω c (y.val c) (z.val c) := rfl

theorem norm_sq (y : VAt h) : ‖y‖ ^ 2 = omegaSq ω y.val := (real_inner_self_eq_norm_sq y).symm

end VAt

variable [GaloisOverReal K]

/-- `V` with the norm `‖·‖_V`: the case `ω = 𝟏`. -/
abbrev VNorm (K : Type) [Field K] [NumberField K] [GaloisOverReal K] : Type := VAt (isOmega_ind (K := K))

theorem VNorm.norm_sq (θ : VNorm K) : ‖θ‖ ^ 2 = vsq θ.val :=
  (VAt.norm_sq θ).trans <| Finset.sum_congr rfl fun c _ => by rw [innAt_apply, form_ind_self]

/-- The map `ι` from `V` with `‖·‖_ω` to `V` with `‖·‖_V`. -/
@[expose] noncomputable def iotaV (h : IsOmega ω) : VAt h →ₗ[ℝ] VNorm K :=
  .pi fun c => (iota ω c ∘ₗ .proj c ∘ₗ VAt.val).codRestrict _ fun _ => iota_mem ω c _

theorem val_iotaV (h : IsOmega ω) (y : VAt h) : (iotaV h y).val = fun c => iota ω c (y.val c) := rfl

/-! ## Coordinates -/

variable {c : Conjugation K} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → K} {s : ℝ}

/-- The Gram matrix of `⟨·,·⟩_c` on a family `e`. -/
noncomputable abbrev gramAt (ω : Conjugation K → RealAlgebra K) (c : Conjugation K) (e : ι → K) : Matrix ι ι ℝ :=
  gramOn (innAt ω c) fun i => ι₀ (e i)

/-- The element of `K^c_ℝ` whose products with the `e i` are the numbers `z i`. -/
@[expose] noncomputable def ofProducts (ω : Conjugation K → RealAlgebra K) (c : Conjugation K) (e : ι → K) :
    (ι → ℝ) →ₗ[ℝ] RealAlgebra K :=
  Fintype.linearCombination ℝ (fun j => ι₀ (e j)) ∘ₗ (gramAt ω c e)⁻¹.mulVecLin

variable (h : IsOmega ω) (li : LinearIndependent ℚ e)
include h li

omit [DecidableEq ι] in
theorem posDef_gramAt : (gramAt ω c e).PosDef :=
  posDef_gramOn (fun _ _ => innAt_comm c h.inV _ _) (linearIndependent_emb.2 li) fun _ _ => h.innAt_pos c

theorem innAt_ofProducts (z : ι → ℝ) (i) : innAt ω c (ofProducts ω c e z) (ι₀ (e i)) = z i := by
  have := congrFun (gramOn_mulVec (innAt ω c) (fun i => ι₀ (e i)) ((gramAt ω c e)⁻¹ *ᵥ z)) i
  rw [mulVec_inv_cancel _ (posDef_gramAt h li).isUnit_det] at this
  exact (innAt_comm c h.inV _ _).trans this.symm

theorem massAt_eq (hs : 0 < s) :
    massAt ω c (Submodule.span ℤ (Set.range e)) s = formMass (s ^ 2 • gramAt ω c e) 0 - 1 := by
  let b := Basis.span ((LinearIndependent.iff_fractionRing ℤ ℚ).2 li)
  rw [formMass_zero_sub_one ((posDef_gramAt h li).smul (by positivity)), massAt,
    ← gaussianSum_equiv (b.equivFun.symm.toEquiv.subtypeEquiv (p := (· ≠ 0)) fun z =>
      b.equivFun.symm.map_ne_zero_iff.symm)]
  refine congrArg _ (funext fun z => ?_)
  simp [map_smul, quad_gramOn, b, Int.cast_smul_eq_zsmul, -map_sum, map_sum (algebraMap K (RealAlgebra K))]

variable (sp : Submodule.span ℚ (Set.range e) = c.fix.toSubmodule)
include sp

omit h li [GaloisOverReal K] in
theorem ofProducts_mem (z : ι → ℝ) : ofProducts ω c e z ∈ c.fixR :=
  (c.span_emb_fix sp).le ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩)

/-- An element of `K^c_ℝ` is determined by its products with a basis. -/
theorem ofProducts_innAt {u : RealAlgebra K} (hu : u ∈ c.fixR) :
    ofProducts ω c e (fun i => innAt ω c u (ι₀ (e i))) = u := by
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((c.span_emb_fix sp).ge hu)
  rw [show (fun i => innAt ω c (∑ j, x j • ι₀ (e j)) (ι₀ (e i))) = gramAt ω c e *ᵥ x from funext fun i => by
    rw [innAt_comm c h.inV, gramAt, gramOn_mulVec, dualCoords_apply]]
  simp [ofProducts, nonsing_inv_mul _ (posDef_gramAt h li).isUnit_det, Fintype.linearCombination_apply]

/-- Integers are the products of an element of `Λ^*`. -/
theorem ofProducts_mem_dualAt (z : ι → ℤ) :
    (ofProducts ω c e fun i => z i) ∈ dualAt ω c (Submodule.span ℤ (Set.range e)) :=
  ⟨ofProducts_mem sp _, fun x hx => by
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    exact ⟨n ⬝ᵥ z, by simp only [map_sum, map_zsmul, innAt_ofProducts h li]; simp [dotProduct]⟩⟩

/-- `D_(Λ^*,s,u)`, with an element of `Λ^*` represented by its products with a basis of `Λ`. -/
theorem lawAt_eq (hs : 0 < s) {u : RealAlgebra K} (hu : u ∈ c.fixR) : lawAt ω c (Submodule.span ℤ (Set.range e)) s u =
    (dualLaw (s ^ 2 • gramAt ω c e) fun i => innAt ω c u (ι₀ (e i))).map fun z => ofProducts ω c e fun i => z i := by
  let g (z : ι → ℤ) : dualAt ω c (Submodule.span ℤ (Set.range e)) :=
    ⟨ofProducts ω c e fun i => z i, ofProducts_mem_dualAt h li sp z⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hz => funext fun i => Int.cast_injective (α := ℝ) ?_, fun y => ?_⟩
    · rw [← innAt_ofProducts (c := c) h li fun i => z i, ← innAt_ofProducts (c := c) h li fun i => z' i]
      exact congrArg (fun y => innAt ω c y (ι₀ (e i))) (congrArg Subtype.val hz)
    · choose z hz using fun i => y.2.2 (e i) (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨z, Subtype.ext (by simpa only [hz] using ofProducts_innAt h li sp y.2.1)⟩
  have hq : (fun z => innAt ω c (g z - u) (g z - u) / s ^ 2) =
      fun z : ι → ℤ => quad (s ^ 2 • gramAt ω c e)⁻¹ fun i => z i - innAt ω c u (ι₀ (e i)) := by
    ext z
    have e' : g z - u = ofProducts ω c e fun i => z i - innAt ω c u (ι₀ (e i)) := by
      conv_lhs => rw [← ofProducts_innAt h li sp hu, ← map_sub]
      rfl
    rw [Matrix.inv_smul_of_ne (by positivity), map_smul, Pi.smul_apply, div_eq_inv_mul, e']
    refine congrArg _ ((quad_gramOn ..).symm.trans ?_)
    rw [mulVecLin_apply, quad_apply, mulVec_inv_cancel _ (posDef_gramAt h li).isUnit_det, dotProduct_comm]
    rfl
  rw [lawAt, ← gaussianLaw_map_equiv (Equiv.ofBijective g hg), PMF.map_comp]
  · exact congrArg (PMF.map _ <| gaussianLaw ·) hq
  · rw [← gaussSummable_equiv (Equiv.ofBijective g hg)]
    exact hq ▸ gaussSummable_form ((posDef_gramAt h li).smul (by positivity)).inv _

end QL.NumberFields
