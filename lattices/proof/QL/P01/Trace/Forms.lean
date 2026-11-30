/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Algebra.Module.LinearMap.Rat
import QL.NumberField.Ideal.Iso
import QL.NumberField.Real.Span

/-! # Sums of Hermitian scaled trace forms; a rational inner product (Definitions 29.6, 29.9, Lemmas 29.7, 29.8(a),
29.10, Remark 29.12) -/

public section

namespace QL.NumberFields

open Module Matrix RealAlgebra
open scoped Matrix.Norms.L2Operator

variable {K : Type} [Field K] [NumberField K] {θ ω : Conjugation K → RealAlgebra K} {c : Conjugation K}
  {Λ : Submodule ℤ K} {η : ℝ}

/-- PAPER. Text after Definition 29.6: `𝔳` contains a rational number `r ≠ 0`, hence `𝔳 ∩ K^c ⊇ r 𝓞_(K^c)`. -/
theorem Conjugation.exists_smul_mem_cut {K : Type} [Field K] [NumberField K] (c : Conjugation K)
    {I : FractionalIdealOf K} (hI : I ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ (r : K) ∈ I ∧ ∀ x ∈ c.fix, IsIntegral ℤ x → r • x ∈ c.cut I := by
  obtain ⟨n, hn, mem⟩ := exists_zsmul_mem hI 1
  refine ⟨n, mod_cast hn, by simpa using mem, fun x hx integral => ⟨?_, c.fix.toSubmodule.smul_mem _ hx⟩⟩
  have product : x * (n • 1) ∈ I := Submodule.smul_mem _ (⟨x, integral⟩ : NumberField.RingOfIntegers K) mem
  simpa [Int.cast_smul_eq_zsmul, mul_comm] using product

/-- PAPER. Text after Definition 29.6: `𝔳 ∩ K^c` is a lattice in `K^c`. -/
theorem Conjugation.isLattice_cut {K : Type} [Field K] [NumberField K] (c : Conjugation K) {I : FractionalIdealOf K}
    (hI : I ≠ 0) :
    c.IsLattice (c.cut I) := by
  refine ⟨(fg_grp I).of_le inf_le_left, le_antisymm (Submodule.span_le.2 fun _ h => h.2) fun x hx => ?_⟩
  obtain ⟨r, hr, -, mem⟩ := c.exists_smul_mem_cut hI
  obtain ⟨n, hn, integral⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ x)).exists_integral_multiple
  have multiple : (r * n) • x ∈ Submodule.span ℚ (c.cut I : Set K) := by
    rw [mul_smul, Int.cast_smul_eq_zsmul]
    exact Submodule.subset_span (mem _ (zsmul_mem hx n) integral)
  exact (Submodule.smul_mem_iff _ (mul_ne_zero hr (mod_cast hn))).1 multiple

theorem Conjugation.IsLattice.emb_mem (h : c.IsLattice Λ) {x} (hx : x ∈ Λ) : ι₀ x ∈ c.fixR :=
  c.emb_mem_fixR.2 (h.span.le (Submodule.subset_span hx))

/-- `θ ∈ V = ⨁_c K^c_ℝ`. -/
@[expose] def InV (θ : Conjugation K → RealAlgebra K) : Prop := ∀ c, θ c ∈ c.fixR

/-- `b_θ(x, y) = ∑_c Tr(θ_c x c(y))`, linear in `θ`, `x` and `y`. -/
@[expose] noncomputable def form : (Conjugation K → RealAlgebra K) →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun θ x => ∑ c, realTrace ∘ₗ .mulLeft ℝ (θ c * x) ∘ₗ (act c.1).toLinearMap)
    (fun _ _ _ => by ext; simp [add_mul, mul_assoc, Finset.sum_add_distrib])
    (fun _ _ _ => by ext; simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ => by ext; simp [add_mul, mul_add, mul_assoc, Finset.sum_add_distrib])
    fun _ _ _ => by ext; simp [mul_assoc, Finset.mul_sum]

theorem form_apply (θ : Conjugation K → RealAlgebra K) (x y) : form θ x y = ∑ c, realTrace (θ c * x * act c.1 y) := by
  simp [form, mul_assoc]

theorem traceSum_eq (θ : Conjugation K → RealAlgebra K) (x y) : traceSum θ x y = form θ x y := by
  simp [traceSum, form_apply, ofReal_realTrace]

open Classical in
/-- The matrix `H_θ`. -/
@[expose] noncomputable def hermMat (θ : Conjugation K → RealAlgebra K) : Matrix (K →+* ℂ) (K →+* ℂ) ℂ :=
  .of fun ρ σ => ∑ c, if c.perm σ = ρ then (θ c).ev σ else 0

/-- A family of elements of `K` as a family in `K_ℝ`. -/
noncomputable abbrev embV (θ : Conjugation K → K) : Conjugation K → RealAlgebra K := fun c => ι₀ (θ c)

theorem inV_embV {θ : Conjugation K → K} : InV (embV θ) ↔ ∀ c, θ c ∈ c.fix := forall_congr' fun c => c.emb_mem_fixR

theorem inV_ind : InV (K := K) Conjugation.ind := Conjugation.ind_mem

@[simp] theorem form_embV (θ : Conjugation K → K) (x y : K) : form (embV θ) (ι₀ x) (ι₀ y) = traceForm θ x y := by
  simp [form_apply, traceForm, ← map_mul]

/-- The form `(x, y) ↦ θ x c(y)` is Hermitian with respect to `c`. -/
private theorem Conjugation.hermitian {t : RealAlgebra K} (ht : t ∈ c.fixR) (x y : RealAlgebra K) :
    act c.1 (t * x * act c.1 y) = t * y * act c.1 x := by
  rw [map_mul, map_mul, c.mem_fixR.1 ht, c.act_act, mul_right_comm]

/-- PAPER. Text after Definition 29.6: the form `h(x, y) = θ x c(y)` is Hermitian with respect to `c`, that is,
`c(h(x, y)) = h(y, x)`; here by components. -/
theorem Conjugation.hermitian_ev {K : Type} [Field K] [NumberField K] {c : Conjugation K} {t : RealAlgebra K}
    (ht : c.Fixes t) (x y : RealAlgebra K) :
    let h (x y : RealAlgebra K) (σ : K →+* ℂ) : ℂ := t.ev σ * x.ev σ * y.ev (σ.comp c.1)
    ∀ σ, h x y (σ.comp c.1) = h y x σ := fun σ => by
  simpa only [ev_mul, ev_map] using congrArg (·.ev σ) (Conjugation.hermitian (c.fixes_iff.1 ht) x y)

/-- PAPER. Text after Definition 29.6: for an invertible `t ∈ K^c_ℝ` a fractional ideal with the form `Tr(t x c(y))` is
an ideal lattice. -/
theorem Conjugation.isIdealLattice {K : Type} [Field K] [NumberField K] {c : Conjugation K} {t : RealAlgebra K}
    (ht : c.Fixes t) (unit : IsUnit t) {I : FractionalIdealOf K} (hI : I ≠ 0) :
    ∃ b : RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ,
      (∀ x y, (b x y : ℂ) = ∑ σ, t.ev σ * x.ev σ * y.ev (σ.comp c.1)) ∧ c.IsIdealLattice I b := by
  classical
  have value (x y) : form (Pi.single c t) x y = realTrace (t * x * act c.1 y) := by
    rw [form_apply, Finset.sum_eq_single c (fun _ _ ne => by simp [ne]) (by simp), Pi.single_eq_same]
  refine ⟨form (Pi.single c t), fun x y => by simp [value, ofReal_realTrace], hI, fun x y => ?_, fun x zero => ?_,
    fun l x _ y _ => by simp [value, mul_assoc, mul_left_comm]⟩
  · rw [value, value, ← realTrace_map c.1, Conjugation.hermitian (c.fixes_iff.1 ht)]
  · have norm_zero : realTrace (t * x * act c.1 (act c.1 (star (t * x)))) = 0 := value .. ▸ zero _
    rwa [c.act_act, ← inner_eq_realTrace, inner_self_eq_zero, unit.mul_right_eq_zero] at norm_zero

/-- Proof of 29.7 (a): `b_θ` is symmetric. -/
theorem form_comm (hθ : InV θ) (x y) : form θ x y = form θ y x := by
  simp only [form_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [← realTrace_map c.1, Conjugation.hermitian (hθ c)]

theorem traceForm_comm {θ : Conjugation K → K} (hθ : InV (embV θ)) (x y) : traceForm θ x y = traceForm θ y x := by
  simpa using form_comm hθ (ι₀ x) (ι₀ y)

private theorem form_self (θ : Conjugation K → RealAlgebra K) (x) :
    (form θ x x : ℂ) = star x.ev ⬝ᵥ hermMat θ *ᵥ x.ev := by
  simp only [form_apply, Complex.ofReal_sum, ofReal_realTrace, dotProduct, mulVec, hermMat, of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun ρ σ => ∑ c : Conjugation K, _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by
    rw [Finset.sum_eq_single (c.perm σ) (fun _ _ h => by simp [h.symm]) (by simp)]
    simp [Conjugation.perm, mul_comm, mul_left_comm]

/-- Proof of 29.7 (b): a matrix with at most one nonzero entry in each row and each column. -/
private theorem norm_monomial {ι : Type} [Fintype ι] [DecidableEq ι] {π : ι → ι} (hπ : π.Injective) (t : ι → ℂ) :
    ‖(.of fun ρ σ => if π σ = ρ then t σ else 0 : Matrix ι ι ℂ)‖ = ‖t‖ := by
  rw [← mul_self_inj (norm_nonneg _) (norm_nonneg _), ← l2_opNorm_conjTranspose_mul_self,
    ← CStarRing.norm_star_mul_self, ← l2_opNorm_diagonal]
  congr 1
  ext σ σ'
  rw [mul_apply, Finset.sum_eq_single (π σ') (fun _ _ h => by simp [h.symm]) (by simp), diagonal_apply]
  by_cases e : σ = σ' <;> simp [e, hπ.eq_iff]

open Classical in
/-- `|x̄ᵀ H x| ≤ ‖H‖ ‖x‖²`; used for the summands of `H_θ` and for `H_θ` itself. -/
theorem norm_quad_le (H : Matrix (K →+* ℂ) (K →+* ℂ) ℂ) (x : RealAlgebra K) :
    ‖star x.ev ⬝ᵥ H *ᵥ x.ev‖ ≤ ‖H‖ * ‖x‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x.ev : EuclideanSpace ℂ _) (WithLp.toLp 2 (H *ᵥ x.ev))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec (WithLp.toLp 2 x.ev)) (norm_nonneg _)).trans_eq ?_)
  rw [mul_left_comm, ← sq, EuclideanSpace.norm_sq_eq, norm_sq_eq_sum_ev]

/-- `|θ_(c,σ)|² ≤ ‖θ‖_V²`; by components `norm_ev_le` (Remark 29.12). -/
theorem norm_sq_le_vsq (hθ : InV θ) (c σ) : ‖(θ c).ev σ‖ ^ 2 ≤ vsq θ := by
  classical
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => ‖θ c‖ ^ 2 / c.deg) (fun c _ => by positivity)
    (Finset.mem_univ c))
  rw [le_div_iff₀ (Nat.cast_pos.2 c.deg_pos), c.deg_eq, norm_sq_eq_sum_ev]
  split_ifs with hc
  · simpa using Finset.single_le_sum (f := fun σ => ‖(θ c).ev σ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  have hne : σ.comp c.1 ≠ σ := fun e => hc (AlgEquiv.ext fun x => σ.injective (RingHom.congr_fun e x))
  have := Finset.sum_le_univ_sum_of_nonneg (s := {σ.comp c.1, σ}) fun σ => sq_nonneg ‖(θ c).ev σ‖
  rw [Finset.sum_pair hne, Conjugation.ev_comp_of_mem (hθ c)] at this
  exact le_trans (by push_cast; linarith) this

/-- Proof of 29.7 (c): `z = Tr_(K/K^c)(x c(y)) ∈ 𝔪 c(𝔪) ∩ K^c`. -/
private theorem trace_mem_cut {𝔪 : FractionalIdealOf K} (c : Conjugation K) {x y} (hx : x ∈ 𝔪) (hy : y ∈ 𝔪) :
    (Algebra.trace c.fix K (x * c.1 y) : K) ∈ c.cut (𝔪 * mapIdeal c.1 𝔪) := by
  have mem {x y} (hx : x ∈ 𝔪) (hy : y ∈ 𝔪) : x * c.1 y ∈ 𝔪 * mapIdeal c.1 𝔪 :=
    FractionalIdeal.mul_mem_mul hx (mem_mapIdeal.2 (by simpa))
  refine ⟨?_, SetLike.coe_mem _⟩
  rw [show (Algebra.trace c.fix K (x * c.1 y) : K) = _ from trace_eq_sum_automorphisms (K := c.fix) (x * c.1 y)]
  refine Submodule.sum_mem (𝔪 * mapIdeal c.1 𝔪 : FractionalIdealOf K).1 fun τ _ => ?_
  obtain h | h := c.aut_cases τ <;> rw [h]
  · exact mem hx hy
  · rw [map_mul, c.apply_apply, mul_comm _ y]
    exact mem hy hx

/-- Proof of 29.7 (c): `Tr(θ_c w) = Tr_c(θ_c z)` for `z = Tr_(K/K^c)(w)`. -/
private theorem trace_eq_tr (c : Conjugation K) {t : K} (ht : t ∈ c.fix) (w : K) :
    (Algebra.trace ℚ K (t * w) : ℝ) = c.tr (ι₀ (t * Algebra.trace c.fix K w)) := by
  rw [← Algebra.trace_trace (S := c.fix), show t * w = (⟨t, ht⟩ : c.fix) • w from rfl, map_smul, ← c.tr_emb]
  rfl

/-- PAPER. Lemma 29.7 (c). -/
theorem trace_form {K : Type} [Field K] [NumberField K] {𝔪 : FractionalIdealOf K} {θ : Conjugation K → K}
    (hθ : ∀ c, θ c ∈ c.traceDual (c.cut (𝔪 * mapIdeal c.1 𝔪))) :
    ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∃ z : ℤ, traceForm θ x y = z := by
  intro x hx y hy
  have (c : Conjugation K) : ∃ z : ℤ, Algebra.trace ℚ K (θ c * x * c.1 y) = z :=
    ((hθ c).2 _ (trace_mem_cut c hx hy)).imp fun z hz => by
      rw [← trace_eq_tr c (hθ c).1, ← mul_assoc] at hz
      exact_mod_cast hz
  choose z hz using this
  exact ⟨∑ c, z c, by simp [traceForm, hz]⟩

/-- PAPER. Text after Lemma 29.7, [BF02, Proposition 6]: for `k = 1` the form `b_θ` is integral on `𝔪` if and only if
`θ_c 𝔪 c(𝔪)` lies in the codifferent; `θ_c` need not be invertible. -/
theorem integral_iff_of_unique {K : Type} [Field K] [NumberField K] (hk : conjugationCount K = 1) (c : Conjugation K)
    {𝔪 : FractionalIdealOf K} (θ : Conjugation K → RealAlgebra K) :
    (∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∃ z : ℤ, traceSum θ (ι₀ x) (ι₀ y) = z) ↔
      ∀ w ∈ 𝔪 * mapIdeal c.1 𝔪, θ c * ι₀ w ∈ lat (codifferent K) := by
  have : Subsingleton (Conjugation K) := (Nat.card_eq_one_iff_unique.1 hk).1
  simp only [traceSum_eq, ← Complex.ofReal_intCast, Complex.ofReal_inj, form_apply, Fintype.sum_subsingleton _ c,
    ← vee_one]
  refine ⟨fun integral w hw => ?_, fun inside x hx y hy => ?_⟩
  · refine FractionalIdeal.mul_induction_on hw (fun a ha b hb => ?_) fun a b ha hb => ?_
    · refine (mem_lat_vee one_ne_zero).2 fun y hy => ?_
      obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hy
      have multiple : algebraMap _ K o * a ∈ 𝔪 := Submodule.smul_mem _ o ha
      simpa [mul_comm, mul_left_comm, mul_assoc] using integral _ multiple _ (mem_mapIdeal.1 hb)
    · rw [map_add, mul_add]
      exact add_mem ha hb
  · have product : x * c.1 y ∈ 𝔪 * mapIdeal c.1 𝔪 := FractionalIdeal.mul_mem_mul hx (mem_mapIdeal.2 (by simpa))
    simpa [mul_assoc] using (mem_lat_vee one_ne_zero).1 (inside _ product) 1 (FractionalIdeal.one_mem_one _)

/-- `ω ∈ V` and `|ω_(c,σ) - 𝟏_(c,σ)| ≤ η`. -/
structure NearOne (η : ℝ) (ω : Conjugation K → RealAlgebra K) : Prop where
  inV : InV ω
  near : ∀ c σ, ‖(ω c).ev σ - c.ind.ev σ‖ ≤ η

/-- What Definition 29.9 needs of `ω`. -/
abbrev IsOmega (ω : Conjugation K → RealAlgebra K) : Prop := NearOne (1 / (8 * conjugationCount K)) ω

theorem NearOne.nonneg (h : NearOne η ω) (c : Conjugation K) : 0 ≤ η :=
  (norm_nonneg _).trans (h.near c (Classical.arbitrary _))

section
variable (ω c)

/-- Definition 29.9 in the library: `⟨x, y⟩_c` for any family `ω`; further `omegaSq`, `dualAt`, `iota`, `iotaK`. -/
@[expose] noncomputable def innAt : RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ := (c.deg : ℝ)⁻¹ • form ω

theorem innAt_apply (x y) : innAt ω c x y = form ω x y / c.deg := (div_eq_inv_mul ..).symm

variable {ω} in
theorem innAt_comm (h : InV ω) (x y) : innAt ω c x y = innAt ω c y x := congrArg (_ * ·) (form_comm h ..)

/-- `‖y‖_ω²`. -/
@[expose] noncomputable def omegaSq (y : Conjugation K → RealAlgebra K) : ℝ := ∑ c, innAt ω c (y c) (y c)

/-- The dual lattice `Λ^*` with respect to `⟨·,·⟩_c`. -/
@[expose] def dualAt (Λ : Submodule ℤ K) : Submodule ℤ (RealAlgebra K) where
  carrier := {y | y ∈ c.fixR ∧ ∀ x ∈ Λ, ∃ z : ℤ, innAt ω c y (ι₀ x) = z}
  zero_mem' := ⟨zero_mem _, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' hy hz := ⟨add_mem hy.1 hz.1, fun x hx =>
    (hy.2 x hx).elim fun m hm => (hz.2 x hx).elim fun n hn => ⟨m + n, by simp [hm, hn]⟩⟩
  smul_mem' n _ hy := ⟨zsmul_mem hy.1 n, fun x hx => (hy.2 x hx).elim fun m hm => ⟨n * m, by rw [map_zsmul]; simp [hm]⟩⟩

/-- The dual lattice of a fractional ideal with respect to `b_ω`. -/
@[expose] def dualForm (I : FractionalIdealOf K) : Set (RealAlgebra K) := {y | ∀ x ∈ I, ∃ z : ℤ, form ω y (ι₀ x) = z}

/-- The map `ι_K`. -/
@[expose] noncomputable def iotaK : RealAlgebra K →ₗ[ℝ] RealAlgebra K :=
  ∑ c : Conjugation K, .mulLeft ℝ (ω c) ∘ₗ (act c.1).toLinearMap

/-- The map `ι_c`. -/
@[expose] noncomputable def iota : RealAlgebra K →ₗ[ℝ] RealAlgebra K :=
  (1 / 2 : ℝ) • (.id + (act c.1).toLinearMap) ∘ₗ iotaK ω

end

/-- PAPER. Text after Definition 29.9: `⟨·,·⟩_c` takes rational values on `K^c`, here even on `K`, if the `ω_c` lie in
`K`. -/
theorem innAt_rat {K : Type} [Field K] [NumberField K] (ω : Conjugation K → K) (c : Conjugation K) (x y : K) :
    ∃ q : ℚ, traceSum (fun c => ι₀ (ω c)) (ι₀ x) (ι₀ y) / c.deg = q :=
  ⟨traceForm ω x y / c.deg, by simp [traceSum_eq]⟩

theorem trR_iotaK (h : InV ω) (y x) : realTrace (iotaK ω y * x) = form ω y x := by
  simp [form_comm h y, form_apply, iotaK, Finset.sum_mul, mul_right_comm]

theorem iota_mem (ω : Conjugation K → RealAlgebra K) (c : Conjugation K) (y) : iota ω c y ∈ c.fixR := by
  simp [Conjugation.mem_fixR, iota, add_comm]

/-- Against an element of `K^c_ℝ`, `x` and `(x + c x) / 2` have the same trace. -/
private theorem trR_half {z} (hz : z ∈ c.fixR) (x) :
    realTrace ((1 / 2 : ℝ) • (x + act c.1 x) * z) = realTrace (x * z) := by
  simp only [smul_mul_assoc, add_mul, map_smul, map_add, c.trR_act_mul, c.mem_fixR.1 hz, smul_eq_mul]
  ring

private theorem trR_iota (h : InV ω) (y) {x} (hx : x ∈ c.fixR) : realTrace (iota ω c y * x) = form ω y x :=
  (trR_half hx _).trans (trR_iotaK h ..)

theorem tr_iota (h : InV ω) (y) {x} (hx : x ∈ c.fixR) : c.tr (iota ω c y * x) = innAt ω c y x := by
  rw [c.tr_apply, innAt_apply, trR_iota h y hx]

/-- A point of `K^c_ℝ` with integral traces against a lattice in `K^c` lies in `K`. -/
private theorem Conjugation.IsLattice.exists_emb_eq (hΛ : c.IsLattice Λ) {z} (hz : z ∈ c.fixR)
    (int : ∀ x ∈ Λ, ∃ n : ℤ, c.tr (z * ι₀ x) = n) : ∃ θ : K, ι₀ θ = z := by
  let t : K →ₗ[ℚ] ℝ := (AddMonoidHom.mk' (fun x : K => c.tr (z * ι₀ x)) (by simp [mul_add])).toRatLinearMap
  have rat_on_fix : c.fix.toSubmodule ≤ (1 : Submodule ℚ ℝ).comap t := by
    rw [← hΛ.span, Submodule.span_le]
    exact fun x hx => (int x hx).elim fun n hn => Submodule.mem_one.2 ⟨n, by simpa [t] using hn.symm⟩
  refine NumberFields.exists_emb_eq (finBasis ℚ K) fun i => ?_
  set x := finBasis ℚ K i
  have half_mem : (1 / 2 : ℚ) • (x + c.1 x) ∈ c.fix := c.mem_fix.2 (by simp [map_rat_smul, add_comm])
  obtain ⟨q, hq⟩ := Submodule.mem_one.1 (rat_on_fix half_mem)
  have trace_eq : realTrace (z * ι₀ x) / c.deg = q := by
    rw [mul_comm, ← trR_half hz, mul_comm, ← c.tr_apply]
    simpa [t, emb_rat_smul] using hq.symm
  exact ⟨q * c.deg, by simp [← trace_eq, c.deg_pos.ne']⟩

/-- `N` is the squared norm of the linear form `ℓ` on `W` with respect to the quadratic form `q`. -/
private structure IsSqNorm (W : Submodule ℝ (RealAlgebra K)) (ℓ q : RealAlgebra K → ℝ) (N : ℝ) : Prop where
  le : ∀ x ∈ W, ℓ x ^ 2 ≤ N * q x
  attained : ∃ x ∈ W, ℓ x = N ∧ q x = N

private theorem IsSqNorm.congr {W} {ℓ ℓ' q : RealAlgebra K → ℝ} {N} (h : IsSqNorm W ℓ q N) (e : ∀ x ∈ W, ℓ x = ℓ' x) :
    IsSqNorm W ℓ' q N :=
  ⟨fun x hx => e x hx ▸ h.le x hx, h.attained.imp fun x ⟨hx, h⟩ => ⟨hx, e x hx ▸ h⟩⟩

/-- If `q ≤ a q'`, the squared norm for `q'` is at most `a` times that for `q`. -/
private theorem IsSqNorm.le_mul {W ℓ} {q q' : RealAlgebra K → ℝ} {N N' a : ℝ} (h : IsSqNorm W ℓ q N)
    (h' : IsSqNorm W ℓ q' N') (hq : ∀ x, q x ≤ a * q' x) (hN : 0 ≤ N) (ha : 0 ≤ a) : N' ≤ a * N := by
  obtain ⟨x, hx, e, e'⟩ := h'.attained
  have := (h.le x hx).trans (mul_le_mul_of_nonneg_left (hq x) hN)
  rw [e, e'] at this
  exact (le_or_gt N' 0).elim (·.trans (mul_nonneg ha hN)) fun h0 => le_of_mul_le_mul_right (by linarith) h0

/-- Proof of 29.10: `x ↦ Tr(z x)` has the norm `‖z‖` for `⟨·,·⟩`, as `conj z ∈ W` (factors `d_c⁻¹` left out). -/
private theorem isSqNorm_inner {W : Submodule ℝ (RealAlgebra K)} {z : RealAlgebra K} (hz : star z ∈ W) :
    IsSqNorm W (fun x => realTrace (z * x)) (‖·‖ ^ 2) (‖z‖ ^ 2) := by
  refine ⟨fun x _ => ?_, _, hz, by rw [← inner_eq_realTrace, real_inner_self_eq_norm_sq], by simp⟩
  simpa [inner_eq_realTrace, real_inner_self_eq_norm_sq, ← sq] using real_inner_mul_inner_self_le z (star x)

variable [GaloisOverReal K]

/-- What Lemma 29.7(a) says of the matrix `H_θ`. -/
structure TraceMatrix (θ : Conjugation K → RealAlgebra K) : Prop where
  isHermitian : (hermMat θ).IsHermitian
  entry : ∀ c σ, hermMat θ (c.perm σ) σ = (θ c).ev σ
  eq_zero : ∀ ρ σ, (∀ c : Conjugation K, c.perm σ ≠ ρ) → hermMat θ ρ σ = 0
  quad : ∀ x, (form θ x x : ℂ) = star x.ev ⬝ᵥ hermMat θ *ᵥ x.ev

/-- Proof of 29.7 (a): `hermMat θ` is the matrix `H_θ`. -/
theorem trace_matrix (hθ : InV θ) : TraceMatrix θ where
  isHermitian := by
    ext ρ σ
    simp only [hermMat, conjTranspose_apply, of_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c.perm σ = ρ
    · subst h
      simp [Conjugation.perm, Conjugation.ev_comp_of_mem (hθ c)]
    · rw [ite_eq_right h, ite_eq_right fun e : c.perm ρ = σ => h (e ▸ conjugations.involutive c ρ), star_zero]
  entry c σ := by
    simp [hermMat, show ∀ c', c'.perm σ = c.perm σ ↔ c' = c from fun _ => (conjugations.injective σ).eq_iff]
  eq_zero ρ σ h := by simp [hermMat, h]
  quad := form_self θ

/-- Proof of 29.7 (b): `H_𝟏 = 1`. -/
private theorem hermMat_ind : hermMat (K := K) Conjugation.ind = by classical exact 1 := by
  classical
  ext ρ σ
  by_cases h : ∃ c : Conjugation K, c.perm σ = ρ
  · obtain ⟨c, rfl⟩ := h
    simp [(trace_matrix inV_ind).entry, Conjugation.ev_ind, one_apply, conjugations.fixed, Set.indicator_apply]
  · rw [(trace_matrix inV_ind).eq_zero _ _ (not_exists.1 h),
      one_apply_ne fun e => h ⟨_, ((conjugations.fixed ..).2 (mem_set_iff.2 rfl)).trans e.symm⟩]

theorem form_ind_self (x : RealAlgebra K) : form Conjugation.ind x x = ‖x‖ ^ 2 := Complex.ofReal_injective <| by
  simp [(trace_matrix inV_ind).quad, hermMat_ind, dotProduct, norm_sq_eq_sum_ev, Complex.conj_mul']

/-- Proof of 29.7 (b); `‖(θ c).ev‖` is the largest `|θ_(c,σ)|`. -/
theorem trace_one : (∀ x y : RealAlgebra K, form Conjugation.ind x y = inner ℝ x y) ∧
    ∀ (θ : Conjugation K → RealAlgebra K) (x), |form θ x x| ≤ (∑ c, ‖(θ c).ev‖) * ‖x‖ ^ 2 := by
  classical
  refine ⟨fun x y => ?_, fun θ x => ?_⟩
  · have h := form_ind_self (x + y)
    simp only [map_add, LinearMap.add_apply, form_ind_self, form_comm inV_ind y x, norm_add_sq_real] at h
    linarith
  have e : hermMat θ = ∑ c, .of fun ρ σ => if c.perm σ = ρ then (θ c).ev σ else 0 := by
    ext; simp [hermMat, Matrix.sum_apply]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, form_self, e, sum_mulVec, dotProduct_sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => (norm_quad_le ..).trans_eq ?_)
  rw [norm_monomial (conjugations.involutive c).injective]

/-- PAPER. Lemma 29.7 (a) and (b), by components. -/
theorem traceForms (K : Type) [Field K] [NumberField K] [GaloisOverReal K] : TraceForms K where
  bilinear θ := ⟨form θ, traceSum_eq θ⟩
  symm θ hθ x y := by rw [traceSum_eq, traceSum_eq, form_comm fun c => c.fixes_iff.1 (hθ c)]
  rational θ x y := by rw [traceSum_eq, form_embV, Complex.ofReal_ratCast]
  matrix θ hθ :=
    have h := trace_matrix fun c => c.fixes_iff.1 (hθ c)
    ⟨hermMat θ, h.isHermitian, h.entry, h.eq_zero, fun x => (traceSum_eq θ x x).trans (h.quad x)⟩
  one x y := by rw [traceSum_eq, trace_one.1]
  le θ _ x := by simpa [traceSum_eq] using trace_one.2 θ x

/-- For `k = 1` the matrix is diagonal with real entries; by components `oneConjugation`. -/
theorem hermMat_diagonal (hk : conjugationCount K = 1) (hθ : InV θ) :
    (hermMat θ).IsDiag ∧ ∀ c σ, ((θ c).ev σ).im = 0 := by
  have hp (c : Conjugation K) (σ) : c.perm σ = σ := (conjugations.fixed ..).2 (mem_set_of_unique hk c σ)
  refine ⟨fun ρ σ hne => (trace_matrix hθ).eq_zero _ _ fun c => by rw [hp]; exact hne.symm, fun c σ => ?_⟩
  rw [← (trace_matrix hθ).entry, hp]
  exact Complex.conj_eq_iff_im.1 ((trace_matrix hθ).isHermitian.apply σ σ)

/-- Lemma 29.8 (a) for the bilinear form; by components `nearInner`. -/
theorem NearOne.bounds (h : NearOne η ω) (x) :
    (1 - conjugationCount K * η) * ‖x‖ ^ 2 ≤ form ω x x ∧ form ω x x ≤ (1 + conjugationCount K * η) * ‖x‖ ^ 2 := by
  have difference := trace_one.2 (ω - Conjugation.ind) x
  have sum_le : ∑ c, ‖((ω - Conjugation.ind : Conjugation K → RealAlgebra K) c).ev‖ ≤ conjugationCount K * η := by
    simpa [conjCount_eq] using Finset.sum_le_card_nsmul Finset.univ (fun c => ‖(ω c - c.ind).ev‖) η fun c _ =>
      (pi_norm_le_iff_of_nonneg (h.nonneg c)).2 (by simpa using h.near c)
  simp only [map_sub, LinearMap.sub_apply, form_ind_self, abs_le] at difference
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right sum_le (sq_nonneg ‖x‖)]

/-- Lemma 29.8(b), last sentence. -/
theorem nearOne_one (hk : conjugationCount K = 1) : NearOne (K := K) 0 1 :=
  ⟨fun c => map_one (act c.1), fun c σ => by simp [Conjugation.ev_ind, mem_set_of_unique hk]⟩

private theorem eighth : (conjugationCount K : ℝ) * (1 / (8 * conjugationCount K)) = 1 / 8 := by field_simp

theorem IsOmega.lt_one : (conjugationCount K : ℝ) * (1 / (8 * conjugationCount K)) < 1 := by rw [eighth]; norm_num

/-- `7/8 ‖x‖² ≤ b_ω(x, x) ≤ 9/8 ‖x‖²`, by Lemma 29.8 (a). -/
theorem IsOmega.bounds (h : IsOmega ω) (x) : 7 / 8 * ‖x‖ ^ 2 ≤ form ω x x ∧ form ω x x ≤ 9 / 8 * ‖x‖ ^ 2 := by
  convert NearOne.bounds h x using 3 <;> rw [eighth] <;> norm_num

theorem IsOmega.innAt_pos (h : IsOmega ω) (c) {x} (hx : x ≠ 0) : 0 < innAt ω c x x :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 c.deg_pos)) (lt_of_lt_of_le (by positivity) (h.bounds x).1)

theorem IsOmega.innAt_nonneg (h : IsOmega ω) (c x) : 0 ≤ innAt ω c x x :=
  (eq_or_ne x 0).elim (fun e => by simp [e]) fun e => (h.innAt_pos c e).le

omit [GaloisOverReal K] in
theorem isOmega_ind : IsOmega (K := K) Conjugation.ind := ⟨inV_ind, fun _ _ => by simp⟩

section
variable (h : NearOne η ω) (hη : conjugationCount K * η < 1)
include h hη

theorem NearOne.pos {x} (hx : x ≠ 0) : 0 < form ω x x :=
  lt_of_lt_of_le (by have := sub_pos.2 hη; positivity) (h.bounds x).1

private theorem NearOne.form_nonneg (x) : 0 ≤ form ω x x :=
  le_trans (by have := sub_pos.2 hη; positivity) (h.bounds x).1

/-- Proof of 29.10: `b_ω(y, ·)` has the norm `b_ω(y, y)^(1/2)` for `b_ω`. -/
private theorem isSqNorm_form {W : Submodule ℝ (RealAlgebra K)} {y} (hy : y ∈ W) :
    IsSqNorm W (form ω y) (fun x => form ω x x) (form ω y y) :=
  ⟨fun x _ => LinearMap.BilinForm.apply_sq_le_of_symm _ (h.form_nonneg hη) ⟨form_comm h.inV⟩ y x, y, hy, rfl, rfl⟩

/-- Proof of 29.10: the two norms of the linear form `Tr(z ·) = b_ω(y, ·)` are compared by 29.8(a). -/
private theorem rep_bounds {W : Submodule ℝ (RealAlgebra K)} {y z} (hy : y ∈ W) (hz : star z ∈ W)
    (eq : ∀ x ∈ W, realTrace (z * x) = form ω y x) :
    (1 - conjugationCount K * η) * form ω y y ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (1 + conjugationCount K * η) * form ω y y := by
  have pos := sub_pos.2 hη
  have η_nonneg := h.nonneg (conjAt (Classical.arbitrary _))
  have for_inner := (isSqNorm_inner hz).congr eq
  have for_form := isSqNorm_form h hη hy
  refine ⟨(le_inv_mul_iff₀ pos).1 ?_, ?_⟩
  · exact for_inner.le_mul for_form (fun x => (le_inv_mul_iff₀ pos).2 (h.bounds x).1) (sq_nonneg _) (by positivity)
  · exact for_form.le_mul for_inner (fun x => (h.bounds x).2) (h.form_nonneg hη y) (by positivity)

/-- The comparison in the proofs of Lemma 29.10 and Proposition 30.6. -/
theorem norm_sq_iotaK (y) : (1 - conjugationCount K * η) * form ω y y ≤ ‖iotaK ω y‖ ^ 2 ∧
    ‖iotaK ω y‖ ^ 2 ≤ (1 + conjugationCount K * η) * form ω y y :=
  rep_bounds h hη (W := ⊤) trivial trivial fun _ _ => trR_iotaK h.inV ..

/-- A map `f` that represents `b_ω` through the trace on `W` is a bijection of `W`, and is determined by this. -/
private theorem rep_spec {W : Submodule ℝ (RealAlgebra K)} {f : RealAlgebra K →ₗ[ℝ] RealAlgebra K}
    (bar : ∀ x ∈ W, star x ∈ W) (maps : ∀ x ∈ W, f x ∈ W) (eq : ∀ y, ∀ x ∈ W, realTrace (f y * x) = form ω y x) :
    Set.BijOn f W W ∧ ∀ y ∈ W, ∀ z ∈ W, z = f y ↔ ∀ x ∈ W, realTrace (z * x) = form ω y x := by
  have ker_zero (y) (hy : y ∈ W) (e : f y = 0) : y = 0 := by
    by_contra h0
    exact (h.pos hη h0).ne' (by simp [← eq y y hy, e])
  have inj : Function.Injective (f.restrict maps) :=
    (injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (ker_zero y y.2 (congrArg Subtype.val e))
  have surj := LinearMap.injective_iff_surjective.1 inj
  refine ⟨⟨maps, fun x hx y hy e => ?_, fun z hz => ?_⟩, fun y hy z hz => ⟨fun e => e ▸ eq y, fun e => ?_⟩⟩
  · exact sub_eq_zero.1 (ker_zero _ (sub_mem hx hy) (by rw [map_sub, e, sub_self]))
  · obtain ⟨y, e⟩ := surj ⟨z, hz⟩
    exact ⟨y, y.2, congrArg Subtype.val e⟩
  · have bar_mem := bar _ (sub_mem hz (maps y hy))
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_eq_realTrace, sub_mul, map_sub, e _ bar_mem, eq _ _ bar_mem,
      sub_self]

/-- `ι_c` is the bijection of `K^c_ℝ` with `Tr_c(ι_c(y) x) = ⟨y, x⟩_c`. -/
theorem iota_spec (c : Conjugation K) : Set.BijOn (iota ω c) c.fixR c.fixR ∧
    ∀ y ∈ c.fixR, ∀ z ∈ c.fixR, z = iota ω c y ↔ ∀ x ∈ c.fixR, c.tr (z * x) = innAt ω c y x := by
  simpa only [Conjugation.tr_apply, innAt_apply, div_left_inj' (Nat.cast_pos.2 c.deg_pos : (0 : ℝ) < _).ne'] using
    rep_spec h hη (fun _ => c.bar_mem) (fun y _ => iota_mem ω c y) fun y _ => trR_iota h.inV y

/-- `ι_K` is the bijection of `K_ℝ` with `Tr(ι_K(y) x) = b_ω(y, x)`. -/
theorem iotaK_spec : Function.Bijective (iotaK ω) ∧ ∀ y z, z = iotaK ω y ↔ ∀ x, realTrace (z * x) = form ω y x := by
  simpa [Set.bijOn_univ] using rep_spec h hη (W := ⊤) (by simp) (by simp) fun y x _ => trR_iotaK h.inV y x

/-- For a basis `(e_i)` of `K^c` the numbers `⟨y, e_i⟩_c` determine `ι_c(y)`. -/
theorem iota_eq_iff {ι : Type} {e : ι → K} (sp : Submodule.span ℚ (Set.range e) = c.fix.toSubmodule) {y z}
    (hy : y ∈ c.fixR) (hz : z ∈ c.fixR) : z = iota ω c y ↔ ∀ i, c.tr (z * ι₀ (e i)) = innAt ω c y (ι₀ (e i)) := by
  rw [(iota_spec h hη c).2 y hy z hz, ← c.span_emb_fix sp]
  exact ⟨fun H i => H _ (Submodule.subset_span ⟨i, rfl⟩), fun H x hx =>
    LinearMap.eqOn_span (f := c.tr ∘ₗ .mulLeft ℝ z) (by rintro _ ⟨i, rfl⟩; exact H i) hx⟩

/-- Lemma 29.10, first assertion. -/
theorem iota_image (hΛ : c.IsLattice Λ) : iota ω c '' dualAt ω c Λ = ι₀ '' c.traceDual Λ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hy, int⟩, rfl⟩
    have int' (x) (hx : x ∈ Λ) : ∃ z : ℤ, c.tr (iota ω c y * ι₀ x) = z := tr_iota h.inV y (hΛ.emb_mem hx) ▸ int x hx
    obtain ⟨θ, hθ⟩ := hΛ.exists_emb_eq (iota_mem ω c y) int'
    exact ⟨θ, ⟨c.emb_mem_fixR.1 (hθ ▸ iota_mem ω c y), by simpa only [map_mul, hθ] using int'⟩, hθ⟩
  · rintro _ ⟨θ, ⟨hθ, int⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := (iota_spec h hη c).1.2.2 (c.emb_mem_fixR.2 hθ)
    exact ⟨y, ⟨hy, fun x hx => by rw [← tr_iota h.inV y (hΛ.emb_mem hx), e, ← map_mul]; exact int x hx⟩, e⟩

/-- Lemma 29.10, second assertion. -/
theorem iotaK_image {I : FractionalIdealOf K} (hI : I ≠ 0) : iotaK ω '' dualForm ω I = lat (vee I) := by
  ext z
  obtain ⟨y, rfl⟩ := (iotaK_spec h hη).1.2 z
  simp only [(iotaK_spec h hη).1.1.mem_set_image, SetLike.mem_coe, mem_lat_vee hI, trR_iotaK h.inV, dualForm,
    Set.mem_ofPred_eq]

end

/-- Lemma 29.10 for the linear maps; by components `iotaMaps`. -/
theorem IsOmega.maps (h : IsOmega ω) :
    (∀ (c : Conjugation K) (Λ : Submodule ℤ K), c.IsLattice Λ → iota ω c '' dualAt ω c Λ = ι₀ '' c.traceDual Λ) ∧
    (∀ I : FractionalIdealOf K, I ≠ 0 → iotaK ω '' dualForm ω I = lat (vee I)) ∧
    (∀ y, InV y → vsq (fun c => iota ω c (y c)) ≤ 9 / 8 * omegaSq ω y) ∧ ∀ y, ‖iotaK ω y‖ ^ 2 ≤ 9 / 8 * form ω y y := by
  have e : 1 + (conjugationCount K : ℝ) * (1 / (8 * conjugationCount K)) = 9 / 8 := by rw [eighth]; norm_num
  refine ⟨fun _ _ => iota_image h lt_one, fun _ => iotaK_image h lt_one, fun y hy => ?_,
    fun y => e ▸ (norm_sq_iotaK h lt_one y).2⟩
  rw [vsq, omegaSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [innAt_apply, ← mul_div_assoc, ← e]
  gcongr
  exact (rep_bounds h lt_one (hy c) (c.bar_mem (iota_mem ω c _)) fun _ => trR_iota h.inV _).2

/-- The entries `ι_c(y_c)_σ` are at most `(9/8)^(1/2) ‖y‖_ω`; by components `norm_ev_iota_le` (Remark 29.12). -/
theorem IsOmega.norm_iota_sq_le (h : IsOmega ω) {y} (hy : InV y) (c σ) :
    ‖(iota ω c (y c)).ev σ‖ ^ 2 ≤ 9 / 8 * omegaSq ω y := by
  obtain ⟨-, -, bound, -⟩ := h.maps
  exact (norm_sq_le_vsq (fun c => iota_mem ω c _) c σ).trans (bound y hy)

omit [GaloisOverReal K] in
theorem nearOne_of_ev (h : NearInd η ω) : NearOne η ω :=
  ⟨fun c => c.fixes_iff.1 (h c).1, fun c σ => c.ev_ind σ ▸ (h c).2 σ⟩

/-- PAPER. Lemma 29.8 (a), by components. -/
theorem nearInner {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K} {η : ℝ}
    (near : NearInd η ω) (x) :
    (1 - conjugationCount K * η) * ‖x‖ ^ 2 ≤ (traceSum ω x x).re ∧ (traceSum ω x x).re ≤
      (1 + conjugationCount K * η) * ‖x‖ ^ 2 := by
  simpa [traceSum_eq] using (nearOne_of_ev near).bounds x

/-- PAPER. Text after Definition 29.9: `7/8 ‖x‖² ≤ b_ω(x, x) ≤ 9/8 ‖x‖²` on `K_ℝ`. -/
theorem omega_bounds {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K}
    (near : NearInd (1 / (8 * conjugationCount K)) ω) (x) :
    7 / 8 * ‖x‖ ^ 2 ≤ (traceSum ω x x).re ∧ (traceSum ω x x).re ≤ 9 / 8 * ‖x‖ ^ 2 := by
  simpa [traceSum_eq] using IsOmega.bounds (nearOne_of_ev near) x

/-- PAPER. Text after Definition 29.9: for a basis `(e_i)` of `K^c` the numbers `⟨y, e_i⟩_c = Tr_c(ι_c(y) e_i)`
determine `z = ι_c(y)`; `inn` is `⟨·,·⟩_c`. -/
theorem iota_of_basis {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K}
    (near : NearInd (1 / (8 * conjugationCount K)) ω) {c : Conjugation K} {m : ℕ} {e : Fin m → K} (basis : c.IsBasis e)
    {y : RealAlgebra K} (hy : c.Fixes y) :
    let inn (x y : RealAlgebra K) : ℝ := (traceSum ω x y).re / c.deg
    (∃! z, c.Fixes z ∧ ∀ i, c.tr (z * ι₀ (e i)) = inn y (ι₀ (e i))) ∧ ∀ z, c.Fixes z →
      ((∀ i, c.tr (z * ι₀ (e i)) = inn y (ι₀ (e i))) ↔ ∀ x, c.Fixes x → c.tr (z * x) = inn y x) := by
  have h : IsOmega ω := nearOne_of_ev near
  simp only [traceSum_eq, Complex.ofReal_re, ← innAt_apply, Conjugation.fixes_iff] at hy ⊢
  have same {z} (hz) := iota_eq_iff h IsOmega.lt_one basis.span hy (z := z) hz
  exact ⟨⟨_, ⟨iota_mem ω c y, (same (iota_mem ω c y)).1 rfl⟩, fun _ hz => (same hz.1).2 hz.2⟩,
    fun z hz => (same hz).symm.trans ((iota_spec h IsOmega.lt_one c).2 y hy z hz)⟩

/-- PAPER. Lemma 29.10, (29.2), for the bijections `ι_c` and `ι_K` of Definition 29.9, by components and for every
family `ω` within `1/(8k)` of `𝟏`; `b` is `b_ω`, and `inn c` is `⟨·,·⟩_c`. -/
theorem iotaMaps {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K}
    (near : NearInd (1 / (8 * conjugationCount K)) ω) :
    let b (x y : RealAlgebra K) : ℝ := (traceSum ω x y).re
    let inn (c : Conjugation K) (x y : RealAlgebra K) : ℝ := b x y / c.deg
    ∃ (ι : Conjugation K → RealAlgebra K →ₗ[ℝ] RealAlgebra K) (ιK : RealAlgebra K →ₗ[ℝ] RealAlgebra K),
      (∀ c : Conjugation K, Set.BijOn (ι c) {y | c.Fixes y} {y | c.Fixes y} ∧
        ∀ y x, c.Fixes y → c.Fixes x → c.tr (ι c y * x) = inn c y x) ∧
      Function.Bijective ιK ∧ (∀ y x, realTrace (ιK y * x) = b y x) ∧
      (∀ (c : Conjugation K) Λ, c.IsLattice Λ →
        ι c '' {y | c.Fixes y ∧ ∀ x ∈ Λ, ∃ z : ℤ, inn c y (ι₀ x) = z} = ι₀ '' c.traceDual Λ) ∧
      (∀ I : FractionalIdealOf K, I ≠ 0 → ιK '' {y | ∀ x ∈ I, ∃ z : ℤ, b y (ι₀ x) = z} = lat (vee I)) ∧
      (∀ y : Conjugation K → RealAlgebra K, (∀ c : Conjugation K, c.Fixes (y c)) →
        vsq (fun c => ι c (y c)) ≤ 9 / 8 * ∑ c, inn c (y c) (y c)) ∧
      ∀ y, ‖ιK y‖ ^ 2 ≤ 9 / 8 * b y y := by
  have h : IsOmega ω := nearOne_of_ev near
  obtain ⟨onto, ontoK, bound, boundK⟩ := h.maps
  simp only [traceSum_eq, Complex.ofReal_re, ← innAt_apply, Conjugation.fixes_iff]
  exact ⟨iota ω, iotaK ω, fun c => ⟨(iota_spec h IsOmega.lt_one c).1, fun y _ _ => tr_iota h.inV y⟩,
    (iotaK_spec h IsOmega.lt_one).1, trR_iotaK h.inV, onto, ontoK, bound, boundK⟩

/-- PAPER. Remark 29.12, first sentence, for `θ ∈ V`. For `k = 1` the entry `θ_(c,σ)` of `H_θ`, in row `π_c(σ)` and
column `σ`, lies on the diagonal and is real. -/
theorem oneConjugation {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {θ : Conjugation K → RealAlgebra K}
    (hk : conjugationCount K = 1) (fixes : ∀ c : Conjugation K, c.Fixes (θ c)) (c : Conjugation K) (σ) :
    c.perm σ = σ ∧ ((θ c).ev σ).im = 0 :=
  ⟨(conjugations.fixed ..).2 (mem_set_of_unique hk c σ), (hermMat_diagonal hk fun c => c.fixes_iff.1 (fixes c)).2 c σ⟩

/-- PAPER. Remark 29.12, second sentence: `|θ_(c,σ)| ≤ ‖θ‖_V` for `θ ∈ V`. -/
theorem norm_ev_le {K : Type} [Field K] [NumberField K] {θ : Conjugation K → RealAlgebra K}
    (fixes : ∀ c : Conjugation K, c.Fixes (θ c)) (c : Conjugation K) (σ) : ‖(θ c).ev σ‖ ≤ √(vsq θ) :=
  Real.le_sqrt_of_sq_le (norm_sq_le_vsq (fun c => c.fixes_iff.1 (fixes c)) c σ)

/-- PAPER. Remark 29.12, second sentence: the entries `θ_(c,σ)` of `θ = ι y` have absolute value at most
`(9/8)^(1/2) ‖y‖_ω`; `inn c` is `⟨·,·⟩_c`. -/
theorem norm_ev_iota_le {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω θ y : Conjugation K → RealAlgebra K}
    (near : NearInd (1 / (8 * conjugationCount K)) ω)
    (fixes : ∀ c : Conjugation K, c.Fixes (y c) ∧ c.Fixes (θ c)) :
    let inn (c : Conjugation K) (x y : RealAlgebra K) : ℝ := (traceSum ω x y).re / c.deg
    (∀ (c : Conjugation K) x, c.Fixes x → c.tr (θ c * x) = inn c (y c) x) →
      ∀ c σ, ‖(θ c).ev σ‖ ≤ √(9 / 8) * √(∑ c, inn c (y c) (y c)) := by
  have h : IsOmega ω := nearOne_of_ev near
  simp only [traceSum_eq, Complex.ofReal_re, ← innAt_apply, Conjugation.fixes_iff] at fixes ⊢
  intro represents c σ
  rw [((iota_spec h IsOmega.lt_one c).2 _ (fixes c).1 _ (fixes c).2).2 (represents c), ← Real.sqrt_mul (by norm_num)]
  exact Real.le_sqrt_of_sq_le (h.norm_iota_sq_le (fun c => (fixes c).1) c σ)

end QL.NumberFields
