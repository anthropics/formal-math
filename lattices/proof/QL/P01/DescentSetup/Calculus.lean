/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Data
import QL.P01.Round.Rounding
import QL.P01.DescentSetup.Forms
import QL.LinAlg.Tensor.Two
public import QL.Lattice.Hermitian.Basic
public import QL.Lattice.Hermitian.Metric.Basic
import QL.LinAlg.Positive.Sup
import QL.LinAlg.Positive.NormLe
import QL.Poly.Tactic.Enc.Derive

/-! # What Section 22 reads of Section 21 (Convention 22.3); lines of positive degree; the form `Q_ψ` (Lemma 22.17)

The trusted `Calculus` holds the objects of Convention 21.12 for `Σ = L_{m,g}`, `m = 2j`, in coordinates, and
`Calculus.Valid` the properties that Section 22 uses. The ordered set `𝒜` is `𝒜_m^+`; `𝒫_j` consists of its elements
other than `⊥`. -/

public section

namespace QL.Descent

attribute [fields] instEncCalculus instEncPairOfEnum instEncPar

open Matrix NumberField
open scoped Kronecker MatrixOrder

/-- If `p ⊗ p` is real, then `|G(p, p)| = G(p, p̄)`, as `p` is real or `i` times a real vector. -/
private theorem norm_complexBilin_eq_herm {ι : Type} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {p : ι → ℂ}
    (hp : ∀ i j, (p i * p j).im = 0) : ‖complexBilin G p p‖ = hermitianProduct G p := by
  have real (x : ι → ℝ) : ‖complexBilin G (castVec (algebraMap ℝ ℂ) x) (castVec (algebraMap ℝ ℂ) x)‖ =
      hermitianProduct G (castVec (algebraMap ℝ ℂ) x) := by
    simpa [bilin_self] using hG.quad_nonneg x
  by_cases h : ∃ i, (p i).re ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h₀ : (p i).im = 0 := by simpa [mul_comm, ← two_mul, hi] using hp i i
    have e : p = castVec (algebraMap ℝ ℂ) fun j => (p j).re :=
      funext fun j => Complex.ext rfl (by simpa [h₀, hi] using hp i j)
    exact e ▸ real _
  · have e : p = Complex.I • castVec (algebraMap ℝ ℂ) fun j => (p j).im :=
      funext fun j => Complex.ext (by simpa using not_exists.1 h j) (by simp)
    rw [e, complexBilin_smul_smul, hermitianProduct_smul_right, norm_mul, real]
    simp

variable (E : Type) [Field E] [NumberField E] (ι ι' υ 𝒜 : Type) (κ : 𝒜 → Type) [Fintype ι] [Fintype ι'] [Fintype υ]
  [∀ α, Fintype (κ α)]

namespace Calculus

variable {E ι ι' υ 𝒜 κ} [Fintype 𝒜] [LinearOrder 𝒜] (C : Calculus E ι ι' υ 𝒜 κ)

section
variable {C}

section
omit [NumberField E] [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜]

theorem ord_anti {e e' : ℕ} (h : e ≤ e') : C.ord e' ≤ C.ord e := Filtered.on_mono fun _ hα => h.trans hα

theorem high_le_ord_two : C.high ≤ C.ord 2 := ord_anti (by unfold eStar; omega)

theorem ord_le_space (e : ℕ) : C.ord e ≤ C.fil.space := fun _ h => (Filtered.mem_on.1 h).1

end

end

variable [OrderBot 𝒜]

/-- The properties of the objects of Convention 21.12 that Section 22 uses. Inequalities for functionals and forms at a
place are asked for those that are defined over `E`. -/
@[sign] structure Valid [DecidableEq ι] [DecidableEq ι'] : Prop where
  /-- (Filtration) of Proposition 21.13 -/
  symm : C.fil.symm = true
  filtered : C.fil.Valid C.L.toHermitianLattice
  card_Z : ∀ α v, (C.fil.Z α v).card ≤ C.nZ
  eps_eq : ∀ α, C.fil.ε α = C.eps α
  /-- the order of `𝒜_m^+` -/
  size_mono : Monotone C.size
  size_lt_two : ∀ α, C.size α < 2 ↔ α = ⊥
  /-- `ι_α(u) = u ∘ R_α` -/
  lift_eq : ∀ α u x y, x ⬝ᵥ C.fil.lift α u *ᵥ y = u ⬝ᵥ C.R α *ᵥ tensorOfTwo x y
  /-- (20.3), with Theorem 21.2 (b) for the partitions of odd size -/
  integral : ∀ α (y : ι → E) (a a' : E), a • y ∈ C.L.carrierModule → a' • y ∈ C.L.carrierModule →
    (∀ β, α < β → C.R β *ᵥ tensorOfTwo y y = 0) → (a * a') • C.R α *ᵥ tensorOfTwo y y ∈ (C.fil.L α).carrierModule
  /-- (Flag vectors) of Proposition 21.13 -/
  mem_ord_two : ∀ F ∈ C.fil.space, F ∈ C.ord 2 ↔ ∀ y, C.IsFlag y → y ⬝ᵥ F *ᵥ y = 0
  flag_of_pure : ∀ y, y ≠ 0 → C.Pure y → C.IsFlag y
  /-- a flag vector over `E` is a multiple of a real unit flag vector at every place (Definition 15.10) -/
  flag_real : ∀ y, y ≠ 0 → C.IsFlag y → ∀ v : Place E, ∃ c : ℝ, (fun i => ((c * v (y i) : ℝ) : ℂ)) ∈ C.L.P v
  exists_flag : ∃ y, y ≠ 0 ∧ C.IsFlag y
  /-- Convention 21.12: `pr_* = ∑_(|α| < e_*) ι_α ∘ [·]_α` -/
  proj_apply : ∀ X, C.proj X = ∑ α with C.size α < eStar C.t, C.fil.lift α (C.fil.comp α X)
  /-- (Projection) of Proposition 21.13 -/
  low : ∀ v : Place E, ∃ Z : Finset ((ι → ℂ) × (ι → ℂ)), Z.card ≤ C.nZ ∧
    (∀ z ∈ Z, hermitianProduct (C.L.T.map v) z.1 = 1 ∧ hermitianProduct (C.L.T.map v) z.2 = 1) ∧
    ∀ X ∈ C.fil.space, ∀ b : ℝ, 0 ≤ b → (∀ z ∈ Z, ‖complexBilin (X.map v) z.1 z.2‖ ≤ b) →
      NormLe (C.L.T.map v) ((C.proj X).map v) (C.cStar * b)
  /-- (Even number of columns) of Proposition 21.13 -/
  T_eq : C.L.T = C.inclᵀ * (C.L'.T ⊗ₖ C.L'.T) * C.incl
  psi₀_eq : C.psi₀ = C.inclᵀ *ᵥ Function.uncurry C.L'.T
  /-- the inclusion maps `w_k` to `w'_k ⊗ w'_k` -/
  incl_eq : C.incl = (of fun k => tensorOfTwo (C.half.col k) (C.half.col k))ᵀ * C.inv
  squares : ∀ v : Place E, ∀ p ∈ C.L.P v, ∃ p' ∈ C.L'.P v, (C.incl.map v).map (↑) *ᵥ p = tensorOfTwo p' p' ∧
    ∀ u, complexBilin ((C.lift₀ u).map v) p' p' = complexValue (atPlace v u) p
  /-- the first inequality of (21.3) -/
  net_le : ∀ (v : Place E) u (ρ : ℝ), NormLe (C.L'.T.map v) ((C.lift₀ u).map v) ρ → supFun (C.L.P v) (atPlace v u) ≤ ρ
  /-- `ι_0` is injective, and the second inequality of (21.3) -/
  net : C.L.RoundingData C.lift₀ C.L'.T (2 ^ C.t) C.nZ
  /-- the remark after Lemma 17.2 -/
  orbits : C.L.Orbits
  /-- Theorem 21.2 (c) and Lemma 15.11 (b) -/
  sub_spec : ∀ y, y ≠ 0 → C.IsFlag y → moduleRank (C.sub (.span E {y})).1 = C.g ∧
    C.L.metric.degree (C.L.line y).1 = (2 * C.j : ℕ) * C.U.metric.degree (C.sub (.span E {y})).1
  /-- `c_* ≥ 2^{δ²}` and `t_g + 2 ≤ δ²` for `δ = rk U` (proof of Lemma 22.18); `2 ≤ rk Σ ≤ (3j)^{t_g}` -/
  two_pow_le : 2 ^ Fintype.card υ ^ 2 ≤ C.cStar
  t_le : C.t + 2 ≤ Fintype.card υ ^ 2
  two_le_card : 2 ≤ Fintype.card ι
  card_le : Fintype.card ι ≤ (3 * C.j) ^ C.t

variable {C} [DecidableEq ι] [DecidableEq ι'] {F X : Matrix ι ι E}

namespace Valid

variable (h : C.Valid)
include h

theorem mem_space : F ∈ C.fil.space ↔ F.IsSymm := by simp [Filtered.mem_space, h.symm]

/-- The `α` with `|α| ≥ e` form a final segment; for the shapes themselves: `ord_eq`. -/
theorem isUpperSet (e : ℕ) : IsUpperSet {α | e ≤ C.size α} := fun _ _ hab ha => ha.trans (h.size_mono hab)

@[sign] theorem eps_pos (α : 𝒜) : 0 < C.eps α := by exact_mod_cast h.eps_eq α ▸ h.filtered.ε_pos α

theorem nonempty : Nonempty ι := Fintype.card_pos_iff.1 (two_pos.trans_le h.two_le_card)

theorem one_le_nZ : 1 ≤ C.nZ := by exact_mod_cast h.net.one_le

@[sign] theorem one_le_cStar : 1 ≤ C.cStar := Nat.one_le_two_pow.trans h.two_pow_le

/-- The first inequality of (21.3) for a functional that has passed the test `±ι_0(u) ≤ ϱ T'`. -/
theorem supFun_le {u : ι → E} {ρ : ℚ} (hu : AbsLe (C.lift₀ u) ((ρ : E) • C.L'.T)) (v : Place E) :
    supFun (C.L.P v) (atPlace v u) ≤ ρ :=
  h.net_le v u ρ ((absLe_iff_normLe h.net.pos (h.net.symm u)).1 hu v)

/-- Some nonzero multiple of a flag vector over `E` is a real unit flag vector at `v`. -/
theorem exists_smul_mem {y : ι → E} (h0 : y ≠ 0) (hy : C.IsFlag y) (v : Place E) :
    ∃ c : ℝ, c ≠ 0 ∧ castVec (algebraMap ℝ ℂ) (c • atPlace v y) ∈ C.L.P v := by
  obtain ⟨c, hc⟩ := h.flag_real y h0 hy v
  refine ⟨c, ?_, hc⟩
  rintro rfl
  simpa [hermitianProduct_eq, quad_apply, dotProduct] using C.L.unit v _ hc

/-- There is a real unit flag vector at every place. -/
theorem exists_real (v : Place E) : ∃ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ C.L.P v := by
  obtain ⟨y, h0, hy⟩ := h.exists_flag
  obtain ⟨c, -, hc⟩ := h.exists_smul_mem h0 hy v
  exact ⟨_, hc⟩

/-- The line of a flag vector over `E` is spanned by a real unit flag vector at every place. -/
theorem spannedByReal {y : ι → E} (h0 : y ≠ 0) (hy : C.IsFlag y) : C.L.SpannedByReal (C.L.line y).1 :=
  NLat.spannedByReal_of_span_eq (h.flag_real y h0 hy)
    ((C.L.span_intersection _).trans (by rw [HermitianLattice.Full.span_eq (M := C.L.toHermitianLattice), top_inf_eq]))

variable [IsTotallyReal E]

section
omit [IsTotallyReal E]

theorem proj_mem (X : Matrix ι ι E) : C.proj X ∈ C.fil.space :=
  h.proj_apply X ▸ Submodule.sum_mem _ fun α _ => (Filtered.mem_on.1 (h.filtered.lift_mem α _)).1

theorem comp_proj (X : Matrix ι ι E) (α : 𝒜) :
    C.fil.comp α (C.proj X) = if C.size α < eStar C.t then C.fil.comp α X else 0 := by
  have e (β) (hβ : β ≠ α) : C.fil.comp α (C.fil.lift β (C.fil.comp β X)) = 0 :=
    (Filtered.mem_on.1 (h.filtered.lift_mem β _)).2 α hβ.symm
  rw [h.proj_apply, map_sum]
  split_ifs with hα
  · rw [Finset.sum_eq_single_of_mem α (by simpa using hα) fun β _ => e β, h.filtered.comp_lift]
  · exact Finset.sum_eq_zero fun β hβ => e β fun e' => hα (e' ▸ (Finset.mem_filter.1 hβ).2)

/-- `X - pr_* X ∈ 𝒮^{e_*}`, from `Calculus.Valid`. That `pr_*` is a projection with kernel `𝒮^{e_*}` is stated for the
maps themselves: `projLow_isProjection`. -/
theorem sub_proj_mem (hX : X ∈ C.fil.space) : X - C.proj X ∈ C.high :=
  Filtered.mem_on.2 ⟨sub_mem hX (h.proj_mem X), fun α hα => by
    rw [map_sub, h.comp_proj, ite_eq_left (not_le.1 hα), sub_self]⟩

theorem proj_proj (X : Matrix ι ι E) : C.proj (C.proj X) = C.proj X := by
  rw [h.proj_apply (C.proj X), h.proj_apply X]
  exact Finset.sum_congr rfl fun α hα => by rw [← h.proj_apply, h.comp_proj, ite_eq_left (Finset.mem_filter.1 hα).2]

/-- The forms in `𝒮^e` vanish at `(y, y)` if `R_α(y ⊗ y) = 0` for `|α| ≥ e`. -/
theorem apply_eq_zero {e : ℕ} (hF : F ∈ C.ord e) {y : ι → E} (hy : ∀ α, e ≤ C.size α → C.R α *ᵥ tensorOfTwo y y = 0) :
    y ⬝ᵥ F *ᵥ y = 0 := by
  rw [← h.filtered.sum_lift_comp (ord_le_space e hF), sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : e ≤ C.size α
  · rw [h.lift_eq, hy α hα, dotProduct_zero]
  · simp [(Filtered.mem_on.1 hF).2 α hα]

end

end Valid

/-! ## Lines of positive degree (Step 4 of the proof of Proposition 22.6) -/

section Lines

variable {α : 𝒜} {c : MForm E (κ α)} {y : ι → E}

section Norm

variable [IsTotallyReal E] (h : Metric E ι) {𝔠 : FractionalIdealOf E} (h𝔠 : 𝔠 ≠ 0) (hy : y ≠ 0)
omit [DecidableEq ι]
include h𝔠 hy

omit [IsTotallyReal E] in
private theorem log_mul_prod : Real.log (FractionalIdeal.absNorm 𝔠 ^ 2 * ∏ v : Place E, h.squaredNormAt v y) =
    2 * Real.log (FractionalIdeal.absNorm 𝔠) + ∑ v : Place E, Real.log (h.squaredNormAt v y) := by
  have pos (v : Place E) := h.squaredNormAt_pos v hy
  rw [Real.log_mul (pow_pos (mod_cast absNorm_pos h𝔠) 2).ne' (Finset.prod_pos fun v _ => pos v).ne', Real.log_pow,
    Real.log_prod fun v _ => (pos v).ne', Nat.cast_ofNat]

/-- If `𝔠 y` has positive degree for `h`, then `Nm(𝔠)² ∏_v h_v(y, y) < 1`. -/
private theorem norm_sq_mul_prod_lt (hd : 0 < h.degree (idealLine 𝔠 y)) :
    FractionalIdeal.absNorm 𝔠 ^ 2 * ∏ v : Place E, h.squaredNormAt v y < 1 := by
  have log_sq (v : Place E) : Real.log (h.squaredNormAt v y) = 2 * Real.log (h.normAt v y) := by simp [← h.normAt_sq]
  rw [h.deg_idealLine h𝔠 hy, mean, ← sub_div, div_pos_iff_of_pos_right degree_pos] at hd
  rw [← Real.log_neg_iff
    (mul_pos (pow_pos (mod_cast absNorm_pos h𝔠) 2) (Finset.prod_pos fun v _ => h.squaredNormAt_pos v hy)),
    log_mul_prod h h𝔠 hy]
  simp only [log_sq, ← Finset.mul_sum]
  linarith

/-- By (10.1): if `𝔠 y` has positive degree for `h`, an element of `𝔠⁻⁴` with absolute value at most `h_v(y, y)²` at
every `v` is zero. -/
private theorem eq_zero_of_deg_pos (hd : 0 < h.degree (idealLine 𝔠 y)) {x : E} (hx : x ∈ (𝔠 ^ 4)⁻¹)
    (hle : ∀ v : Place E, |v x| ≤ h.squaredNormAt v y ^ 2) : x = 0 := by
  by_contra x_ne
  have small := Real.log_neg (mul_pos (pow_pos (mod_cast absNorm_pos h𝔠) 2)
    (Finset.prod_pos fun v _ => h.squaredNormAt_pos v hy)) (norm_sq_mul_prod_lt h h𝔠 hy hd)
  have norm_le :=
    (log_absNorm_le hx x_ne).trans (mean_le_mean (y := fun v => 2 * Real.log (h.squaredNormAt v y)) fun v =>
    (Real.log_le_log (abs_pos.2 ((map_ne_zero v).2 x_ne)) (hle v)).trans_eq (Real.log_pow ..))
  rw [map_inv₀, map_pow, Rat.cast_inv, Rat.cast_pow, Real.log_inv, Real.log_pow, mean, ← Finset.mul_sum,
    div_le_div_iff_of_pos_right degree_pos, Nat.cast_ofNat] at norm_le
  linarith [log_mul_prod h h𝔠 hy]

end Norm

/-- By (Filtration), the operator norm of `u ∘ R_α` is at most `ε_α ‖u‖_P`. -/
private theorem Valid.normLe_lift (h : C.Valid) (v : Place E) (u : κ α → E) :
    NormLe (C.L.T.map v) ((C.fil.lift α u).map v) (C.eps α * supFun ((C.fil.L α).P v) (atPlace v u)) :=
  (C.L.over v ▸ h.eps_eq α ▸ h.filtered.normLe_map α v u).mono (mul_le_mul_of_nonneg_left
    (supFun_mono ((C.fil.L α).compact v) (h.filtered.Z_sub α v) _) (mod_cast (h.eps_pos α).le))

/-- Step 4, the display: `φ_α(z, z)^{1/2} ≤ ε_α s_α^{1/2} T(y, y)` for `z = R_α(y ⊗ y)`, from the bound for the
operator norm of the forms `u ∘ R_α`, for the functional `u = φ_α(·, z)`. -/
theorem Valid.sqrt_le [∀ α, DecidableEq (κ α)] (h : C.Valid) (hc : (C.fil.L α).IsMajorized c) (v : Place E)
    (opNorm : ∀ u, NormLe (C.L.T.map v) ((C.fil.lift α u).map v) (C.eps α * supFun ((C.fil.L α).P v) (atPlace v u))) :
    √(v (C.R α *ᵥ tensorOfTwo y y ⬝ᵥ c.φ *ᵥ C.R α *ᵥ tensorOfTwo y y)) ≤ C.eps α * √c.s * v (y ⬝ᵥ C.L.T *ᵥ y) := by
  set z := C.R α *ᵥ tensorOfTwo y y
  have hT : 0 ≤ v (y ⬝ᵥ C.L.T *ᵥ y) := C.L.over.squaredNormAt_eq v y ▸ C.L.metric.squaredNormAt_nonneg v y
  have hφ := (hc.integral.totPos v).posSemidef
  have nonneg : 0 ≤ v (z ⬝ᵥ c.φ *ᵥ z) := map_form v z c.φ z ▸ hφ.dotProduct_mulVec_nonneg _
  have supNorm_le : supFun ((C.fil.L α).P v) (atPlace v (c.φ *ᵥ z)) ≤ √(v (z ⬝ᵥ c.φ *ᵥ z)) * √c.s := by
    refine QL.supFun_le (by positivity) fun p hp => ?_
    rw [← Real.sqrt_mul nonneg, atPlace_mulVec]
    refine Real.le_sqrt_of_sq_le ((normSq_complexValue_mulVec_le hφ _ p).trans ?_)
    rw [quad_apply, ← map_form, ← hc.exp_logBound]
    gcongr
    exact (le_supForm ((C.fil.L α).compact v) _ hp).trans (hc.supForm_le v)
  have value_le := (opNorm (c.φ *ᵥ z)).abs_le (C.L.over v ▸ (C.L.metric.posDef v).posSemidef) (atPlace v y)
  rw [quad_apply, quad_apply, ← map_form, h.lift_eq, dotProduct_comm, abs_of_nonneg nonneg, ← map_form] at value_le
  obtain zero | pos := (Real.sqrt_nonneg (v (z ⬝ᵥ c.φ *ᵥ z))).eq_or_lt
  · rw [← zero]
    positivity
  refine le_of_mul_le_mul_left ?_ pos
  rw [Real.mul_self_sqrt nonneg]
  calc _ ≤ C.eps α * supFun ((C.fil.L α).P v) (atPlace v (c.φ *ᵥ z)) * v (y ⬝ᵥ C.L.T *ᵥ y) := value_le
    _ ≤ C.eps α * (√(v (z ⬝ᵥ c.φ *ᵥ z)) * √c.s) * v (y ⬝ᵥ C.L.T *ᵥ y) := by gcongr
    _ = _ := by ring

/-- By (20.3), `𝔠² z ⊆ Σ_α` and `φ_α(z, z) ∈ 𝔠⁻⁴` for `z = R_α(y ⊗ y)`, if `𝔠 y ⊆ Σ` and `R_β(y ⊗ y) = 0` for `β >
α`. -/
theorem Valid.mem_inv_pow_four (h : C.Valid) {φ : Matrix (κ α) (κ α) E} (hφ : (C.fil.L α).HasIntegralValues φ)
    {𝔠 : FractionalIdealOf E} (h𝔠 : 𝔠 ≠ 0) (hy : idealLine 𝔠 y ≤ C.L.carrierModule)
    (hα : ∀ β, α < β → C.R β *ᵥ tensorOfTwo y y = 0) :
    C.R α *ᵥ tensorOfTwo y y ⬝ᵥ φ *ᵥ C.R α *ᵥ tensorOfTwo y y ∈ (𝔠 ^ 4)⁻¹ := by
  have smul_mem {b} (hb : b ∈ 𝔠 * 𝔠) : b • C.R α *ᵥ tensorOfTwo y y ∈ (C.fil.L α).carrierModule :=
    FractionalIdeal.mul_induction_on hb
      (fun a ha a' ha' => h.integral α y a a' (hy ⟨a, ha, rfl⟩) (hy ⟨a', ha', rfl⟩) hα)
      fun a a' ha ha' => add_smul a a' (C.R α *ᵥ tensorOfTwo y y) ▸ add_mem ha ha'
  rw [FractionalIdeal.mem_inv_iff (pow_ne_zero 4 h𝔠), show 𝔠 ^ 4 = 𝔠 * 𝔠 * (𝔠 * 𝔠) by ring]
  refine fun w hw => FractionalIdeal.mul_induction_on hw (fun b hb b' hb' => ?_) fun a a' ha ha' => ?_
  · convert isIntegral_iff_mem_one.1 (hφ _ (smul_mem hb) _ (smul_mem hb')) using 1
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, mul_comm, smul_eq_mul]
  · exact mul_add _ a a' ▸ Submodule.add_mem _ ha ha'

/-- Step 4 of the proof of Proposition 22.6: a line of positive degree for `K` is pure, if
`ε_α s_α^{1/2} T(y, y) ≤ K(y, y)` for the last `α` with `R_α(y ⊗ y) ≠ 0`. -/
theorem Valid.pure_of_deg_pos [IsTotallyReal E] [∀ α, DecidableEq (κ α)] (h : C.Valid) {cs : ∀ α, MForm E (κ α)}
    (hc : ∀ α, α ≠ ⊥ → (C.fil.L α).IsMajorized (cs α)) {K : Matrix ι ι E} (hK : TotPos K) (hy : y ≠ 0)
    (hd : 0 < (Metric.ofE K hK).degree (C.L.line y).1)
    (hle : ∀ α, α ≠ ⊥ → (∀ β, α < β → C.R β *ᵥ tensorOfTwo y y = 0) → ∀ v : Place E,
      C.eps α * √(cs α).s * v (y ⬝ᵥ C.L.T *ᵥ y) ≤ v (y ⬝ᵥ K *ᵥ y)) : C.Pure y := by
  classical
  intro α₀ h₀
  by_contra hne
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image {α | C.R α *ᵥ tensorOfTwo y y ≠ 0} id ⟨α₀, by simpa⟩
  simp only [Finset.mem_filter_univ, id] at hα hmax
  have hb : α ≠ ⊥ := ne_bot_of_le_ne_bot h₀ (hmax _ hne)
  have top (β) (hβ : α < β) : C.R β *ᵥ tensorOfTwo y y = 0 := by_contra fun e => (hmax β e).not_gt hβ
  obtain ⟨𝔠, h𝔠, e⟩ := exists_eq_idealLine (C.L.line y).asLattice.finitelyGenerated (C.L.rk_line (C.L.mem_span y) hy)
    ((C.L.span_intersection _).ge ⟨C.L.mem_span y, Submodule.mem_span_singleton_self y⟩) hy
  have pos (v : Place E) := ((hc α hb).integral.totPos v).dotProduct_mulVec_pos (mt (atPlace_eq_zero v).1 hα)
  simp only [star_trivial, ← map_form] at pos
  refine (map_ne_zero _).1 (pos (Classical.arbitrary _)).ne' (eq_zero_of_deg_pos (.ofE K hK) h𝔠 hy (e ▸ hd)
    (h.mem_inv_pow_four (hc α hb).integral.val h𝔠 (e ▸ (C.L.line y).2.le) top) fun v => ?_)
  rw [abs_of_pos (pos v), (Metric.over_ofE K hK).squaredNormAt_eq]
  exact Real.sqrt_le_iff.1 ((h.sqrt_le (hc α hb) v (h.normLe_lift v)).trans (hle α hb top v)) |>.2

end Lines

/-! ## The form `Q_ψ` -/

/-- `T'_ψ(𝔱', 𝔱') = ψ(𝔱)` for `𝔱 = 𝔱' ⊗ 𝔱'`. -/
private theorem Valid.exists_complexBilin_Tpsi (h : C.Valid) (ψ : ι → E) {v : Place E} {p : ι → ℂ} (hp : p ∈ C.L.P v) :
    ∃ p' ∈ C.L'.P v, (C.incl.map v).map (algebraMap ℝ ℂ) *ᵥ p = tensorOfTwo p' p' ∧
      complexBilin ((C.Tpsi ψ).map v) p' p' = complexValue (atPlace v ψ) p := by
  obtain ⟨p', hp', e, hu⟩ := h.squares v p hp
  refine ⟨p', hp', e, ?_⟩
  rw [Tpsi, Matrix.map_add _ (map_add v), map_add, Pi.add_apply, Pi.add_apply, hu, map_sub, map_sub, Pi.sub_apply,
    h.psi₀_eq, atPlace_mulVec, transpose_map, complexValue_pull, Complex.coe_algebraMap, e,
    show complexValue _ (tensorOfTwo p' p') = complexBilin (C.L'.T.map v) p' p' by
      simp [complexBilin_eq_sum, complexValue_apply, dotProduct, Fintype.sum_prod_type, tensorOfTwo_apply, mul_assoc,
        Function.uncurry], add_sub_cancel]

/-- Proof of D.1, Step 4: `Q_ψ` from its values at the `(w_k, w_k')`. -/
theorem Valid.Q_eq (h : C.Valid) (ψ : ι → E) : C.invᵀ * C.values (C.Tpsi ψ) * C.inv = C.Q ψ := by
  have entry {m : Type} [Fintype m] (A : Matrix m ι E) (K : Matrix m m E) (a b) :
      (Aᵀ * K * A) a b = A.col a ⬝ᵥ K *ᵥ A.col b := congrFun₂ (Matrix.mul_assoc ..) a b
  have values :
      C.values (C.Tpsi ψ) = (of fun k => tensorOfTwo (C.half.col k) (C.half.col k))ᵀᵀ * (C.Tpsi ψ ⊗ₖ C.Tpsi ψ) *
      (of fun k => tensorOfTwo (C.half.col k) (C.half.col k))ᵀ := by
    ext a b
    rw [entry, values, map_apply, entry, sq, ← tensorOfTwo_dotProduct, ← kronecker_mulVec_tensorOfTwo]
    rfl
  rw [values, Q, h.incl_eq, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Proof of Lemma 22.17. -/
theorem Valid.reference [IsTotallyReal E] (h : C.Valid) {ψ : ι → E}
    (hψ : AbsLe (C.lift₀ (ψ - C.psi₀)) (((1 / 4 : ℚ) : E) • C.L'.T)) :
    TotLe (((9 / 16 : ℚ) : E) • C.L.T) (C.Q ψ) ∧ TotLe (C.Q ψ) (((25 / 16 : ℚ) : E) • C.L.T) ∧
      C.Q ψ - sqf ψ ∈ C.ord 2 ∧ ∀ v : Place E, (∀ p ∈ C.L.P v, ‖complexValue (atPlace v ψ) p‖ ≤ 5 / 4) ∧
        ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ C.L.P v → 3 / 4 ≤ |atPlace v ψ ⬝ᵥ x| := by
  have hT (v : Place E) := (C.L'.totPos v).posSemidef
  have lo (v : Place E) : (3 / 4 : ℝ) • C.L'.T.map v ≤ (C.Tpsi ψ).map v := by
    have lower := totLe_smul_iff.1 hψ.2 v
    rw [Matrix.map_neg _ (map_neg v)] at lower
    rw [Tpsi, Matrix.map_add _ (map_add v)]
    linear_combination (norm := (apply le_of_eq; push_cast; module)) lower
  have hi (v : Place E) : (C.Tpsi ψ).map v ≤ (5 / 4 : ℝ) • C.L'.T.map v := by
    rw [Tpsi, Matrix.map_add _ (map_add v)]
    linear_combination (norm := (apply le_of_eq; push_cast; module)) totLe_smul_iff.1 hψ.1 v
  have pos (v : Place E) : ((C.Tpsi ψ).map v).PosSemidef := ((hT v).smul (by norm_num)).of_le (lo v)
  have pull (v : Place E) (F : Matrix ι' ι' E) : (C.inclᵀ * (F ⊗ₖ F) * C.incl).map v =
      (C.incl.map v)ᵀ * (F.map v ⊗ₖ F.map v) * C.incl.map v := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, kronecker_map]
  have sq (v : Place E) (c : ℝ) : (c * c) • C.L.T.map v =
      (C.incl.map v)ᵀ * ((c • C.L'.T.map v) ⊗ₖ (c • C.L'.T.map v)) * C.incl.map v := by
    rw [h.T_eq, pull, smul_kronecker, kronecker_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  have Q_eq_sq (v : Place E) {p} (hp : p ∈ C.L.P v) :
      complexBilin ((C.Q ψ).map v) p p = complexValue (atPlace v ψ) p ^ 2 := by
    obtain ⟨p', -, e, e'⟩ := h.exists_complexBilin_Tpsi ψ hp
    rw [Q, pull, complexBilin_pull, e, ← e', pow_two]
    exact complexBilin_kronecker ..
  refine ⟨smul_totLe_iff.2 fun v => ?_, totLe_smul_iff.2 fun v => ?_, (h.mem_ord_two _ ?_).2 fun y hy => ?_,
    fun v => ⟨fun p hp => ?_, fun x hx => ?_⟩⟩
  · rw [show ((9 / 16 : ℚ) : ℝ) = 3 / 4 * (3 / 4) by norm_num, sq, Q, pull]
    have := (hT v).smul (a := (3 / 4 : ℝ)) (by norm_num)
    exact conj_mono (kronecker_mono this this (lo v) (lo v)) _ᵀ
  · rw [show ((25 / 16 : ℚ) : ℝ) = 5 / 4 * (5 / 4) by norm_num, sq, Q, pull]
    exact conj_mono (kronecker_mono (pos v) (pos v) (hi v) (hi v)) _ᵀ
  · have : (C.Tpsi ψ).IsSymm := C.L'.totPos.isSymm.add (h.net.symm (ψ - C.psi₀))
    exact h.mem_space.2 ((IsSymm.conj (by ext; simp [this.apply]) _ᵀ).sub (isSymm_sqf ψ))
  · obtain rfl | h0 := eq_or_ne y 0
    · simp
    obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
    obtain ⟨c, c0, hc⟩ := h.exists_smul_mem h0 hy v
    have : complexBilin ((C.Q ψ - sqf ψ).map v) (castVec (algebraMap ℝ ℂ) (c • atPlace v y))
        (castVec (algebraMap ℝ ℂ) (c • atPlace v y)) = 0 := by
      rw [Matrix.map_sub _ (map_sub v), map_sub, Pi.sub_apply, Pi.sub_apply, Q_eq_sq v hc, map_sqf,
        complexBilin_vecMulVec, pow_two, sub_self]
    rw [complexBilin_ofReal, Complex.ofReal_eq_zero] at this
    simpa [bilin_apply, ← map_form, c0] using this
  · obtain ⟨p', hp', -, e⟩ := h.exists_complexBilin_Tpsi ψ hp
    calc _ = ‖complexBilin ((C.Tpsi ψ).map v) p' p'‖ := by rw [e]
      _ ≤ hermitianProduct ((C.Tpsi ψ).map v) p' :=
        norm_complexBilin_le p' le_rfl ((neg_nonpos.2 (pos v).nonneg).trans (pos v).nonneg)
      _ ≤ 5 / 4 := by simpa [C.L'.unit v p' hp'] using hermitianProduct_mono (hi v) p'
  · obtain ⟨p', hp', square, value⟩ := h.exists_complexBilin_Tpsi ψ hx
    have real (i j) : (p' i * p' j).im = 0 := by
      simpa [mulVec, dotProduct, tensorOfTwo_apply] using congrArg Complex.im (congrFun square (i, j)).symm
    calc (3 / 4 : ℝ) ≤ hermitianProduct ((C.Tpsi ψ).map v) p' := by
          simpa [C.L'.unit v p' hp'] using hermitianProduct_mono (lo v) p'
      _ = _ := by
          rw [← norm_complexBilin_eq_herm (pos v) real, value]
          exact (congrArg _ (complexValue_ofReal ..)).trans (Complex.norm_real _)

end Calculus

end QL.Descent
