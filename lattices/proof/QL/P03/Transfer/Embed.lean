/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Levels
import QL.P03.Transfer.Overlattice
public import QL.P02.QFinite.Sample
public import QL.P02.Solutions
import QL.P02.Q.Step
import QL.P02.Iterate.Alg

/-! # Paper 3, Section 16: what the two constructions share

The grid `𝔾 = X^*/R`, the vectors `(σ (w + l x), χ l)` of `Emb(x)`, and the procedure of Corollary 2.7. -/

public section

namespace QL.P03

open P02 QL.Draw Euclid Matrix Real Alg
open scoped ENNReal InnerProductSpace

variable {n nb l p : ℕ} {b : List (QVec n)} {s2 : ℚ}

/-- A marked line comes first; its value is stored for what follows. -/
theorem hfast_stored [HMode] [Phase] {Γ : Ctx} {a o c : Γ.ι → ℕ} {α γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    {y : ∀ i, α i} {line} {t : ∀ p : (Γ.ext α fun i x => x = y i).ι, Alg holeSig (γ p.1)} (hy : Poly Γ y)
    (h : HFast (Γ.ext α fun i x => x = y i) (fun p => a p.1) (fun p => o p.1) (fun _ => 1) (fun p => c p.1) t) :
    HFast Γ a o (fun _ => 1) c fun i => (Alg.step line (y i)).bind fun _ => t ⟨i, _, rfl⟩ := by
  have first : HFast Γ a o (fun _ => 0) (fun _ => 0) fun i => .step line (y i) :=
    ⟨.step _ hy, fun _ => .step, fun _ => zero_le, _, .const 0, fun _ => zero_le⟩
  refine (first.bind (N' := fun _ => 1) (c' := c) ?_).mono (.const 1) (by simp) (by simp)
  refine (h.le (Ctx.Le.refl.ext.cut .var fun p => out_step.1 p.2.2)).congr ?_
  rintro ⟨i, x, out⟩
  obtain rfl := out_step.1 out
  rfl

/-! ## The grid -/

/-- Fact 1.5 (b) for the points of `𝔾`. -/
theorem pr_gLaw_tail (h : Indep b) (len : b.length ≤ nb) {s t : ℝ} (hs : 0 < s) (ht : (√(2 * π))⁻¹ ≤ t) :
    (gridGaussian (fam b) l s).prob {e | t * √nb * s ≤ ‖toSpace (gptQ b l e)‖} ≤ tailFn t ^ nb := by
  rw [gLaw_eq_xLaw]
  refine (PMF.pr_mono _ fun e he => ?_).trans (h.isBasis.dual.pr_xLaw_tail (r := 2 ^ l * s) (by positivity) len ht)
  rw [Set.mem_ofPred_eq, vecR_gptQ h, gpt_eq, norm_smul, norm_inv, norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ (by positivity)] at he
  exact (mul_left_comm ..).trans_le he

/-- The basis `b` and the width `s = √s2` are as in Corollary 2.7 and Section 2.4, with `nb` in place of `n`. -/
@[sign] structure GridOk (b : List (QVec n)) (nb : ℕ) (s2 : ℚ) : Prop where
  indep : Indep b
  ne : b ≠ []
  length_le : b.length ≤ nb
  large : 16 ≤ nb
  pos : 0 < s2

namespace GridOk

variable (h : GridOk b nb s2)
include h

/-- `R = 2^l` is the least power of two that satisfies `R ≥ 2` and (Discretization) for `r = √2/s`. -/
theorem isLeast_lgGrid : IsLeast {l | 1 ≤ l ∧ Fine (fam b) l nb (√2 / √s2)} (lgGrid b nb s2) := by
  have iff_le (l) : Fine (fam b) l nb (√2 / √s2) ↔ ⌈16 * nb * (2 / s2) * maxNormSq (dualL b)⌉₊ ≤ 4 ^ l := by
    have factor : (0 : ℚ) < 16 * nb * (2 / s2) := by positivity
    rw [← sqrt_div zero_le_two, show (2 / s2 : ℝ) = (2 / s2 : ℚ) by simp, fine_iff h.indep (by positivity), Nat.ceil_le,
      ← le_div_iff₀' factor, maxNormSq_le_iff (by positivity)]
    simp only [le_div_iff₀' factor, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨⟨le_max_left .., (iff_le _).2 ?_⟩, fun l ⟨one_le, fine⟩ => max_le one_le ?_⟩
  · exact (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right ..))
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 ((iff_le l).1 fine)

theorem fine : Fine (fam b) (lgGrid b nb s2) nb (√2 / √s2) := h.isLeast_lgGrid.1.2

/-- By (Discretization), the basis of `𝔾` and the width `s` satisfy the hypothesis of Fact 1.5 (d). -/
theorem gridWide : GridWide b (lgGrid b nb s2) s2 := by
  have s0 : (0 : ℝ) < √s2 := sqrt_pos.2 (mod_cast h.pos)
  refine ⟨h.pos, fun c => ?_⟩
  have fine := h.fine c
  rw [mul_right_comm, ← mul_div_assoc, div_le_iff₀ s0] at fine
  grw [log_div_pi_le h.length_le (le_trans (by norm_num) h.large), ← fine, ← one_le_sqrt.2 (one_le_two (α := ℝ))]
  nlinarith [mul_nonneg (sqrt_nonneg (nb : ℝ)) (norm_nonneg (dualFamily (fam b) c))]

/-- The function `f` of the sample is at most `g + r` outside the set `A`. -/
theorem wp_gridDraw_le (hp : 8 ≤ p) {f : Coefficients b.length → ℝ≥0∞} (hf : ∀ e, f e ≤ 1)
    {g : Coefficients b.length → ℝ} (hg : ∀ e, g e ∈ Set.Icc 0 1) {r c : ℝ} (h0 : 0 ≤ r)
    {A : Set (Coefficients b.length)} (hA : (gridGaussian (fam b) (lgGrid b nb s2) √s2).prob A ≤ c)
    (le : ∀ e ∉ A, f e ≤ .ofReal (g e) + .ofReal r) :
    (drawG b (lgGrid b nb s2) s2 p).wp (Laws.fair.fn 0) 0 f ≤
      .ofReal ((gridGaussian (fam b) (lgGrid b nb s2) √s2).expectation g + (c + r) + 2⁻¹ ^ p) := by
  classical
  have tv := h.indep.tv_drawGLaw h.gridWide hp
  generalize gridGaussian (fam b) (lgGrid b nb s2) √s2 = μ at *
  refine (dist_drawG _ _ _ _ f).trans_le ((PMF.tsum_mul_le_add_tv _ μ hf).trans ?_)
  have mean : (𝔼⁻ e ← μ, .ofReal (g e)) = .ofReal (μ.expectation g) := PMF.HasEx.tsum_mul_ofReal (hg · |>.1)
  have split (e) : f e ≤ .ofReal (g e) + ((if e ∈ A then 1 else 0) + .ofReal r) := by
    split_ifs with he
    · exact (hf e).trans (le_self_add.trans le_add_self)
    · simpa using le e he
  have ex0 : 0 ≤ μ.expectation g := tsum_nonneg fun e => mul_nonneg (μ.real_nonneg e) (hg e).1
  have c0 : 0 ≤ c := (μ.pr_nonneg A).trans hA
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ex0 (by positivity),
    ENNReal.ofReal_add c0 h0]
  grw [PMF.tsum_mul_mono fun e _ => split e, PMF.tsum_mul_add, PMF.tsum_mul_add, mean, PMF.tsum_mul_ite,
    PMF.tsum_mul_const, tv, ← hA]
  rfl

end GridOk

/-! ## The vectors of the embedding lattice -/

/-- `ℝ^(n+1) = ℝ^n ⊕ ℝ` -/
@[expose] noncomputable def toExt (n : ℕ) : Vec (Fin (n + 1)) ≃ₗᵢ[ℝ] Ext (Vec (Fin n)) where
  toFun v := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init v.ofLp), v (.last n))
  invFun G := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) G.fst.ofLp G.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by simp
  right_inv G := by simp; rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    rfl

section
variable {B : QMat n} {σ χ : ℚ} {x u : QVec n} {v : QVec (n + 1)}

@[simp] theorem toExt_fst (v : Vec (Fin (n + 1))) : (toExt n v).fst = WithLp.toLp 2 (Fin.init v.ofLp) := rfl

@[simp] theorem toExt_snd (v : Vec (Fin (n + 1))) : (toExt n v).snd = v (.last n) := rfl

theorem toExt_lamBasis (w : Fin (n + 1) → ℝ) : toExt n (WithLp.toLp 2 (matR (lamBasis B σ χ x) *ᵥ w)) =
    WithLp.toLp 2 ((σ : ℝ)⁻¹ • WithLp.toLp 2 (matR B *ᵥ Fin.init w),
      (w (.last n) - ⟪toSpace x, WithLp.toLp 2 (matR B *ᵥ Fin.init w)⟫_ℝ) / χ) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ((toExt_fst _).trans ?_) ((toExt_snd _).trans ?_))
  · ext i
    simp [Fin.init, mulVec, dotProduct, Fin.sum_univ_castSucc, lamBasis, Finset.mul_sum, div_eq_inv_mul, mul_assoc]
  · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, lamBasis, PiLp.inner_apply, castPoint_apply, eq_ratCast,
      Fin.init]
    simp [Finset.mul_sum, Finset.sum_mul, div_eq_inv_mul, mul_sub]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    ring

theorem isUnit_det_lamBasis (hB : IsUnit B.det) (hσ : 0 < σ) (hχ : 0 < χ) : IsUnit (lamBasis B σ χ x).det := by
  rw [← isUnit_det_map_iff (Rat.castHom ℝ), isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨w, hw, h⟩
  have e := toExt_lamBasis (B := B) (σ := σ) (χ := χ) (x := x) w
  rw [h, WithLp.toLp_zero, map_zero] at e
  have first : matR B *ᵥ Fin.init w = 0 := by simpa [hσ.ne'] using (congrArg WithLp.fst e).symm
  have last : w (.last n) = 0 := by simpa [first, hχ.ne'] using (congrArg WithLp.snd e).symm
  have init : Fin.init w = 0 := eq_zero_of_mulVec_eq_zero (isUnit_det_map (Rat.castHom ℝ) hB).ne_zero first
  refine hw (funext fun i => ?_)
  cases i using Fin.lastCases
  exacts [last, congrFun init _]

theorem toExt_mem_lamOf {v : Vec (Fin (n + 1))} :
    toExt n v ∈ lamOf (latM (matR B)) σ χ (toSpace x) ↔ v ∈ latM (matR (lamBasis B σ χ x)) := by
  rw [mem_latM_iff_mulVec]
  constructor
  · rintro ⟨y, hy, i, e⟩
    obtain ⟨z, hz⟩ := mem_latM_iff_mulVec.1 hy
    refine ⟨Fin.snoc (α := fun _ => ℤ) z i, ?_⟩
    rw [← WithLp.toLp_injective 2 |>.eq_iff, ← (toExt n).injective.eq_iff, WithLp.toLp_ofLp, e, toExt_lamBasis,
      ← WithLp.toLp_ofLp 2 y, hz]
    simp [Fin.init_def]
  · rintro ⟨z, hz⟩
    rw [← WithLp.toLp_ofLp 2 v, hz, toExt_lamBasis]
    exact ⟨_, mem_latM_iff_mulVec.2 ⟨Fin.init z, rfl⟩, z (.last n), rfl⟩

theorem toExt_mem_emb (hB : IsUnit B.det) (hσ : 0 < σ) (hχ : 0 < χ) {v : Vec (Fin (n + 1))} :
    toExt n v ∈ emb (latM (matR B)) σ χ (toSpace x) ↔ v ∈ dual (latM (matR (lamBasis B σ χ x))) := by
  have h := isFullRankLattice_latM (isUnit_det_map (Rat.castHom ℝ) hB).ne_zero
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hχ' : (0 : ℝ) < χ := by exact_mod_cast hχ
  rw [← dual_lamOf h.isLattice hσ' hχ' (h.top ▸ Submodule.mem_top), mem_dual, mem_dual, (spans_lamOf h hσ' hχ' _).top,
    (isFullRankLattice_latM (isUnit_det_map (Rat.castHom ℝ) (isUnit_det_lamBasis hB hσ hχ)).ne_zero).top,
    (toExt n).surjective.forall]
  simp only [Submodule.mem_top, toExt_mem_lamOf, LinearIsometryEquiv.inner_map_map]

theorem latL_cols (B : QMat n) : latL (cols B) = latM (matR B) := (lat_eq_latL B).symm

theorem mem_dualL_cols (hB : IsUnit B.det) : x ∈ listSpan ℤ (dualL (cols B)) ↔ toSpace x ∈ dual (latM (matR B)) := by
  rw [mem_spanZ, (indep_cols_iff.2 hB.ne_zero).latL_dualL.2, latL_cols]

theorem InEmb.far_mem (h : InEmb b σ χ x v) (hx : x - u ∈ listSpan ℤ (dualL b)) :
    far x u (embParts σ χ x v) ∈ listSpan ℤ (dualL b) :=
  add_mem h.2 (by rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem hx _)

variable (hσ : 0 < σ) (hχ : 0 < χ)
include hσ hχ

/-- `v = (σ (w' + l u), χ l)` -/
private theorem toExt_eq (h : (v (.last n) / χ).den = 1) (u : QVec n) : toExt n (toSpace v) = WithLp.toLp 2
    ((σ : ℝ) • (toSpace (far x u (embParts σ χ x v)) + (embParts σ χ x v).2 • toSpace u),
      (χ : ℝ) * (embParts σ χ x v).2) := by
  have init : Fin.init v = σ • (far x u (embParts σ χ x v) + ((embParts σ χ x v).2 : ℚ) • u) := by
    simp [far, embParts, smul_sub, hσ.ne']
  have last : v (.last n) = χ * (embParts σ χ x v).2 := by
    rw [embParts, Rat.coe_int_num_of_den_eq_one h, mul_div_cancel₀ _ hχ.ne']
  change WithLp.toLp 2 (toSpace (Fin.init v), ((v (.last n) : ℚ) : ℝ)) = _
  conv_lhs => rw [init, last, toSpace_smul, map_add toSpace, toSpace_smul, Rat.cast_mul, Rat.cast_intCast,
    Int.cast_smul_eq_zsmul]

theorem inEmb_iff (hB : IsUnit B.det) :
    InEmb (cols B) σ χ x v ↔ toSpace v ∈ dual (latM (matR (lamBasis B σ χ x))) := by
  rw [← toExt_mem_emb hB hσ hχ, InEmb, mem_dualL_cols hB]
  refine ⟨fun ⟨den, mem⟩ => ⟨_, mem, _, by simpa [far] using toExt_eq (x := x) hσ hχ den x⟩, fun ⟨w, hw, l, e⟩ => ?_⟩
  have init : toSpace (Fin.init v) = (σ : ℝ) • (w + l • toSpace x) := congrArg WithLp.fst e
  have last : v (.last n) / χ = l := by
    rw [div_eq_iff hχ.ne', mul_comm]
    exact_mod_cast (show ((v (.last n) : ℚ) : ℝ) = χ * l from congrArg WithLp.snd e)
  refine ⟨by rw [last, Rat.den_intCast], ?_⟩
  rwa [embParts, last, Rat.num_intCast, map_sub toSpace, toSpace_smul, toSpace_smul, init, Rat.cast_inv,
    inv_smul_smul₀ (mod_cast hσ.ne'), Rat.cast_intCast, Int.cast_smul_eq_zsmul, add_sub_cancel_right]

/-- The bound of Lemma 3.5 for `w'`. -/
theorem InEmb.norm_far_le (h : InEmb b σ χ x v) {t : ℝ} (le : ‖toSpace v‖ ≤ t) (hu : σ * ‖toSpace u‖ ≤ χ) :
    ‖toSpace (far x u (embParts σ χ x v))‖ ≤ √2 * t / σ := by
  have hσ' : (0 : ℝ) < σ := mod_cast hσ
  have hχ' : (0 : ℝ) < χ := mod_cast hχ
  have t0 := (norm_nonneg _).trans le
  rw [← (toExt n).norm_map, toExt_eq (x := x) hσ hχ h.1 u] at le
  refine (norm_le_of_emb hσ' hχ' le).trans ?_
  gcongr
  rw [← mul_pow, ← div_pow]
  linarith [pow_le_one₀ (n := 2) (by positivity) ((div_le_one hχ').2 hu)]

/-- If `w' = 0`, then `l ≠ 0` and `x + w/l = u`. -/
theorem InEmb.stops (h : InEmb b σ χ x v) (ne : v ≠ 0) (hx : x - u ∈ listSpan ℤ (dualL b))
    (e : far x u (embParts σ χ x v) = 0) :
    Stops b (embParts σ χ x v) ∧ x + ((embParts σ χ x v).2 : ℚ)⁻¹ • (embParts σ χ x v).1 = u := by
  have l0 : (embParts σ χ x v).2 ≠ 0 := fun l0 =>
    ne (toSpace_injective ((toExt n).injective (by simp [toExt_eq (x := x) hσ hχ h.1 u, e, l0])))
  have quot : ((embParts σ χ x v).2 : ℚ)⁻¹ • (embParts σ χ x v).1 = -(x - u) := by
    rw [eq_neg_of_add_eq_zero_left e, smul_neg, inv_smul_smul₀ (Int.cast_ne_zero.2 l0)]
  exact ⟨⟨l0, quot ▸ neg_mem hx⟩, by simp [quot]⟩

end

/-! ## The procedure of Corollary 2.7 -/

theorem subst_collect {S S' : Interface} {j N : ℕ} (t : Alg S (Coefficients b.length)) (h : ∀ q, Alg S' (S.Answer q)) :
    (collect b nb s2 j N t).subst h = collect b nb s2 j N (t.subst h) := by
  simp only [collect, keepShort, forEach, subst]
  congr 2
  funext ⟨l, s⟩
  cases l <;> rfl

theorem GridOk.prob_collect (h : GridOk b nb s2) {S : Interface} {L : Laws S} {w j N : ℕ}
    {D : HBox (b.length * lgGrid b nb s2) (b.length * w)} (hf : 1 - (boxDecoder D).success (fam b) √s2 ≤ 0.003)
    {qs : Alg S (Coefficients b.length)} {μ} (hqs : qs.Dist L μ)
    (near : (boxDecoder D).NearQ (fam b) nb √s2 (√2 / √s2) μ) (hj : j ≤ b.length) {e : ℝ} (he : 0 < e) (he' : e < 1)
    (hN : 54 * (j + log (1 / e)) ≤ N) :
    ((collect b nb s2 j N qs).prob L fun o => ¬∃ U ∈ o,
      U.length = j ∧ Indep U ∧ ∀ y ∈ U, toSpace y ∈ latL b ∧ ‖toSpace y‖ ≤ √(2 * nb) / √s2) ≤ .ofReal e := by
  have hs : (0 : ℝ) < s2 := mod_cast h.pos
  rw [collect, prob_bind_pure]
  refine le_trans (prob_mono fun U _ no hU => no ⟨U, ite_eq_right hU.1.not_lt, hU⟩)
    (pr_keepShort_qsample (upper_laws L) h.indep (List.length_pos_iff.2 h.ne) h.length_le h.large (le_max_left ..) _
      (sqrt_pos.2 hs) hf h.fine hqs near (by simp [sq_sqrt hs.le]) hj he he' hN)

/-! ## Running times -/

variable {Γ : Ctx} {n nb p a o j N c : Γ.ι → ℕ} {b : ∀ i, List (QVec (n i))} {s2 σ χ : Γ.ι → ℚ} {x : ∀ i, QVec (n i)}
  {y : ∀ i, QVec (n i) × ℤ}

@[poly] theorem poly_lamBasis {B : ∀ i, QMat (n i)} (hB : Poly Γ B) (hσ : Poly Γ σ) (hχ : Poly Γ χ) (hx : Poly Γ x) :
    Poly Γ fun i => lamBasis (B i) (σ i) (χ i) (x i) := by
  have hn := hB.enum_of_matrix.un
  poly [lamBasis]

derive_poly embParts given unary n
derive_poly far

section
variable (hD : Poly Γ fun i => dualL (b i))
include hD

theorem poly_lgGrid (hnb : Poly Γ nb) (hs : Poly Γ s2) : PolyU Γ fun i => lgGrid (b i) (nb i) (s2 i) := by
  unfold lgGrid
  poly

theorem poly_stops (hy : Poly Γ y) : Poly Γ fun i => Stops (b i) (y i) := by
  exact Poly.and' (by poly) (poly_mem_spanZ (by poly) hD)

variable (hn : PolyU Γ n)
include hn

theorem poly_inEmb {v : ∀ i, QVec (n i + 1)} (hσ : Poly Γ σ) (hχ : Poly Γ χ) (hx : Poly Γ x) (hv : Poly Γ v) :
    Poly Γ fun i => InEmb (b i) (σ i) (χ i) (x i) (v i) := Poly.and' (by poly) (poly_mem_spanZ (by poly) hD)

end

variable (hn : PolyU Γ n) (hb : Poly Γ b)
include hn hb

theorem hfast_collect [HMode] [Phase] (hnb : Poly Γ nb) (hs : Poly Γ s2) (hj : Poly Γ j) (hN : PolyU Γ N) {qs}
    (hqs : HFast Γ a o (fun _ => 1) c qs) :
    HFast Γ a o (fun _ => 1) (fun i => N i * c i) fun i => collect (b i) (nb i) (s2 i) (j i) (N i) (qs i) :=
  (P02.hfast_keepShort (hqs.map (poly_xptQ hn.weaken hb.weaken .var)) (by poly) hj hN).map (by poly)

variable (hnb : PolyU Γ nb) (hs : Poly Γ s2) (ok : ∀ i, GridOk (b i) (nb i) (s2 i))
  (hl : PolyU Γ fun i => lgGrid (b i) (nb i) (s2 i))
include hs ok hl

/-- The numbers of the sampler for `D_(𝔾,s)` are recorded; all draws of what follows read them. -/
theorem brisk_gridNumbers {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {k : ∀ i, Klein.Ortho (b i).length → Alg (S i) (α i)} {line : List ℕ}
    (hD : Poly Γ fun i => dualL (b i)) (hp : PolyU Γ p) :
      let g i := Klein.ortho (fineGram (b i) (lgGrid (b i) (nb i) (s2 i))) (s2 i)
      (∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → Brisk Δ (fun _ => ⊤) (fun j => Draw.kleinFrom 0 (p (φ j)) (g (φ j))) →
        Brisk Δ (fun j => ans (φ j)) fun j => k (φ j) (g (φ j))) →
      Brisk Γ ans fun i => (Alg.step line (g i)).bind (k i) := by
  intro g rest
  have indep i := (ok i).indep
  refine .share (poly_dualFrame (poly_inv_of_dual hn hb hD indep) indep) fun frame => ?_
  have inverse := frame.fst
  refine .share (a := fun j => fineGram (b j.1) (lgGrid (b j.1) (nb j.1) (s2 j.1))) (by poly [fineGram]) fun gram =>
    .step_share (poly_fineOrtho frame.weaken hs.weaken.weaken hl.weaken.weaken) fun numbers => ?_
  exact rest Ctx.Le.refl.ext.ext.ext (Draw.swift_kleinFrom hb.un_length.weaken⁺ gram.weaken
    (poly_zero hb.un_length.weaken⁺) (fun _ => (indep _).posDef_fineGram _) (fun _ => (ok _).pos.le) hp.weaken⁺ numbers)

omit hn in
include hnb in
/-- QSample for the decoders on `𝔾`. -/
theorem exists_gridSample [HMode] [Phase] [Among] [Turns] [Turns.Built] (hΓ : (QCtx.of Γ).Ok) {w : Γ.ι → ℕ}
    (hw : PolyU Γ w) :
    ∃ qs : ∀ i, Alg holeSig (Coefficients (b i).length),
      HFast Γ (fun i => (b i).length * lgGrid (b i) (nb i) (s2 i)) (fun i => (b i).length * w i) (fun _ => 1)
        (fun _ => 2) qs ∧
      (∀ i, Follows ((b i).length * lgGrid (b i) (nb i) (s2 i)) ((b i).length * w i)
        (qsampleP (b i) (nb i) (lgGrid (b i) (nb i) (s2 i)) (s2 i) (2 / s2 i)) (qs i)) ∧
      ∀ i (β : HBox ((b i).length * lgGrid (b i) (nb i) (s2 i)) ((b i).length * w i)), Among.ok β.env → ∃ μ,
        (qs i).Dist (holeLaws β) μ ∧ (boxDecoder β).NearQ (fam (b i)) (nb i) √(s2 i) (√2 / √(s2 i)) μ := by
  have width (i) : 1 / s2 i ≤ 2 / s2 i := div_le_div_of_nonneg_right one_le_two (ok i).pos.le
  have fine (i) : Fine (fam (b i)) (lgGrid (b i) (nb i) (s2 i)) (nb i) √(2 / s2 i : ℚ) := by simpa using (ok i).fine
  obtain ⟨qs, does⟩ := does_qsample hΓ hb hs (by poly) hnb hl hw (ok · |>.indep) (ok · |>.length_le)
    (fun i => le_trans (by norm_num) (ok i).large) (ok · |>.pos) width fun i => (fine i).grid (width i)
  exact ⟨qs, does.fast, does.follows, fun i β env => (does.exists_law i β env).imp fun μ law =>
    ⟨law.1, by simpa using Decoder.nearQ_of_le (law.2 (fine i))⟩⟩

end QL.P03
