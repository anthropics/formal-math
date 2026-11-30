/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.String
import QL.P02.Q.Step
import QL.Lattice.Gauss.Op.Conv
import QL.P03.Decoding.Reversed
import QL.P03.ExtrapolateWeights
public import QL.P03.Decoding.Quantum
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Basic
public import QL.Gauss.Weight.TailFn
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 3, proof of Proposition 11.7: the decoder, its failure probability and its circuit -/

public section

namespace QL.P03

open P02 Matrix Real Alg MeasureTheory
open Euclid (mem_spannedLattice)
open scoped ENNReal Pointwise

open Euclid in
/-- For `z ∼ D_(Λ, a)` and `e₀ ∼ ν_b`, the distribution of `z + e₀` is within `2ι / (1 - ι)` of `ν_c`, where
`c² = a² + b²`. The square is completed in `rhoOp_mul_rhoOp`, on which `tv_mix_add_le` rests; by Fact 1.5 (a), the
factor `ρ_(ab/c)(Λ - ·)` of the density is constant up to a factor in `[1 - ι, 1 + ι]`. -/
private theorem tv_mix_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Λ : Submodule ℤ V} {a b c ι : ℝ} (h : IsFullRankLattice Λ)
    (ha : 0 < a) (hb : 0 < b) (e : c ^ 2 = a ^ 2 + b ^ 2) (hc : 0 < c)
    (le : gaussianMass (a * b / c)⁻¹ ((dual Λ : Set V) \ {0}) ≤ ι) (lt : ι < 1) :
    ((cosetLaw Λ a 0).mix fun z => (gaussianMeasure V b).map (z + ·)).totalVariation (gaussianMeasure V c) ≤
      2 * ι / (1 - ι) := by
  obtain rfl : c = √(a ^ 2 + b ^ 2) := by rw [← e, sqrt_sq hc.le]
  have flat := nearConst_rhoCoset h.isLattice h.top (by positivity) ((flatness_eq ..).trans_le le)
  have := flat.nonneg
  rw [cosetLaw, PMF.mix_map]
  refine (tv_mix_add_le h.isLattice ha hb flat lt 0).trans ?_
  logs

variable {n p : ℕ}

namespace Str

variable {s : Str n p}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {b : Fin s.ψ.k → F}

private theorem Formed.gram_e (h : s.Formed) : gram ℝ (Sp.e (s.ψ.G s.B s.τ2)) = (s.ψ.G s.B s.τ2)⁻¹ := by
  ext i j
  simp [gram, Sp.inner_eq h.posDef, Sp.e, bilin_apply]

omit [FiniteDimensional ℝ F] in
/-- P03, proof of Proposition 11.7: the isometry from `M_ψ` onto `τ X` sends `ℤ^k ⊂ V_ψ` onto `τ⁻¹ X*`: after scaling by
`1/τ`, the dual basis has the Gram matrix of the basis `(𝐞_j)`. -/
private theorem Formed.gram_dual (h : s.Formed) (hb : gram ℝ b = (s.τ2 : ℝ)⁻¹ • s.Γ.map re) :
    gram ℝ (Euclid.dualFamily b) = (s.τ2 : ℝ) • gram ℝ (Sp.e (s.ψ.G s.B s.τ2)) := by
  have hτ : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  have hb' := isBasis_spannedLattice (posDef_gram_iff_linearIndependent.1 (hb ▸ h.posDef.smul (inv_pos.2 hτ)))
  have := (posDef_gram_iff_linearIndependent.2 hb'.dual.indep).isUnit_det
  rw [← nonsing_inv_nonsing_inv _ this, hb'.inv_gram_dual, hb, h.gram_e]
  refine inv_eq_right_inv ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  exact mul_nonsing_inv _ h.posDef.isUnit_det

/-- `‖𝐞_j‖² = (Γ⁻¹)_jj` -/
private theorem Formed.normSq_e (h : s.Formed) (j) : ‖Sp.e (s.ψ.G s.B s.τ2) j‖ ^ 2 = (s.Γ⁻¹ j j : ℚ) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (congrFun₂ h.gram_e j j).trans (congrFun₂ ((Matrix.inv_map_ringHom _) s.Γ) j j)

private theorem Formed.lgR_spec (h : s.Formed) (j) : 4 * s.κ ^ 2 * √s.n₈ * ‖Sp.e (s.ψ.G s.B s.τ2) j‖ ≤ 2 ^ s.lgR := by
  have e := h.normSq_e j
  have le : 16 * s.κ ^ 4 * s.n₈ * s.Γ⁻¹ j j ≤ (4 ^ s.lgR : ℕ) := by
    rw [← Nat.ceil_le]
    let bound (j) : ℕ := ⌈16 * s.κ ^ 4 * s.n₈ * s.Γ⁻¹ j j⌉₊
    calc bound j ≤ Finset.univ.sup bound := Finset.le_sup (Finset.mem_univ j)
      _ ≤ 4 ^ Nat.clog 4 (Finset.univ.sup bound) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 4 ^ s.lgR := Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
  logs

/-- `R = 2^lgR` is the least power of two `R ≥ 2` with `R ≥ 4 κ² max{n,8}^(1/2) max_j ‖𝐞_j‖`. -/
theorem Formed.isLeast_lgR (h : s.Formed) :
    IsLeast {l | 1 ≤ l ∧ ∀ j, 4 * s.κ ^ 2 * √s.n₈ * ‖Sp.e (s.ψ.G s.B s.τ2) j‖ ≤ 2 ^ l} s.lgR := by
  refine ⟨⟨le_max_left .., h.lgR_spec⟩, fun l ⟨pos, large⟩ => max_le pos ((Nat.clog_le_iff_le_pow (by norm_num)).2
    (Finset.sup_le fun j _ => Nat.ceil_le.2 ?_))⟩
  logs [large j, h.normSq_e j]

omit [FiniteDimensional ℝ F] in
/-- The step «The lattice»: (Discretization) holds for every basis with the Gram matrix `τ⁻² Γ`. -/
theorem Formed.fine (h : s.Formed) (hb : gram ℝ b = (s.τ2 : ℝ)⁻¹ • s.Γ.map re) : Fine b s.lgR s.n₈ (s.κ / √s.τ2) := by
  intro j
  have hτ : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  have e : ‖Euclid.dualFamily b j‖ = √s.τ2 * ‖Sp.e (s.ψ.G s.B s.τ2) j‖ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt hτ.le, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact congrFun₂ (h.gram_dual hb) j j
  logs [h.isLeast_lgR.1.2 j, (Nat.succ_pos _ : 0 < s.κ)]

/-- `r₀² = r² - 1/κ² > 0`, as `1/r = κ - 1`. -/
private theorem Check.r₀Sq_mem (h : s.Check) : 0 < s.r₀Sq ∧ s.r₀Sq ≤ 1 := by
  have J_pos : (0 : ℚ) < s.J := mod_cast h.site.J
  have lt : 1 / (s.κ : ℚ) ^ 2 < s.rSq := by
    rw [rSq]
    gcongr
    simp [kappa]
  exact ⟨sub_pos.2 lt, (sub_le_self _ (by positivity)).trans h.rSq_mem.2⟩

variable (s) in
/-- `s₃ = (κ² + 1/r₀²)^(-1/2)` -/
private noncomputable def s₃ : ℝ := (√(s.κ ^ 2 + 1 / s.r₀Sq))⁻¹

/-- `s₃ = r₀ / (κ r)` -/
private theorem Check.s₃_eq (h : s.Check) : s.s₃ = 1 / s.κ * √s.r₀Sq / (1 / (2 * s.J)) := by
  have J_pos : (0 : ℝ) < s.J := mod_cast h.site.J
  have hκ : (0 : ℝ) < s.κ := mod_cast Nat.succ_pos _
  have hr : (0 : ℝ) < s.r₀Sq := mod_cast h.r₀Sq_mem.1
  have sum : (s.r₀Sq : ℝ) + 1 / s.κ ^ 2 = (1 / (2 * s.J)) ^ 2 := by
    rw [r₀Sq, rSq]
    push_cast
    ring
  rw [s₃, ← sq_eq_sq₀ (by positivity) (by positivity), inv_pow, sq_sqrt (by positivity), div_pow, mul_pow,
    sq_sqrt hr.le, ← sum]
  field

/-- `1/r = κ - 1` -/
private theorem inv_r : (1 / (2 * s.J) : ℝ)⁻¹ = s.κ - 1 := by simp [kappa]

/-- P03, proof of Proposition 11.7: `s₃² = (2κ - 1) / κ⁴ ≥ κ⁻⁴`, as `1/r = κ - 1`. -/
private theorem Check.le_s₃ (h : s.Check) : (s.κ ^ 2 : ℝ)⁻¹ ≤ s.s₃ := by
  have hκ : (1 : ℝ) ≤ s.κ := mod_cast Nat.succ_pos _
  have hJ : (0 : ℝ) < s.J := mod_cast h.site.J
  have hr : (0 : ℝ) < s.r₀Sq := mod_cast h.r₀Sq_mem.1
  have twice : (2 * s.J : ℝ) = s.κ - 1 := by rw [← inv_r, one_div, inv_inv]
  have ne : (s.κ - 1 : ℝ) ≠ 0 := twice ▸ by positivity
  refine le_of_sq_le_sq ?_ (inv_nonneg.2 (sqrt_nonneg _))
  calc _ = 1 / (s.κ : ℝ) ^ 4 := by field
    _ ≤ (2 * s.κ - 1) / s.κ ^ 4 := by gcongr; linarith
    _ = s.s₃ ^ 2 := by
        rw [h.s₃_eq, div_pow, mul_pow, sq_sqrt hr.le, r₀Sq, rSq]
        push_cast
        rw [twice]
        field

/-- P03, proof of Proposition 11.7: the nonzero vectors of `s₃ R M_ψ` have norm at least `4 max{n,8}^(1/2)`. Some
coefficient `⟨𝐞_j, y⟩` is a nonzero integer, so that `‖y‖ ≥ 1 / max ‖𝐞_j‖` (`long`). -/
private theorem Check.le_norm (h : s.Check) {y : s.V} (hy : y ∈ spannedLattice (Sp.c (s.ψ.G s.B s.τ2))) (ne : y ≠ 0) :
    4 * √s.n₈ ≤ s.s₃ * 2 ^ s.lgR * ‖y‖ := by
  have hκ : (0 : ℝ) < s.κ := mod_cast Nat.succ_pos _
  have s₃_nonneg : 0 ≤ s.s₃ := h.le_s₃.trans' (by positivity)
  obtain ⟨j, long⟩ : ∃ j, 1 ≤ ‖Sp.e (s.ψ.G s.B s.τ2) j‖ * ‖y‖ := by
    obtain ⟨z, rfl⟩ := mem_spannedLattice.1 hy
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! zero
      simp [zero] at ne
    have coefficient := abs_real_inner_le_norm (∑ i, (z i : ℝ) • Sp.c (s.ψ.G s.B s.τ2) i) (Sp.e _ j)
    simp only [sum_inner, real_inner_smul_left, Sp.inner_c h.posDef, Sp.e, Sp.co_of, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at coefficient
    exact ⟨j, (one_le_abs_intCast hj).trans (coefficient.trans_eq (mul_comm ..))⟩
  calc 4 * √s.n₈ = (s.κ ^ 2 : ℝ)⁻¹ * (4 * s.κ ^ 2 * √s.n₈ * 1) := by field
    _ ≤ s.s₃ * (4 * s.κ ^ 2 * √s.n₈ * (‖Sp.e (s.ψ.G s.B s.τ2) j‖ * ‖y‖)) := by gcongr; exact h.le_s₃
    _ ≤ s.s₃ * 2 ^ s.lgR * ‖y‖ := by grw [← mul_assoc _ ‖_‖, h.lgR_spec j, mul_assoc]

/-- `ι = ρ_(1/s₃)(R M_ψ ∖ {0}) ≤ 10^(-6)`, by Fact 1.5 (b). -/
private theorem Check.iota_le (h : s.Check) :
    gaussianMass s.s₃⁻¹ ((Euclid.dual ((2 ^ s.lgR : ℝ)⁻¹ • s.ψ.Z s.B s.τ2) : Set s.V) \ {0}) ≤ 1e-6 := by
  have hr : (0 : ℝ) < s.r₀Sq := mod_cast h.r₀Sq_mem.1
  have pos : 0 < s.s₃ := by unfold s₃; positivity
  have h8 : (8 : ℝ) ≤ s.n₈ := mod_cast le_max_right ..
  have rank := (isBasis_spannedLattice (Sp.linearIndependent_c h.posDef)).latticeRank_eq.le.trans
    (s.ψ.le.trans (le_max_left n 8))
  have two : (√(2 * π))⁻¹ < 2 := Step.inv_sqrt_two_pi_lt_one.trans one_lt_two
  have tail := (tailFn_antitoneOn two.le (by linarith : _ ≤ (4 : ℝ)) (by norm_num)).trans Step.tailFn_two_le
  rw [Rep.Z, gaussianMass_dual_inv_smul (by positivity), Sp.dual_e h.posDef]
  calc _ ≤ tailFn 4 ^ s.n₈ / (1 - tailFn 4 ^ s.n₈) := by
        refine gaussianMass_diff_le_of_le_norm (Sp.spans_c h.posDef).isLattice (by positivity) (by simp [n₈]) rank
          (by linarith) fun y hy ne => ?_
        rw [← mul_div_assoc, div_le_iff₀' (by positivity), mul_inv_le_iff₀' pos, ← mul_assoc]
        exact h.le_norm hy ne
    _ ≤ 1.01 * exp (-10 * s.n₈) := (Step.tail_div_le (by norm_num) tail (by norm_num) (le_max_right ..)).2
    _ ≤ 1e-6 := by logs

section
variable [Turns] {β : HBox (n * p) 1} {L : Coset s.ψ.k s.lgR → PMF (Coefficients s.ψ.k)}

variable (s β L) in
/-- `L x` is the law of the output of the algorithm on the input `x`, when it is given the box `β`. -/
@[expose] def IsCosetLaw : Prop := ∀ x, ∃ κ, L x = (PMF.uniformOfFintype _).bind κ ∧ ∀ ω,
  ((s.decodeGiven x ω).subst meanAE).Dist (.one fun q : (aeSig n).Query => runLaw β (q.1.finite p).run q.2.1 q.2.2)
    (κ ω)

variable (h : s.Good (boxLaw p β)) (hβ : β.Plain) (hL : s.IsCosetLaw β L)
include h hβ hL

/-- For fixed `z`, the output is `R z` if `u = z + e₀` is a good error vector, except with probability `10^(-5) +
10^(-6)`. -/
private theorem Good.fail_le (x : Coefficients s.ψ.k) :
    1 - (L (Ket.residueOf (2 ^ s.lgR) x)).real x ≤ 1e-5 + (1e-6 + ((gaussianMeasure s.V √s.r₀Sq).map
      (latticePoint (fun j => (2 ^ s.lgR : ℝ)⁻¹ • Sp.e (s.ψ.G s.B s.τ2) j) x + ·)).real (s.badErr (boxLaw p β))) := by
  obtain ⟨κ, law, dist⟩ := hL (Ket.residueOf (2 ^ s.lgR) x)
  have hr := h.check.r₀Sq_mem
  set z := latticePoint (fun j => (2 ^ s.lgR : ℝ)⁻¹ • Sp.e (s.ψ.G s.B s.τ2) j) x with hz
  choose l hl using fun j => (ZMod.intCast_eq_iff (2 ^ s.lgR) (x j) _).1 rfl
  have exact (i) : |(((Ket.residueOf (2 ^ s.lgR) x i).val / 2 ^ s.lgR : ℚ) : ℝ) - ((-l) i + Sp.co z i)| ≤ 0 := by
    have co : Sp.co z i = (2 ^ s.lgR : ℝ)⁻¹ * x i := by simp [hz, latticePoint_eq_sum_cast ℝ, Sp.e, Pi.single_apply,
      mul_comm]
    have rep : (x i : ℝ) = (x i : ZMod (2 ^ s.lgR)).val + 2 ^ s.lgR * l i := mod_cast hl i
    rw [co, rep, abs_nonpos_iff, Ket.residueOf]
    simp [field, -ZMod.natCast_val]
  have key := h.lex_noise_le ⟨hr.1.le, hr.2⟩ ⟨hr.1.le, hr.2⟩ exact (zero_add _).le
  rw [Rep.noiseLaw_self h.data h.bounded.valid (mod_cast hr.1), ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg (by norm_num)] at key
  rw [← PMF.pr_singleton, ← PMF.pr_compl, map_measureReal_apply (measurable_const_add z) h.measurableSet_badErr,
    ← add_assoc, add_comm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), PMF.ofReal_pr, law,
    PMF.toOuterMeasure_bind_apply]
  refine le_trans (PMF.tsum_mul_mono fun ω _ => ?_) key
  rw [← PMF.ofReal_pr]
  refine ((dist ω).prob (· ≠ x)).ge.trans ((prob_subst_dist (fun q _ => dist_meanAE q) _).trans
    ((prob_one_le hβ ..).trans ((wp_bind ..).trans_le ((Rep.always_noiseText ω).wp_laws.trans_le ?_))))
  refine prob_mono (t := s.decodeFin _) fun l' _ ne e => ne (funext fun j => ?_)
  rw [e]
  exact (by simp [Ket.residueOf] : _ = _).trans (hl j).symm

omit [FiniteDimensional ℝ F] in
/-- The step «The failure probability of the decoder». The step `law` is P03, proof of Proposition 11.7: after scaling
by `1/τ`, the lattice `𝔾` is `R⁻¹ ℤ^k`, and `D_(𝔾, τ/κ)` is `D_(R⁻¹ ℤ^k, 1/κ)`. -/
theorem Good.succProb (hb : gram ℝ b = (s.τ2 : ℝ)⁻¹ • s.Γ.map re) :
    1 - decodingProbability b s.lgR (√s.τ2 / s.κ) L ≤ 1e-4 := by
  have c := h.check
  have hτ : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  have hJ : (0 : ℝ) < s.J := mod_cast c.site.J
  have hκ : (0 : ℝ) < s.κ := mod_cast Nat.succ_pos _
  have hr : (0 : ℝ) < s.r₀Sq := mod_cast c.r₀Sq_mem.1
  have hR : (2 ^ s.lgR : ℝ)⁻¹ ≠ 0 := by positivity
  have he := isBasis_spannedLattice (posDef_gram_iff_linearIndependent.1 (c.gram_e ▸ c.posDef.inv))
  have law : gridGaussian b s.lgR (√s.τ2 / s.κ) = pointGaussian (fun j => (2 ^ s.lgR : ℝ)⁻¹ • Sp.e (s.ψ.G s.B s.τ2) j)
      (1 / s.κ) := by
    rw [gLaw_eq_xLaw, xLaw_smul (by positivity), xLaw_eq, xLaw_eq, c.gram_dual hb, smul_smul, mul_pow, mul_pow, div_pow,
      sq_sqrt hτ.le]
    congr 2
    field_simp
  have prob (z : s.V) : IsProbabilityMeasure ((gaussianMeasure s.V √s.r₀Sq).map (z + ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_add z).aemeasurable).2 inferInstance
  have hm := h.measurableSet_badErr
  have tv := tv_mix_le (ι := 1e-6) (c := 1 / (2 * s.J))
    ⟨(he.smul hR).isLat, (Euclid.linearSpan_smul hR _).trans Sp.spans_e.top⟩
    (one_div_pos.2 hκ) (sqrt_pos.2 hr) (by rw [sq_sqrt hr.le, r₀Sq, rSq]; push_cast; ring) (by positivity)
    (c.s₃_eq ▸ c.iota_le) (by norm_num)
  have bad := (Measure.real_le_add_tv _ _ hm).trans
    (add_le_add (ENNReal.toReal_le_of_le_ofReal (by norm_num) h.gauss_badErr) tv)
  have bdd (z : s.V) : |((gaussianMeasure s.V √s.r₀Sq).map (z + ·)).real (s.badErr (boxLaw p β))| ≤ 1 :=
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  rw [PMF.real_mix _ _ hm, ← (he.smul hR).xLaw_map (one_div_pos.2 hκ), PMF.ex_map_eq, ← law] at bad
  have fail := PMF.ex_le_ex_add (μ := gridGaussian b s.lgR (√s.τ2 / s.κ)) (d := 1e-5 + 1e-6)
    (fun x _ => (h.fail_le hβ hL x).trans_eq (by ring)) (hg := PMF.Bdd.hasEx ⟨1, fun _ => bdd _⟩)
  rw [PMF.HasEx.ex_sub, PMF.ex_const] at fail
  calc _ ≤ 8.4e-5 + 2 * 1e-6 / (1 - 1e-6) + (1e-5 + 1e-6) := fail.trans (add_le_add_left bad _)
    _ ≤ (8.4 + 1 + 0.1 + 0.3) * 1e-5 := by norm_num
    _ ≤ 1e-4 := by norm_num

end

/-! ## The circuit -/

/-- `T < 32 / ε₀` is at most `1/δ` times a polynomial. -/
theorem Check.two_pow_lgT_le {n p : ℕ} {s : Str n p} (h : s.Check) :
    2 ^ lgT (tiltErr s.rows.length s.J s.ε) ≤
      ⌈1 / s.δ⌉₊ * (32 + 1728 * sqrtUp s.rows.length * s.J ^ 2 * n ^ 2) := by
  have steps := ((lgT_spec (h.errs.tilt h.site.J s.rows.length).pos).2 (min_le_left ..)).le
  have root : 1 ≤ sqrtUp s.rows.length := sqrtUp_pos _
  rcases min_choice 1 (6 * s.ε / (sqrtUp s.rows.length * cJ s.J)) with e | e <;> rw [tiltErr, e] at steps ⊢
  · logs [h.range.pos, h.range.le_one]
  · logs [ε, θ, theta, h.range.pos, h.range.one_le, h.site.J, cJ_pos h.site.J, cJ_le_two_mul (J := s.J)]

section
variable {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (h : Poly Γ s) (k : Known Γ s)
include h k

/-- `lg R` is at most a polynomial. -/
theorem poly_lgR : PolyU Γ fun i => (s i).lgR := by
  have inverse := k.inv
  have width := k.κ
  poly [lgR]

private theorem polyU_noiseLen : PolyU Γ fun i => (s i).noise₀.len :=
  Rep.polyU_noiseLen (by poly) (poly_hTwo_of h k.J) (by poly)

omit h in
private theorem poly_r₀Sq : Poly Γ fun i => (s i).r₀Sq := by
  have square := rSq.poly k.J
  have width := k.κ
  poly [r₀Sq]

end

private theorem poly_shift {Γ : Ctx} {k l : Γ.ι → ℕ} {t : ∀ i, Fin (k i) → ℚ} {x : ∀ i, Coset (k i) (l i)}
    (hl : PolyU Γ l) (hx : Poly Γ x) (ht : Poly Γ t) :
    Poly Γ fun i => (fun j => ((x i j).val : ℚ) / 2 ^ l i) + t i := by
  have : Poly Γ fun i j => ((x i j).val : ℚ) / 2 ^ l i :=
    Poly.fun_map (φ := fun i (u : ZMod (2 ^ l i)) => (u.val : ℚ) / 2 ^ l i) hx (by poly)
  poly

private theorem poly_out {Γ : Ctx} {k l : Γ.ι → ℕ} {x : ∀ i, Coset (k i) (l i)} {y : ∀ i, Fin (k i) → ℤ}
    (hl : PolyU Γ l) (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i j => ((x i j).val : ℤ) - 2 ^ l i * y i j := by poly

theorem enc_comp_cast {k k' : ℕ} (e : k' = k) {α : Type} [Enc α] (f : Fin k → α) : enc f = enc (f ∘ Fin.cast e) := by
  subst e; rfl

/-! ## The decoder -/

/-- The calls of the decoder differ in `𝐰` and in the target only. -/
private noncomputable def callAt {n p : ℕ} (s : Str n p) (w : Fin s.ψ.k → ℚ) (t : Bool × (Fin s.ψ.k → ℚ)) :
    Est n × ℚ × ℚ :=
  (⟨s.B, s.τ2, s.J, hEst n s.rows.length s.J s.ε, s.hψ, s.ψ, w, .inr t⟩, tiltErr s.rows.length s.J s.ε,
    s.ε' / s.rows.length)

private theorem subst_contFrom {S S' : Interface} {h : ∀ q : S.Query, Alg S' (S.Answer q)} {c ω} :
    (Draw.contFrom c ω).subst h = Draw.contFrom c ω := by
  simp only [Draw.contFrom, Draw.locate, Alg.bisection, halve, bind_eq, subst, subst_step]
  congr 1
  funext v
  congr 2
  funext p
  congr 1
  funext _
  split <;> rfl

/-- The computation of the noise makes no call. -/
private theorem subst_noiseText {S S' : Interface} {h : ∀ q : S.Query, Alg S' (S.Answer q)} {n : ℕ} {ψ : Rep ℚ n}
    {B τ2 c₁ c₂ h' hψ line ω} :
    (ψ.noiseText B τ2 c₁ c₂ h' hψ line ω).subst h = ψ.noiseText B τ2 c₁ c₂ h' hψ line ω := by
  simp only [Rep.noiseText, normals, bind_eq, subst, subst_step, subst_tab, subst_contFrom]

private theorem subst_estimate {n p : ℕ} {s : Str n p} (q) : (s.estimate q).subst meanAE =
    (tab fun i => meanAE (s.callAt (s.w i) (q.1.isNone, q.2))).bind fun y => .step [11, 4, 8] (tiltRead s.J s.ε y) :=
  congrArg (Alg.bind · _) (subst_tab ..)

/-- The iterations `l` of step 2 of Algorithm 10.2, with quantum estimates. -/
private noncomputable abbrev iterations {n p : ℕ} (s : Str n p) (l : List ℕ) (t z₀ : Fin s.ψ.k → ℚ) :
    Alg (aeSig n) (Fin s.ψ.k → ℚ) :=
  forEach l z₀ fun i z => (Alg.step [10, 2, 2, 1] ((2 ^ i : ℚ) • (t - z))).bind fun target =>
    ((s.estimate (some i, target)).subst meanAE).bind fun y => .step [10, 2, 2] (z + ((2 ^ i)⁻¹ : ℚ) • s.plus *ᵥ y)

private theorem subst_refine {n p : ℕ} {s : Str n p} (N t) :
    ((refine ℚ s.plus.mulVec N t).subst s.estimate).subst meanAE = ((s.estimate (none, t)).subst meanAE).bind fun y =>
      (Alg.step [10, 2, 1] (s.plus *ᵥ y)).bind (s.iterations (.range N) t) := by
  simp only [refine, bind_eq, subst, subst_step, subst_forEach]

/-- The estimates from outcomes of amplitude estimation are possible answers to the calls for means. -/
private theorem out_of_meanAE {n : ℕ} {α : Type} {t : Alg (meanSig n) α} {y} (h : (t.subst meanAE).Out ⊤ y) :
    t.Out meanAns y :=
  (out_subst.1 h).mono fun _ _ ⟨z, _, last⟩ _ => out_step.1 last ▸ meanOk_readMean z

/-- A call, given `J`. -/
private theorem poly_callAt {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hs : Poly Γ s)
    (hJ : PolyU Γ fun i => (s i).J) {w t} (hw : Poly Γ w) (ht : Poly Γ t) :
    Poly Γ fun i => (s i).callAt (w i) (t i) := by
  have hε := ε.poly hs hJ
  poly [callAt, Est]

/-- The target in round `j` of step 2 of Algorithm 10.2. -/
private theorem poly_target {Γ : Ctx} {j k : Γ.ι → ℕ} (hj : PolyU Γ j) {t z : ∀ i, Fin (k i) → ℚ} (ht : Poly Γ t)
    (hz : Poly Γ z) : Poly Γ fun i => (2 ^ j i : ℚ) • (t i - z i) := by
  poly

/-- The point `z_(j+1)` of step 2 of Algorithm 10.2. -/
private theorem poly_next {Γ : Ctx} {n p j : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hj : PolyU Γ j)
    (plus : Poly Γ fun i => (s i).plus) {z y} (hz : Poly Γ z) (hy : Poly Γ y) :
    Poly Γ fun i => z i + ((2 ^ j i)⁻¹ : ℚ) • (s i).plus *ᵥ y i := by
  poly

private theorem poly_rounded {Γ : Ctx} {k : Γ.ι → ℕ} {t z : ∀ i, Fin (k i) → ℚ} (ht : Poly Γ t) (hz : Poly Γ z) :
    Poly Γ fun i l => round ((t i - z i) l) := by poly

variable [HMode] [Phase] [Among] [Turns]

/-- A uniform template with `1/δ` times polynomially many steps follows the algorithms `t j`; the circuits of Fact A.3
answer the calls. -/
private abbrev Circuits (Q : QCtx) {n p : Q.par.ι → ℕ} (s : ∀ i, Str (n i) (p i)) (c : Q.par.ι → ℕ)
    {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] (t : ∀ j, Alg (aeSig (n (Q.π j))) (Y j)) : Prop :=
  HReversed Q (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / (s i).δ⌉₊) c (S := fun i => aeSig (n i))
    (fun i _ _ 𝓢 => aeRun (p i) 𝓢) t

section
variable {Q : QCtx} {n p : Q.par.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hQ : Q.Ok) (hs : Poly Q.par s)
include hQ hs

section Check
variable [Fact HMode.allow] [Turns.Built] (check : ∀ i, (s i).Check) (hJ : PolyU Q.par fun i => (s i).J)
include check hJ

/-- One mean: `l` runs of the circuit of Fact A.3, and the median. -/
private theorem circuits_mean {w : ∀ j, Fin (s (Q.π j)).ψ.k → ℚ} {t : ∀ j, Bool × (Fin (s (Q.π j)).ψ.k → ℚ)}
    (hw : Poly Q.all w) (ht : Poly Q.all t) :
    Circuits Q s (fun i => (s i).callsEach) fun j => meanAE ((s _).callAt (w j) (t j)) := by
  have sample := poly_callAt (w := fun _ => 0) (t := fun _ => (true, 0)) hs hJ (by poly) (by poly)
  have hq := poly_callAt (hQ.poly hs) (hQ.poly hJ) hw ht
  have factor : PBd Q.par fun i => 32 + 1728 * sqrtUp (s i).rows.length * (s i).J ^ 2 * n i ^ 2 := by poly
  have outcomes : Circuits Q s _ _ :=
    .tab (f := fun j _ => ask (S := aeSig _) ((s _).callAt (w j) (t j))) hQ (polyU_reps sample.snd.snd) fun ok =>
      .ask ((calls_aeRun ok (Rep.poly_n (poly_ψ hs)) (poly_p hs) sample hq.weaken fun _ => ⟨_, _, rfl⟩).mono factor
        (fun i => (check i).two_pow_lgT_le) fun _ => Nat.sub_le _ 1) fun _ => Nat.mul_pos two_pos (Nat.two_pow_pos _)
  refine (outcomes.bind (.step outcomes.next _ (poly_readMean (lgT.polyU hq.snd.fst).weaken .var))).mono
    fun i => le_of_eq ?_
  simp only [callAt, callsEach]
  ring

/-- One estimate of Algorithm 10.2. -/
private theorem circuits_estimate {q : ∀ j, Option ℕ × (Fin (s (Q.π j)).ψ.k → ℚ)} (hq : Poly Q.all q) :
    Circuits Q s (fun i => (s i).rows.length * (s i).callsEach) fun j => ((s _).estimate (q j)).subst meanAE := by
  have hs' := hQ.poly hs
  have rows := Poly.un_dim (poly_w hs)
  have J : PolyU Q.all fun j => (s (Q.π j)).J := hQ.poly hJ
  have means : Circuits Q s _ _ :=
    .tab (f := fun j i => meanAE ((s _).callAt ((s _).w i) ((q j).1.isNone, (q j).2))) hQ rows fun ok =>
      circuits_mean ok hs check hJ ((poly_w hs').weaken.app .var) (hq.fst.option_isNone.mk hq.snd).weaken
  have read := means.bind (k := fun j y => .step [11, 4, 8] (tiltRead (s (Q.π j)).J (s (Q.π j)).ε y))
    (.step means.next _ (poly_tiltRead J.weaken (ε.poly hs' J).weaken .var))
  exact read.congr fun j => (subst_estimate _).symm

/-- Step 2 of Algorithm 10.2, from the point `z₀` of step 1. -/
private theorem circuits_rounds (plus : Poly Q.all fun j => (s (Q.π j)).plus) {t z₀ : ∀ j, Fin (s (Q.π j)).ψ.k → ℚ}
    (ht : Poly Q.all t) (h₀ : Poly Q.all z₀)
    (start : ∀ j, ∃ y, (((s _).estimate (none, t j)).subst meanAE).Out ⊤ y ∧ z₀ j = (s _).plus *ᵥ y) :
    Circuits Q s (fun i => (s i).rounds * ((s i).rows.length * (s i).callsEach))
      fun j => (s _).iterations (.range (s (Q.π j)).rounds) (t j) (z₀ j) := by
  have hs' := hQ.poly hs
  have hN := hQ.poly (poly_rounds hs)
  refine (HReversed.forEach (c := fun i => (s i).rows.length * (s i).callsEach + 0) hQ (poly_rounds hs)
    (fun _ => List.length_range) (by poly) h₀ (fun ok => ?_) ?_).mono fun _ => by simp
  · have round := polyU_round (T := fun j => Fin (s (Q.π j)).ψ.k → ℚ) (P := fun j x => ∃ u v,
      List.range (s (Q.π j)).rounds = u ++ x.1 :: v ∧ ((s _).iterations u (t j) (z₀ j)).Out ⊤ x.2) hN
      fun _ _ ⟨u, v, e, _⟩ => by simp [e]
    refine .step_bind ok (poly_target round ht.weaken Poly.var.snd) fun _ _ _ ok later target => ?_
    have next := circuits_estimate ok hs check hJ (((PolyU.toPoly round).le later).some.mk target)
    exact next.bind (.step next.next _
      (poly_next (round.le later).weaken (plus.weaken.le later).weaken (Poly.var.snd.le later).weaken .var))
  · refine (small_refine hs' fun _ => check _).mono fun j z ⟨u, v, e, o⟩ => ?_
    have le : u.length ≤ (s (Q.π j)).rounds := by simpa using (congrArg List.length e).ge.trans' (by simp)
    have range : List.range u.length = u := by simpa [List.take_range, le] using congrArg (List.take u.length) e
    obtain ⟨y, first, point⟩ := start j
    refine ⟨t j, u.length, le, out_of_meanAE ?_⟩
    rw [subst_refine, range]
    exact ⟨y, first, z₀ j, out_step.2 point, o⟩

/-- Algorithm 10.2 -/
private theorem circuits_decode (plus : Poly Q.all fun j => (s (Q.π j)).plus) {t : ∀ j, Fin (s (Q.π j)).ψ.k → ℚ}
    (ht : Poly Q.all t) : Circuits Q s (fun i => (s i).callsAll) fun j => ((decode ℚ (s _).plus.mulVec
      (s (Q.π j)).rounds (t j) fun x l => round (x l)).subst (s _).estimate).subst meanAE := by
  have first := circuits_estimate hQ hs check hJ (q := fun j => (none, t j)) ((Poly.const _).mk ht)
  have start : Circuits (Q.ext ..) s _ _ := .step first.next [10, 2, 1] (.mulVec (.const 1) plus.weaken .var)
  have rounds := circuits_rounds start.next hs check hJ plus.weaken.weaken ht.weaken.weaken .var
    fun x => ⟨_, x.1.2.2, out_step.1 x.2.2⟩
  have refined := (first.bind (k := fun j y => (Alg.step [10, 2, 1] ((s _).plus *ᵥ y)).bind
    ((s _).iterations (.range (s (Q.π j)).rounds) (t j))) (start.bind rounds)).congr fun _ => (subst_refine ..).symm
  refine (refined.bind (k := fun j z => .step [10, 2, 3] fun l => round ((t j - z) l))
    (.step refined.next _ (poly_rounded ht.weaken .var))).mono fun i => le_of_eq ?_
  simp only [callsAll]
  ring

/-- After the check: the matrix of `Ĝ⁺`, and Algorithm 10.2, which reads it. -/
private theorem circuits_passed (known : Known Q.par s) {t : ∀ j, Fin (s (Q.π j)).ψ.k → ℚ} (ht : Poly Q.all t) :
    Circuits Q s (fun i => (s i).callsAll) fun j => (Alg.step [11, 6, 2] (s (Q.π j)).plus).bind fun P =>
      ((decode ℚ P.mulVec (s (Q.π j)).rounds (t j) fun x l => round (x l)).subst (s _).estimate).subst meanAE := by
  have plus : Circuits Q s _ _ := .step hQ [11, 6, 2] (poly_plus (hQ.poly hs) (hQ.poly known))
  have decoded := circuits_decode plus.next hs check hJ (Poly.var.congr fun x => out_step.1 x.2.2) ht.weaken
  refine (plus.bind (decoded.congr fun x => ?_)).mono fun _ => (Nat.zero_add _).le
  rw [out_step.1 x.2.2]

end Check

/-- A uniform template follows the algorithm of Lemma 11.6, in whatever way the target is computed. -/
private def Decoded {Γ : Ctx} {n p : Γ.ι → ℕ} (s : ∀ i, Str (n i) (p i)) : Prop :=
  ∀ (Δ : Ctx) (φ : Δ.ι → Γ.ι) (t : ∀ j, Fin (s (φ j)).ψ.k → ℚ), QCtx.Ok ⟨Γ, Δ, φ⟩ → Poly Δ t →
    Circuits ⟨Γ, Δ, φ⟩ s (fun i => ⌊decodeCalls (n i) (s i).δ⌋₊) fun j => ((s _).decodeFin (t j)).subst meanAE

omit hQ in
open _root_.Classical in
private theorem decoded_of_check [Fact HMode.allow] [Turns.Built] (known : Known Q.par s) (check : ∀ i, (s i).Check) :
    Decoded s := fun Δ φ t hQ ht => by
  have test : Circuits ⟨_, Δ, φ⟩ s _ _ := .step hQ [11, 6, 1] (Poly.decide (poly_check (hQ.poly hs) (hQ.poly known)))
  refine (test.bind ((circuits_passed test.next hs check known.J known ht.weaken).congr fun x => ?_)).mono
    fun i => (Nat.zero_add _).trans_le (Nat.le_floor (check i).callsAll_le)
  rw [out_step.1 x.2.2, decide_eq_true (check _)]
  rfl

omit hQ in
open _root_.Classical in
private theorem decoded_of_not_check (known : Known Q.par s) (fail : ∀ i, ¬(s i).Check) :
    Decoded s := fun Δ φ t hQ _ => by
  have test : Circuits ⟨_, Δ, φ⟩ s _ _ := .step hQ [11, 6, 1] (Poly.decide (poly_check (hQ.poly hs) (hQ.poly known)))
  have dim := (Rep.polyEnum_k (poly_ψ (hQ.poly hs)) (Rep.poly_n (poly_ψ (hQ.poly hs)))).weaken
    (P := fun j => (Alg.step [11, 6, 1] (decide (s (φ j)).Check)).Out (S := aeSig (n (φ j))) ⊤)
  refine (test.bind ((HReversed.pure (y := fun _ => 0) test.next (.lam dim (.const (0 : ℤ)))).congr fun x => ?_)).mono
    fun i => Nat.zero_le _
  rw [out_step.1 x.2.2, decide_eq_false (fail _)]
  rfl

/-- The part of the decoder that follows the Hadamard gates. -/
private theorem circuits_decodeGiven (known : Known Q.par s) (hR : PolyU Q.par fun i => (s i).lgR) (fin : Decoded s)
    {x : ∀ j, Coset (s (Q.π j)).ψ.k (s (Q.π j)).lgR} {ω : ∀ j, Fin (s (Q.π j)).noise₀.len → Bool} (hx : Poly Q.all x)
    (hω : Poly Q.all ω) : Circuits Q s (fun i => ⌊decodeCalls (n i) (s i).δ⌋₊)
      fun j => ((s _).decodeGiven (x j) (ω j)).subst meanAE := by
  have hs' := hQ.poly hs
  replace hR : PolyU Q.all _ := hQ.poly hR
  have known' : Known Q.all fun j => s (Q.π j) := hQ.poly known
  have bound : PolyU Q.all fun j => (s (Q.π j)).hψ := by poly
  have drawn : Brisk Q.all (fun _ => ⊤) fun j => (s (Q.π j)).ψ.noiseText (S := noInterface) (s _).B (s _).τ2 (s _).r₀Sq
      (s _).r₀Sq (s _).hTwo (s _).hψ [11, 7, 3] (ω j) :=
    .share (poly_r₀Sq known') fun width => Rep.brisk_noiseText known'.D.weaken (poly_τ2 hs').weaken
      (poly_ψ hs').weaken width width (poly_hTwo_of hs' known'.J).weaken bound.weaken hω.weaken
  have computed : Circuits Q s _ _ := .compute hQ drawn
  have noise := computed.congr (t' := fun j => ((s _).ψ.noiseText _ _ _ _ _ _ [11, 7, 3] (ω j)).subst meanAE)
    fun _ => subst_noiseText.trans subst_noiseText.symm
  refine (noise.bind (c' := fun i => ⌊decodeCalls (n i) (s i).δ⌋₊ + 0) (.step_bind noise.next
    (poly_shift hR.weaken hx.weaken .var) fun _ _ _ ok later target => ?_)).mono fun _ => by simp
  have decoded := fin _ _ _ ok target
  exact decoded.bind (.step decoded.next [11, 7, 5]
    (poly_out (hR.weaken.le later).weaken (hx.weaken.le later).weaken .var))

end

/-- The template `T` is the decoder of the string `s`. -/
@[expose] def IsDecoder {n p k : ℕ} (s : Str n p) (e : k = s.ψ.k) {w : ℕ} (T : HUnit (k * s.lgR) (k * w)) : Prop :=
  ∃ wf : T.WF (n * p) 1, T.calls ≤ ⌊decodeCalls n s.δ⌋₊ ∧ Builds (n * p) 1 (s.decoderOf e w) T ∧
    ∀ β, Among.ok β.env → ∃ L, s.IsCosetLaw β L ∧
      ∀ a, (boxDecoder (T.box wf β)).law a = (L (a ∘ Fin.cast e.symm)).map (· ∘ Fin.cast e)

variable {Γ : Ctx} {n p k : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hΓ : (QCtx.of Γ).Ok) (hs : Poly Γ s)
  (known : Known Γ s) (hR : PolyU Γ fun i => (s i).lgR) (e : ∀ i, k i = (s i).ψ.k)
include hΓ hs known hR

/-- The decoder around the circuits for Lemma 11.6. -/
private theorem exists_decoder_of (fin : Decoded s) :
    ∃ (w : Γ.ι → ℕ) (T : ∀ i, HUnit (k i * (s i).lgR) (k i * w i)), PolyU Γ w ∧ Poly Γ T ∧
      (∃ m, PBd Γ m ∧ ∀ i, (T i).cost ≤ (⌈1 / (s i).δ⌉₊ + 1) * m i) ∧ ∀ i, (s i).IsDecoder (e i) (T i) := by
  have hk : PolyU Γ k := (Rep.polyU_k (poly_ψ hs)).congr fun i => by rw [e]
  have len := polyU_noiseLen hs known
  have hQ := hΓ.drawn (hk.un_mul hR) len
  have reversed := circuits_decodeGiven hQ hs known hR fin
    (x := fun j => vecOfBits _ _ _ j.1.2.1 ∘ Fin.cast (e j.1.1).symm) (ω := fun j => j.2.1)
    ((poly_coset (hQ.poly hk) (hQ.poly hR) Poly.var.weaken).of_enc fun _ => enc_comp_cast ..) .var
  obtain ⟨bound, bound_poly, le_bound⟩ := reversed.small
  obtain ⟨m, hm, bound_le⟩ := hQ.exists_le bound_poly
  have short i a ω y hy : leafCount y ≤ m i := (le_bound ⟨⟨i, a, trivial⟩, ω, trivial⟩ y hy).trans (bound_le _)
  have fits i a ω y
      (hy : (((s i).decodeGiven (vecOfBits _ (s i).lgR _ a ∘ Fin.cast (e i).symm) ω).subst meanAE).Out ⊤ y) :
      coefOf _ _ (coefBits (m i + 1) (y ∘ Fin.cast (e i))) = y ∘ Fin.cast (e i) := by
    refine coefOf_coefBits fun l => ?_
    have entry : |y (l.cast (e i))| < 2 ^ m i :=
      calc _ < 2 ^ leafCount (y (l.cast (e i))) := abs_lt_two_pow_leafCount _
        _ ≤ 2 ^ m i := pow_le_pow_right₀ one_le_two ((leafCount_apply_le y _).trans (short i a ω y hy))
    rw [pow_succ]
    dsimp only [Function.comp]
    omega
  obtain ⟨T, hT, cost, spec⟩ := HReversed.exists_unit hΓ (hk.un_mul hR) len (P := fun i y => leafCount y ≤ m i)
    (t := fun i a ω => ((s i).decodeGiven (vecOfBits _ (s i).lgR _ a ∘ Fin.cast (e i).symm) ω).subst meanAE)
    (code := fun i y => coefBits (m i + 1) (y ∘ Fin.cast (e i))) (hk.un_mul hm.un_succ) reversed
    (.of_le hm.bd fun _ _ => id) short
    (poly_coefBits hk.weaken hm.un_succ.weaken (Poly.var.of_enc fun _ => enc_comp_cast ..))
  refine ⟨_, T, hm.un_succ, hT, cost, fun i => ?_⟩
  obtain ⟨wf, ⟨calls, -⟩, ⟨r, C, follows, builds⟩, laws⟩ := spec i
  refine ⟨wf, calls, builds.mono fun 𝓢 𝓤 pure => ⟨r, vecOfBits _ _ _, _, C, vecOfBits_vecBits le_rfl,
    fun a ω => ⟨follows _ _ _ a ω, fits i a ω⟩, pure⟩, fun β env => ?_⟩
  choose κ dist _ using fun (x : Coset (s i).ψ.k (s i).lgR) ω =>
    (follows _ _ _ (vecBits _ (x ∘ Fin.cast (e i))) ω).exists_law (W := β.W) β.nsq_adv (hasLaw_aeRun β)
  refine ⟨fun x => (PMF.uniformOfFintype _).bind (κ x),
    fun x => ⟨_, rfl, fun ω => by simpa only [vecOfBits_vecBits le_rfl] using! dist x ω⟩, fun a => ?_⟩
  replace dist := dist (a ∘ Fin.cast (e i).symm)
  rw [law_boxDecoder, laws β _ (hasLaw_aeRun β) env (vecBits _ a) _ dist, PMF.map_comp, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ω => PMF.map_congr_support fun y hy => ?_)
  exact fits i _ ω y (((dist ω).out hy).mono fun _ _ _ => trivial)

/-- The step «The decoder». The outcome of the check of Lemma 11.6 depends on the string only; the circuit is
constructed for this outcome, together with the width of its output. -/
theorem exists_decoder [Fact HMode.allow] [Turns.Built] :
    ∃ (w : Γ.ι → ℕ) (T : ∀ i, HUnit (k i * (s i).lgR) (k i * w i)),
      Poly Γ T ∧ PBd Γ w ∧ (∃ m, PBd Γ m ∧ ∀ i, (T i).cost ≤ (⌈1 / (s i).δ⌉₊ + 1) * m i) ∧
      ∀ i, (s i).IsDecoder (e i) (T i) := by
  classical
  have part (R : Γ.ι → Prop) : (QCtx.of (Γ.sub R)).Ok :=
    have ⟨_, hl, lt⟩ := hΓ.lg
    ⟨hΓ.unary.sub R, .refl, hΓ.inp.weakenSub, .refl, _, hl.weakenSub, fun i => lt i.1⟩
  obtain ⟨wPass, TPass, width_pass, unit_pass, ⟨mPass, bound_pass, cost_pass⟩, spec_pass⟩ :=
    exists_decoder_of (part fun i => (s i).Check) hs.weakenSub known.weakenSub hR.weakenSub (fun i => e i.1)
      (decoded_of_check (Q := .of (Γ.sub _)) hs.weakenSub known.weakenSub fun i => i.2)
  obtain ⟨wFail, TFail, width_fail, unit_fail, ⟨mFail, bound_fail, cost_fail⟩, spec_fail⟩ :=
    exists_decoder_of (part fun i => ¬(s i).Check) hs.weakenSub known.weakenSub hR.weakenSub (fun i => e i.1)
      (decoded_of_not_check (Q := .of (Γ.sub _)) hs.weakenSub known.weakenSub fun i => i.2)
  let U i : Σ w : UnaryNumber, HUnit (k i * (s i).lgR) (k i * w.n) :=
    if h : (s i).Check then ⟨⟨wPass ⟨i, h⟩⟩, TPass ⟨i, h⟩⟩ else ⟨⟨wFail ⟨i, h⟩⟩, TFail ⟨i, h⟩⟩
  have hU : Poly Γ U := (poly_check hs known).dite (PolyT.cons width_pass unit_pass) (PolyT.cons width_fail unit_fail)
  have width : PBd Γ fun i => (U i).1.n :=
    (width_pass.bd.of_sub.max width_fail.bd.of_sub).of_le fun i => by by_cases h : (s i).Check <;> simp [U, h]
  have spec i : (U i).2.cost ≤ (⌈1 / (s i).δ⌉₊ + 1) * ((if h : (s i).Check then mPass ⟨i, h⟩ else 0) +
      if h : ¬(s i).Check then mFail ⟨i, h⟩ else 0) ∧ (s i).IsDecoder (e i) (U i).2 := by
    by_cases h : (s i).Check
    · rw [show U i = ⟨_, TPass ⟨i, h⟩⟩ from dite_eq_left h]
      exact ⟨by simpa [h] using cost_pass ⟨i, h⟩, spec_pass ⟨i, h⟩⟩
    · rw [show U i = ⟨_, TFail ⟨i, h⟩⟩ from dite_eq_right h]
      exact ⟨by simpa [h] using cost_fail ⟨i, h⟩, spec_fail ⟨i, h⟩⟩
  exact ⟨fun i => (U i).1.n, fun i => (U i).2, hU.sigma_snd, width,
    ⟨_, bound_pass.of_sub.add bound_fail.of_sub, fun i => by simpa using (spec i).1⟩, fun i => (spec i).2⟩

end Str

end QL.P03
