/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Quotient.Gaussian
import QL.P03.Quotient.Run
public import QL.P03.Extrapolate.Extra
public import QL.P03.Limits.Text
import QL.Lattice.Torus.Haar

/-! # Paper 3, Sections 5.2, 8 and 9: claims in the running text -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid MeasureTheory ProbabilityTheory Matrix Real
open scoped InnerProductSpace Pointwise

variable {k m n : ℕ}

/-! ## Section 8.1: representations -/

/-- Vectors with the Gram matrix `Γ` span an isometric image of the lattice of the vectors `c_j`. -/
private theorem Sp.exists_isometry_of_gram {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {b : Fin k → F} (hb : gram ℝ b = Γ) :
    ∃ e : Sp Γ →ₗᵢ[ℝ] F, linearImage e.toLinearMap (spannedLattice (c Γ)) = spannedLattice b := by
  obtain ⟨f, image, norm_eq⟩ := QL.exists_isometry (linearIndependent_c hΓ) ((gram_c hΓ).trans hb.symm)
  specialize image ⊤
  simp only [latOf_top] at image norm_eq
  exact ⟨⟨f, fun x => norm_eq x ((spans_c hΓ).top.ge trivial)⟩, image⟩

section
variable {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K} {ψ : Rep K n}

/-- PAPER. P03 Algorithm 8.7, the text after it: `M_ψ` is isometric to `τ` times the lattice with the basis `(D; W)`,
whose entries lie in the field of `B` and `W`. -/
theorem Rep.exists_isometry_rows (hd : Data B τ2) (h : ψ.Valid) :
    ∃ e : ψ.V B τ2 →ₗᵢ[ℝ] Vec (Fin n ⊕ Fin ψ.W.length),
      linearImage e.toLinearMap (ψ.M B τ2) = √(re τ2) • latM ((fromRows (ψ.D B) ψ.Wm).map re) := by
  have gram_eq : Matrix.gram ℝ (fun j => (WithLp.toLp 2 ((√(re τ2) • (fromRows (ψ.D B) ψ.Wm).map re).col j) :
      Vec (Fin n ⊕ Fin ψ.W.length))) = ψ.G B τ2 := by
    ext i j
    simp [gram_apply, PiLp.inner_apply, Rep.G, Rep.gram, mul_apply, Finset.mul_sum, mul_mul_mul_comm,
      mul_self_sqrt hd.re_pos.le, mul_comm]
  obtain ⟨e, he⟩ := Sp.exists_isometry_of_gram (Rep.posDef_G hd h) gram_eq
  refine ⟨e, ?_⟩
  rw [← latM_smul]
  exact he

/-- PAPER. P03 Section 5.2: by (8.3), the Gram-Schmidt norms that remain after the removals lie between `2^(-n/2) H` and
`2^(n/2) H`. -/
theorem Rep.Profile.mem_Ioo {H2 : K} (hH : 0 < √(re H2)) (h : ψ.Profile B τ2 H2) (j : Fin ψ.k) :
    ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ ∈
      Set.Ioo (2 ^ (-(n : ℝ) / 2) * √(re H2)) (2 ^ ((n : ℝ) / 2) * √(re H2)) := by
  have index : (j : ℝ) < n := mod_cast j.2.trans_le ψ.le
  have rank : (ψ.k : ℝ) ≤ n := mod_cast ψ.le
  refine ⟨lt_of_lt_of_le ?_ (h j).1, (h j).2.trans_le ?_⟩
  · exact mul_lt_mul_of_pos_right (rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)) hH
  · have nonneg : (0 : ℝ) ≤ j := j.1.cast_nonneg
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) hH.le

/-- PAPER. P03 Definition 8.2, the text before it: in the coordinates `⟪d_j, z⟫` the quotient torus is `ℝ^k / ℤ^k`, and
the image of the associated measure in it is the image of `ν_1` on `V_ψ`. -/
theorem Rep.Represents.map_torusMap (hd : Data B τ2) {g} (h : ψ.Represents B τ2 g) {μ} (hμ : g.Assoc μ) :
    μ.map (torusMap (L := latK B) _ fun _ => rowMap_mem (Rep.d_mem hd h.valid)) =
      (gaussianMeasure (ψ.V B τ2) 1).map fun x => pr (integerLattice (Fin ψ.k)) (WithLp.toLp 2 (Sp.co x)) := by
  obtain ⟨law, coords, -⟩ := h.assoc hd hμ
  have hm : Measurable (torusMap (L := latK B) _ fun _ => rowMap_mem (Rep.d_mem hd h.valid)) :=
    QuotientAddGroup.measurable_from_quotient.2 (measurable_pr.comp (rowMap (ψ.d B)).continuous.measurable)
  have first : Measurable fun x : ψ.V B τ2 => pr (integerLattice (Fin ψ.k)) (WithLp.toLp 2 (Sp.co x)) :=
    measurable_pr.comp (Continuous.measurable (by fun_prop))
  rw [law, Measure.map_map hm (measurable_pr.fun_comp Rep.measurable_point)]
  conv_rhs => rw [← Measure.fst_prod (ν := cube (n - ψ.k)) (μ := gaussianMeasure _ 1), Measure.fst,
    Measure.map_map first measurable_fst]
  exact congrArg (Measure.map · _) (funext fun p => congrArg (pr _) (PiLp.ext fun j => coords p.1 p.2 j))

end

/-- PAPER. P03 Definition 8.1, the text after it: the image of the associated measure in the torus with dual group `L'`,
which a basis `(d_j)` of `L'` identifies with `ℝ^k / ℤ^k`, is the image of a centered Gaussian measure on `ℝ^k`. -/
theorem QuotGauss.Assoc.exists_gaussian {B : Matrix (Fin n) (Fin n) ℝ} {τ2 : ℝ} (hd : Data B τ2)
    {g : QuotGauss (latK B) √(re τ2)} {μ} (hμ : g.Assoc μ) :
    ∃ (k : ℕ) (d : Fin k → Vec (Fin n)) (hb : IsBasis d g.sub) (S : Matrix (Fin k) (Fin k) ℝ), S.PosDef ∧
      μ.map (torusMap (L := latK B) _ fun _ => rowMap_mem fun j => g.sat.le (hb.mem j)) =
        (multivariateGaussian 0 S).map (pr (integerLattice (Fin k))) := by
  rcases (latticeRank g.sub).eq_zero_or_pos with zero | pos
  · have bot : g.sub = ⊥ := (hd.spans.dual.isLattice.mono g.sat.le).rk_eq_zero_iff.1 zero
    have := hμ.prob
    have : Subsingleton (Torus (integerLattice (Fin 0))) := QuotientAddGroup.mk_surjective.subsingleton
    refine ⟨0, ![], ⟨linearIndependent_empty_type, by simp [spannedLattice, bot]⟩, 1, .one, Measure.ext fun s _ => ?_⟩
    induction s using Subsingleton.set_cases <;> simp
  · obtain ⟨ψ, -, h⟩ := g.exists_rep hd pos
    have hG : (ψ.G B τ2).PosDef := Rep.posDef_G hd h.valid
    refine ⟨ψ.k, ψ.d B, ⟨Rep.linearIndependent_d hd h.valid, h.sub.symm⟩, (1 / (2 * π)) • ψ.G B τ2,
      hG.smul (by positivity), ?_⟩
    rw [h.map_torusMap hd hμ, ← Sp.map_co_cgauss hG one_pos, sqrt_one,
      Measure.map_map measurable_pr (Continuous.measurable (by fun_prop))]
    rfl

/-! ## Section 8.2: the map `G` of a system of gradients -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_rowMap_le (g : Fin m → V) (x : V) : ‖rowMap g x‖ ≤ frobRows g * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, frobRows, ← sqrt_sq (norm_nonneg x), ← sqrt_mul (by positivity), Finset.sum_mul]
  gcongr with i
  rw [← mul_pow]
  gcongr
  exact norm_inner_le_norm ..

variable [MeasurableSpace V] {f F : V → ℝ} {θ b : ℝ} {ζ g : Fin m → V}

/-- A lower bound for the least singular value of the map with the rows `g_f(ζ_i)`. -/
theorem IsSystem.le_norm_grd (h : IsSystem f θ ζ g) (x : V) :
    (3 / 4 * θ - θ / 400) * ‖x‖ ≤ ‖rowMap (fun i => grd f (ζ i)) x‖ := by
  have split : rowMap g x = rowMap (fun i => grd f (ζ i)) x + rowMap (fun i => g i - grd f (ζ i)) x := by
    ext i
    simp [inner_sub_left]
  have near : ‖rowMap (fun i => g i - grd f (ζ i)) x‖ ≤ θ / 400 * ‖x‖ := by grw [norm_rowMap_le, h.near]
  have triangle := split ▸ norm_add_le (rowMap (fun i => grd f (ζ i)) x) (rowMap (fun i => g i - grd f (ζ i)) x)
  linarith [h.inj x]

/-- PAPER. P03 Section 5.2: for the parameter `θ` of (8.2), `‖G u‖ ≥ δ ‖u‖ / (C n²)` with `C = 13`; so every shift of
the center changes, to first order, the mean of `a^ζ` for one of the vectors `ζ`. -/
theorem IsSystem.le_norm_grd_theta {δ : ℝ} (hδ : Range n δ) (h : IsSystem f (theta n δ) ζ g) (u : V) :
    δ * ‖u‖ / (13 * n ^ 2) ≤ ‖rowMap (fun i => grd f (ζ i)) u‖ ∧ (u ≠ 0 → ∃ i, ⟪grd f (ζ i), u⟫_ℝ ≠ 0) := by
  have bound : δ * ‖u‖ / (13 * n ^ 2) ≤ ‖rowMap (fun i => grd f (ζ i)) u‖ :=
    calc _ = 9 / 13 * theta n δ * ‖u‖ := by rw [theta]; field
      _ ≤ (3 / 4 * theta n δ - theta n δ / 400) * ‖u‖ := by gcongr; linarith [hδ.theta_pos]
      _ ≤ _ := h.le_norm_grd u
  refine ⟨bound, fun ne => by_contra fun none => ?_⟩
  have zero : rowMap (fun i => grd f (ζ i)) u = 0 := PiLp.ext (by simpa using none)
  rw [zero, norm_zero] at bound
  exact bound.not_gt (by positivity)

/-! ## Section 9; the output of Algorithm 8.7 -/

/-- PAPER. P03 Section 9: the operators `U_(e^(-t))`, `t > 0`, form a semigroup. -/
theorem noise_noise [BorelSpace V] (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    noise (exp (-s)) (noise (exp (-t)) F) = noise (exp (-(s + t))) F := by
  have inside {r : ℝ} (hr : 0 < r) : 0 < 1 - exp (-r) ^ 2 :=
    sub_pos.2 (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.2 (neg_lt_zero.2 hr)) two_ne_zero)
  have cont : Continuous (smooth (1 - exp (-t) ^ 2) F) := (contDiff_smooth hF hb (inside ht)).continuous
  have law : gaussianMeasure V √(exp (-t) ^ 2 * (1 - exp (-s) ^ 2)) =
      (gaussianMeasure V √(1 - exp (-s) ^ 2)).map (exp (-t) • ·) := by
    rw [gaussianMeasure_map_smul, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]
  have total : 1 - exp (-(s + t)) ^ 2 = exp (-t) ^ 2 * (1 - exp (-s) ^ 2) + (1 - exp (-t) ^ 2) := by
    rw [neg_add, exp_add]
    ring
  ext v
  rw [noise.eq_1 (exp (-(s + t))), total, ← smooth_smooth hF hb (mul_pos (by positivity) (inside hs)) (inside ht),
    smooth, law, integral_map (by fun_prop) (by fun_prop), noise, smooth]
  simp only [noise, smul_add, smul_smul, ← exp_add, neg_add, add_comm]

/-- PAPER. P03 Definition 9.3, the text after it: if `u ∼ ν_(1/2J)`, then `± j u` plus noise of width `√ϑ_j` has the
distribution `ν_1`. -/
theorem map_smul_conv [BorelSpace V] {J : ℕ} (j : Fin J) {c : ℝ} (hc : |c| = (j : ℕ) + 1) :
    (gaussianMeasure V (1 / (2 * J))).map (c • ·) ∗ gaussianMeasure V √(vth true J j) = gaussianMeasure V 1 := by
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 j.pos
  have total : (c * (1 / (2 * J))) ^ 2 + vth true J j = 1 := by
    simp only [mul_pow, ← sq_abs c, hc, vth, vartheta, Bool.cond_true]
    push_cast
    field
  rw [gaussianMeasure_map_smul, gaussianMeasure_conv, sq_sqrt (vth_pos true j).le, total, sqrt_one]

end

/-- PAPER. P03 Definition 8.5, the text before it, with the bound of Section 5.2: Algorithm 8.7 returns a short vector
of `L*`, or vectors `ζ_i` such that the map `G` with the rows `g_f(ζ_i)` satisfies `‖G u‖ ≥ δ ‖u‖ / (13 n²)`, in every
run that ends. -/
theorem reduce_le_norm_grd {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K]
    [Enc K] {B : Matrix (Fin n) (Fin n) K} {τ2 δ H2 : K} {hn : 0 < n} {a : Vec (Fin n) → ℝ} (hd : Data B τ2)
    (hp : Params n δ H2) (ha : IsAcceptOn (latK B) a) (hadv : re δ ≤ adv (latK B) a √(re τ2)) :
    (reduce B τ2 δ H2 hn).Sure (goodAns B τ2 δ a) fun
      | none => False
      | some (.inl d) => vecK d ∈ dual (latK B) ∧ vecK d ≠ 0 ∧ ‖vecK d‖ < √(re H2) / √(re τ2)
      | some (.inr x) => ∀ u, re δ * ‖u‖ / (13 * n ^ 2) ≤
          ‖rowMap (fun i : Fin x.2.length => grd (x.1.acc B τ2 a) (x.1.zeta B τ2 x.2[i].1)) u‖ := fun o out => by
  have good := reduce_good hd hp ha hadv o out
  rcases o with _ | d | x
  · exact good
  · exact good
  · have system := good.2.2.1
    rw [Pre.IsSystem, re_theta] at system
    exact fun u => (system.le_norm_grd_theta hp.real u).1

end QL.P03
