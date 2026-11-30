/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Short
public import QL.P02.Q.Draw
public import QL.Cited.Mic08.Exact
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds
import QL.Prob.Coupling.LiftsLaw

/-! # Paper 2, Appendix B.2: the finite-precision versions of the algorithms of Sections 21 and 22 -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg

/-! ## The methods for small ranks -/

section
variable {n : ℕ}

/-- A shortest nonzero vector of the dual lattice [MV10]. -/
@[expose] noncomputable def exactDual (B : List (QVec n)) : QVec n := gptQ B 0 (Voronoi.shortest (gramL B)⁻¹)

private theorem exactDual_spec {B : List (QVec n)} (h : Indep B) (ne : B ≠ []) :
    toSpace (exactDual B) ∈ dual (latL B) ∧ exactDual B ≠ 0 ∧ ‖toSpace (exactDual B)‖ =
      successiveMinimum (dual (latL B)) 1 := by
  obtain ⟨nonzero, shortest⟩ := Voronoi.shortest_spec h.posDef.inv (List.length_eq_zero_iff.not.2 ne)
  have point (z : Coefficients B.length) : toSpace (gptQ B 0 z) = ∑ i, (z i : ℝ) • dualFamily (fam B) i := by
    simp [vecR_gptQ h, gridPoint]
  have norm_sq (z : Coefficients B.length) : ‖toSpace (gptQ B 0 z)‖ ^ 2 = quadZ (gramL B)⁻¹ z := by
    rw [point, ← quad_gram, gram_dualFamily h, gram_fam, matR, Matrix.inv_map_ringHom]
    exact (congrArg _ (by simp [funext_iff])).trans (quad_map (Rat.castHom ℝ) _ (ratV z))
  have mem : toSpace (exactDual B) ∈ dual (latL B) := h.isBasis.dual.spannedLattice_eq.le
    (mem_spannedLattice.2 ⟨_, (point _).symm⟩)
  have ne_zero : toSpace (exactDual B) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← sq_pos_iff, exactDual, norm_sq]
    exact_mod_cast quadZ_pos h.posDef.inv nonzero
  refine ⟨mem, fun zero => ne_zero (zero ▸ map_zero toSpace), le_antisymm ?_ ?_⟩
  · obtain ⟨⟨x, ⟨hx, x_ne⟩, norm_eq⟩, -⟩ :=
      isLeast_lam_one h.isLat.isLat_dual fun bot => ne_zero (by simpa [bot] using mem)
    obtain ⟨z, rfl⟩ := mem_spannedLattice.1 (h.isBasis.dual.spannedLattice_eq.ge hx)
    rw [← norm_eq, ← point]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [exactDual, norm_sq, norm_sq]
    exact_mod_cast shortest z fun zero => x_ne (by simp [zero])
  · exact lam_one_le mem ne_zero

noncomputable instance : Minimal where
  minima _ _ := inferInstance
  dual := exactDual
  dual_spec B ne h := by
    obtain ⟨mem, nonzero, short⟩ := exactDual_spec h ne
    have same : Common.latticeOf (rowsOf (dualL B))ᵀ = dual (latL B) := h.latL_dualL.2
    exact ⟨same ▸ mem, nonzero, (same ▸ short).trans_le (one_mul _).ge⟩

end

/-! ## The choices that the changes (i)–(iv) allow

Throughout, `β = 2^(-p₁)` and `p₁ = j`. -/

section Changes

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {S : Interface} {n k m q p j : ℕ}

/-! ### Every choice that (iii) allows meets the hypotheses of the theorems of Sections 21 and 22 -/

section
variable {φ μ : ℝ}

theorem trunc_le (hμ : 0 ≤ μ) : (⌊2 ^ j * μ⌋₊ : ℝ) / 2 ^ j ≤ μ := by logs

theorem Above.factor (h : Above (2⁻¹ ^ j) φ (exp μ)) (hμ : 0 ≤ μ) : Factor j φ μ := ⟨μ, ⟨trunc_le hμ, le_rfl⟩, h⟩

theorem Factor.one_le (h : Factor j φ μ) : 1 ≤ φ :=
  have ⟨_, mem, above⟩ := h
  (one_le_exp (mem.1.trans' (by positivity))).trans above.1

theorem Factor.le (h : Factor j φ μ) : φ ≤ (1 + 2⁻¹ ^ j) * exp μ :=
  have ⟨_, mem, above⟩ := h
  above.2.trans (by gcongr; exact mem.2)

/-- The logarithm of the rounded factor is close to `μ`. -/
theorem Factor.abs_log_sub_le (h : Factor j φ μ) : |log φ - μ| ≤ 2⁻¹ ^ j := by
  obtain ⟨ν, ⟨le_ν, ν_le⟩, above⟩ := h
  obtain ⟨le_log, log_le⟩ := log_exp _ ▸ above.log_mem (exp_pos _)
  have le_trunc : μ ≤ (⌊2 ^ j * μ⌋₊ : ℝ) / 2 ^ j + 2⁻¹ ^ j := by
    rw [inv_pow, ← one_div, ← add_div, le_div_iff₀' (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem ChangeReal.good {A : Arith K} {α δ η : ℝ} (h : ChangeReal A n m α δ j) (α_pos : 0 < α)
    (one_le : 1 ≤ lenH m δ α) (hη : (lenH m δ α + 2) * 2⁻¹ ^ j ≤ η) (η_le : η ≤ 1) : A.Good n m α δ η := by
  have β_pos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have β_le : 3 * 2⁻¹ ^ j ≤ η := by nlinarith
  have le : 2⁻¹ ^ j ≤ η := by linarith
  have len : |re A.h - lenH m δ α| ≤ lenH m δ α * 2⁻¹ ^ j := abs_le.2 ⟨by linarith [h.h.1], by linarith [h.h.2]⟩
  refine
    { h with
      τ := h.τ.mono le (by positivity)
      s ϱ hϱ := (h.s ϱ hϱ).mono le (by positivity [re_pos.2 hϱ])
      path x hx := (h.path x hx).mono le (log_nonneg (by simpa using re_le_re.2 hx.le))
      χ_le := h.χ₀.2
      le_χ := ?_
      h := len.trans (by linarith)
      start t ht := ⟨(h.start t ht).one_le, (h.start t ht).abs_log_sub_le.trans le⟩
      top := ?_ }
  · logs [h.χ₀.1, (1 : ℝ) ≤ (1 + η) * (1 - 2⁻¹ ^ j)]
  · rcases h.top with top | top
    · refine ⟨top.one_le, (abs_sub_le _ (lenH m δ α) _).trans ?_⟩
      rw [abs_sub_comm (lenH ..)]
      linarith [top.abs_log_sub_le]
    · exact ⟨top.one_le, top.abs_log_sub_le.trans le⟩

/-! ### Every choice that (i), (ii) and (iv) allow meets the hypotheses of the theorems of Sections 21 and 22 -/

/-- The rounded noise `χ̂ x̂` is close to `χ x`. -/
private theorem abs_noise_sub_le {β χ χ' x x' : ℝ} (β_pos : 0 < β) (β_le : β ≤ 1) (χ_pos : 0 < χ) (hχ : Above β χ' χ)
    (hx : |x' - x| ≤ β) : |χ' * x' - χ * x| ≤ 3 * β * (χ + |χ * x|) :=
  calc |χ' * x' - χ * x| = |χ' * (x' - x) + (χ' - χ) * x| := by ring_nf
    _ ≤ χ' * |x' - x| + (χ' - χ) * |x| := by
      grw [abs_add_le, abs_mul, abs_mul, abs_of_pos (χ_pos.trans_le hχ.1), abs_of_nonneg (sub_nonneg.2 hχ.1)]
    _ ≤ 2 * χ * β + β * χ * |x| := by gcongr <;> nlinarith [hχ.2]
    _ ≤ 3 * β * (χ + χ * |x|) := by nlinarith [mul_pos β_pos χ_pos, abs_nonneg x]
    _ = _ := by rw [abs_mul, abs_of_pos χ_pos]

/-- Procedures whose laws are allowed by the changes (i), (ii) and (iv). -/
theorem Lots.AllowedFor.good [NeZero q] {B : List (QVec n)} {μ : Lots PMF k m q B.length} {k' : ℕ}
    (allowed : μ.AllowedFor k' j) {D : Draws S ℚ k m q p} {E ans T} (upper : Upper E ans)
    (factor : ∀ x, Law E (D.factor x) (μ.factor x)) (noise : ∀ χ, Law E (D.noise χ) (μ.noise χ))
    (bit : Law E D.bit μ.bit) (rerand : Law E D.rerand μ.rerand) (run : ∀ y, Law E (D.run y) (T.law y)) {η : ℝ}
    (hη : 3 * 2⁻¹ ^ j ≤ η) : D.Good k' E ans T η := by
  have β_pos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have β_le : 2⁻¹ ^ j ≤ η := by linarith
  refine ⟨upper, fun x hx => ?_, fun χ hχ f g hg f_le fg => ?_, ⟨_, bit, allowed.bit.trans β_le⟩,
    ⟨_, rerand, Rerand.near_of_tv (allowed.rerand.trans β_le)⟩, run⟩
  · obtain ⟨ν, ν₀, f, rounded, above, exact, close⟩ := allowed.factor x hx
    have uniform := (Lifts.of_measurePreserving ⟨(measurable_const_mul _).nat_floor, exact.symm⟩).and_ae le_rfl
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _)
    refine (rounded ▸ factor x).lifts (((uniform.pmf_of_tv le_rfl close).pmf_map _ ?_).le ((zero_add _).trans_le β_le))
    rintro _ y ⟨rfl, mem⟩
    have near : Factor j _ y := ⟨_, ⟨le_rfl, trunc_le mem.1⟩, above _⟩
    refine ⟨mem, near.abs_log_sub_le.trans β_le, re_le_re.1 ((map_one re).trans_le near.one_le), near.le.trans ?_⟩
    gcongr
    exacts [by linarith, mem.2]
  · obtain ⟨χ', ν, γ, above, scaled, _, fst, snd, bad⟩ := allowed.noise χ hχ
    have coupled := Lifts.of_coupled (R := fun (a : ℚ) (x : ℝ) => |x - a| ≤ 2⁻¹ ^ j)
      (.of_measure fst snd (by simpa only [not_le] using bad))
    rw [← PMF.lex_eq_lintegral] at coupled
    have near := (scaled ▸ noise χ).lifts (coupled.pmf_map (χ' * ·)
      (Q := fun e x => |re e - re χ * x| ≤ η * (re χ + |re χ * x|)) fun a x close => by
        rw [map_mul]
        exact (abs_noise_sub_le β_pos (half_pow_le_one j) (re_pos.2 hχ) above
          ((abs_sub_comm ..).trans_le close)).trans (by gcongr; positivity [re_pos.2 hχ]))
    rw [show gaussianMeasure ℝ (re χ) = (gaussianMeasure ℝ 1).map (re χ • ·) by rw [gaussianMeasure_map_smul, mul_one],
      lintegral_map hg (by fun_prop)]
    exact (near f _ (hg.comp (by fun_prop)) f_le fun _ _ => fg _ _).trans
      (add_le_add_right (ENNReal.ofReal_le_ofReal β_le) _)

/-- One error bound `η` covers all changes. -/
theorem exists_error {ε : ℚ} {H : ℕ} (hε : 0 < ε) (hj : precFor p n ε H ≤ j) : ∃ η : ℝ, ((ε : ℝ)⁻¹ + 3) * 2⁻¹ ^ j ≤ η ∧
    2⁻¹ ^ j ≤ η * 0.001 ^ n ∧ η ≤ ε ∧ ∀ H' : ℝ, 0 ≤ H' → H' ≤ H → Precise η ε H' p := by
  have sum_le : (ε : ℝ)⁻¹ + H ≤ 2 ^ Nat.size (⌈ε⁻¹⌉₊ + H) :=
    calc (ε : ℝ)⁻¹ + H ≤ (⌈ε⁻¹⌉₊ + H : ℕ) := by push_cast; gcongr; exact_mod_cast Nat.le_ceil ε⁻¹
      _ ≤ _ := Nat.cast_le_two_pow_size _
  unfold precFor at hj
  generalize Nat.size _ = s at *
  refine ⟨2⁻¹ ^ (256 * (p + s)), by logs [(ε : ℝ)⁻¹ + 3 ≤ 4 * 2 ^ s], by logs, by logs, fun H' H'_nonneg H'_le => ?_⟩
  rw [Precise, inv_pow, inv_mul_le_one₀ (by positivity), mul_comm 256, pow_mul, pow_add]
  gcongr
  linarith

theorem Iter.Ok.bits_le {I : Iter ℚ n} (h : I.Ok k m q) : I.bits ≤ Nat.size ⌈32 + 2 * gsMaxSq I.B / I.ϱ ^ 2⌉₊ := by
  have ratio_nonneg : 0 ≤ maxGramSchmidtNorm (fam I.B) / I.ϱ := div_nonneg (maxGramSchmidtNorm_nonneg _)
    (mod_cast h.ϱ_pos.le)
  rw [Iter.bits, re_rat, logb_le_iff_le_two_pow (by linarith)]
  calc 4 + maxGramSchmidtNorm (fam I.B) / I.ϱ ≤ 32 + 2 * (maxGramSchmidtNorm (fam I.B) / I.ϱ) ^ 2 := by
        nlinarith [sq_nonneg (maxGramSchmidtNorm (fam I.B) / I.ϱ - 1)]
    _ = (32 + 2 * gsMaxSq I.B / I.ϱ ^ 2 : ℚ) := by
      push_cast
      rw [h.indep.gsMaxSq_eq, mul_div_assoc, div_pow]
    _ ≤ _ := mod_cast Nat.le_two_pow_size_ceil (K := ℚ) _

theorem Iter.Ok.near {I : Iter ℚ n} (hI : I.Ok k m q) (real : ChangeReal I.A n m (re I.α) (re I.δ) j)
    (floor : Above (2⁻¹ ^ j) (re I.floor) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)))
    (sigmaUp : Above (2⁻¹ ^ j) (re I.sigmaUp) (√2 * integerSmoothing (re I.ε) * maxGramSchmidtNorm (fam I.B)))
    (rhoUp : Within (2⁻¹ ^ j) (re I.rhoUp) (I.exactUp m q)) {η : ℝ} (le : ((re I.ε)⁻¹ + 3) * 2⁻¹ ^ j ≤ η)
    (η_le : η ≤ re I.ε) : I.Near k m q η := by
  have β_pos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have β_le : 2⁻¹ ^ j ≤ η := by nlinarith [hI.le_inv_ε]
  have eta_pos := etaZ_pos hI.ε_pos
  have len_le : lenH m (re I.δ) (re I.α) ≤ (re I.ε)⁻¹ := hI.numbers_le_inv.2.2.1
  exact ⟨hI, β_pos.le.trans β_le, η_le,
    real.good hI.α_pos hI.one_le_lenH (le.trans' (by gcongr; linarith)) (η_le.trans hI.ε_lt.le),
    floor.mono β_le (by positivity), sigmaUp.mono β_le (by positivity), rhoUp.mono β_le (I.exactUp_nonneg m q hI.ε_pos)⟩

end Changes

/-! ## The versions with fair bits, runs of the test and calls of the quantum step -/

open scoped ENNReal

variable {n k m q p r j : ℕ}

@[instance_reducible] instance : InterfaceCode (finSig n k m q p r) :=
  @instInterfaceCodeAdd (coinSig ⊞ testSig k m q p) _ (@instInterfaceCodeAdd coinSig (testSig k m q p) _ _) _

/-- The outputs of the quantum step have coefficients in `[-R/2, R/2]`. -/
@[expose] def finAns : AllowedAnswers (finSig n k m q p r) :=
  AllowedAnswers.add (S := coinSig ⊞ testSig k m q p) (S' := stepSig n k m q r) ⊤ fun x y => ∀ c, 2 * |y c| ≤ 2 ^ x.1.n

/-- Fair bits, runs of `T`, and the laws `O` for the quantum step. -/
@[expose] noncomputable def finLaws (T : Test k m q p) (O : ∀ x, PMF ((stepSig n k m q r).Answer x)) :
    Laws (finSig n k m q p r) :=
  (Laws.fair.add (.one T.law)).add (.one O)

/-- With fair bits, the procedures `t` have the laws `μ`. -/
structure Lots.Dist (t : Lots (Alg coinSig) k m q r) (μ : Lots PMF k m q r) : Prop where
  factor : ∀ h, (t.factor h).Dist .fair (μ.factor h)
  noise : ∀ χ, (t.noise χ).Dist .fair (μ.noise χ)
  bit : t.bit.Dist .fair μ.bit
  rerand : t.rerand.Dist .fair μ.rerand
  onX : ∀ r, (t.onX r).Dist .fair (μ.onX r)
  onG : ∀ l s, (t.onG l s).Dist .fair (μ.onG l s)

theorem wideG_iff {l : ℕ} {B : List (QVec n)} {s : ℚ} (h : Indep B) : WideG B l s ↔ 0 < s ∧ Fine (fam B) l n (1 / s) :=
    and_congr_right fun hs => by
  rw [← fine_iff h (by positivity), Rat.cast_div, Rat.cast_one, Rat.cast_pow, sqrt_div zero_le_one, sqrt_one,
    sqrt_sq (mod_cast hs.le)]

theorem xLaw_fam (B : List (QVec n)) (r : ℚ) :
    pointGaussian (fam B) r = gaussianLaw fun y => normSq (xptQ B y) / r ^ 2 := by
  simp only [pointGaussian, ← vecR_xptQ, norm_vecR_sq]

theorem gLaw_fam {B : List (QVec n)} (h : Indep B) (l) (s : ℚ) :
    gridGaussian (fam B) l s = gaussianLaw fun e => normSq (gptQ B l e) / s ^ 2 := by
  simp only [gridGaussian, ← vecR_gptQ h, norm_vecR_sq]

/-- The choices are allowed by the changes (i)–(iv), with `p₁ = j`. -/
structure Job.Allowed [Rounding] (J : Job n) : Prop where
  real : ChangeRealIter J.iter J.m J.q J.j
  lots : ∃ μ, J.choices.toLots.Dist μ ∧ μ.Allowed J.choices.floor J.j

theorem Job.Allowed.one_le_factor [Rounding] {J : Job n} (h : J.Allowed) {x : ℚ} (hx : 0 < x) :
    (J.choices.factor x).Sure ⊤ (1 ≤ ·) := by
  obtain ⟨μ, dist, allowed⟩ := h.lots
  obtain ⟨ν, -, f, factor, above, -⟩ := allowed.factor x hx
  intro φ out
  have possible := (out.mono (ans' := Laws.fair.ans) fun _ _ _ => ⟨_, rfl, by simp⟩).wp_ne_zero
    (f := Pi.single φ 1) (p := 0) (τ := 0) (by simp)
  rw [dist.factor x, tsum_eq_single φ (by simp +contextual), factor] at possible
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (left_ne_zero_of_mul possible)
  exact_mod_cast (one_le_exp (by positivity)).trans (above a).1

/-- The choices are allowed, for all inputs of Proposition 22.2. -/
class Rounding.Allowed [Rounding] : Prop where
  allowed : ∀ {n} {J : Job n}, J.Ok → J.Allowed

theorem tv_pi_uniform_le {A : Type} [Fintype A] [Nonempty A] {μ : PMF A} {e : ℝ}
    (h : μ.totalVariation (PMF.uniformOfFintype A) ≤ e) (k : ℕ) :
    (PMF.pi fun _ : Fin k => μ).totalVariation (PMF.uniformOfFintype _) ≤ k * e := by
  rw [← PMF.pi_uniform]
  exact (PMF.tv_pi_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left h k.cast_nonneg)

theorem dist_many_unifMod (q j k : ℕ) :
    (tab fun _ : Fin k => Draw.unifMod q j).Dist .fair (PMF.pi fun _ => (Draw.unifApx q j).map (↑)) :=
  .tab fun _ => Draw.dist_unifMod q j

theorem tv_many_unifMod (q j k : ℕ) [NeZero q] :
    (PMF.pi fun _ : Fin k => (Draw.unifApx q j).map ((↑) : ℕ → ZMod q)).totalVariation (PMF.uniformOfFintype _) ≤
      k * 2⁻¹ ^ j :=
  tv_pi_uniform_le (Draw.tv_unifMod q j) k

/-- The procedures with random bits and the runs of the test make no call of the quantum step. -/
theorem Job.draws_asks [Rounding] (J : Job n) {ans : AllowedAnswers J.Sig} {ok : J.Sig.Query → Prop}
    (left : ∀ q, ok (.inl q)) :
    J.draws.All fun t => t.Asks ans ok := by
  constructor <;> intros <;> exact .inl fun _ _ => left _

namespace Job.Ok

variable {J : Job n} (h : J.Ok)
include h

theorem eight_le : 8 ≤ J.j := by
  have prec := h.prec
  have two_le := h.two_le
  unfold precOf precFor at prec
  omega

variable [Rounding]

theorem iter : J.iter.Ok J.k J.m J.q := { h with }

variable [Rounding.Allowed]

theorem allowed : J.Allowed := Rounding.Allowed.allowed h

private theorem good_of_le {η : ℝ} (le : ((J.ε : ℝ)⁻¹ + 3) * 2⁻¹ ^ J.j ≤ η) (η_le : η ≤ J.ε) :
    J.iter.Good J.k J.m J.q η :=
  have real := h.allowed.real
  ⟨h.iter.near real.toChangeReal real.floor real.sigmaUp real.rhoUp le η_le, real.toCounts⟩

theorem good : J.iter.Good J.k J.m J.q J.ε :=
  have ⟨_, le, _, le_ε, _⟩ := exists_error (re_pos.1 h.ε_pos) h.prec
  h.good_of_le (le.trans le_ε) le_rfl

/-- The hypotheses of Section 22 hold for the choices that Appendix B.2, (i)–(iv), allows. -/
theorem ready (T : Test J.k J.m J.q J.p) (O) {write} :
    ∃ η, J.iter.Ready J.draws (J.gauss write) ((finLaws T O).fn 0) (finLaws T O).ans T η := by
  obtain ⟨η, le, err, η_le, precise⟩ := exists_error (re_pos.1 h.ε_pos) h.prec
  obtain ⟨_, dist, allowed⟩ := h.allowed.lots
  have inv_pos : (0 : ℝ) < (J.ε : ℝ)⁻¹ := inv_pos.2 h.ε_pos
  have inv_le : (J.ε : ℝ)⁻¹ ≤ ⌈J.ε⁻¹⌉₊ := mod_cast Nat.le_ceil J.ε⁻¹
  have good := h.good_of_le le η_le
  have draws : J.draws.Good J.B.length ((finLaws T O).fn 0) (finLaws T O).ans T η :=
    allowed.good (D := J.draws) (T := T) (upper_laws (finLaws T O)) (fun x => (dist.factor x).inl.inl)
      (fun χ => (dist.noise χ).inl.inl) dist.bit.inl.inl dist.rerand.inl.inl
      (fun _ => (Law.ask (L := .one T.law) rfl).inr.inl) (le.trans' (by gcongr; linarith))
  refine ⟨η, good, draws, precise _ (add_nonneg inv_pos.le (zero_le_two.trans good.two_le_bits)) ?_,
    fun l s hs fine => ⟨_, (dist.onG l s).inl.inl, le_trans ?_ err⟩,
    fun r => ⟨_, (dist.onX r).inl.inl, fun wide => le_trans (xLaw_fam J.B r ▸ allowed.onX r wide) err⟩⟩
  · exact (add_le_add inv_le h.iter.bits_le).trans_eq (Nat.cast_add ..).symm
  · exact gLaw_fam h.indep l s ▸ allowed.onG l s ((wideG_iff h.indep).2 ⟨hs, fine⟩)

/-- P02 Proposition B.2 for Proposition 22.2 and the subroutine of Proposition 23.1: the probabilities. -/
theorem holds (T : Test J.k J.m J.q J.p) (O) {write} :
    J.iter.Holds J.draws (J.gauss write) ((finLaws T O).fn 0) T := (h.ready T O).elim fun _ ready => ready.holds

/-- If `q ϱ ≥ 1.01 P₁ ‖B̃‖`, the quantum step is not called, unless the end `fin` of the last round calls it. -/
theorem asks_ending (one : 1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B) ≤ J.q * J.ϱ) {fin}
    (hfin : ∀ ω, (fin ω).Asks ⊤ (·.isLeft)) :
    (whether [22, 2, 1] J.iter.Large (J.iter.iterateWith J.draws J.gauss fin) J.iter.small).Asks ⊤ (·.isLeft) := by
  have left {γ : Type} (u : Alg (coinSig ⊞ testSig J.k J.m J.q J.p) γ) : (u.inl : Alg J.Sig γ).Asks ⊤ (·.isLeft) :=
    .inl fun _ _ => rfl
  refine .whether (fun big => h.good.asks_iterateWith (J.draws_asks fun _ => rfl)
    (fun x hx => .inl (.inl (h.allowed.one_le_factor hx))) (fun _ => left _) (fun _ _ => left _) big.1
    (fun _ _ _ lt => ?_) hfin) fun _ => .step_bind (.step_bind .step)
  exact absurd (h.good.rounds_eq one ▸ lt) (by omega)

/-- P02 Proposition B.2: if `q ϱ ≥ 1.01 P₁ ‖B̃‖`, the subroutine of Proposition 23.1 does not call QSample. -/
theorem asks_classical (one : 1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B) ≤ J.q * J.ϱ) :
    J.classical.Asks ⊤ (·.isLeft) := h.asks_ending one fun _ => .step

end Job.Ok

end QL.P02
