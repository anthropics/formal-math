/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Numbers
import QL.Lattice.Smoothing.Closure
import QL.P02.Cut.Filtration
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.P02.Q.Draw
import QL.P02.Q.Step
import QL.Lattice.Geometry.Transference
public import QL.P02.Decoder.Direction
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds
public import QL.Comb.List.Split

/-! # Paper 2, Section 22: the claims, and their proofs for exact (`η = 0`) and for rounded numbers -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg
open scoped Pointwise

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {S : Interface} {n k m q p : ℕ} [NeZero q] {D : Draws S K k m q p}
  {E : Fn S} {ans : AllowedAnswers S} {T : Test k m q p} {η : ℝ}

omit [NeZero q] in
/-- The numbers `h_μ` of step 2 of NearOrthogonal, if `σ⁺ ≤ x σ₀`. -/
theorem Setup.Good.pathLen_le [FloorRing K] [Enc K] {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q}
    {P : Setup K n O.k' q} {ε : ℝ}
    {σ₀ σ' : K} {u : Fin n → K} (hP : P.Good O m ε η) (seg : IsSeg X (re σ₀) (vecK u)) {x : ℝ} (hx : 1 ≤ x)
    (le : re σ' ≤ x * re σ₀) (b) :
    re (P.pathLen σ₀ σ' (P.factor u b)) ≤ (1 + η) * log x := by
  have width_pos : 0 < re σ₀ := seg.pos
  have one_le := hP.one_le_factor seg b
  rw [Setup.pathLen]
  split_ifs with short
  · rw [map_zero]
    positivity [log_nonneg hx]
  have one_lt : 1 < re (σ' / (P.factor u b * σ₀)) := by simpa only [map_one] using re_lt_re.2 (not_le.1 short)
  have ratio_le : re (σ' / (P.factor u b * σ₀)) ≤ x := by
    rw [map_div₀, map_mul]
    grw [le]
    logs
  exact (hP.arith.path _ (not_le.1 short)).2.trans (by gcongr)

variable {I : Iter K n} {G : Gauss S K n k m q I.B.length}

/-- The error vectors and the samples of round `0` are drawn within statistical distance `β`. -/
structure Gauss.Close (G : Gauss S K n k m q I.B.length) (E : Fn S) (β : ℝ) : Prop where
  onG : ∀ l s, 0 < s → Fine (fam I.B) l n (1 / re s) → ∃ μ,
    Law E (G.onG l s) μ ∧ μ.totalVariation (gridGaussian (fam I.B) l (re s)) ≤ β
  onX : ∀ r, ∃ μ, Law E (G.onX r) μ ∧ (I.floor ≤ r → μ.totalVariation (pointGaussian (fam I.B) (re r)) ≤ β)

/-- `G.qs` is QSample or its finite-precision version, for a decoder with the output laws of `Dec_ω` (Lemma 19.4). -/
@[expose] def Gauss.Quantum [FloorRing K] [Enc K] (G : Gauss S K n k m q I.B.length) (E : Fn S) (T : Test k m q p) :
    Prop :=
  ∀ l ϱ ω, ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (U : Decoder I.B.length l Z),
    U.law = (I.setup q).decLaw T l ϱ ω ∧ ∀ s r, ∃ μ, Law E (G.qs l ϱ ω (G.write l ϱ ω) s r) μ ∧
      (1 ≤ l → 0 < s → 1 / re s ≤ √(re r) → Fine (fam I.B) l n √(re r) → U.NearQ (fam I.B) n (re s) √(re r) μ)

/-- The numbers and the classical random choices are exact (`η = 0`) or precise enough. -/
structure Iter.Ready (I : Iter K n) (D : Draws S K k m q p) (G : Gauss S K n k m q I.B.length) (E : Fn S)
    (ans : AllowedAnswers S)
    (T : Test k m q p) (η : ℝ) : Prop extends I.Good k m q η where
  draws : D.Good I.B.length E ans T η
  precise : Precise η (re I.ε) ((re I.ε)⁻¹ + I.bits) p
  close : G.Close E (η * 0.001 ^ n)

/-- The claims of Proposition 22.2, in (b) for every `ε' ≥ 2ε/3`, and those on the subroutine of Proposition 23.1.
The proofs give `3/4` of the printed error bounds; the rest pays for the compilation of gates. -/
structure Iter.Holds [FloorRing K] [Enc K] [Minimal] (I : Iter K n) (D : Draws S K k m q p)
    (G : Gauss S K n k m q I.B.length) (E : Fn S) (T : Test k m q p) : Prop where
  alg : (16 ≤ n → G.Quantum E T) → IsDist T (re I.α) (re I.δ) →
    pr E (I.short D G) (¬I.Right ·) ≤ .ofReal (3 / 4 * re I.ε₁)
  sound : largeC * log (I.bits / re I.ε) ≤ n → ∀ ε', 2 / 3 * re I.ε ≤ ε' →
    ¬IsSmooth ε' (√(2 * n) * re I.ϱ / re I.α) (latL I.B) →
    (pr E (I.short D G) fun o => ∃ U, o = some (.inl U)) ≤ .ofReal (3 / 4 * 8⁻¹ ^ n) ∧
      (pr E (I.classical D G) fun o => ∃ U, o = some (.inl U)) ≤ .ofReal (3 / 4 * 8⁻¹ ^ n)
  classical : largeC * log (I.bits / re I.ε) ≤ n →
    1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B) ≤ q * re I.ϱ → IsDist T (re I.α) (re I.δ) →
    (pr E (I.classical D G) fun o => ¬(o = some (.inl []) ∧
      IsSmooth (2 / 3 * re I.ε) (√(2 * n) * re I.ϱ / re I.α) (latL I.B) ∨ ∃ a, o = some (.inr a) ∧ I.Right o)) ≤
      .ofReal (3 / 4 * re I.ε₁)

theorem Iter.Near.setup (hI : I.Near k m q η) (hn : 16 ≤ n) :
    Setup.Good (overQ hI.indep hI.rank) (I.setup q) m (re I.ε) η :=
  { hI with
    n_ge := hn
    α_pos := re_pos.1 hI.α_pos
    α_lt := re_lt_re.1 (hI.α_lt.trans_eq (map_one re).symm)
    δ_pos := re_pos.1 hI.δ_pos
    δ_le := re_le_re.1 (hI.δ_le.trans_eq (map_one re).symm)
    lat_eq := rfl
    lab := labQ_eq hI.indep hI.rank }

section
omit [NeZero q]
variable [Minimal]

/-- The last one of the exact minima is the longest one, of norm `λ_r`. -/
private theorem norm_le_last_exactMinima {B : List (QVec n)} (h : Indep B) (ne : B ≠ []) :
    ‖toSpace ((exactMinima B).getLastD 0)‖ = successiveMinimum (latL B) (latticeRank (latL B)) ∧
      ∀ u ∈ exactMinima B, ‖toSpace u‖ ≤ successiveMinimum (latL B) (latticeRank (latL B)) := by
  obtain ⟨full, norm_eq⟩ := exactMinima_spec h
  have pos : 0 < (exactMinima B).length := full.card ▸ h.rk_latL ▸ List.length_pos_iff.2 ne
  have last_lt : (exactMinima B).length - 1 < (exactMinima B).length := Nat.sub_one_lt pos.ne'
  have last : ‖fam (exactMinima B) ⟨_, last_lt⟩‖ = successiveMinimum (latL B) (latticeRank (latL B)) := by
    rw [norm_eq, Nat.sub_add_cancel pos, full.card]
  constructor
  · rw [← last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem last_lt]
    rfl
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact (norm_eq ⟨i, hi⟩).trans_le (lam_mono h.isLat (full.card ▸ hi) le_rfl)

/-- P02, proof of Proposition 22.2. If `λ_r` is large, the shortest dual vector is orthogonal to the term of the
filtration at `ϱ/2`. -/
private theorem Iter.Good.right_dual (hI : I.Good k m q η)
    (long : 2 * n * re I.ϱ / re I.α < successiveMinimum (latL I.B) (latticeRank (latL I.B))) :
    I.Right (some (.inr (toK (Minimal.dual I.B)))) := by
  obtain ⟨mem, ne, norm_le⟩ := Minimal.dual_short hI.indep hI.ne
  have ϱ_pos : 0 < re I.ϱ := hI.ϱ0
  have rank_pos : 1 ≤ latticeRank (latL I.B) := hI.indep.rk_latL ▸ List.length_pos_iff.2 hI.ne
  have rank_le : (latticeRank (latL I.B) : ℝ) ≤ n := by rw [hI.indep.rk_latL]; exact_mod_cast hI.indep.length_le
  obtain ⟨-, -, transference⟩ := minkowski_transference hI.indep.isLat rank_pos
  have norm_pos : 0 < ‖toSpace (Minimal.dual I.B)‖ :=
    norm_pos_iff.2 (mt (fun e => toSpace_injective (e.trans (map_zero toSpace).symm)) ne)
  have norm_mul_lt : ‖toSpace (Minimal.dual I.B)‖ * (2 * n * re I.ϱ / re I.α) < n :=
    calc _ < successiveMinimum (dual (latL I.B)) 1 * successiveMinimum (latL I.B) (latticeRank (latL I.B)) :=
          mul_lt_mul' norm_le long (by positivity [hI.α_pos]) (norm_pos.trans_le norm_le)
      _ ≤ n := transference.trans rank_le
  have short : ‖toSpace (Minimal.dual I.B)‖ < integerSmoothing (re I.ε) / (re I.ϱ / 2) :=
    calc _ < re I.α / (2 * re I.ϱ) := by
          rw [← mul_div_assoc, div_lt_iff₀ hI.α_pos] at norm_mul_lt
          rw [lt_div_iff₀ (by positivity)]
          nlinarith [hI.n2]
      _ < 2 * integerSmoothing (re I.ε) / re I.ϱ := by
          rw [div_lt_div_iff₀ (by positivity) ϱ_pos]
          nlinarith [hI.α_lt, hI.one_le_etaZ]
      _ = _ := by ring
  refine ⟨fun zero => ne (toSpace_injective ?_), ?_, fun y hy => ?_⟩
  · rw [← vecK_toK (K := K), zero, vecK_zero, map_zero toSpace]
  · rw [vecK_toK]
    exact sp_latL I.B ▸ mem.1
  · have orthogonal : inner ℝ (toSpace (Minimal.dual I.B)) y = 0 :=
      (span_le (p := LinearMap.ker (innerₗ _ (toSpace (Minimal.dual I.B))))).2
        (inner_eq_zero_of_mem_smoothTerm hI.ε_pos hI.ε_lt hI.indep.isLat (by positivity) mem short) hy
    rw [vecK_toK, orthogonal, abs_zero]
    positivity

theorem Iter.Good.right_small [Enc K] (hI : I.Good k m q η) {S : Interface} {ans : AllowedAnswers S} :
    I.small.Sure ans I.Right := by
  obtain ⟨last, norm_le⟩ := norm_le_last_exactMinima hI.indep hI.ne
  have bound_nonneg : 0 ≤ 2 * n * re I.ϱ / re I.α := by positivity [hI.α_pos, hI.ϱ0]
  have test : (2 * n * I.ϱ / I.α) ^ 2 < (normSq ((exactMinima I.B).getLastD 0) : K) ↔
      2 * n * re I.ϱ / re I.α < successiveMinimum (latL I.B) (latticeRank (latL I.B)) := by
    rw [← re_lt_re, re_normSq, ← last, ← sq_lt_sq₀ bound_nonneg (norm_nonneg _)]
    simp [map_ofNat]
  refine .step_bind (.step_bind (.step ?_))
  split_ifs with long
  · exact hI.right_dual (test.1 long)
  · exact ⟨(exactMinima_spec hI.indep).1, fun u hu => (norm_le u hu).trans (not_lt.1 (mt test.2 long))⟩

end

/-- PAPER. P02 Section 22.1: if `y ∼ D_(X, q σ)`, then `y / q ∼ D_(q⁻¹ X, σ)`. -/
theorem map_xLaw_over {n q : ℕ} [NeZero q] {B : List (QVec n)} (h : Indep B) {σ : ℝ} (hσ : 0 < σ) :
    (pointGaussian (fam B) (q * σ)).map (fun y => toSpace ((q : ℚ)⁻¹ • xptQ B y)) =
      cosetLaw ((q : ℝ)⁻¹ • latL B) σ 0 := by
  rw [← xLaw_smul (Nat.cast_pos.2 (NeZero.pos q)), latL, ← (isBasis_over h).xLaw_map hσ]
  simp only [funext (latPoint_smul _ _), toSpace_smul, vecR_xptQ, Rat.cast_inv, Rat.cast_natCast]

/-- A family of distributions on coefficient vectors that is close to `D_(X, q σ)` gives an accurate sampler. -/
theorem accurate_over {B : List (QVec n)} (h : Indep B) {μ : K → PMF (Coefficients B.length)} {J : Set ℝ}
    (hJ : ∀ x ∈ J, 0 < x) {N : ℕ}
    (le : ∀ σ : Fin N → K, (∀ i, re (σ i) ∈ J) →
      (PMF.pi fun i => μ (σ i)).totalVariation (PMF.pi fun i => pointGaussian (fam B) (q * re (σ i))) ≤ 1 / 16) :
    Accurate ((q : ℝ)⁻¹ • latL B) (fun σ => (μ σ).map fun y => (q : ℚ)⁻¹ • xptQ B y) J N := by
  intro σ hσ
  have mapped := (PMF.tv_map_le _ _ fun x i => toSpace ((q : ℚ)⁻¹ • xptQ B (x i))).trans (le σ hσ)
  rw [PMF.map_pi _ fun _ y => toSpace ((q : ℚ)⁻¹ • xptQ B y),
    PMF.map_pi _ fun _ y => toSpace ((q : ℚ)⁻¹ • xptQ B y)] at mapped
  simpa only [map_xLaw_over h (hJ _ (hσ _)), PMF.map_comp, Function.comp_def] using mapped

omit [Emb K] [NeZero q] in
theorem sure_sampler [FloorRing K] (U σ) : (I.sampler G U σ).Sure ans (toSpace · ∈ (q : ℝ)⁻¹ • latL I.B) :=
  .bind (fun _ _ => trivial) fun y _ => .step ⟨_, xptQ_mem _ y, by simp [toSpace_smul]⟩

/-- The state before round `i`. -/
@[expose] def Iter.Before [FloorRing K] [Enc K] (I : Iter K n) (G : Gauss S K n k m q I.B.length) (T : Test k m q p)
    (i : ℕ)
    (U : Option (K × Omega K n k m q × BinaryTree)) : Prop :=
  i < I.rounds q ∧ (i = 0 ∧ U = none ∨ ∃ j ω, i = j + 1 ∧ U = some (I.rho q j, ω, G.write (I.lgR q) (I.rho q j) ω) ∧
    (I.setup q).failure T (I.lgR q) (I.rho q j) ω ≤ re I.f₀)

namespace Iter.Good

variable (hI : I.Good k m q η)
include hI

omit [NeZero q]

omit hI in
theorem le_f₀ (big : I.Large) : 0.18 ^ n ≤ re I.f₀ / 2 := by
  simpa only [map_pow, re_ofScientific, map_div₀, map_ofNat] using re_le_re.2 big.2.1

/-- P02, proof of Proposition 22.2: `√(3 f₀ N) + N 2^(-n) ≤ 1/16`. -/
theorem errors_le [FloorRing K] (big : I.Large) : √(3 * re I.f₀ * I.count) + I.count * 2⁻¹ ^ n ≤ 1 / 16 := by
  have count_pos : (0 : ℝ) < I.count := mod_cast hI.count_pos
  have decoder_error : √(3 * re I.f₀ * I.count) ≤ 1 / 32 := by
    have f₀_le := (le_div_iff₀ (by positivity)).1 (re_f₀.trans_le (min_le_right ..))
    exact sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have precision_error : (I.count : ℝ) * 2⁻¹ ^ n ≤ 1 / 32 := by logs [big.2.2]
  linarith

/-- P02, proof of Proposition 22.2: the grid is fine enough for all widths of the quantum step. -/
theorem fine_width [FloorRing K] (i) : Fine (fam I.B) (I.lgR q) n (√2 / re ((I.setup q).s (I.rho q i))) :=
  hI.fine ((hI.sqrt_two_div_s_le (hI.rho_pos i)).trans (mul_le_mul_of_nonneg_left (hI.rho_le_rhoUp i) hI.q0.le))

theorem fine_err [FloorRing K] (i) : Fine (fam I.B) (I.lgR q) n (1 / re ((I.setup q).s (I.rho q i))) := fun j => by
  have width_pos : 0 < re ((I.setup q).s (I.rho q i)) := hI.s_pos (hI.rho_pos i)
  refine le_trans ?_ (hI.fine_width i j)
  gcongr
  exact one_le_sqrt.2 one_le_two

omit hI in
/-- P02, proof of Proposition B.2, the margin in the proof of Proposition 22.2. -/
theorem _root_.QL.P02.inv_sqrt_two_lt : 1 / √2 < 3 / 4 := by interval

/-- P02, proof of Proposition 22.2: `1/s(ϱᵢ) ≤ rᵢ₊₁`, by way of `rᵢ/√2`. -/
theorem inv_s_le_succ (i) : 1 / re ((I.setup q).s (I.rho q i)) ≤ q * re (I.rho q (i + 1)) := by
  have q_pos : (0 : ℝ) < q := hI.q0
  have rho_pos : 0 < re (I.rho q i) := re_pos.2 (hI.rho_pos i)
  calc _ ≤ q * re (I.rho q i) / √2 := hI.inv_s_le_div (hI.rho_pos i)
    _ = q * (1 / √2 * re (I.rho q i)) := by ring
    _ ≤ q * (3 / 4 * re (I.rho q i)) := by gcongr _ * (?_ * _); exact inv_sqrt_two_lt.le
    _ ≤ _ := by gcongr; simpa [map_ofNat] using re_le_re.2 (hI.le_rho_succ i)

/-- P02, proof of Proposition 22.2: the widths of round `j + 1` satisfy the hypothesis `r ≥ 1/s` of Theorem 19.6. -/
theorem inv_s_le_width {j σ} (le : I.rho q (j + 1) ≤ σ) : 1 / re ((I.setup q).s (I.rho q j)) ≤ q * re σ :=
  (hI.inv_s_le_succ j).trans (mul_le_mul_of_nonneg_left (re_le_re.2 le) hI.q0.le)

/-- P02, proof of Proposition 22.2: `4^I e^h ϱᵢ ≤ ϱ⁺`, by way of `e^h max {ϱᵢ, 8.4 χ₀ ‖B̃‖}`. -/
theorem stages_le_rhoUp [FloorRing K] (i) :
    4 ^ (I.setup q).stages (I.rho q i) * exp (re I.A.h) * re (I.rho q i) ≤ re I.rhoUp := by
  have rho_le : re (I.rho q i) ≤ re (I.rho q 0) := re_le_re.2 (hI.rho_le i)
  have rho_pos : 0 < re (I.rho q 0) := re_pos.2 (hI.rho_pos 0)
  have gs_nonneg : 0 ≤ maxGramSchmidtNorm (fam I.B) := maxGramSchmidtNorm_nonneg _
  calc _ = exp (re I.A.h) * (4 ^ (I.setup q).stages (I.rho q i) * re (I.rho q i)) := by ring
    _ ≤ exp (re I.A.h) * max (re (I.rho q i)) (8.4 * re I.A.χ₀ * maxGramSchmidtNorm (fam I.B)) := by
        gcongr
        exact hI.stages_le (hI.rho_pos i)
    _ ≤ exp (re I.A.h) * (9 * (re (I.rho q 0) + maxGramSchmidtNorm (fam I.B))) := by
        gcongr
        exact max_le (by linarith) (by nlinarith [hI.χ_mem.2])
    _ ≤ _ := (mul_left_comm ..).trans_le hI.le_rhoUp.1

/-- If `q ϱ ≥ 1.01 P₁ ‖B̃‖`, there is one round. -/
theorem rounds_eq (one : 1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B) ≤ q * re I.ϱ) :
    I.rounds q = 1 := by
  have floor_le : I.floor ≤ q * I.ϱ := by
    rw [← re_le_re, map_mul, map_natCast]
    calc re I.floor ≤ (1 + η) * (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) := hI.above_floor.2
      _ ≤ 1.01 * (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) := by
        gcongr
        linarith [hI.η_small]
      _ ≤ _ := (mul_assoc ..).ge.trans one
  rw [Iter.rounds, Nat.sInf_eq_zero.2 (.inl ?_)]
  exact Iter.Near.r_zero.trans (max_eq_left floor_le)

variable [FloorRing K]

/-- P02, proof of Proposition 22.2: a decoder with failure probability at most `f₀` shows that the lattice is smooth. -/
theorem isSmooth [Enc K] {ε' : ℝ} (hε : 2 / 3 * re I.ε ≤ ε') {l ω}
    (f : (I.setup q).failure T l I.ϱ ω ≤ re I.f₀) : IsSmooth ε' (√(2 * n) * re I.ϱ / re I.α) (latL I.B) := by
  have width_pos : 0 < re ((I.setup q).s I.ϱ) := hI.s_pos hI.ϱ_pos
  have ε_pos : 0 < re I.ε := hI.ε_pos
  have ε_small : re I.ε ≤ 1 / 10 ^ 5 := hI.ε_small
  have lat : IsDiscreteLattice (latL I.B) := hI.indep.isLat
  set success := decodingProbability (fam I.B) l (re ((I.setup q).s I.ϱ)) ((I.setup q).decLaw T l I.ϱ ω)
  have le_success : 1 - re I.ε / 2 ≤ success := by
    change 1 - success ≤ _ at f
    linarith [Iter.Good.f₀_le (I := I)]
  refine IsSmooth.mono (by linarith) (one_div_pos.2 width_pos) lat (fun W hW => ?_) (hI.inv_s_le hI.ϱ_pos)
  rcases eq_or_ne W ⊥ with rfl | ne
  · rw [gaussianMass, bot_coe, tsum_singleton, gaussianWeight_zero]
    exact one_le_pow₀ (by linarith)
  rw [one_div, inv_inv]
  calc _ ≤ gaussianMass (re ((I.setup q).s I.ϱ)) (dual (latL I.B) : Set _) :=
    gaussianMass_mono lat.isLat_dual width_pos hW subset_rfl
    _ ≤ 1 / success := rhoSet_dual_le_inv_succProb hI.indep.isBasis width_pos (by linarith)
    _ ≤ 1 + ε' := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    _ ≤ _ := le_self_pow₀ (by linarith) ((lat.isLat_dual.mono hW).rk_eq_zero_iff.not.2 ne)

/-- P02, proof of Proposition 22.2: `(l + 2) ε₀ ≤ ε₁`, with a quarter of `ε₁` to spare. -/
theorem errors_add_le : (I.rounds q + 2) * re (I.ε₀ q) ≤ 3 / 4 * re I.ε₁ := by
  have error_pos : 0 < re (I.ε₀ q) := re_pos.2 hI.ε₀_mem.1
  have rounds_pos : (1 : ℝ) ≤ I.rounds q := mod_cast Nat.succ_pos _
  have error_eq : 4 * I.rounds q * re (I.ε₀ q) = re I.ε₁ := by
    rw [Iter.ε₀, map_div₀, map_mul, map_ofNat, map_natCast]
    field_simp
  nlinarith

/-- P02, proof of Proposition 22.2: the end of step 3 in the last round. -/
theorem pr_finish [Enc K] (big : I.Large) (hE : Upper E ans) (hQ : G.Quantum E T) {ω}
    (f : (I.setup q).failure T (I.lgR q) I.ϱ ω ≤ re I.f₀) :
    pr E (I.finish G ω) (¬I.Right ·) ≤ .ofReal (re (I.ε₀ q)) := by
  obtain ⟨Z, _, _, U, law_eq, sample⟩ := hQ (I.lgR q) _ ω
  obtain ⟨μ, law, near⟩ := sample ((I.setup q).s I.ϱ) (2 / (I.setup q).s I.ϱ ^ 2)
  have width_pos : 0 < re ((I.setup q).s I.ϱ) := hI.s_pos hI.ϱ_pos
  have fine : Fine (fam I.B) (I.lgR q) n (√2 / re ((I.setup q).s I.ϱ)) := hI.rho_last rfl ▸ hI.fine_width _
  have root : √(re (2 / (I.setup q).s I.ϱ ^ 2)) = √2 / re ((I.setup q).s I.ϱ) := by
    rw [map_div₀, map_pow, map_ofNat, sqrt_div zero_le_two, sqrt_sq width_pos.le]
  rw [root] at near
  replace near := near (le_max_left ..) (re_pos.1 width_pos) (by gcongr; exact one_le_sqrt.2 one_le_two) fine
  obtain ⟨error_pos, error_le⟩ := hI.ε₀_mem
  have error_lt : re (I.ε₀ q) < 1 := by simpa using re_lt_re.2 (error_le.trans_lt (by norm_num : (1 / 4 : K) < 1))
  have failure_le : 1 - U.success (fam I.B) (re ((I.setup q).s I.ϱ)) ≤ 0.003 := by
    rw [Decoder.success, law_eq]
    exact f.trans hI.f₀_small
  have kept := pr_keepShort_qsample hE hI.indep (List.length_pos_iff.2 hI.ne) hI.indep.length_le big.1 (le_max_left ..)
    U width_pos failure_le fine law near (b := 2 * n / (I.setup q).s I.ϱ ^ 2) (by simp [map_ofNat]) le_rfl
    (re_pos.2 error_pos) error_lt hI.runs.le
  refine le_trans (prob_mono (t := keepShort ..) fun V _ => mt fun ⟨length_eq, indep, short⟩ => ?_) kept
  rw [ite_eq_right length_eq.ge.not_gt]
  refine ⟨⟨indep, fun _ => (short _ (List.getElem_mem _)).1, length_eq.trans hI.indep.rk_latL.symm⟩, fun u hu => ?_⟩
  calc ‖toSpace u‖ ≤ √(2 * n) * (1 / re ((I.setup q).s I.ϱ)) := (short u hu).2.trans_eq (mul_one_div ..).symm
    _ ≤ √(2 * n) * (√(2 * n) * re I.ϱ / re I.α) := mul_le_mul_of_nonneg_left (hI.inv_s_le hI.ϱ_pos) (sqrt_nonneg _)
    _ = 2 * n * re I.ϱ / re I.α := by rw [← mul_div_assoc, ← mul_assoc, mul_self_sqrt (by positivity)]

end Iter.Good

open Classical in
/-- A loop in which each step fails with probability at most `r`, and the step that ends the loop with probability at
most `t` more. -/
theorem pr_forEachUntil_le_add (hE : Upper E ans) {α β σ : Type} {l : List β} {k : β → σ → Alg S (σ ⊕ α)} {s : σ}
    {P : α → Prop} (J : List β → σ → Prop) {r t : ENNReal} (h₀ : J [] s)
    (h : ∀ u x v s, l = u ++ x :: v → J u s → ∀ c, t ≤ c →
      (k x s).wp E 0 (Sum.elim (fun s => if J (u ++ [x]) s then c else 1) fun a => pr E (.pure a) (¬P ·)) ≤ r + c) :
    (pr E (forEachUntil l s k) fun y => ¬y.elim (J l) P) ≤ l.length * r + t := by
  suffices ∀ v u s, l = u ++ v → J u s → (pr E (forEachUntil v s k) fun y => ¬y.elim (J l) P) ≤ v.length * r + t from
      this l [] s rfl h₀
  intro v
  induction v with
  | nil =>
    intro u s e hs
    rw [pr_def, wp_forEachUntil_nil hE.good]
    simp [e, hs]
  | cons x v ih =>
    intro u s e hs
    rw [pr_def, wp_forEachUntil_cons hE.good, zero_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ r,
      add_assoc]
    refine le_trans (wp_mono hE.good ?_) (h u x v s e hs _ le_add_self)
    rintro (s' | a) -
    · simp only [Sum.elim_inl]
      split
      · exact ih (u ++ [x]) s' (by simp [e]) ‹_›
      · exact wp_le_const fun _ _ => by split <;> simp
    · exact le_rfl

namespace Iter.Ready

variable (hI : I.Ready D G E ans T η) (big : I.Large)
include hI big

omit big in
/-- P02, proof of Proposition 22.2: the sampler of round `0` is accurate for `N` vectors, as `q σ ≥ r₀ ≥ P₁ ‖B̃‖`. -/
private theorem accurate_first [FloorRing K] : ∃ law, IsSampler E ans ((q : ℝ)⁻¹ • latL I.B) (I.sampler G none) law ∧
    Accurate ((q : ℝ)⁻¹ • latL I.B) law (.Icc (re (I.rho q 0)) (re I.rhoUp)) I.count := by
  choose μ law close using hI.close.onX
  refine ⟨_, ⟨fun σ => (law (q * σ)).map_step _, sure_sampler _⟩, accurate_over hI.indep
    (fun x hx => (re_pos.2 (hI.rho_pos 0)).trans_le hx.1) fun σ hσ => (PMF.tv_pi_le ..).trans ?_⟩
  have each (i) : (μ (q * σ i)).totalVariation (pointGaussian (fam I.B) (q * re (σ i))) ≤ η := by
    have wide : I.floor ≤ q * σ i :=
      calc I.floor ≤ I.r₀ q := le_max_right ..
        _ = q * I.rho q 0 := Iter.Near.r_zero.symm.trans (hI.mul_rho 0).symm
        _ ≤ q * σ i := mul_le_mul_of_nonneg_left (re_le_re.1 (hσ i).1) hI.q_pos.le
    have error_le : η * 0.001 ^ n ≤ η := mul_le_of_le_one_right hI.η_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
    simpa only [map_mul, map_natCast] using (close _ wide).trans error_le
  refine (Finset.sum_le_card_nsmul _ _ η fun i _ => each i).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have inv_large : 10 ^ 5 ≤ (re I.ε)⁻¹ := hI.le_inv_ε
  have bits_large : 2 ≤ I.bits := hI.two_le_bits
  refine hI.precise.mul_le_of_le hI.η_nonneg (by linarith) (hI.count_le.1.trans ?_)
  generalize (re I.ε)⁻¹ = u, I.bits = b at *
  logs [u ≤ u + (u + b), b ≤ u + (u + b)]

/-- So is the sampler of round `j + 1`, the quantum step for a decoder of round `j` that rarely fails. -/
private theorem accurate_next [FloorRing K] [Enc K] (hQ : G.Quantum E T) {j ω}
    (f : (I.setup q).failure T (I.lgR q) (I.rho q j) ω ≤ re I.f₀) :
    ∃ law, IsSampler E ans ((q : ℝ)⁻¹ • latL I.B)
        (I.sampler G (some (I.rho q j, ω, G.write (I.lgR q) (I.rho q j) ω))) law ∧
      Accurate ((q : ℝ)⁻¹ • latL I.B) law (.Icc (re (I.rho q (j + 1))) (re I.rhoUp)) I.count := by
  obtain ⟨Z, _, _, U, law_eq, sample⟩ := hQ (I.lgR q) (I.rho q j) ω
  choose μ law near using sample
  have pos x (hx : x ∈ Set.Icc (re (I.rho q (j + 1))) (re I.rhoUp)) : 0 < x :=
    (re_pos.2 (hI.rho_pos _)).trans_le hx.1
  refine ⟨_, ⟨fun σ => (law _ ((q * σ) ^ 2)).map_step _, sure_sampler _⟩, accurate_over hI.indep pos fun σ hσ => ?_⟩
  have q_pos : (0 : ℝ) < q := hI.q0
  have width_pos : 0 < re ((I.setup q).s (I.rho q j)) := hI.s_pos (hI.rho_pos j)
  have wide (i) := hI.inv_s_le_width (re_le_re.1 (hσ i).1)
  have fine (i) : Fine (fam I.B) (I.lgR q) n (q * re (σ i)) := hI.fine (mul_le_mul_of_nonneg_left (hσ i).2 q_pos.le)
  have root (i) : √(re ((q * σ i) ^ 2)) = q * re (σ i) := by
    rw [map_pow, map_mul, map_natCast, sqrt_sq (mul_pos q_pos (pos _ (hσ i))).le]
  have each (i) : U.NearQ (fam I.B) n (re ((I.setup q).s (I.rho q j))) (q * re (σ i))
      (μ ((I.setup q).s (I.rho q j)) ((q * σ i) ^ 2)) := by
    rw [← root]
    exact near _ _ (le_max_left ..) (re_pos.1 width_pos) (root i ▸ wide i) (root i ▸ fine i)
  have failure_le : 1 - U.success (fam I.B) (re ((I.setup q).s (I.rho q j))) ≤ re I.f₀ := by
    rwa [Decoder.success, law_eq]
  obtain ⟨-, -, finite⟩ := U.runs_law hI.indep.isBasis (List.length_pos_iff.2 hI.ne) hI.indep.length_le
    (le_trans (by norm_num) big.1) (le_max_left ..) width_pos (by linarith [Iter.Good.f₀_le (I := I), hI.ε_small])
    wide fine
  exact (finite _ each).trans (le_trans (by gcongr) (hI.errors_le big))

/-- The sampler of a round is accurate for `N` vectors. -/
theorem accurate [FloorRing K] [Enc K] (hQ : 1 < I.rounds q → G.Quantum E T) {i U} (hU : I.Before G T i U) :
    ∃ law, IsSampler E ans ((q : ℝ)⁻¹ • latL I.B) (I.sampler G U) law ∧
      Accurate ((q : ℝ)⁻¹ • latL I.B) law (.Icc (re (I.rho q i)) (re I.rhoUp)) I.count := by
  obtain ⟨lt, ⟨rfl, rfl⟩ | ⟨j, ω, rfl, rfl, f⟩⟩ := hU
  · exact hI.accurate_first
  · exact hI.accurate_next big (hQ (by omega)) f

/-- The hypotheses of Section 21 hold. -/
private theorem search {samp law} (hs : IsSampler E ans ((q : ℝ)⁻¹ • latL I.B) samp law) :
    Setup.Ready (overQ hI.indep hI.rank) (I.setup q) D samp law E ans T (re I.ε) η ((re I.ε)⁻¹ + I.bits) :=
  ⟨hI.setup big.1, hI.draws, hs, hI.precise, by linarith [inv_pos.2 hI.ε_pos, hI.two_le_bits]⟩

omit big in
/-- The rounding error is small in comparison with the lengths of the paths. -/
private theorem error_mul_le : η * ((re I.ε)⁻¹ + I.bits) ≤ 1 / 16 :=
  hI.precise.mul_le hI.η_nonneg (by linarith [hI.le_inv_ε]) (by linarith [hI.le_inv_ε, hI.two_le_bits])

variable [FloorRing K]

/-- P02, proof of Proposition 22.2: the paths of NearOrthogonal have length `h_μ ≤ ln (ϱ⁺/ϱ)`. -/
private theorem pathLen_le [Enc K] {x : K × (Fin n → K)} (seg : IsSeg (latL I.B) (re x.1) (vecK x.2)) (le : I.ϱ ≤ x.1)
    (b) :
    re ((I.setup q).pathLen x.1 I.sigmaUp ((I.setup q).factor x.2 b)) ≤ log (re I.rhoUp / re I.ϱ) := by
  have ϱ_pos : 0 < re I.ϱ := hI.ϱ0
  have ϱ_le : re I.ϱ ≤ re x.1 := re_le_re.2 le
  have five_le : 5 ≤ re I.rhoUp / re I.ϱ := by
    grw [← hI.le_rhoUp.1, ← re_le_re.2 (hI.le_rho 0), ← maxGramSchmidtNorm_nonneg, add_zero]
    logs [hI.len_pos]
  have width_le : re I.sigmaUp ≤ re I.rhoUp / re I.ϱ / 5 * re x.1 :=
    calc re I.sigmaUp ≤ re I.rhoUp / 5 := by linarith [hI.le_rhoUp.2.1]
      _ ≤ _ := by logs [0 < re I.rhoUp]
  refine ((hI.setup big.1).pathLen_le seg (by linarith) width_le b).trans ?_
  rw [log_div (by linarith) (by norm_num)]
  nlinarith [one_le_log (by norm_num : (3 : ℝ) ≤ 5), hI.η_nonneg, hI.error_mul_le,
    mul_le_mul_of_nonneg_left hI.log_rhoUp_le hI.η_nonneg]

omit big in
/-- P02 Appendix B.2, (iv): for a segment with `4 σ₀ ≤ 4^I ϱ_j` the widths at which NearOrthogonal calls its sampler are
at most `ϱ⁺` (with a further factor `2` for the roundings). -/
theorem widths_le_rhoUp {i} {σ₀ : K} (le : 4 * σ₀ ≤ 4 ^ (I.setup q).stages (I.rho q i) * I.rho q i) :
    2 * (2 * max (exp (re I.A.h) * re σ₀) (re I.sigmaUp)) ≤ re I.rhoUp := by
  have ray_le : 4 * (exp (re I.A.h) * re σ₀) ≤ re I.rhoUp :=
    calc _ = exp (re I.A.h) * re (4 * σ₀) := by rw [map_mul, map_ofNat]; ring
      _ ≤ exp (re I.A.h) * re (4 ^ (I.setup q).stages (I.rho q i) * I.rho q i) := by
        gcongr
        exact re_le_re.2 le
      _ = 4 ^ (I.setup q).stages (I.rho q i) * exp (re I.A.h) * re (I.rho q i) := by
        rw [map_mul, map_pow, map_ofNat]
        ring
      _ ≤ _ := hI.stages_le_rhoUp i
  have path_le : 4 * re I.sigmaUp ≤ re I.rhoUp := by
    have width_nonneg : 0 ≤ re I.sigmaUp :=
      hI.above_sigmaUp.1.trans' (by positivity [etaZ_pos hI.ε_pos, maxGramSchmidtNorm_nonneg (fam I.B)])
    linarith [hI.le_rhoUp.2.1]
  rw [← mul_assoc, mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (by linarith) (by linarith)

/-- P02, proof of Proposition 22.2: step 2 of a round. -/
theorem pr_direction [Enc K] (hT : IsDist T (re I.α) (re I.δ)) {i samp law}
    (hs : IsSampler E ans ((q : ℝ)⁻¹ • latL I.B) samp law)
    (acc : Accurate ((q : ℝ)⁻¹ • latL I.B) law (.Icc (re (I.rho q i)) (re I.rhoUp)) I.count)
    {x : K × (Fin n → K)} (stuck : Setup.Stuck (O := overQ hI.indep hI.rank) (I.setup q) T x) (le : I.rho q i ≤ x.1)
    (le' : 4 * x.1 ≤ 4 ^ (I.setup q).stages (I.rho q i) * I.rho q i) :
    (pr E ((I.setup q).direction D samp x.1 x.2 I.sigmaUp (I.ε₀ q)) fun a => ¬I.Right (some (.inr a))) ≤
      .ofReal (re (I.ε₀ q)) := by
  have ϱ_le : I.ϱ ≤ x.1 := (hI.le_rho i).trans le
  have smooth_width : √2 * integerSmoothing (re I.ε) * maxGramSchmidtNorm (fam I.B) ≤ re I.sigmaUp := hI.above_sigmaUp.1
  have widths_le : 4 * max (exp (re I.A.h) * re x.1) (re I.sigmaUp) ≤ re I.rhoUp := by
    linarith [hI.widths_le_rhoUp le']
  have length_nonneg : 0 ≤ (re I.ε)⁻¹ + I.bits := by linarith [inv_pos.2 hI.ε_pos, hI.two_le_bits]
  have factor_le : (1 + η) * exp (η * ((re I.ε)⁻¹ + I.bits)) ≤ 4 := by
    have η_nonneg := hI.η_nonneg
    grw [exp_le_one_add_two_mul (mul_nonneg hI.η_nonneg length_nonneg) (by linarith [hI.error_mul_le]), hI.error_mul_le,
      hI.η_small]
    norm_num
  have drawn {N} (h : I.Drawn m N) := acc.mono (hI.le_count h) (Set.Icc_subset_Icc (re_le_re.2 le) widths_le)
  have direction := P02.pr_direction (hI.search big hs) hI.ε₀_mem.1 hI.ε₀_mem.2
    (fun b => (hI.pathLen_le big stuck.1 ϱ_le b).trans hI.log_rhoUp_le) factor_le
    ⟨drawn (.inl ⟨_, by simp, rfl⟩), fun b long => drawn (.inr ⟨_, long,
      (congrArg re (ite_eq_right long.not_ge)).ge.trans (hI.pathLen_le big stuck.1 ϱ_le b), rfl⟩)⟩ hT stuck smooth_width
  refine (prob_mono (hE := hI.draws.upper) fun a _ => mt fun ⟨ne, mem, orthogonal⟩ => ?_).trans direction
  have term_le : smoothTerm (re I.ε) (latL I.B) (re I.ϱ / 2) ≤ smoothTerm (re I.ε) (latL I.B) (re x.1 / 2) :=
    smoothTerm_mono hI.ε_pos hI.indep.isLat (by positivity [hI.ϱ0]) (by linarith [re_le_re.2 ϱ_le])
  exact ⟨ne, sp_latL I.B ▸ mem, fun y hy => orthogonal y (span_mono term_le hy)⟩

/-- The common part of the proofs of Propositions 22.2 (a) and 23.1; `fin` ends the last round. -/
private theorem pr_iterateWith_le [Enc K] (hT : IsDist T (re I.α) (re I.δ)) (hQ : 1 < I.rounds q → G.Quantum E T)
    {fin : Omega K n k m q → Alg S (IterOut K n)} {R : IterOut K n → Prop}
    (hR : ∀ a, I.Right (some (.inr a)) → R (some (.inr a)))
    (hfin : ∀ ω, (I.setup q).failure T (I.lgR q) I.ϱ ω ≤ re I.f₀ →
      pr E (fin ω) (¬R ·) ≤ .ofReal (re (I.ε₀ q))) :
    pr E (I.iterateWith D G fin) (¬R ·) ≤ .ofReal ((I.rounds q + 1) * re (I.ε₀ q)) := by
  have hE : Upper E ans := hI.draws.upper
  refine le_trans (prob_mono (t := forEachUntil ..) fun y _ h => mt (fun h' => ?_) h)
    ((pr_forEachUntil_le_add hE (P := R) (fun u => I.Before G T u.length) (r := .ofReal (re (I.ε₀ q)))
      (t := .ofReal (re (I.ε₀ q))) ⟨Nat.succ_pos _, .inl ⟨rfl, rfl⟩⟩ fun u i v U e hU c hc => ?_).trans ?_)
  · cases y
    · exact absurd h'.1 (by simp)
    · exact h'
  · obtain rfl : u.length = i := (List.range_eq_append_cons e).1.symm
    obtain ⟨law, hs, acc⟩ := hI.accurate big hQ hU
    obtain ⟨_, error, close⟩ := hI.close.onG _ _ (re_pos.1 (hI.s_pos (hI.rho_pos u.length))) (hI.fine_err _)
    have enough : 2 * log (5 / re (I.ε₀ q)) / re I.f₀ ≤ I.tests :=
      le_trans (by gcongr; exacts [hI.f₀_pos.le, le_add_of_nonneg_right (by positivity)]) hI.le_tests.1
    have test := pr_round (hI.search big hs) (hI.rho_pos _)
      (acc.mono (hI.le_count (.inl ⟨_, List.mem_cons_self, rfl⟩)) (Set.Icc_subset_Icc_right (hI.stages_le_rhoUp _)))
      error close (Iter.Good.le_f₀ big) hI.ε₀_mem.1 hI.ε₀_mem.2 enough
    refine (wp_le_prob (t := (I.setup q).round ..) (x := 1) (y := c) (fun r _ _ => wp_le_const ?_)
      fun r hr good => ?_).trans (add_le_add_left ((mul_one _).trans_le test) _)
    · rintro (_ | _) - <;> simp only [Sum.elim_inl, Sum.elim_inr, pr_def, wp_pure] <;> split <;> simp
    rw [not_not] at good
    rcases r with ω | x
    · change wp E 0 (ite ..) _ ≤ _
      split_ifs with last
      · exact (hfin ω (hI.rho_last last ▸ good)).trans hc
      · have more : (u ++ [u.length]).length < I.rounds q := by
          rw [List.length_append, List.length_singleton]
          exact lt_of_le_of_ne hU.1 last
        have next : I.Before G T (u ++ [u.length]).length
            (some (I.rho q u.length, ω, G.write (I.lgR q) (I.rho q u.length) ω)) :=
          ⟨more, .inr ⟨_, ω, by simp, rfl, good⟩⟩
        exact (ite_eq_left next).le
    · obtain ⟨stuck, le, le'⟩ := good
      exact (prob_mono (t := (I.setup q).direction ..) fun a _ => mt (hR a)).trans
        ((hI.pr_direction big hT hs acc stuck le le').trans hc)
  · have error_pos : 0 < re (I.ε₀ q) := re_pos.2 hI.ε₀_mem.1
    rw [List.length_range, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) error_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The error probabilities add up to at most `3/4 · ε₁`. -/
theorem pr_iterateWith [Enc K] (hT : IsDist T (re I.α) (re I.δ)) (hQ : 1 < I.rounds q → G.Quantum E T)
    {fin : Omega K n k m q → Alg S (IterOut K n)} {R : IterOut K n → Prop}
    (hR : ∀ a, I.Right (some (.inr a)) → R (some (.inr a)))
    (hfin : ∀ ω, (I.setup q).failure T (I.lgR q) I.ϱ ω ≤ re I.f₀ →
      pr E (fin ω) (¬R ·) ≤ .ofReal (re (I.ε₀ q))) :
    pr E (I.iterateWith D G fin) (¬R ·) ≤ .ofReal (3 / 4 * re I.ε₁) :=
  (hI.pr_iterateWith_le big hT hQ hR hfin).trans
    (ENNReal.ofReal_le_ofReal (by linarith [hI.errors_add_le, re_pos.2 hI.ε₀_mem.1]))

omit big in
/-- P02, proof of Proposition 22.2: `e^(-f₀ N₁/2) ≤ e^(-2.1 n) ≤ 8^(-n)`; the term `ln (5/ε₀)` of `N₁` gives a further
factor `3/4`. -/
private theorem exp_tests_le : exp (-re I.f₀ * I.tests / 2) ≤ 3 / 4 * 8⁻¹ ^ n := by
  obtain ⟨enough, -⟩ := hI.le_tests
  obtain ⟨error_pos, error_le⟩ := hI.ε₀_mem
  have three_le : 3 ≤ 5 / I.ε₀ q := (le_div_iff₀ error_pos).2 (by linarith)
  have one_le : 1 ≤ log (5 / re (I.ε₀ q)) := one_le_log (by simpa [map_ofNat] using re_le_re.2 three_le)
  rw [div_le_iff₀ hI.f₀_pos] at enough
  calc _ ≤ exp (-1) * exp (-2.1 * n) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    _ ≤ 3 / 4 * 8⁻¹ ^ n := by gcongr; exacts [by interval, by logs]

/-- The proof of Proposition 22.2 (b), for every test `T` and every end `fin` of the last round. -/
theorem pr_iterateWith_sound [Enc K] {ε' : ℝ} (hε : 2 / 3 * re I.ε ≤ ε')
    (rough : ¬IsSmooth ε' (√(2 * n) * re I.ϱ / re I.α) (latL I.B)) (fin : Omega K n k m q → Alg S (IterOut K n)) :
    (pr E (I.iterateWith D G fin) fun o => ∃ U, o = some (.inl U)) ≤ .ofReal (3 / 4 * 8⁻¹ ^ n) := by
  have hE : Upper E ans := hI.draws.upper
  refine le_trans (prob_mono (t := forEachUntil ..) fun y _ h => ?_)
    ((prob_forEachUntil_le (P := fun o => ¬∃ U, o = some (.inl U)) (fun _ _ => True)
      (fun i => if i + 1 = I.rounds q then .ofReal (3 / 4 * 8⁻¹ ^ n) else 0) trivial fun u i v U _ _ => ?_).trans ?_)
  · cases y
    · exact nomatch h
    · exact not_not.2 h
  · split_ifs with last
    · obtain ⟨_, error, close⟩ := hI.close.onG _ _ (re_pos.1 (hI.s_pos (hI.rho_pos i))) (hI.fine_err i)
      refine (prob_bind_le (r' := 0) (pr_round_failure hE hI.draws.run (hI.setup big.1) (hI.rho_pos i) error close
        (Iter.Good.le_f₀ big)) fun r _ good => ?_).trans
        ((add_zero _).trans_le (ENNReal.ofReal_le_ofReal hI.exp_tests_le))
      rcases r with ω | x
      · have rare : (I.setup q).failure T (I.lgR q) (I.rho q i) ω ≤ re I.f₀ :=
          not_lt.1 fun lt => good ⟨ω, rfl, lt⟩
        exact absurd (hI.isSmooth hε (hI.rho_last last ▸ rare)) rough
      · exact (prob_eq_zero (by rintro _ ⟨a, -, rfl⟩; simp)).le
    · refine (prob_eq_zero ?_).le
      refine .step_bind ?_
      rintro _ ⟨ω | x, -, out⟩
      · simp only [last, ite_false] at out
        cases out_step_bind.1 out
        simp
      · obtain ⟨a, -, rfl⟩ := out
        simp
  · refine (Finset.sum_eq_single (s := .range _) (I.rounds q - 1) (fun i _ ne => ite_eq_right (by omega))
      fun _ => ite_eq_right (by simp_all)).trans_le ?_
    split <;> simp

omit big in
/-- P02 Proposition 22.2 and the subroutine of Proposition 23.1: the probabilities, for exact and for rounded
numbers. -/
theorem holds [Enc K] [Minimal] : I.Holds D G E T where
  alg hQ hT := by
    rw [Iter.short, pr_whether]
    split_ifs with big
    · exact hI.pr_iterateWith big hT (fun _ => hQ big.1) (fun _ => id) fun _ =>
        hI.pr_finish big hI.draws.upper (hQ big.1)
    · exact (prob_eq_zero (hE := hI.draws.upper) (hI.right_small.mono fun _ => not_not.2)).trans_le zero_le
  sound large _ hε rough := by
    have big : I.Large := hI.large large
    rw [Iter.short, Iter.classical, pr_whether, pr_whether, ite_eq_left big, ite_eq_left big]
    exact ⟨hI.pr_iterateWith_sound big hε rough _, hI.pr_iterateWith_sound big hε rough _⟩
  classical large one hT := by
    have big : I.Large := hI.large large
    have one_round : (I.rounds q : ℝ) = 1 := mod_cast hI.rounds_eq one
    have errors : 2 * re (I.ε₀ q) ≤ 3 / 4 * re I.ε₁ := by
      linarith [one_round ▸ hI.errors_add_le, re_pos.2 hI.ε₀_mem.1]
    rw [Iter.classical, pr_whether, ite_eq_left big]
    refine (hI.pr_iterateWith_le big hT (fun lt => absurd (hI.rounds_eq one ▸ lt) (lt_irrefl 1))
      (fun a r => .inr ⟨a, rfl, r⟩) fun ω f => ?_).trans
        (ENNReal.ofReal_le_ofReal (errors.trans_eq' (by rw [one_round, one_add_one_eq_two])))
    exact (prob_eq_zero (hE := hI.draws.upper) (.step fun no => no (.inl ⟨rfl, hI.isSmooth le_rfl f⟩))).trans_le zero_le

end Iter.Ready

/-! ## The widths for which the sampler is called -/

section
variable {ok : S.Query → Prop} (h : D.All fun t => t.Asks ans ok) (one_le : ∀ x, 0 < x → (D.factor x).Sure ans (1 ≤ ·))
  {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q} {P : Setup K n O.k' q} {ε : ℝ} (hP : P.Good O m ε η)
  {samp : K → Alg S (QVec n)} {ϱ : K} (hϱ : 0 < ϱ) (hs : ∀ σ, ϱ ≤ σ → (samp σ).Asks ans ok)
include h one_le hϱ
omit [NeZero q]

private theorem asks_copies {α : Type} {x σ : K} (hx : 0 < x) (le : ϱ ≤ σ) {f : K → Alg S α}
    (hf : ∀ φ, ϱ ≤ φ * σ → (f φ).Asks ans ok) (N) : ((rep N (D.factor x)).bind (mapA · f)).Asks ans ok :=
  (Asks.mapA fun _ _ => h.factor x).bind fun _ out => .mapA fun φ mem =>
    hf φ (le.trans (le_mul_of_one_le_left (hϱ.le.trans le) ((sure_rep (one_le x hx) N _ out).2 φ mem)))

include hP hs

variable [FloorRing K] [Enc K]

private theorem asks_round {err} (he : err.Asks ans ok) (l ε₀ N₁) : (P.round D samp err l ϱ ε₀ N₁).Asks ans ok := by
  have wide (i : ℕ) : ϱ ≤ 4 ^ i * ϱ := le_mul_of_one_le_left hϱ.le (one_le_pow₀ (by norm_num))
  have runs {α} (t : Alg (testSig k m q p) α) : (t.subst D.run).Asks ans ok :=
    .subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) fun y _ => h.run y
  have drawn (p₀) : (P.drawOmega D samp ϱ p₀).Asks ans ok := by
    walk ! [asks_copies h one_le hϱ (re_pos.1 hP.conv.h_pos) (wide _), h.noise, h.bit, h.rerand]
  walk [Setup.round, Setup.trial, Asks.forEachUntil ⊤ trivial fun _ _ _ _ _ _ _ _ => trivial]

private theorem asks_direction {σ₀ u} (seg : IsSeg X (re σ₀) (vecK u)) (le : ϱ ≤ σ₀) (σ' ε₀) :
    (P.direction D samp σ₀ u σ' ε₀).Asks ans ok := by
  have now {a : ℕ} (F : Fam K n) (pos : 0 < F.h) (le : ϱ ≤ F.σ₀) c (stat : _ → Matrix (Fin a) (Fin a) K) v e p₀ :
      (P.estimateNow D samp F c stat v e p₀).Asks ans ok := by
    walk ! [asks_copies h one_le hϱ pos le, h.noise, h.bit, h.rerand, h.run]
  have path (b) : (P.pathEstimate D samp σ₀ u σ' ε₀ (P.factor u b)).Asks ans ok :=
    .ite (fun _ => .pure) fun long => now (.path ..) (re_pos.1 ((log_pos
      (by simpa using re_lt_re.2 (not_le.1 long))).trans_le (hP.arith.path _ (not_le.1 long)).1))
      (le.trans (le_mul_of_one_le_left (hϱ.le.trans le) (re_le_re.1 (by simpa using hP.one_le_factor seg b)))) _ _ _ _ _
  exact (now (.ray ..) (re_pos.1 hP.conv.h_pos) le _ _ _ _ _).bind fun _ _ => .step_bind <| .whether (fun _ => .step)
    fun _ => (path false).bind fun _ _ => (path true).bind fun _ _ => .step

omit h one_le hs in
private theorem sure_round (mem : ∀ σ, (samp σ).Sure ans (toSpace · ∈ O.Y)) (err l ε₀ N₁) :
    (P.round D samp err l ϱ ε₀ N₁).Sure ans (Sum.elim ⊤ fun x => IsSeg X (re x.1) (vecK x.2) ∧ ϱ ≤ x.1) := by
  refine (sure_drawOmega D mem P ϱ _).bind fun ω ⟨len, inside⟩ => (Sure.forEachUntil (fun _ _ => True) trivial
    (P := fun x => IsSeg X (re x.1) (vecK x.2) ∧ ϱ ≤ x.1) fun _ _ _ _ _ _ => ?_).bind fun r hr => .step
      (by cases r <;> exact hr)
  refine .bind (fun _ _ => trivial) fun e _ => .step_bind <|
    .whether (fun short => .bind (fun _ => id) fun r out => .step ?_) fun _ => .pure trivial
  split
  · trivial
  · have sure := hP.sure_decode hϱ len inside short r ((out_subst.1 out).mono fun _ _ _ => trivial) ‹_›
    exact ⟨sure.2.1, sure.2.2.1⟩

end

namespace Iter.Good

variable (hI : I.Good k m q η) {ok : S.Query → Prop} (h : D.All fun t => t.Asks ans ok)
  (one_le : ∀ x, 0 < x → (D.factor x).Sure ans (1 ≤ ·)) (hX : ∀ r, (G.onX r).Asks ans ok)
  (hG : ∀ l s, (G.onG l s).Asks ans ok)
include hI h one_le hX hG

/-- The sampler of round `i + 1` calls the quantum step for the number `R` of the algorithm, for `s = s(ϱᵢ)` and for
`r ≥ 1/s`. -/
theorem asks_iterateWith [FloorRing K] [Enc K] (hn : 16 ≤ n) (hQ : ∀ i ω r, i + 1 < I.rounds q →
      1 / re ((I.setup q).s (I.rho q i)) ≤ √(re r) → (G.qs (I.lgR q) (I.rho q i) ω (G.write (I.lgR q) (I.rho q i) ω)
        ((I.setup q).s (I.rho q i)) r).Asks ans ok) {fin} (hfin : ∀ ω, (fin ω).Asks ans ok) :
    (I.iterateWith D G fin).Asks ans ok := by
  refine .step_bind <| .step_bind <| .bind (.forEachUntil
    (fun u U => ∀ x ∈ U, ∃ j, u.length = j + 1 ∧ x.1 = I.rho q j ∧ x.2.2 = G.write (I.lgR q) x.1 x.2.1) nofun
    (fun u i v U U' e _ out => ?_) fun u i v U e hU => .step_bind ?_) fun _ _ => .pure
  all_goals obtain ⟨rfl : i = u.length, lt⟩ := List.range_eq_append_cons e
  · obtain ⟨_ | _, -, out⟩ := out_step_bind.1 out
    · split at out
      · obtain ⟨_, -, ⟨⟩⟩ := out
      · cases out_step_bind.1 out
        rintro _ ⟨⟩
        exact ⟨_, List.length_append, rfl, rfl⟩
    · obtain ⟨_, -, ⟨⟩⟩ := out
  have hP := hI.setup hn
  have samp σ (le : I.rho q u.length ≤ σ) : (I.sampler G U σ).Asks ans ok := by
    refine .bind ?_ fun _ _ => .step
    rcases U with _ | ⟨_, ω, written⟩
    · exact hX _
    obtain ⟨j, len, rfl, rfl : written = G.write _ (I.rho q j) ω⟩ := hU _ rfl
    have pos : 0 ≤ q * re σ := mul_nonneg hI.q0.le (re_nonneg.2 ((hI.rho_pos _).le.trans le))
    refine hQ j _ _ (len ▸ lt) ((hI.inv_s_le_width (len ▸ le)).trans_eq ?_)
    rw [map_pow, map_mul, map_natCast, sqrt_sq pos]
  refine (asks_round h one_le hP (hI.rho_pos _) samp (hG _ _) _ _ _).bind ?_
  rintro (ω | x) out
  · walk
  · have ⟨seg, le⟩ := sure_round hP (hI.rho_pos _) (sure_sampler _) _ _ _ _ _ out
    exact (asks_direction h one_le hP (hI.rho_pos _) samp seg le _ _).bind fun _ _ => .pure

/-- So does the end of the last round; the quantum step is called only for `16 ≤ n`. -/
theorem asks_short [FloorRing K] [Enc K] [Minimal]
    (hQ : 16 ≤ n → ∀ i ω r, 1 / re ((I.setup q).s (I.rho q i)) ≤ √(re r) →
      (G.qs (I.lgR q) (I.rho q i) ω (G.write (I.lgR q) (I.rho q i) ω) ((I.setup q).s (I.rho q i)) r).Asks ans ok) :
    (I.short D G).Asks ans ok := by
  refine .whether (fun big => hI.asks_iterateWith h one_le hX hG big.1 (fun i ω r _ => hQ big.1 i ω r) fun ω =>
    .step_bind (.bind (asks_keepShort (.bind ?_ fun _ _ => .pure) _ _ _) fun _ _ => .step))
    fun _ => .step_bind (.step_bind .step)
  rw [← hI.rho_last rfl]
  refine hQ big.1 _ _ _ (le_sqrt_of_sq_le ?_)
  rw [map_div₀, map_pow, map_ofNat, div_pow]
  gcongr
  norm_num

end Iter.Good

end QL.P02
