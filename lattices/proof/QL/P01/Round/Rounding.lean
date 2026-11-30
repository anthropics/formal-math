/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Round
public import QL.P01.Major.Basic
public import QL.P01.Data.Apps
import QL.Num.Logs.Basic
import QL.P01.Data.Check.Plain
import QL.LinAlg.Positive.NormLe
import QL.Text.Alg.Ask.Sampling
import QL.Gauss.Form.SamplingInstance
public import QL.Text.Alg.Semantics.Prob
import QL.LinAlg.Positive.Sup

/-! # Randomized rounding, also along a filtration; the square-root step (Section 19) -/

public section

namespace QL

open Matrix NumberField Module Alg
open scoped MatrixOrder ENNReal

/-! ## Randomized rounding (Proposition 19.3) -/

section
variable {ι κ : Type} [Fintype ι]

theorem near_nearRho [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {N m : ℕ} {e s : ℚ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 < e) (hs : 0 < s) :
    Near (nearRho N m e s) (Theta0 N m * √e * √s) := by
  have := Theta0_pos (N := N) (mZ := m) (mod_cast hN) (mod_cast hm)
  exact simeq_spec (by positivity)

section Place

variable {E : Type} [Field E] {lift : (ι → E) →ₗ[E] Matrix κ κ E} {v : Place E}

/-- `ι_v` extends `ι`. -/
theorem liftAt_atPlace (u : ι → E) : liftAt lift v (atPlace v u) = (lift u).map v := by
  classical
  ext a b
  conv_rhs => rw [pi_eq_sum_univ' u]
  simp [liftAt, Matrix.sum_apply]

/-- `ι_v` is the only linear map that extends `ι`. -/
theorem liftAt_eq {L : (ι → ℝ) →ₗ[ℝ] Matrix κ κ ℝ} (extends_lift : ∀ u, (lift u).map v = L (atPlace v u)) (u : ι → ℝ) :
    liftAt lift v u = L u := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' u]
  simp only [liftAt, extends_lift, map_sum, map_smul, atPlace_single, map_one]

end Place

namespace NLat

/-! ### The hypotheses and the test -/

section Test

variable {E : Type} [Field E] {S : NLat E ι} {lift : (ι → E) →ₗ[E] Matrix κ κ E} {A : Matrix κ κ E} {ε m : ℝ}

/-- Proposition 19.3, proof: errors of at most `b` at the points of suitable sets `Z_v`, with `b ε ≤ ϱ`, imply that the
test is passed; the proof takes `b = Θ₀ s^{1/2}`. -/
theorem RoundingData.exists_points [CharZero E] [Fintype κ] (h : S.RoundingData lift A ε m) :
    ∃ Z : Place E → Finset (ι → ℂ), (∀ v : Place E, ↑(Z v) ⊆ S.P v ∧ ((Z v).card : ℝ) ≤ m) ∧
      ∀ (b : ℝ) (ρ : ℚ) (u : ι → E), 0 ≤ b → b * ε ≤ ρ →
        (∀ v : Place E, ∀ z ∈ Z v, ‖complexValue (atPlace v u) z‖ ≤ b) →
        AbsLe (lift u) ((ρ : E) • A) := by
  choose Z hZ hm hu using h.operator
  refine ⟨Z, fun v => ⟨hZ v, hm v⟩, fun b ρ u hb hρ hz => ?_⟩
  have sup_le (v : Place E) : (ε * supFun (Z v) (atPlace v u)) • A.map v ≤ (ρ : ℝ) • A.map v :=
    smul_le_smul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (supFun_le hb (hz v)) h.ε_pos.le).trans ((mul_comm _ _).trans_le hρ))
      (h.pos v).posSemidef.nonneg
  have operator (v : Place E) := liftAt_atPlace (lift := lift) u ▸ hu v (atPlace v u)
  exact ⟨totLe_smul_iff.2 fun v => (operator v).1.trans (sup_le v),
    totLe_smul_iff.2 fun v => (Matrix.map_neg _ (map_neg v) _).trans_le ((operator v).2.trans (sup_le v))⟩

end Test

/-! ### The sampling instance and the probability of passing the test -/

variable {k : ℕ} [DecidableEq ι]

section Sample

variable {S : NLat (EN k) ι} {a : MForm (EN k) ι} {lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k)} {A : Matrix κ κ (EN k)}
  {ε m : ℝ} {ρ : ℚ}

/-- Proposition 19.3, proof: the inequalities of Lemma 19.2 (b) at `m` points for every place, with `x = log(f N m)`,
hold except with probability at most `N m · 5 e^(-x) = 5/f`; the proof takes `f = 20`. -/
theorem _root_.QL.pr_dualModLaw_points {M : HermitianLattice (EN k) ι} [M.Full] {φ G : Matrix ι ι (EN k)}
    (val : M.HasIntegralValues φ) (pos : TotPos φ) (hG : TotPos G)
    (trace : ∑ v : Place (EN k), ((G.map v)⁻¹ * φ.map v).trace ≤ 1 / 2 ^ 6)
    (c : ι → EN k) {α : Type} {Z : Place (EN k) → Finset α} (hm : 1 ≤ m) (card : ∀ v, ((Z v).card : ℝ) ≤ m)
    (z : Place (EN k) → α → ι → ℂ) {f : ℝ} (hf : 3 ≤ f) :
    (dualModLaw M.carrierModule (.ofE G hG) fun v => atPlace v c).prob {χ | ¬∀ v, ∀ p ∈ Z v,
      ‖complexValue (atPlace v ((χ : ι → EN k) - c)) (z v p)‖ ^ 2 ≤
        Real.log (f * 2 ^ k * m) * 2 ^ k * hermitianProduct (G.map v) (z v p)} ≤ 5 / f := by
  have one_le_log : 1 ≤ Real.log (f * 2 ^ k * m) := by logs
  have card_le : (Fintype.card ((v : Place (EN k)) × Z v) : ℝ) ≤ 2 ^ k * m := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => card v).trans_eq ?_
    simp [card_place]
  have tail (p : (v : Place (EN k)) × Z v) := dualModLaw_tail val pos hG trace c p.1 (z p.1 p.2) one_le_log
  refine (PMF.pr_le_sum_of_subset _ fun χ hχ => ?_).trans ((Finset.sum_le_sum fun p _ => tail p).trans ?_)
  · by_contra! all
    exact hχ fun v p hp => not_lt.1 (all ⟨v, p, hp⟩)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ 2 ^ k * m * (5 * Real.exp (-Real.log (f * 2 ^ k * m))) := by gcongr
      _ = 2 ^ k * m * (5 / (f * 2 ^ k * m)) := by rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
      _ = 5 / f := by field_simp

theorem IsMajorized.totPos_width (h : S.IsMajorized a) : TotPos ((2 ^ 6 * 2 ^ k : EN k) • a.G) := fun v => by
  rw [Matrix.map_smul_ringHom]
  exact (h.pos v).smul (by simp [map_ofNat])

/-- Proposition 19.3, proof: the hypothesis of Lemma 19.2 holds for `S = 2⁶ N G`. -/
theorem IsMajorized.sum_trace_width_le (h : S.IsMajorized a) :
    ∑ v : Place (EN k), ((((2 ^ 6 * 2 ^ k : EN k) • a.G).map v)⁻¹ * a.φ.map v).trace ≤ 1 / 2 ^ 6 := by
  have := h.toTraceCond.sum_trace_le (c := 2 ^ 6) (by norm_num)
  simpa only [finrank_EN, Nat.cast_pow, Nat.cast_ofNat] using this

variable [Enumeration ι] [QCoord (EN k)]

/-- Proposition 19.3, proof: the call is made on a sampling instance. -/
theorem IsMajorized.valid_roundInst (h : S.IsMajorized a) (c : ι → EN k) : (S.roundInst a c).Valid :=
  (S.isZBasis_sharpBasis.valid_instOn h.integral.val h.integral.totPos h.totPos_width h.sum_trace_width_le c false).1

/-- Proposition 19.3, proof: the errors of a sample at finitely many points of the norming sets are small. -/
theorem IsMajorized.pr_law_points (h : S.IsMajorized a) {Z : Place (EN k) → Finset (ι → ℂ)} (hZ : ∀ v, ↑(Z v) ⊆ S.P v)
    (hm : 1 ≤ m) (hc : ∀ v, ((Z v).card : ℝ) ≤ m) (c : ι → EN k) : (S.roundInst a c).law.prob {y | ¬∀ v, ∀ z ∈ Z v,
      ‖complexValue (atPlace v (S.ofCoords y - c)) z‖ ≤ Theta0 (2 ^ k) m * √a.s} ≤ 1 / 4 := by
  have hN : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hs : (0 : ℝ) < a.s := by exact_mod_cast h.s_pos
  have log_nonneg : 0 ≤ Real.log (20 * 2 ^ k * m) := by logs
  refine (S.pr_law_inst a.φ h.totPos_width c false
    {χ | ¬∀ v, ∀ z ∈ Z v, ‖complexValue (atPlace v (χ - c)) z‖ ≤ Theta0 (2 ^ k) m * √a.s}).trans_le ?_
  have union_bound := pr_dualModLaw_points h.integral.val h.integral.totPos h.totPos_width h.sum_trace_width_le c hm hc
    (fun _ z => z) (f := 20) (by norm_num)
  have quarter : (5 / 20 : ℝ) = 1 / 4 := by norm_num
  refine (PMF.pr_mono _ fun χ => mt fun small v z hz => le_of_sq_le_sq ?_ (by positivity)).trans
    (union_bound.trans_eq quarter)
  have herm_le := h.herm_le (hZ v hz)
  calc _ ≤ Real.log (20 * 2 ^ k * m) * 2 ^ k * (2 ^ 6 * 2 ^ k * hermitianProduct (a.G.map v) z) := by
        simpa only [Matrix.map_smul_ringHom, hermitianProduct_smul, map_mul, map_pow, map_ofNat] using small v z hz
    _ ≤ Real.log (20 * 2 ^ k * m) * 2 ^ k * (2 ^ 6 * 2 ^ k * a.s) := by gcongr
    _ = 2 ^ 6 * (2 ^ k) ^ 2 * Real.log (20 * 2 ^ k * m) * a.s := by ring
    _ ≤ Theta0 (2 ^ k) m ^ 2 * a.s := by gcongr; exact Theta0_sq_ge hN hm
    _ = _ := by rw [mul_pow, Real.sq_sqrt hs.le]

/-- Proposition 19.3, proof: a sample from the discrete Gaussian fails the test with probability at most `1/4`. -/
theorem IsMajorized.pr_law_not_absLe [Fintype κ] (h : S.IsMajorized a) (hd : S.RoundingData lift A ε m)
    (hρ : Theta0 (2 ^ k) m * ε * √a.s ≤ ρ) (c : ι → EN k) :
    (S.roundInst a c).law.prob {y | ¬AbsLe (lift (S.ofCoords y - c)) ((ρ : EN k) • A)} ≤ 1 / 4 := by
  obtain ⟨Z, hZ, hp⟩ := hd.exists_points
  have := Theta0_pos (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k) hd.one_le
  exact (PMF.pr_mono _ fun y => mt (hp _ ρ _ (by positivity) (by linarith))).trans
    (h.pr_law_points (fun v => (hZ v).1) hd.one_le (fun v => (hZ v).2) c)

end Sample

/-! ### The algorithm -/

variable [Enumeration ι] [Enc ι] [QCoord (EN k)] [Fintype κ] [DecidableEq κ] [Enumeration κ] [Enc κ]
  (S : NLat (EN k) ι) (a : MForm (EN k) ι) (lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k))
  (A : Matrix κ κ (EN k)) (ρ : ℚ) (c : ι → EN k)

/-- The functional that an answer stands for. -/
private theorem plain_answer (y : Fin (S.roundInst a c).D → ℤ) :
    (Test.functionalOn (D := (S.roundInst a c).D) (Test.reader S.sharpBasis) y : Alg SamplingAndCoins _).Plain
      (S.ofCoords y) :=
  Test.plain_functionalOn ..

/-- Proposition 19.3: the output, for every sampling oracle. -/
theorem rounding_sure (symm : ∀ u, (lift u).IsSymm) (hA : A.IsSymm) :
    Sure ⊤ (S.rounding a lift A ρ c) (S.Rounded lift A ρ c) := by
  refine (Test.plain_instText ..).sure_bind
    (.retry (t := roundingTry lift A ρ c ⟨S.roundInst a c, Test.reader S.sharpBasis⟩) fun χ ⟨y, _, h⟩ => ?_)
  simp only [bind_eq, out_bind, out_step, (S.plain_answer a c y).out, (Test.plain_absLe₁ ..).out, exists_eq_left] at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  exact ⟨S.ofCoords_mem y,
    (Test.absPasses_iff (symm _) (hA.smul _)).1 (by simpa only [decide_eq_true_eq] using ht)⟩

/-- All calls of a randomized rounding are made on the same query. -/
theorem rounding_asks : Asks ⊤ (S.rounding a lift A ρ c) (· = .inl (S.roundInst a c)) :=
  (Test.plain_instText ..).asks_bind <| .retry (.bind (asks_sample (by rfl)) fun _ _ =>
    (Test.plain_functionalOn ..).asks_bind ((Test.plain_absLe₁ ..).asks_bind .step))

omit [DecidableEq ι] [Enc ι] in
theorem _root_.QL.HermitianLattice.inst_D (M : HermitianLattice (EN k) ι) [M.Full] (φ G : Matrix ι ι (EN k))
    (c : ι → EN k) (b : Bool) :
    (M.inst φ G c b).D = 2 ^ k * Fintype.card ι := by
  have := M.isZBasis_sharpBasis.card_eq
  rwa [Fintype.card_fin, finrank_EN, M.rk_eq_card] at this

omit [DecidableEq ι] [Enc ι] in
theorem _root_.QL.HermitianLattice.onInstance_inst {M : HermitianLattice (EN k) ι} [M.Full] {φ G : Matrix ι ι (EN k)}
    {c : ι → EN k} {b : Bool} (valid : (M.inst φ G c b).Valid) {D : ℕ} (pos : 0 < Fintype.card ι)
    (hD : 2 ^ k * Fintype.card ι ≤ D) :
    OnInstance D (.inl (M.inst φ G c b)) :=
  ⟨valid, (Nat.mul_pos (Nat.two_pow_pos k) pos).trans_eq (M.inst_D ..).symm, (M.inst_D ..).trans_le hD⟩

omit [DecidableEq ι] [Enc ι] in
theorem roundInst_D : (S.roundInst a c).D = 2 ^ k * Fintype.card ι := S.inst_D ..

variable {S a lift A ρ} in
/-- Proposition 19.3: the calls are made on sampling instances of dimension at most `D`, if `N rk Σ ≤ D`. -/
theorem rounding_onInstance (h : S.IsMajorized a) {D : ℕ} (pos : 0 < Fintype.card ι)
    (hD : 2 ^ k * Fintype.card ι ≤ D) : Asks ⊤ (S.rounding a lift A ρ c) (OnInstance D) :=
  (S.rounding_asks a lift A ρ c).mono fun _ e => e ▸ HermitianLattice.onInstance_inst (h.valid_roundInst c) pos hD

variable {S a lift A ρ} {ε m : ℝ} (h : S.IsMajorized a) (hd : S.RoundingData lift A ε m)
  (hρ : Theta0 (2 ^ k) m * ε * √a.s ≤ ρ)
include h hd hρ

/-- Proposition 19.3: the answer of a Gaussian oracle fails the test with probability at most `1/2`. -/
theorem roundingTry_prob :
    (roundingTry lift A ρ c ⟨S.roundInst a c, Test.reader S.sharpBasis⟩).prob gauss (· = none) ≤ 2⁻¹ := by
  classical
  have decides (u) := Test.absPasses_iff (hd.symm u) (hd.pos.isSymm.smul (ρ : EN k))
  refine (wp_sample_le (p := 0) (τ := 0) (x := 1) (y := 0) (h.valid_roundInst c) (h.pr_law_not_absLe hd hρ c)
    (fun y _ => by
      simp only [bind_eq, wp_bind, wp_step, (S.plain_answer a c y).wp, (Test.plain_absLe₁ ..).wp]
      split_ifs <;> simp)
    fun y hy => by
      simp [-map_sub, (S.plain_answer a c y).wp, (Test.plain_absLe₁ ..).wp,
        (decides _).2 (not_not.1 hy)]).trans ?_
  have quarters : 1 / 4 + ((S.roundInst a c).eps : ℝ) ≤ 2⁻¹ := by linarith [(S.roundInst a c).eps_le]
  grw [quarters, ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-- Proposition 19.3: for a Gaussian oracle there are at most two rounds in expectation, each with one call. -/
theorem rounding_wp (p : SamplingAndCoins.Query → ℝ≥0∞) (τ : ℝ≥0∞) :
    (S.rounding a lift A ρ c).wp (gauss.fn p) τ 0 ≤ 2 * (τ + p (.inl (S.roundInst a c))) := by
  have read (y : SamplingAndCoins.Answer (.inl (S.roundInst a c))) := S.plain_answer a c y
  rw [rounding, bind_eq, wp_bind, (Test.plain_instText ..).wp]
  have attempt : (roundingTry lift A ρ c ⟨S.roundInst a c, Test.reader S.sharpBasis⟩).wp (gauss.fn p) τ 0 ≤
      p (.inl (S.roundInst a c)) := by
    simp [roundingTry, wp_sample, Laws.fn, (read _).wp, (Test.plain_absLe₁ ..).wp]
  rw [add_comm]
  exact (Spends.retry (P := ⊤) ((Spends.of_cost (ans := ⊤) attempt).imp fun o _ => by cases o <;> trivial)
    (roundingTry_prob c h hd hρ)).reading (ι := .id _)

end NLat

end

/-! ## Filtered spaces of forms; rounding along a filtration; the square-root step (19.4, 19.5, 19.6) -/

variable {E : Type} [Field E] [CharZero E] {ι : Type} [Fintype ι]

namespace Filtered

variable {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  (C : Filtered E ι 𝒜 κ)

omit [CharZero E] [LinearOrder 𝒜] in
/-- PAPER. Definition 19.4: if the sum in (i) is direct, there are matrices for the components `F ↦ [F]_α`; so the field
`compMat` restricts nothing. -/
theorem exists_compMat (inj : Function.Injective C.total) :
    ∃ P, ∀ u α, ({ C with compMat := P } : Filtered E ι 𝒜 κ).comp α (C.total u) = u α := by
  classical
  obtain ⟨g, hg⟩ := C.total.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have expand (F : Matrix ι ι E) : g F = ∑ p : ι × ι, F p.1 p.2 • g (single p.1 p.2 1) := by
    conv_lhs => rw [matrix_eq_sum_single F]
    simp [Fintype.sum_prod_type, ← map_smul]
  refine ⟨fun α => of fun p j => g (single p.1 p.2 1) α j, fun u α => funext fun j => ?_⟩
  have left : g (C.total u) = u := LinearMap.congr_fun hg u
  conv_rhs => rw [← left, expand]
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

variable {C} {M : HermitianLattice E ι} {U U' : Set 𝒜} {F : Matrix ι ι E}

omit [CharZero E] [Fintype ι] [LinearOrder 𝒜] in
theorem total_apply (u : ∀ α, κ α → E) : C.total u = ∑ α, C.lift α (u α) := by simp [total]

omit [CharZero E] [Fintype 𝒜] [LinearOrder 𝒜] in
theorem comp_apply (α : 𝒜) (F : Matrix ι ι E) : C.comp α F = F.uncurry ᵥ* C.compMat α := rfl

omit [CharZero E] [Fintype ι] [Fintype 𝒜] [LinearOrder 𝒜] in
theorem mem_space : F ∈ C.space ↔ (C.symm → F.IsSymm) := Iff.rfl

omit [CharZero E] [Fintype 𝒜] [LinearOrder 𝒜] in
theorem mem_on : F ∈ C.on U ↔ F ∈ C.space ∧ ∀ α ∉ U, C.comp α F = 0 := by simp [on]

omit [CharZero E] [Fintype 𝒜] [LinearOrder 𝒜] in
theorem on_mono (h : U ⊆ U') : C.on U ≤ C.on U' := fun _ hF =>
  mem_on.2 ⟨(mem_on.1 hF).1, fun α hα => (mem_on.1 hF).2 α fun h' => hα (h h')⟩

omit [CharZero E] [Fintype 𝒜] [LinearOrder 𝒜] in
@[simp] theorem on_univ : C.on Set.univ = C.space := by ext; simp [mem_on]

namespace Valid

omit [CharZero E] [Fintype ι] in
private theorem total_single (α : 𝒜) (u : κ α → E) : C.total (Pi.single α u) = C.lift α u := by
  rw [total_apply, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp), Pi.single_eq_same]

variable (h : C.Valid M)
include h
omit [CharZero E]

theorem sum_lift_comp (hF : F ∈ C.space) : ∑ α, C.lift α (C.comp α F) = F := by
  obtain ⟨u, rfl⟩ : F ∈ LinearMap.range C.total := h.range_total ▸ hF
  simp only [h.comp_total, ← total_apply]

/-- The text after Definition 19.4: `ι_α(u)` has component zero at every `α' ≠ α`. -/
theorem lift_mem (α : 𝒜) (u : κ α → E) : C.lift α u ∈ C.on {α} := by
  rw [← total_single]
  exact mem_on.2 ⟨h.range_total ▸ ⟨_, rfl⟩, fun β hβ => by rw [h.comp_total, Pi.single_eq_of_ne hβ]⟩

@[simp] theorem comp_lift (α : 𝒜) (u : κ α → E) : C.comp α (C.lift α u) = u := by
  rw [← total_single, h.comp_total, Pi.single_eq_same]

theorem lift_inj (α : 𝒜) : Function.Injective (C.lift α) := fun u u' e => by
  rw [← h.comp_lift α u, e, h.comp_lift]

/-- Lemma 19.5, proof: by (ii), `ϑ_α(u)` lies in `𝒮^{≥ α}`. -/
theorem theta_mem (α : 𝒜) (u : κ α → E) : C.theta α u ∈ C.ge α := by
  simpa using add_mem (on_mono Set.Ioi_subset_Ici_self (h.theta_sub α u))
    (Submodule.smul_mem _ (2 : E) (on_mono (by simp) (h.lift_mem α u)))

/-- The text after Definition 19.4: `ϑ_α(u)` has the component `2 u` at `α`. -/
theorem comp_theta (α : 𝒜) (u : κ α → E) : C.comp α (C.theta α u) = (2 : E) • u := by
  simpa [h.comp_lift, sub_eq_zero] using (mem_on.1 (h.theta_sub α u)).2 α (by simp)

/-- Definition 19.4 (iii) for functionals that are defined over `E`. -/
theorem normLe_map (α : 𝒜) (v : Place E) (u : κ α → E) :
    NormLe (M.metric.gram v) ((C.lift α u).map v) (C.ε α * supFun (C.Z α v) (atPlace v u)) :=
  liftAt_atPlace (lift := C.lift α) u ▸ h.normLe α v (atPlace v u)

theorem on_empty : C.on ∅ = ⊥ := eq_bot_iff.2 fun F hF => by
  simpa [(mem_on.1 hF).2] using (h.sum_lift_comp (mem_on.1 hF).1).symm

end Valid

/-! ### Randomized rounding along a filtration (Lemma 19.5) -/

variable (C)

/-- `F_e = ∑ ι_α(2 χ_α - c_α)`. -/
@[expose] noncomputable def error (B : Finset 𝒜) (F : Matrix ι ι E) (χ : ∀ α, κ α → E) : Matrix ι ι E :=
  ∑ α ∈ B, C.lift α ((2 : E) • χ α - C.center B F χ α)

/-- Every `χ_α`, `α ∈ B`, has passed the test of the randomized rounding of `c_α / 2` in the proof of Lemma 19.5. -/
@[expose] def Passed (T : Matrix ι ι E) (B : Finset 𝒜) (ρ : 𝒜 → ℚ) (F : Matrix ι ι E) (χ : ∀ α, κ α → E) : Prop :=
  ∀ α ∈ B, (C.L α).Rounded (C.hatLift α) (fromBlocks T 0 0 T) (ρ α) ((2⁻¹ : E) • C.center B F χ α) (χ α)

variable {C} {T : Matrix ι ι E} {B : Finset 𝒜} {ρ : 𝒜 → ℚ} {χ χ' : ∀ α, κ α → E}

omit [CharZero E] [Fintype 𝒜] in
theorem center_congr {α : 𝒜} (h : ∀ β < α, χ β = χ' β) : C.center B F χ α = C.center B F χ' α := by
  unfold center
  rw [Finset.sum_congr rfl fun β hβ => by rw [h β (Finset.mem_filter.1 hβ).2]]

omit [CharZero E] [Fintype ι] in
private theorem map_dilation (v : Place E) (F : Matrix ι ι E) : F.dilation.map v = (F.map v).dilation := by
  simp [dilation, fromBlocks_map, transpose_map]

omit [CharZero E] [Fintype ι] in
private theorem map_double (v : Place E) (T : Matrix ι ι E) :
    (fromBlocks T 0 0 T).map v = fromBlocks (T.map v) 0 0 (T.map v) := by
  simp [fromBlocks_map]

omit [Fintype 𝒜] [LinearOrder 𝒜] [CharZero E] [Fintype ι] in
private theorem liftAt_hatLift (α : 𝒜) (v : Place E) (u : κ α → ℝ) :
    liftAt (C.hatLift α) v u = (liftAt (C.lift α) v u).dilation := by
  ext (i | i) (j | j) <;> simp [liftAt, hatLift, dilation, Matrix.sum_apply]

omit [Fintype 𝒜] in
/-- The test at `α` bounds the operator norm of `ι_α(2 χ_α - c_α)` (proof of Lemma 19.5). -/
theorem Passed.normLe (hχ : C.Passed T B ρ F χ) (hT : TotPos T) {α : 𝒜} (hα : α ∈ B) (v : Place E) :
    NormLe (T.map v) ((C.lift α ((2 : E) • χ α - C.center B F χ α)).map v) (2 * ρ α) := by
  have h : NormLe (T.map v) ((C.lift α (χ α - (2⁻¹ : E) • C.center B F χ α)).map v) (ρ α) := by
    rw [normLe_iff_dilation (hT v), ← map_dilation, ← map_double, ← Matrix.map_neg _ (map_neg v)]
    exact ⟨totLe_smul_iff.1 (hχ α hα).le.1 v, totLe_smul_iff.1 (hχ α hα).le.2 v⟩
  have := h.smul 2
  rwa [abs_two, ← map_ofNat v, ← Matrix.map_smul_ringHom, ← map_smul, smul_sub, smul_inv_smul₀ two_ne_zero,
    map_ofNat] at this

/-- The rounded form is `𝓞`-valued (Lemma 19.5). -/
theorem Valid.oValued_rounded (h : C.Valid M) (hχ : C.Passed T B ρ F χ) :
    M.HasIntegralValues (C.rounded B χ) := fun x hx y hy => by
  rw [rounded, sum_mulVec, dotProduct_sum]
  exact IsIntegral.sum _ fun α hα => h.theta_val α _ (hχ α hα).mem x hx y hy

omit [CharZero E] in
/-- Lemma 19.5, proof: the hypotheses of Proposition 19.3 hold at `α`; (19.3) is condition (iii). -/
theorem Valid.roundingData (h : C.Valid M) (hT : M.metric.Over T) (α : 𝒜) {m : ℝ} (h1 : 1 ≤ m)
    (hm : ∀ v : Place E, (C.Z α v).card ≤ m) : (C.L α).RoundingData (C.hatLift α) (fromBlocks T 0 0 T) (C.ε α) m where
  inj _ _ e := h.lift_inj α (fromBlocks_inj.1 e).2.1
  symm _ := .fromBlocks isSymm_zero rfl isSymm_zero
  pos v := by
    classical
    exact map_double v T ▸ (hT.totPos v).fromBlocks (hT.totPos v)
  ε_pos := h.ε_pos α
  one_le := h1
  operator v := ⟨C.Z α v, h.Z_sub α v, hm v, fun u => by
    rw [map_double, liftAt_hatLift, ← normLe_iff_dilation (hT.totPos v), ← hT v]
    exact h.normLe α v u⟩

/-- Proof of Lemma 19.5, the output, for `B = U ∖ U'` with an upper set `U`; an interval `[α₁, α₂]` is the case
`U = {α ≥ α₁}`, `U' = {α > α₂}` (`orders_sure`). -/
theorem Valid.orders_upper (h : C.Valid M) (hT : M.metric.Over T) (hU : IsUpperSet U) (hB : ↑B = U \ U')
    (hF : F ∈ C.on U) (hχ : C.Passed T B ρ F χ) :
    M.HasIntegralValues (C.rounded B χ) ∧ C.rounded B χ ∈ C.on U ∧ C.error B F χ ∈ C.on U ∧
      C.rounded B χ - F - C.error B F χ ∈ C.on U' ∧
      ∀ v : Place E, NormLe (M.metric.gram v) ((C.error B F χ).map v) (2 * ∑ α ∈ B, (ρ α : ℝ)) := by
  have mem {α} : α ∈ B ↔ α ∈ U ∧ α ∉ U' := by rw [← Finset.mem_coe, hB, Set.mem_sdiff]
  have rounded_mem : C.rounded B χ ∈ C.on U :=
    sum_mem fun α hα => on_mono (hU.Ici_subset (mem.1 hα).1) (h.theta_mem α _)
  have error_mem : C.error B F χ ∈ C.on U := sum_mem fun α hα => on_mono (by simp [(mem.1 hα).1]) (h.lift_mem α _)
  obtain ⟨rest_mem, rest_zero⟩ := mem_on.1 (sub_mem (sub_mem rounded_mem hF) error_mem)
  refine ⟨h.oValued_rounded hχ, rounded_mem, error_mem, mem_on.2 ⟨rest_mem, fun α hα => ?_⟩, fun v => ?_⟩
  · by_cases upper : α ∈ U
    swap
    · exact rest_zero α upper
    have hα := mem.2 ⟨upper, hα⟩
    have comp_error : C.comp α (C.error B F χ) = (2 : E) • χ α - C.center B F χ α := by
      rw [error, map_sum, Finset.sum_eq_single_of_mem α hα fun β _ hβ => (mem_on.1 (h.lift_mem β _)).2 α hβ.symm,
        h.comp_lift]
    have comp_rounded :
        C.comp α (C.rounded B χ) = (2 : E) • χ α + C.comp α (∑ β ∈ B with β < α, C.theta β (χ β)) := by
      rw [rounded, ← Finset.sum_filter_not_add_sum_filter B (· < α), map_add, map_sum, ← h.comp_theta]
      congr 1
      exact Finset.sum_eq_single_of_mem α (by simp [hα]) fun β hβ hne => (mem_on.1 (h.theta_mem β _)).2 α fun hle =>
        (Finset.mem_filter.1 hβ).2 (lt_of_le_of_ne hle hne)
    rw [map_sub, map_sub, comp_error, comp_rounded, center, map_sub]
    abel
  · rw [hT v, Finset.mul_sum, show (C.error B F χ).map v = _ from map_sum v.toAddMonoidHom.mapMatrix _ B]
    exact .sum B fun α hα => hχ.normLe hT.totPos hα v

/-- The form `F(x, y) = B₀(x, y) + B₀(y, x)` of the square-root step (Corollary 19.6). -/
@[expose] def sqrtForm (C : Filtered E ι 𝒜 κ) (χ : ∀ α, κ α → E) : Matrix ι ι E :=
  C.rounded Finset.univ χ + (C.rounded Finset.univ χ)ᵀ

/-- Corollary 19.6, the output: an integral form with `3/4 X T ≤ F ≤ 5/4 X T`. Of the printed hypothesis
`ρ_α ≥ Θ₀ ε_α exp(Ω_α / 2)` only `ρ_α > 0` is assumed. -/
theorem Valid.sqrt [M.Full] (h : C.Valid M) (hT : M.metric.Over T) (hρ : ∀ α, 0 < ρ α) {X : ℚ} (hX : 16 * ∑ α, ρ α ≤ X)
    (hχ : C.Passed T Finset.univ ρ (((X / 2 : ℚ) : E) • T) χ) :
    M.IsIntegralForm (C.sqrtForm χ) ∧ TotLe (((3 / 4 * X : ℚ) : E) • T) (C.sqrtForm χ) ∧
      TotLe (C.sqrtForm χ) (((5 / 4 * X : ℚ) : E) • T) := by
  have symm : (C.sqrtForm χ).IsSymm := isSymm_add_transpose_self _
  have hTs (v : Place E) : T.IsSymm := .ext fun i j => v.injective ((hT.totPos v).isHermitian.apply i j)
  have space (v : Place E) : T ∈ C.space := fun _ => hTs v
  have bounds (v : Place E) : ((3 / 4 * X : ℚ) : ℝ) • T.map v ≤ (C.sqrtForm χ).map v ∧
      (C.sqrtForm χ).map v ≤ ((5 / 4 * X : ℚ) : ℝ) • T.map v := by
    obtain ⟨-, -, -, rounded_eq, norm_error⟩ := h.orders_upper hT isUpperSet_univ (U' := ∅) (by simp)
      (C.on_univ ▸ C.space.smul_mem _ (space v)) hχ
    rw [h.on_empty, Submodule.mem_bot, sub_sub, sub_eq_zero] at rounded_eq
    set Fe := (C.error Finset.univ (((X / 2 : ℚ) : E) • T) χ).map v
    have form_eq : (C.sqrtForm χ).map v = (X : ℝ) • T.map v + (Fe + Feᵀ) := by
      ext i j
      simp [sqrtForm, rounded_eq, Fe, (hTs v).apply i j, map_ofNat]
      ring
    have error_le : NormLe (T.map v) Fe (X / 8) := (hT v ▸ norm_error v).mono (by rify at hX; linarith)
    have value_eq (x : ι → ℝ) : x ⬝ᵥ (C.sqrtForm χ).map v *ᵥ x = X * x ⬝ᵥ T.map v *ᵥ x + 2 * x ⬝ᵥ Fe *ᵥ x := by
      rw [form_eq, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
        mulVec_transpose, dotProduct_comm x (x ᵥ* Fe), ← dotProduct_mulVec, two_mul]
    have error_value x := abs_le.1 (error_le.abs_le (hT.totPos v).posSemidef x)
    simp only [quad_apply] at error_value
    have symm_smul (c : ℝ) := ((hTs v).map v).smul c
    simp only [le_iff_quad (symm_smul _) (symm.map v), le_iff_quad (symm.map v) (symm_smul _), quad_apply, value_eq,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    exact ⟨fun x => by linarith [(error_value x).1], fun x => by linarith [(error_value x).2]⟩
  refine ⟨⟨symm, fun x hx y hy => ?_, fun v x _ hx => ?_⟩, smul_totLe_iff.2 fun v => (bounds v).1,
    totLe_smul_iff.2 fun v => (bounds v).2⟩
  · rw [sqrtForm, add_mulVec, dotProduct_add, dotProduct_mulVec x _ᵀ, vecMul_transpose, dotProduct_comm _ y]
    exact (h.oValued_rounded hχ x hx y hy).add (h.oValued_rounded hχ y hy x hx)
  · have hx := (hT.totPos v).dotProduct_mulVec_pos hx
    obtain h𝒜 | h𝒜 := isEmpty_or_nonempty 𝒜
    · rw [← h.sum_lift_comp (space v)] at hx
      simp at hx
    have : 0 < X := lt_of_lt_of_le (mul_pos (by norm_num) (Finset.sum_pos (fun α _ => hρ α) Finset.univ_nonempty)) hX
    refine lt_of_lt_of_le ?_ (quad_mono (bounds v).1 x)
    rw [map_smul]
    exact mul_pos (by positivity) hx

end Filtered

/-! ### The algorithms -/

namespace Filtered

variable {k : ℕ} [QCoord (EN k)] {ι : Type} [Fintype ι] {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {κ : 𝒜 → Type}
  [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] (C : Filtered (EN k) ι 𝒜 κ)
  (T : Matrix ι ι (EN k)) (a : ∀ α, MForm (EN k) (κ α)) (ρ : 𝒜 → ℚ) (B : Finset 𝒜) (F : Matrix ι ι (EN k))

/-- The queries of a randomized rounding along a filtration. -/
@[expose] def Query (q : SamplingAndCoins.Query) : Prop :=
  ∃ α ∈ B, ∃ χ, q = .inl ((C.L α).roundInst (a α) ((2⁻¹ : EN k) • C.center B F χ α))

/-- The functionals at the members of `u` have passed their tests, the others are zero. -/
@[expose] def Inv (u : List 𝒜) (χ : ∀ α, κ α → EN k) : Prop :=
  (∀ β ∈ u, (C.L β).Rounded (C.hatLift β) (fromBlocks T 0 0 T) (ρ β) ((2⁻¹ : EN k) • C.center B F χ β) (χ β)) ∧
    ∀ β ∉ u, χ β = 0

/-- The invariant of the loop; the state holds the sums of the terms of `F` and of `F_e` at the members of `u`. -/
structure Carried (u : List 𝒜) (s : (∀ α, κ α → EN k) × Matrix ι ι (EN k) × Matrix ι ι (EN k)) : Prop where
  inv : C.Inv T ρ B F u s.1
  form : s.2.1 = C.rounded {β ∈ B | β ∈ u} s.1
  sum : s.2.2 = ∑ β ∈ B with β ∈ u, C.lift β ((2 : EN k) • s.1 β - C.center B F s.1 β)

omit [QCoord (EN k)] [Fintype 𝒜] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] in
theorem carried_nil : C.Carried T ρ B F [] (0, 0, 0) := ⟨⟨by simp, by simp⟩, by simp [rounded], by simp⟩

omit [Fintype 𝒜] in
theorem mem_prefix {u v : List 𝒜} {α : 𝒜} (e : B.sort (· ≤ ·) = u ++ α :: v) :
    α ∈ B ∧ ∀ β, β ∈ u ↔ β ∈ B ∧ β < α := by
  have h := (B.sortedLT_sort).pairwise
  simp only [← Finset.mem_sort (s := B) (· ≤ ·), e, List.pairwise_append, List.pairwise_cons] at h ⊢
  grind

omit [Fintype 𝒜] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [QCoord (EN k)] [∀ α, DecidableEq (κ α)] in
/-- The partial sum of `F` gives the center `c_α`. -/
theorem Carried.center {u v : List 𝒜} {α : 𝒜} {s} (h : C.Carried T ρ B F u s) (e : B.sort (· ≤ ·) = u ++ α :: v) :
    C.comp α (F - s.2.1) = C.center B F s.1 α := by
  have before := (mem_prefix B e).2
  rw [h.form, rounded, Filtered.center, Finset.filter_congr (q := (· < α)) (by grind)]

variable [DecidableEq ι] [Enumeration ι] [Enc ι] in
omit [Fintype 𝒜] in
theorem Carried.step {u v : List 𝒜} {α : 𝒜} {s} (symm : T.IsSymm) (e : B.sort (· ≤ ·) = u ++ α :: v)
    (h : C.Carried T ρ B F u s) :
    Abides ⊤ (C.Query a B F) (C.roundStep T a ρ F α s) (C.Carried T ρ B F (u ++ [α])) := by
  obtain ⟨mem, before⟩ := mem_prefix B e
  have center (x β) (le : β ≤ α) : C.center B F (Function.update s.1 α x) β = C.center B F s.1 β :=
    center_congr fun γ hγ => Function.update_of_ne (hγ.trans_le le).ne ..
  have rounded := (C.L α).rounding_sure (a α) (C.hatLift α) (fromBlocks T 0 0 T) (ρ α)
    ((2⁻¹ : EN k) • C.center B F s.1 α) (fun _ => .fromBlocks isSymm_zero rfl isSymm_zero)
    (.fromBlocks symm transpose_zero symm)
  have members : B.filter (· ∈ u ++ [α]) = insert α (B.filter (· ∈ u)) := by grind
  rw [roundStep, h.center C T ρ B F e]
  refine .step_bind (.bind ⟨rounded, fun q o => ⟨α, mem, s.1, NLat.rounding_asks _ _ _ _ _ _ q o⟩⟩
    fun x hx => .step_bind (.pure ⟨⟨fun β hβ => ?_, ?_⟩, ?_, ?_⟩))
  · rw [center x β (by grind)]
    obtain rfl | hne := eq_or_ne β α
    · simpa using hx
    · simpa [hne] using h.inv.1 β (by simpa [hne] using hβ)
  · exact fun β hβ => (Function.update_of_ne (by grind) ..).trans (h.inv.2 β (by grind))
  · dsimp only
    rw [members, Filtered.rounded, Finset.sum_insert (by grind), h.form, add_comm, Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun β hβ => by rw [Function.update_of_ne (by grind)])
  · dsimp only
    rw [members, Finset.sum_insert (by grind), h.sum, add_comm, center x α le_rfl, Function.update_self]
    refine congrArg _ (Finset.sum_congr rfl fun β hβ => ?_)
    have lt : β < α := by grind
    rw [center x β lt.le, Function.update_of_ne lt.ne]

variable [DecidableEq ι] [Enumeration ι] [Enc ι]

omit [Fintype 𝒜] in
theorem roundAlong_abides (symm : T.IsSymm) : Abides ⊤ (C.Query a B F) (C.roundAlong T a ρ B F)
    fun s => C.Passed T B ρ F s.1 ∧ s.2 = (C.rounded B s.1, C.error B F s.1) :=
  (Abides.forEach (C.Carried T ρ B F) (C.carried_nil ..) fun _ _ _ _ e h => h.step C T a ρ B F symm e).imp fun _ h =>
    ⟨fun α hα => h.inv.1 α (by simpa), Prod.ext (h.form.trans (by simp)) (h.sum.trans (by simp [error]))⟩

omit [Fintype 𝒜] in
/-- The forms come from functionals that have passed their tests. -/
theorem orders_abides (symm : T.IsSymm) : Abides ⊤ (C.Query a B F) (C.orders T a ρ B F) fun o =>
    ∃ χ, C.Passed T B ρ F χ ∧ o = (C.rounded B χ, C.error B F χ) :=
  (C.roundAlong_abides T a ρ B F symm).bind fun s hs => .pure ⟨s.1, hs⟩

variable {C T a ρ B F} {M : HermitianLattice (EN k) ι} {m : ℝ}

omit [Fintype 𝒜] [∀ α, Enc (κ α)] [DecidableEq ι] [Enumeration ι] [Enc ι] in
/-- Lemma 19.5: the queries are sampling instances of dimension at most `D`. -/
theorem Query.onInstance {q : SamplingAndCoins.Query} (h : C.Query a B F q) (ha : ∀ α ∈ B, (C.L α).IsMajorized (a α))
    {D : ℕ}
    (hD : ∀ α ∈ B, 0 < Fintype.card (κ α) ∧ 2 ^ k * Fintype.card (κ α) ≤ D) : OnInstance D q :=
  let ⟨α, hα, _, e⟩ := h
  e ▸ HermitianLattice.onInstance_inst ((ha α hα).valid_roundInst _) (hD α hα).1 (hD α hα).2

omit [Fintype 𝒜] in
/-- Lemma 19.5: the calls are made on sampling instances of dimension at most `D`. -/
theorem orders_onInstance (symm : T.IsSymm) (ha : ∀ α ∈ B, (C.L α).IsMajorized (a α)) {D : ℕ}
    (hD : ∀ α ∈ B, 0 < Fintype.card (κ α) ∧ 2 ^ k * Fintype.card (κ α) ≤ D) :
    Asks ⊤ (C.orders T a ρ B F) (OnInstance D) :=
  (C.orders_abides T a ρ B F symm).asks.mono fun _ h => h.onInstance ha hD

/-- Corollary 19.6: the calls are made on sampling instances of dimension at most `D`. -/
theorem sqrtStep_onInstance (symm : T.IsSymm) (ha : ∀ α, (C.L α).IsMajorized (a α)) {D : ℕ}
    (hD : ∀ α, 0 < Fintype.card (κ α) ∧ 2 ^ k * Fintype.card (κ α) ≤ D) (X : ℚ) :
    Asks ⊤ (C.sqrtStep T a ρ X) (OnInstance D) :=
  (orders_onInstance symm (fun α _ => ha α) fun α _ => hD α).bind fun _ _ => .step

omit [QCoord (EN k)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [DecidableEq ι] [Enumeration ι] [Enc ι] in
theorem Given.pos (hg : C.Given a ρ B m) (h : C.Valid M) {α : 𝒜} (hα : α ∈ B) : 0 < ρ α := by
  logs [Theta0_pos (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k) hg.one_le, h.ε_pos α, (hg.maj α hα).s_pos, hg.le α hα]

namespace Valid

variable (h : C.Valid M) (hT : M.metric.Over T)
include h hT

/-- Lemma 19.5: the output, for every sampling oracle. -/
theorem orders_sure {α₁ α₂ : 𝒜} (hB : ↑B = Set.Icc α₁ α₂) (hF : F ∈ C.ge α₁) :
    Sure ⊤ (C.orders T a ρ B F) fun o => M.HasIntegralValues o.1 ∧ o.1 ∈ C.ge α₁ ∧ o.2 ∈ C.ge α₁ ∧
      o.1 - F - o.2 ∈ C.gt α₂ ∧ ∀ v : Place (EN k), NormLe (M.metric.gram v) (o.2.map v) (2 * ∑ α ∈ B, (ρ α : ℝ)) :=
  (C.orders_abides T a ρ B F hT.totPos.isSymm).sure.mono fun _ ⟨_, passed, forms⟩ =>
    forms ▸ h.orders_upper hT (isUpperSet_Ici _) (by rw [hB, Set.Ici_sdiff_Ioi]) hF passed

/-- Corollary 19.6: the output, for every sampling oracle. -/
theorem sqrtStep_sure [M.Full] (hg : C.Given a ρ Finset.univ m) {X : ℚ} (hX : 16 * ∑ α, ρ α ≤ X) :
    Sure ⊤ (C.sqrtStep T a ρ X) fun F => M.IsIntegralForm F ∧ TotLe (((3 / 4 * X : ℚ) : EN k) • T) F ∧
      TotLe F (((5 / 4 * X : ℚ) : EN k) • T) :=
  (C.orders_abides T a ρ _ _ hT.totPos.isSymm).sure.bind fun _ ⟨_, passed, forms⟩ =>
    .step (forms ▸ h.sqrt hT (fun α => hg.pos h (Finset.mem_univ α)) hX passed)

variable {p : SamplingAndCoins.Query → ℝ≥0∞} {τ x : ℝ≥0∞}

/-- Lemma 19.5: one randomized rounding for each `α ∈ B`, with at most two calls in expectation; `x` bounds the price of
a call. -/
theorem orders_wp (hg : C.Given a ρ B m) (hp : ∀ q, C.Query a B F q → p q ≤ x) :
    (C.orders T a ρ B F).wp (gauss.fn p) τ 0 ≤ τ + B.card * (τ + 2 * (τ + x)) := by
  rw [← B.length_sort (· ≤ ·)]
  change (C.roundAlong T a ρ B F).wp _ τ 0 ≤ _
  refine wp_forEach_le (gauss.good_top p) (C.Carried T ρ B F) (C.carried_nil ..)
    (fun _ _ _ _ e h => (h.step C T a ρ B F hT.totPos.isSymm e).sure) fun u α v s e hs => ?_
  have hα := (mem_prefix B e).1
  rw [roundStep, hs.center C T ρ B F e]
  refine (NLat.rounding_wp _ (hg.maj α hα) (h.roundingData hT α hg.one_le (hg.card_le α hα)) (hg.le α hα) p τ).trans ?_
  gcongr
  exact hp _ ⟨_, (mem_prefix B e).1, _, rfl⟩

/-- Corollary 19.6: one randomized rounding for each `α`, with at most two calls in expectation. -/
theorem sqrtStep_wp (hg : C.Given a ρ Finset.univ m) {X : ℚ}
    (hp : ∀ q, C.Query a Finset.univ (((X / 2 : ℚ) : EN k) • T) q → p q ≤ x) :
    (C.sqrtStep T a ρ X).wp (gauss.fn p) τ 0 ≤ τ + Fintype.card 𝒜 * (τ + 2 * (τ + x)) := h.orders_wp hT hg hp

end Valid

end Filtered

end QL
