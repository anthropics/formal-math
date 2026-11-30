/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Descent.Rule
public import QL.P01.ApproxAlgorithm
public import QLStatement.P01.Side.RankTwo.Step
import QL.P01.Rank2.Forms
import QL.P01.Boot.Params
import QL.P01.DescentSetup.Forms
import QL.P01.RankTwoOracle.Basic
import QL.P01.Major.SpecialShapes
import QL.P01.RankTwo.Base
import QL.Num.Logs.Basic
import QL.Close.Vegas.Exists
import QL.Text.Alg.Runs.History
import QL.P01.ApproxInfima
import QL.P01.Square.Theorem
import QL.LinAlg.Tensor.Exterior
import QL.P01.Maps.Under
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Sup
import QL.LinAlg.Field.RowOperations

/-! # The improvement step in rank two over `ℤ` (Examples 18.4 and 18.5) -/

public section

namespace QL.Rank2

open Matrix NumberField Shape Square Descent Alg RankTwo Real Tower Finset Part3 Approx
open scoped MatrixOrder

/-! ## The improvement step in rank two over `ℤ` (Example 18.4)
`E = EN 0` has degree one, and `tr` identifies it with `ℚ`. With the number `Θ` of `P : Par`: `r = Θ¹¹`, `e^{2ϰ} = Θ⁴`,
`𝗄 = r Θ`. The objects `q`, `χ`, `G` are any output of the algorithm of Proposition 22.6 (`quadText`). -/

/-! ### The lattice `(ℤ², 𝔤_{r,t})` of item 3 -/

section Plane

variable {P : Par} {t : EN 0} {b : Fin 2 → ℤ}

private theorem gram_tr : (P.exactQuery t).gram.map tr = gram (P.Θ ^ 11) (tr t) := by
  have v := onePlace
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((gram_map numbers.1 _ v).symm.trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Query.gram, RankTwo.gram, Par.exactQuery, place_eq_tr numbers.1 v t]

/-- There is a shortest nonzero vector: Gauss reduction returns one. -/
theorem exists_isShortest (P : Par) (t : EN 0) : ∃ b, IsShortest (gram (P.Θ ^ 11) (tr t)) b := by
  have pos : (gram (P.Θ ^ 11) (tr t)).PosDef := gram_tr ▸ (gram_spec (P.exactQuery t)).1
  obtain ⟨p, out⟩ := exists_out nonempty_gauss
    ((wp_gaussRound fun _ => exchanges_le pos le_rfl).trans_lt (by finiteness)).ne
  obtain ⟨basis, reduced⟩ := gaussReduce_sure pos p (out.mono fun _ _ _ => trivial)
  exact ⟨_, basis.fst_ne_zero, fun _ => reduced.fst_le (isSymm_gram _ _) basis⟩

/-- An answer of the rank-two algorithm for `N = 1` comes from a Gauss-reduced basis `p`. -/
private theorem out_base {a} (h : (rankTwo 0 (P.exactQuery t)).Out ⊤ a) : ∃ p : Tower.Pair, p.IsBasis ∧
    p.Reduced (gram (P.Θ ^ 11) (tr t)) ∧ a = if val (gram (P.Θ ^ 11) (tr t)) p.1 p.1 < (P.Θ ^ 4)⁻¹ then
      .inr (Submodule.span (EN 0) {fun i => (p.1 i : EN 0)})
      else .inl ((roundedForm (4 * P.Θ ^ 4) (gram (P.Θ ^ 11) (tr t)) p).map (↑)) := by
  obtain ⟨p, hp, e⟩ := h
  have reduced := gaussReduce_sure (gram_spec _).1 p hp
  rw [gram_tr] at reduced e
  simp only [out_ite, out_step] at e
  exact ⟨p, reduced.1, reduced.2, (apply_ite (a = ·) ..).mpr e⟩

private theorem val_gram (r τ : ℚ) (x : Fin 2 → ℤ) : val (gram r τ) x x = r * (x 0 - τ * x 1) ^ 2 + x 1 ^ 2 / r := by
  rw [Tower.val, dot_gram, ← sq, ← sq, Rat.cast_id]

/-- The nonzero multiples of `(1, 0)` have `𝔤 ≥ r`. -/
private theorem le_val_of_snd {r τ : ℚ} (hr : 0 ≤ r) {x : Fin 2 → ℤ} (hx : x ≠ 0) (snd : x 1 = 0) :
    r ≤ val (gram r τ) x x := by
  have fst : x 0 ≠ 0 := fun e => hx (funext (Fin.forall_fin_two.2 ⟨e, snd⟩))
  simpa [val_gram, snd] using le_mul_of_one_le_right hr (show (1 : ℚ) ≤ x 0 ^ 2 from mod_cast sq_pos_of_ne_zero fst)

/-- Gauss reduction starts from a vector with `𝔤 = r`, and `𝔤 ≥ 1/r` on all nonzero vectors. -/
private theorem events_base_le {n : ℕ} (hn : (P.Θ ^ 11) ^ 2 ≤ 3 ^ n) (L : Laws SamplingAndCoins) :
    (rankTwo 0 (P.exactQuery t)).events L ≤ n + 3 := by
  have one_le : 1 ≤ P.Θ ^ 11 := one_le_pow₀ P.one_le
  set r := P.Θ ^ 11
  have lower (x : Fin 2 → ℤ) (hx : x ≠ 0) : r⁻¹ ≤ val (gram r (tr t)) x x := by
    by_cases snd : x 1 = 0
    · exact ((inv_le_one_of_one_le₀ one_le).trans one_le).trans (le_val_of_snd (by positivity) hx snd)
    · rw [val_gram, inv_eq_one_div]
      exact le_add_of_nonneg_of_le (by positivity) (by gcongr; exact_mod_cast sq_pos_of_ne_zero snd)
  have start : val (gram r (tr t)) ![1, 0] ![1, 0] ≤ 3 ^ n * r⁻¹ := by
    simpa [val_gram, ← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le one_le), sq] using hn
  have exchanges j := le_of_exchanges (j := j) (isSymm_gram _ _) (by positivity) lower isBasis_start start
  refine (events_base _ L).trans_le ((wp_gaussRound (gram_tr ▸ exchanges)).trans ?_)
  push_cast
  rw [mul_one, add_assoc]
  gcongr
  norm_num

/-- On the inputs with `r = Θ¹¹` and `e^(2ϰ) = Θ⁴` Gauss reduction has boundedly many rounds. -/
theorem exists_events_le (P : Par) : ∃ n : ℕ, ∀ t, (rankTwo 0 (P.exactQuery t)).events gauss ≤ n + 3 :=
  (pow_unbounded_of_one_lt ((P.Θ ^ 11) ^ 2) (show (1 : ℚ) < 3 by norm_num)).imp fun _ lt _ =>
    events_base_le lt.le gauss

/-- The parameter `t` itself serves as its approximation `t̃` (Lemma 22.1). -/
theorem approximates_exactQuery (P : Par) : P.Approximates (k := 0) P.exactQuery := fun t => by
  have nonneg v := (totPos_gram (pow_pos (one_pos.trans_le P.one_le) 11) t v).posSemidef.nonneg
  refine ⟨t, rfl, smul_totLe_iff.2 fun v => ?_, totLe_smul_iff.2 fun v => ?_⟩
  · exact smul_le_of_le_one_left (nonneg v) (by norm_num)
  · exact le_smul_of_one_le_left (nonneg v) (by norm_num)

/-- The answers of Gauss reduction are correct. -/
theorem correct_of_out {a} (h : (rankTwo 0 (P.exactQuery t)).Out ⊤ a) : (P.exactQuery t).Correct 6 a :=
  base_sure (finrank_EN 0) _ le_rfl a h

variable (hb : IsShortest (gram (P.Θ ^ 11) (tr t)) b)
include hb

/-- A shortest vector with `𝔤 < 1` is, up to sign, the first vector of a reduced basis, as `det 𝔤 = 1`. -/
private theorem eq_or_neg (h : val (gram (P.Θ ^ 11) (tr t)) b b < (P.Θ ^ 4)⁻¹) {p : Tower.Pair} (basis : p.IsBasis)
    (reduced : p.Reduced (gram (P.Θ ^ 11) (tr t))) : b = p.1 ∨ b = -p.1 := by
  set g := gram (P.Θ ^ 11) (tr t) with g_eq
  have fst_le : val g p.1 p.1 ≤ val g b b := reduced.fst_le (isSymm_gram _ _) basis hb.1
  have le_fst : val g b b ≤ val g p.1 p.1 := hb.2 _ basis.fst_ne_zero
  have lt_one : val g b b < 1 := h.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ P.one_le))
  have det : val g p.1 p.1 * val g p.2 p.2 = val g p.1 p.2 ^ 2 + ((p.1 0 * p.2 1 - p.1 1 * p.2 0) ^ 2 : ℤ) := by
    have hr := pow_pos (one_pos.trans_le P.one_le) 11
    simp only [g_eq, Tower.val, dot_gram, Rat.cast_id]
    push_cast
    generalize P.Θ ^ 11 = r at hr
    field
  rw [Int.isUnit_sq basis, Int.cast_one] at det
  have one_le : 1 ≤ val g p.1 p.1 * val g p.2 p.2 := det ▸ le_add_of_nonneg_left (sq_nonneg _)
  have nonneg : 0 ≤ val g p.1 p.1 := le_trans (by positivity) reduced.1
  obtain snd_le | ⟨n, rfl, multiple⟩ := reduced.le_or_eq (isSymm_gram _ _) basis b
  · have product_lt : val g p.1 p.1 * val g p.2 p.2 < 1 :=
      (mul_le_of_le_one_right nonneg (snd_le.trans lt_one.le)).trans_lt (fst_le.trans_lt lt_one)
    exact absurd one_le product_lt.not_ge
  have fst_ne : val g p.1 p.1 ≠ 0 := fun zero => by simp [zero, zero_lt_one.not_ge] at one_le
  have n_sq : (n : ℚ) ^ 2 = 1 := mul_right_cancel₀ fst_ne (by linarith)
  obtain rfl | rfl := sq_eq_one_iff.1 (show n ^ 2 = 1 by exact_mod_cast n_sq) <;> simp

/-- Item 3: the two cases. -/
private theorem plane [Apps] [Pow2Rule] : Plane P t b where
  form long a out := by
    obtain ⟨p, basis, reduced, rfl⟩ := out_base out
    have fst_long := long.trans (hb.2 _ basis.fst_ne_zero)
    rw [← gram_tr] at reduced fst_long
    exact ⟨_, ite_eq_right (gram_tr ▸ fst_long.not_gt),
      roundedForm_spec numbers.1 _ basis reduced fst_long (by rw [gram_tr]; rfl)⟩
  line short a out := by
    have correct := correct_of_out out
    obtain ⟨p, basis, reduced, rfl⟩ := out_base out
    rw [ite_eq_left ((reduced.fst_le (isSymm_gram _ _) basis hb.1).trans_lt short)] at correct ⊢
    have line_eq : (P.exactQuery t).lat.intersection (.span (EN 0) {fun i => (p.1 i : EN 0)}) =
        .span (𝓞 (EN 0)) {fun i => (b i : EN 0)} := by
      refine (cut_span_fst _ basis).trans ?_
      obtain rfl | rfl := eq_or_neg hb short basis reduced
      · rfl
      · rw [← Submodule.span_neg, Set.neg_singleton]
        simp [Pi.neg_def]
    exact ⟨_, rfl, line_eq, line_eq ▸ (by simpa [Query.kappa, Par.exactQuery] using correct.lt_deg)⟩
  near h := by
    have one_le := P.one_le
    have snd : b 1 ≠ 0 := fun e => ((le_val_of_snd (by positivity) hb.1 e).trans_lt h).not_ge (by logs)
    rw [val_gram] at h
    have first : (b 1 : ℝ) ^ 2 ≤ P.Θ ^ 11 / P.Θ ^ 4 := by
      have part : (b 1 : ℚ) ^ 2 / P.Θ ^ 11 ≤ (P.Θ ^ 4)⁻¹ := (le_add_of_nonneg_left (by positivity)).trans h.le
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div] at part
      exact_mod_cast part
    have second : (b 0 - tr t * b 1 : ℝ) ^ 2 ≤ (P.Θ ^ 11 * P.Θ ^ 4 : ℝ)⁻¹ := by
      have part : P.Θ ^ 11 * (b 0 - tr t * b 1) ^ 2 ≤ (P.Θ ^ 4)⁻¹ := (le_add_of_nonneg_right (by positivity)).trans h.le
      rw [← le_inv_mul_iff₀ (by positivity), ← mul_inv] at part
      exact_mod_cast part
    rw [show (tr t : ℝ) - b 0 / b 1 = -((b 0 - tr t * b 1) / b 1) by field_simp; ring, abs_neg, abs_div]
    have kappa : exp (-(log (P.Θ ^ 4) / 2)) = (√(P.Θ ^ 4))⁻¹ := by logs
    rw [kappa]
    refine ⟨mod_cast abs_pos.2 snd, (abs_le_sqrt first).trans_eq (sqrt_div' _ (by positivity)), ?_⟩
    gcongr
    exact (abs_le_sqrt second).trans_eq (by rw [sqrt_inv, sqrt_mul (by positivity), mul_inv])

end Plane

/-! ### The step -/

/-- These numbers as the parameters of Section 16.2. -/
@[expose]
noncomputable def Setup.setting {P : Par} {η : ℚ} {M j : ℕ} (h : Setup P η M j) : Boot.Setting Const.boot 1 2 η :=
  Const.setting le_rfl le_rfl (mod_cast h.η_pos) (mod_cast h.η_le) (Approx.near_mcOf ⟨le_rfl, le_rfl, h.η_pos, h.η_le⟩)
    h.M_near (Θ := P.Θ) (by simpa [tau] using h.par.theta)

/-- Text after Example 18.1: `D = 16 M` and `M ≥ e^{c_Q} = Θ²²`, by Lemma 16.4 (a). -/
theorem Setup.pow_le {P : Par} {η : ℚ} {M j : ℕ} (h : Setup P η M j) :
    h.setting.D = 16 * M ∧ exp h.setting.cQ = P.Θ ^ 22 ∧ (P.Θ : ℝ) ^ 22 ≤ M := by
  set S := h.setting
  have e : exp S.cQ = P.Θ ^ 22 := by logs [show S.cQ = 22 * log P.Θ from rfl, P.pow.pos]
  refine ⟨rfl, e, e ▸ (le_log_iff_exp_le h.M_near.pos).1 (show _ ≤ log S.M from ?_)⟩
  have params : 400 * (Boot.bigL 1 2 η + S.cQ) ≤ log S.M := S.bigL_le_log_M Const.boot_good
  linarith [S.sq_le_bigL, S.four_le_sq, S.cQ_nonneg]

/-- A sum over the nonempty `α ∈ 𝒜_m^+` is a sum over the even `a` with `2 ≤ a ≤ m`. -/
theorem sum_Pset (j : ℕ) (F : Shape 2 → ℝ) : ∑ α ∈ Pset 2 1 j, F α = ∑ a ∈ Icc 2 (2 * j) with Even a, F (row a) := by
  refine (sum_bij (fun a _ => row a) (fun a ha => ?_) (fun a _ b _ e => ?_) (fun α hα => ?_) fun _ _ => rfl).symm
  · obtain ⟨h, e⟩ := mem_filter.1 ha
    have := mem_Icc.1 h
    exact mem_Pset.2 ⟨(part this.2).mem, row_ne_zero (by omega), by rwa [size_row]⟩
  · simpa [size_row, -size_smul] using congrArg size e
  · obtain ⟨h, h0, e⟩ := mem_Pset.1 hα
    have := size_le ⟨α, h⟩
    refine ⟨α.size, mem_filter.2 ⟨mem_Icc.2 ⟨?_, this⟩, e⟩, (eq_row ⟨α, h⟩).symm⟩
    have := mt size_eq_zero.1 h0
    obtain ⟨r, hr⟩ := e
    omega

section
variable (U : LatData (EN 0) (Fin 2)) (P : Par)

theorem evenPart_ne_bot {m a : ℕ} (h : a ≤ m) (he : Even a) (h0 : a ≠ 0) : evenPart h he ≠ ⊥ := fun e =>
  h0 ((size_part h).symm.trans (Alpha.size_eq_zero.2 (congrArg Subtype.val e)))

theorem exists_evenPart {m : ℕ} (α : AlphaEven inRange m) : ∃ a h he, α = evenPart (a := a) h he :=
  ⟨_, size_le α.1, α.2, Subtype.ext (part_size α.1).symm⟩

private theorem complexBilin_eq_zero_of_flag {m : ℕ} {X : Matrix (SST (row m)) (SST (row m)) (EN 0)}
    (h : ∀ y, IsFlagSS _ y → y ⬝ᵥ X *ᵥ y = 0) (v : Place (EN 0)) {p} (hp : IsFlagSS _ p) :
    complexBilin (X.map v) p p = 0 :=
  (ssComp_bot_eq_zero_iff inRange (X.map (Complex.ofRealHom.comp v))).1
    (by rw [ssComp_map, (ssComp_bot_eq_zero_iff inRange X).2 h]; ext; simp) p hp

variable {j : ℕ} (c : MForm (EN 0) (SST (row (2 * j)))) (cs : Forms)
  {ι : Type} (q : Matrix ι ι (EN 0)) (χ : ι → EN 0)

theorem formK_eq : formK P q χ = q + chiSq P.Θ χ := by rw [formK, ← pow_succ, chiSq]

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

section
omit [Pow2Rule.Sound]

/-- The left-hand side of (18.2) is that of (17.3). -/
theorem hypSum_eq {j : ℕ} (hj : 12 ≤ 2 * j) (x : ℕ → ℝ) :
    hypSum j x = ∑ α ∈ Pset 2 1 j, wOf 2 1 j (fun α => epsNear 2 1 (2 * j) α) α * x α.size := by
  rw [sum_Pset, ← sum_filter_add_sum_filter_not (filter Even (Icc 2 (2 * j))) (· < 12), hypSum, mul_sum]
  congr 1 <;> refine sum_congr (by ext; simp only [mem_filter, mem_Icc, mem_Ico]; grind) fun a ha => ?_ <;>
    simp [wOf, size_row, eStar, tg, (mem_filter.1 ha).2, mul_assoc, -size_smul]

/-- Item 1: `ψ_0(x^{⊗ m}) = T'(x^{⊗ j}, x^{⊗ j})`, and this determines `ψ_0`. -/
private theorem eq_psi₀_iff (j : ℕ) (ψ : SST (row (2 * j)) → EN 0) :
    ψ = (objects U j).psi₀ ↔ ∀ x, ψ ⬝ᵥ pw (2 * j) x = pw j x ⬝ᵥ (L U j).T *ᵥ pw j x := by
  have value x : (objects U j).psi₀ ⬝ᵥ pw (2 * j) x = pw j x ⬝ᵥ (L U j).T *ᵥ pw j x := by
    have := incl_mulVec_ssVal (two_mul_smul j (ω 2 1)) (of fun a _ => x a)
    rw [ssVal_row two_pos, ssVal_row two_pos] at this
    rw [show (objects U j).psi₀ = (objects U j).inclᵀ *ᵥ _ from rfl, mulVec_transpose, ← dotProduct_mulVec]
    refine (congrArg (_ ⬝ᵥ ·) this).trans ?_
    simp only [dotProduct, mulVec, tensorOfTwo_apply, Fintype.sum_prod_type, Finset.mul_sum, Function.uncurry]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  refine ⟨fun e => e ▸ value, fun h => dotProduct_eq _ _ (LinearMap.congr_fun (LinearMap.ext_on_range
    (f := dotProductBilin (EN 0) (EN 0) ψ) (g := dotProductBilin (EN 0) (EN 0) (objects U j).psi₀)
    span_ssVal fun γ => ?_))⟩
  rw [ssVal_row two_pos]
  exact (h _).trans (value _).symm

omit [Part3.Apps] [Pow2Rule] in
/-- The constant `6` of Gauss reduction is admissible: `6 ≤ a_0`. -/
theorem six_le_a₀ {P : Par} {D : ℕ} (h : P.For 0 2 D) : 6 ≤ P.a₀ := by
  logs [le_Theta0 (N := (2 ^ 0 : ℕ)) (mZ := (2 ^ 0 : ℕ)) (by simp) (by simp), Const.six_le_Ca, h.a₀.le]

end

namespace StepInput

variable {U P c cs} {η : ℚ} {M : ℕ} (h : StepInput U P c cs η M)
include h

omit [Pow2Rule.Sound] in
theorem twelve_le : 12 ≤ 2 * j :=
  (show 12 ≤ M from le_trans (by norm_num) (h.setting.two_pow_le_M Const.boot_good)).trans h.lt.le

omit [Pow2Rule.Sound] in
theorem six_le : 6 ≤ P.a₀ := six_le_a₀ h.par

theorem valid : (objects U j).Valid := valid_calculus U inRange j (by have := h.twelve_le; omega)

theorem large : (objects U j).Large P.a₀ P.Θ :=
  large_of_near Nat.one_le_two_pow one_pos one_lt_two (by have := h.twelve_le; omega) h.le
    (one_le_two.trans h.valid.two_le_card) h.valid.card_le h.par.a₀ h.par.theta

omit [Pow2Rule.Sound] in
/-- The data are an input of an improvement step (Definition 22.5): (18.2) is (17.3). -/
theorem stepIn : (objects U j).StepIn P.Θ c (onAlpha cs) := by
  have h12 := h.twelve_le
  have two {a} (ha : a ≤ 2 * j) (he : Even a) (h0 : evenPart ha he ≠ ⊥) : 2 ≤ a := by
    obtain rfl | h1 := a.eq_zero_or_pos
    · exact (h0 (Subtype.ext (part_zero _))).elim
    · exact Nat.le_of_dvd h1 he.two_dvd
  have maj (α) (hα : α ≠ ⊥) : ((objects U j).fil.L α).IsMajorized (onAlpha cs α) := by
    obtain ⟨a, ha, he, rfl⟩ := exists_evenPart α
    exact h.pieces a he (two ha he hα) ha
  refine ⟨⟨maj, le_trans (le_of_eq ?_) (h.hyp.trans_eq (by simp [expOmega]))⟩, h.maj, h.pow⟩
  rw [hypSum_eq h12, ← sum_coe_sort (Pset ..), sum_subtype (p := (· ≠ ⊥)) _ (by simp)]
  refine Fintype.sum_equiv (psetEquiv inRange j) _ _ fun ⟨α, hα⟩ => ?_
  rw [calculus_w, exp_half, (maj α hα).exp_logBound]
  obtain ⟨a, ha, he, rfl⟩ := exists_evenPart α
  exact congrArg (fun a => _ * √(cs (nu (2 * j) a)).s) (size_row a).symm

variable {q G : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0)} {χ : SST (row (2 * j)) → EN 0}
  (ho : (quadText U P c cs).Out ⊤ (q, χ, G))
include ho

theorem after : (objects U j).After P (lamRoot P.Θ c) c q χ G :=
  h.stepIn.after h.valid h.large _ ho

/-- The executions of the parts of `quadText` that lead to the output `(q, χ, G)`. -/
private theorem exists_parts : ((L U (2 * j)).rounding c (objects U j).lift₀ (L U j).T (P.Θ ^ 12 * lamRoot P.Θ c / 4)
      (((P.Θ ^ 12 * lamRoot P.Θ c : ℚ) : EN 0) • (objects U j).psi₀)).Out ⊤ χ ∧ ∃ o,
    ((objects U j).fil.roundAlong (L U (2 * j)).T (onAlpha cs) ((objects U j).rho P.Θ (onAlpha cs)) (objects U j).lowSet
      ((objects U j).vanishing P.Θ (lamRoot P.Θ c) χ)).Out ⊤ o ∧
    ((objects U j).lowRank P.Θ (lam P c) ((objects U j).fil.rounded (objects U j).lowSet o.1) (chiSq P.Θ χ)
      ((objects U j).K₀ P.Θ (lamRoot P.Θ c) χ o.2.2) (onAlpha cs)
      ((objects U j).rho P.Θ (onAlpha cs))).Out ⊤ (q, G) := by
  simp only [quadText, Calculus.quadric, Filtered.orders, bind_eq, pure_eq, out_bind, out_step, out_pure,
    exists_eq_left, h.valid.Q_eq] at ho
  obtain ⟨χ', chi, _, ⟨s, low, rfl⟩, ⟨q', G'⟩, lowRank, ⟨⟩⟩ := ho
  have form : s.2.1 = (objects U j).fil.rounded (objects U j).lowSet s.1 :=
    congrArg Prod.fst ((Filtered.roundAlong_abides _ _ _ _ _ _ (objects U j).L.totPos.isSymm).sure _ low).2
  exact ⟨chi, s, low, form ▸ lowRank⟩

/-- `K ≥ λ_0 T`, and `ϱ_α T(y, y) ≤ K(y, y)` if `R_β(y ⊗ y) = 0` for `β > α` (proof of Proposition 22.6, Steps 3
and 4). -/
theorem le_formK : TotLe (((objects U j).lam₀ (lam P c) : EN 0) • (L U (2 * j)).T) (formK P q χ) ∧
    ∀ y α, α ≠ ⊥ → (∀ β, α < β → (objects U j).R β *ᵥ tensorOfTwo y y = 0) → ∀ v : Place (EN 0),
      (objects U j).rho P.Θ (onAlpha cs) α * v (y ⬝ᵥ (L U (2 * j)).T *ᵥ y) ≤ v (y ⬝ᵥ formK P q χ *ᵥ y) := by
  obtain ⟨chi, o, low, lowRank⟩ := exists_parts h ho
  obtain ⟨passed, forms⟩ := (Filtered.roundAlong_abides _ _ _ _ _ _ (objects U j).L.totPos.isSymm).sure _ low
  rw [forms] at lowRank
  have hn := h.stepIn.numbers h.valid h.large
  have hχ := h.valid.rounding_sure _ _ _ χ chi
  have hq := (h.stepIn.lowIn h.valid h.large hn hχ passed).lowRank_sure h.valid h.large _ lowRank
  exact formK_eq P q χ ▸ ⟨hq.lo, fun _ _ => h.stepIn.rho_mul_le h.valid h.large hn hχ passed hq⟩

theorem sqAt_H' (v : Place (EN 0)) (y) : (h.after ho).H'.squaredNormAt v y = tr (y ⬝ᵥ formH P q χ *ᵥ y) := by
  rw [← place_eq_tr (finrank_EN 0) v, map_form, Metric.squaredNormAt_real, (h.after ho).H'_gram, formH,
    Matrix.map_add _ (map_add v), Matrix.map_smul_ringHom, map_ratCast, map_sqf, kk',
    sq_sqrt (by positivity)]
  push_cast
  rfl

/-- Item 1, and the first sentence of item 2. -/
private theorem functional :
    Functional U P c χ ((bigI P c : EN 0)⁻¹ • χ) ((objects U j).Q ((bigI P c : EN 0)⁻¹ • χ)) := by
  have hq := (h.after ho).quadric
  have hμ : 0 < lamRoot P.Θ c := mod_cast (h.after ho).root.pos
  have e : bigI P c = P.Θ ^ 12 * lamRoot P.Θ c := by rw [bigI, ← pow_succ]
  have psi_eq : (bigI P c : EN 0)⁻¹ • χ = Calculus.psi P.Θ (lamRoot P.Θ c) χ := by
    rw [Calculus.psi, e, one_div, Rat.cast_inv]
  rw [psi_eq]
  obtain ⟨lo, hi, mem, -⟩ := h.valid.reference ((h.stepIn.numbers h.valid h.large).absLe_psi h.large
    (h.valid.rounding_sure _ _ _ χ (exists_parts h ho).1))
  have flag := (h.valid.mem_ord_two _ (Calculus.ord_le_space 2 mem)).1 mem
  exact
    { rounding := e ▸ (exists_parts h ho).1
      integral y hy := isIntegral_iff.1 (hq.mem y hy)
      values v x hx := by
        rw [e]
        push_cast
        exact ⟨hq.le_abs v x hx, by
          simpa using (le_supFun ((L U _).compact v) _ (p := castVec (algebraMap ℝ ℂ) x) hx).trans (hq.sup_le v)⟩
      between := ⟨lo, hi⟩
      flags v p hp := by
        have := complexBilin_eq_zero_of_flag flag v hp
        rwa [Matrix.map_sub _ (map_sub v), map_sub, Pi.sub_apply, Pi.sub_apply, map_sqf, complexBilin_vecMulVec,
          sub_eq_zero, ← sq] at this
      component u hu := ((components _ _).vanishes _ u hu).1 fun y hy => by
        rw [smul_mulVec, dotProduct_smul, flag y hy, smul_zero]
      square := pow_succ P.Θ 11 ▸ Calculus.chiSq_eq (one_pos.trans_le P.one_le).ne' hμ.ne' }

/-- Item 2: `q = ∑_a ϑ_a(ζ_a)` over the even `a` with `2 ≤ a ≤ m` comes from randomized roundings on the `Σ_a` with
errors of norm at most `2 ϱ_a`. -/
private theorem fromRoundings : FromRoundings U P c cs q χ := by
  have rounds {B F o} (run : ((objects U j).fil.roundAlong (L U (2 * j)).T (onAlpha cs)
      ((objects U j).rho P.Θ (onAlpha cs)) B F).Out ⊤ o) {a} (ha : a ≤ 2 * j) (he : Even a) (mem : evenPart ha he ∈ B) :
      IsRounding U P cs B F o.1 ha he :=
    have passed := ((Filtered.roundAlong_abides _ _ _ _ _ _ (objects U j).L.totPos.isSymm).sure _ run).1
    have norm := passed.normLe (objects U j).L.totPos mem
    ⟨mem, fun y hy => isIntegral_iff.1 ((passed _ mem).mem y hy), norm⟩
  obtain ⟨-, o, low, lowRank⟩ := exists_parts h ho
  simp only [Calculus.lowRank, Filtered.orders, bind_eq, pure_eq, out_bind, out_step, out_pure,
    exists_eq_left] at lowRank
  obtain ⟨s, sum, _, ⟨o', high, rfl⟩, out_eq⟩ := lowRank
  rw [((Filtered.roundAlong_abides _ _ _ _ _ _ (objects U j).L.totPos.isSymm).sure _ high).2] at out_eq
  refine ⟨o, s, o', low, sum, high, congrArg Prod.fst out_eq, fun a ha he h2 => ?_⟩
  split_ifs with h12
  · exact rounds low ha he (mem_filter.2 ⟨mem_univ _, evenPart_ne_bot ha he (by omega), (size_part ha).trans_lt h12⟩)
  · exact rounds high ha he (mem_filter.2 ⟨mem_univ _, (not_lt.1 h12).trans_eq (size_part ha).symm⟩)

/-- Item 2. -/
private theorem quadric : Quadric U P c cs q G χ := by
  have hq := (h.after ho).quadric
  have lo := (h.le_formK ho).1
  rw [Calculus.lam₀, card_SST_row, ← div_div] at lo
  exact
    { roundings := fromRoundings h ho
      symm := hq.symm
      values x hx y hy := isIntegral_iff.1 (hq.val x hx y hy)
      flags v p hp := complexBilin_eq_zero_of_flag hq.flag v hp
      metric := ⟨formK_eq P q χ ▸ hq.pos, by exact_mod_cast lo⟩
      majorant := ⟨hq.trace.pos, fun v =>
        ⟨formK_eq P q χ ▸ hq.trace.trace_le v, fun p hp => by exact_mod_cast hq.trace.herm_le hp⟩⟩ }

/-- A line that Gauss reduction returns has degree greater than `ϰ'`. -/
theorem kappa'_lt {ξ S} (hS : (rankTwo 0 (P.exactQuery ((pairOf P.Θ q χ G).t ξ))).Out ⊤ (.inr S)) :
    moduleRank (((h.after ho).pair.plane ξ).saturatedCut S).1 = 1 ∧
      kappa' P.Θ < ((h.after ho).pair.plane ξ).metric.degree (((h.after ho).pair.plane ξ).saturatedCut S).1 :=
  (h.after ho).kappa'_lt (approximates_exactQuery P) (correct_of_out hS)

/-- Items 3 and 4. -/
theorem sampling : Sampling U P c q G χ (pairOf P.Θ q χ G) where
  data := ⟨by rw [pairOf, ← pow_succ, pow_zero, mul_one], (h.after ho).pair⟩
  metric ξ := ⟨rfl, (pairOf P.Θ q χ G).pull_g ξ⟩
  test _ passed v p hp := by
    exact_mod_cast (le_supFun ((L U _).compact v) _ hp).trans ((h.after ho).supFun_circ_le passed v)
  form ξ mem passed H out := by
    have correct := base_sure (finrank_EN 0) _ h.six_le _ out
    obtain ⟨⟨-, -, chi_le, -⟩, maj, bound⟩ := (h.after ho).form (approximates_exactQuery P) mem passed correct
    refine ⟨by rwa [← pow_succ], maj.integral, fun J => (Test.plain_correct ..).sure_bind ?_⟩
    rw [ite_eq_left (by simpa using correct)]
    exact .step_bind ((MForm.plain_normalText ..).sure_bind (.pure ⟨_, rfl, maj.normalize bound⟩))
  compare := by
    refine ⟨by simpa [kk', pairOf, pow_succ] using (h.after ho).kk'_mem.2,
      (TotLe.refl q).add (smul_totLe_iff.2 fun v => ?_)⟩
    rw [Matrix.map_smul_ringHom, map_ratCast, map_sqf]
    refine smul_le_smul_of_nonneg_right (Rat.cast_le.2 ?_) (posSemidef_sqf _).nonneg
    logs [P.one_le]
  rare hH := by
    refine ⟨(h.after ho).pair.Φ_pos, ?_⟩
    refine le_trans (PMF.pr_mono _ fun ξ ⟨S, hS⟩ => ?_) ((h.after ho).pr_hasLine fun Y hY => ?_)
    · exact ⟨_, (h.kappa'_lt ho hS).imp_right le_of_lt⟩
    obtain ⟨w, hw, rfl⟩ := exists_isPrimitive Y hY
    have v := onePlace
    rw [hw.line_eq, deg_span Rank2.numbers.1 _ hw.1 v, h.sqAt_H' ho]
    linarith [log_nonneg (show (1 : ℝ) ≤ tr (w ⬝ᵥ formH P q χ *ᵥ w) from mod_cast hH w hw.mem hw.1)]

omit ho in
/-- Example 18.4, by Proposition 22.11. -/
theorem descentStep : DescentStep U P c cs where
  out := by
    let : Under 0 (SST ((2 * j) • ω 2 1)) (Fin 2) := .of U
    refine .answer (ans' := ⊤) (fun _ _ _ => trivial)
      ((h.stepIn.descentStep_sure h.valid h.large (approximates_exactQuery P)).of_top.mono ?_)
    rintro (c' | S) ho
    exacts [⟨ho.1, ho.2.2⟩, ⟨ho.1, by exact_mod_cast ho.2⟩]
  ends := by
    have h6 := h.six_le
    have exact := approximates_exactQuery P
    let : Under 0 (SST ((2 * j) • ω 2 1)) (Fin 2) := .of U
    refine .of_events ?_
    obtain ⟨n, hn⟩ := exists_events_le P
    have asks : Asks (gauss.ans.add (correct P.a₀))
        ((objects U j).descentStep (under := .of U) P P.exactQuery (onAlpha cs) c)
        (Sum.elim ⊤ (· ∈ Set.range P.exactQuery)) :=
      (h.stepIn.descentStep_asks h.valid h.large (fun t _ => Set.mem_range_self t)
        (Input.dimLe_of inRange h.le)).of_top.mono fun | .inl _ => fun _ => trivial | .inr _ => id
    have answered := wp_answer_le (f := 0) asks (fun q _ => (base_sure (finrank_EN 0) q h6).of_top)
      fun q ⟨t, e⟩ => e ▸ hn t
    refine (answered.trans (h.stepIn.descentStep_wp h.valid h.large exact (x := 1 + _)
      fun | .inl _ => le_self_add | .inr _ => le_rfl)).trans_lt ?_
    finiteness
  numbers := ⟨by simpa [expOmega] using (h.stepIn.numbers h.valid h.large).root,
    fun a ha he h2 => (h.stepIn.numbers h.valid h.large).rho _ (evenPart_ne_bot ha he (by omega))⟩
  psi₀ := eq_psi₀_iff U j
  items := fun (_, _, _) ho => ⟨h.functional ho, h.quadric ho, h.sampling ho⟩
  plane t := ⟨exists_isShortest P t, fun _ hb => plane hb⟩

end StepInput

end

/-! ## Short vectors in an improvement step in rank two over `ℤ` (Example 18.5); its hypotheses can be met -/

private theorem under_pw {m : ℕ} (hm : 0 < m) {w : Fin 2 → EN 0} (hw : w ≠ 0) :
    Maps.underLine one_le_two (.span (EN 0) {pw m w}) = .span (EN 0) {w} := by
  obtain ⟨_, γ, hγ, e⟩ := Matrix.exists_isUnit_col (x := fun _ : Fin 1 => w) (.of_subsingleton 0 hw)
  have flag : ssVal (row m) γ = pw m w := by rw [ssVal_row two_pos, show γ.col ⟨0, two_pos⟩ = w from e 0]
  rw [Maps.underLine_span one_le_two (pw_ne_zero two_pos hw), ← flag, ← one_smul (EN 0) (ssVal _ γ),
    Maps.under_smul_ssVal hm one_pos one_le_two one_ne_zero hγ, funext e, Set.range_const]

/-- `(ℤ w)^(⊗ m) = ℤ w^(⊗ m)`. -/
private theorem powSpan_span_singleton (m : ℕ) (w : Fin 2 → EN 0) :
    tensorPowerSpan (.span (𝓞 (EN 0)) {w}) m = .span (𝓞 (EN 0)) {fun f : Fin m → Fin 2 => ∏ i, w (f i)} := by
  refine (tensorSpanOfFamily_span fun _ => {w}).trans
    (congrArg (Submodule.span _) (Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, fun _ => rfl, rfl⟩, ?_⟩))
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg tensorOfFamily (funext hx)

/-- The last assertion of Theorem 21.2 (c) for `g = 1` and `W = ℤ w`: the line `L_m ∩ ℚ y` is `ℤ w^(⊗ m)`. -/
private theorem line_eq_pw {U : LatData (EN 0) (Fin 2)} {m : ℕ} {y : SST (row m) → EN 0} {w : Fin 2 → EN 0}
    (hw : IsPrimitive U.lat w)
    (e : ((weylLattice (row m) U.lat).line (yM _ (EN 0) *ᵥ y)).1 = flagLine (row m) fun _ => U.lat.line w) :
    ((L U m).toHermitianLattice.line y).1 = .span (𝓞 (EN 0)) {pw m w} := by
  ext x
  have in_words : x ∈ ((L U m).toHermitianLattice.line y).1 ↔
      yM _ (EN 0) *ᵥ x ∈ ((weylLattice (row m) U.lat).line (yM _ (EN 0) *ᵥ y)).1 := by
    rw [LatData.weylN_toLat, LatData.lat_weyl]
    refine and_congr_right' (Submodule.mem_span_singleton.trans
      (.trans (exists_congr fun a => ?_) Submodule.mem_span_singleton.symm))
    rw [← mulVec_smul]
    exact yMat_injective.eq_iff.symm
  rw [in_words, e, flagLine, mem_wordMod_row two_pos, hw.line_eq, powSpan_span_singleton, mem_span_singleton,
    mem_span_singleton]
  refine exists_congr fun n => ?_
  rw [← yMat_injective.eq_iff, ← (letters two_pos m).surjective.injective_comp_right.eq_iff, mulVec_smul]
  exact iff_of_eq (congrArg _ (funext fun f => congrArg (n • ·) (yM_mulVec_pw two_pos w f).symm))

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

namespace StepInput

variable {U : LatData (EN 0) (Fin 2)} {P : Par} {j : ℕ} {c : MForm (EN 0) (SST (row (2 * j)))}
  {cs : Forms} {η : ℚ} {M : ℕ} (h : StepInput U P c cs η M)
  {q G : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0)} {χ y : SST (row (2 * j)) → EN 0}
  (ho : (quadText U P c cs).Out ⊤ (q, χ, G))

include h ho

/-- The argument of Example 18.5, for any `y ∈ Σ` and the largest number `a ≥ 1` with `z = R_a(y ⊗ y) ≠ 0`. -/
private theorem largest (hy : y ∈ (L U (2 * j)).carrierModule) {a : ℕ} (ha : a ≤ 2 * j) {z : SST (nu (2 * j) a) → EN 0}
    (h1 : 1 ≤ a) (hz : z = R (EN 0) ha *ᵥ tensorOfTwo y y) (h0 : z ≠ 0)
    (hmax : ∀ b (hb : b ≤ 2 * j), a < b → R (EN 0) hb *ᵥ tensorOfTwo y y = 0) :
    Largest U P cs ha z (tr (z ⬝ᵥ (cs (nu (2 * j) a)).φ *ᵥ z)) (tr (y ⬝ᵥ (L U (2 * j)).T *ᵥ y))
      (tr (y ⬝ᵥ formK P q χ *ᵥ y)) (tr (y ⬝ᵥ formH P q χ *ᵥ y)) := by
  have v := onePlace
  have he : Even a := Nat.not_odd_iff_even.1 fun ho =>
    h0 (hz ▸ ssR_tensorOfTwo_of_odd inRange ((size_part ha).symm ▸ ho) y)
  have h2 : 2 ≤ a := Nat.le_of_dvd h1 he.two_dvd
  have ne_bot := evenPart_ne_bot ha he (by omega)
  have top (β) (hβ : evenPart ha he < β) : (objects U j).R β *ᵥ tensorOfTwo y y = 0 := by
    obtain ⟨b, hb, _, rfl⟩ := exists_evenPart β
    exact hmax b hb ((part_lt_part ha hb).1 hβ)
  have mem : z ∈ (Sigma U (2 * j) a).carrierModule := by
    have := h.valid.integral (evenPart ha he) y 1 1 (by rwa [one_smul]) (by rwa [one_smul]) top
    rw [mul_one, one_smul] at this
    exact hz ▸ this
  have maj := h.pieces a he h2 ha
  have pos := (maj.integral.totPos v).dotProduct_mulVec_pos (mt (atPlace_eq_zero v).1 h0)
  have sqrt_le : √(v (z ⬝ᵥ (cs (nu (2 * j) a)).φ *ᵥ z)) ≤
      eps (2 * j) a * √(cs (nu (2 * j) a)).s * v (y ⬝ᵥ (L U (2 * j)).T *ᵥ y) := by
    subst hz
    refine h.valid.sqrt_le (α := evenPart ha he) maj v fun u => ?_
    have map_eq : (formOf (R (EN 0) ha) u).map v = formOf (R ℝ ha) (atPlace v u) :=
      (formOf_map ..).trans (congrArg (formOf · _) (ssR_map v (part ha).R))
    exact (congrArg (NormLe _ · _) map_eq).mpr (normLe_formOf_R U (by omega) ha he v (atPlace v u))
  have le_K : rho U P cs ha he * v (y ⬝ᵥ (L U (2 * j)).T *ᵥ y) ≤ v (y ⬝ᵥ formK P q χ *ᵥ y) :=
    (h.le_formK ho).2 _ _ ne_bot top v
  have K_le := quad_mono ((h.sampling ho).compare.2 v) (atPlace v y)
  have T_nonneg := ((L U (2 * j)).totPos v).posSemidef.dotProduct_mulVec_nonneg (atPlace v y)
  have rho_pos := (h.descentStep.numbers.2 a ha he h2).pos
  have le_rho : eps (2 * j) a * √(cs (nu (2 * j) a)).s ≤ rho U P cs ha he :=
    ((h.stepIn.numbers h.valid h.large).le_rho h.valid h.large ne_bot :)
  simp only [quad_apply, star_trivial, ← map_form] at pos K_le T_nonneg
  obtain ⟨n, hn⟩ := isIntegral_iff.1 (maj.integral.val z mem z mem)
  have n_pos : 0 < n := by simpa [hn] using pos
  simp only [place_eq_tr (finrank_EN 0) v] at pos sqrt_le le_K K_le T_nonneg
  have integer : tr (z ⬝ᵥ (cs (nu (2 * j) a)).φ *ᵥ z) = n := (congrArg tr hn).trans (tr_intCast n)
  generalize tr (z ⬝ᵥ (cs (nu (2 * j) a)).φ *ᵥ z) = x at integer pos sqrt_le ⊢
  generalize tr (y ⬝ᵥ (L U (2 * j)).T *ᵥ y) = T at sqrt_le le_K T_nonneg ⊢
  generalize tr (y ⬝ᵥ formK P q χ *ᵥ y) = K at le_K K_le ⊢
  generalize tr (y ⬝ᵥ formH P q χ *ᵥ y) = H' at K_le ⊢
  have norm : x ≤ eps (2 * j) a * √(cs (nu (2 * j) a)).s * √x * T :=
    calc (x : ℝ) = √x * √x := (mul_self_sqrt pos.le).symm
      _ ≤ eps (2 * j) a * √(cs (nu (2 * j) a)).s * T * √x := mul_le_mul_of_nonneg_right sqrt_le (sqrt_nonneg _)
      _ = _ := mul_right_comm ..
  have le_sq : (x : ℝ) ≤ (rho U P cs ha he * T) ^ 2 :=
    (sqrt_le_iff.1 (sqrt_le.trans (mul_le_mul_of_nonneg_right le_rho T_nonneg))).2
  have sq_le : (rho U P cs ha he * T : ℝ) ^ 2 ≤ H' ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg rho_pos.le T_nonneg) (le_K.trans K_le) 2
  exact
    { even := he
      mem
      integer := ⟨n, n_pos, integer⟩
      norm
      forms := ⟨mod_cast le_K, mod_cast K_le⟩
      squares := ⟨by exact_mod_cast le_sq, by exact_mod_cast sq_le⟩ }

variable (hy : IsPrimitive (L U (2 * j)).toHermitianLattice y) (hH : tr (y ⬝ᵥ formH P q χ *ᵥ y) < 1)
include hy hH

/-- The line `ℤ y_0` has positive degree for `H'`. -/
private theorem deg_pos : 0 < (h.after ho).H'.degree ((L U (2 * j)).line y).1 := by
  have v := onePlace
  have := log_neg ((h.after ho).H'.squaredNormAt_pos v hy.1) ((h.sqAt_H' ho v y).trans_lt (mod_cast hH))
  rw [hy.line_eq, deg_span Rank2.numbers.1 _ hy.1 v]
  linarith

/-- Example 18.5: `R_a(y_0 ⊗ y_0) = 0` for all `a ≥ 1`. Otherwise the largest `a` with `z = R_a(y_0 ⊗ y_0) ≠ 0` gives a
positive integer `φ_a(z, z) ≤ H'(y_0, y_0)² < 1`. -/
private theorem R_eq_zero {a : ℕ} (ha : a ≤ 2 * j) (h1 : 1 ≤ a) : R (EN 0) ha *ᵥ tensorOfTwo y y = 0 := by
  have v := onePlace
  have nonneg : 0 ≤ tr (y ⬝ᵥ formH P q χ *ᵥ y) :=
    mod_cast ((h.after ho).H'.squaredNormAt_nonneg v y).trans_eq (h.sqAt_H' ho v y)
  induction hk : 2 * j - a using Nat.strong_induction_on generalizing a with | _ k ih => ?_
  by_contra h0
  have chain := h.largest ho hy.mem ha h1 rfl h0 fun b hb hab => ih _ (by omega) hb (by omega) rfl
  obtain ⟨n, n_pos, hn⟩ := chain.integer
  have lt_one : (n : ℚ) < 1 := hn ▸ (chain.squares.1.trans chain.squares.2).trans_lt (pow_lt_one₀ nonneg hH two_ne_zero)
  exact absurd (mod_cast lt_one : n < 1) (by omega)

/-- Example 18.5, for a primitive vector `y_0 ∈ Σ` with `H'(y_0, y_0) < 1`. -/
private theorem short : Short U P c G χ (pairOf P.Θ q χ G) y where
  pure _ := h.R_eq_zero ho hy hH
  power := by
    have hj : 0 < 2 * j := by have := h.twelve_le; omega
    obtain ⟨W, -, -, hW, -, -, -, e⟩ := exists_line_eq inRange hj U.lat
      (fun e => hy.1 (yMat_injective (e.trans (mulVec_zero _).symm)))
      (tensorOfTwo_self_mem_Vsq (yMat_mulVec_mem y) fun α hα _ => by
        rw [← part_size α, ← kronecker_mulVec_tensorOfTwo, ← ssMap_mulVec_eq_zero_iff (part _).R_mem]
        exact h.R_eq_zero ho hy hH _ (Nat.pos_of_ne_zero (mt Alpha.size_eq_zero.1 hα)))
    obtain ⟨w, hw, rfl⟩ := exists_isPrimitive W hW
    have same_line := hy.line_eq.symm.trans (line_eq_pw hw e)
    obtain ⟨n, hn⟩ := mem_span_singleton.1 (same_line.le (Submodule.mem_span_singleton_self y))
    obtain ⟨n', hn'⟩ := mem_span_singleton.1 (same_line.ge (Submodule.mem_span_singleton_self _))
    have unit : n * n' = 1 :=
      smul_left_injective ℤ hy.1 (show (n * n') • y = (1 : ℤ) • y by rw [mul_smul, ← hn', ← hn, one_smul])
    refine ⟨w, hw, ?_⟩
    obtain rfl | rfl := Int.eq_one_or_neg_one_of_mul_eq_one unit <;> simp [hn]
  lines ξ hξ ht (S : Submodule _ _) hS := by
    have span_eq := span_slope (q := P.exactQuery _) (one_le_pow₀ P.one_le) (correct_of_out hS)
    obtain ⟨rank, large⟩ := h.kappa'_lt ho hS
    have contains : of ![ξ, χ] *ᵥ y ∈ (P.exactQuery ((pairOf P.Θ q χ G).t ξ)).lat.intersection S :=
      (h.after ho).map_line_le hy.1 (h.deg_pos ho hy hH) hξ ht rank large
        ⟨y, hy.line_eq.ge (Submodule.mem_span_singleton_self y), rfl⟩
    have mem_iff (z) (hz : ![z, 1] ∈ S) (x) : of ![ξ, χ] *ᵥ x ∈ S ↔ (ξ - z • χ) ⬝ᵥ x = 0 := by
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (span_eq.le hz)
      obtain rfl : b = 1 := by simpa using congrFun hb 1
      rw [span_eq, ← one_smul (EN 0) ![slope S, 1], hb]
      exact (pairOf P.Θ q χ G).f_mem_span_iff
    exact ⟨contains, ⟨_, span_eq.ge (Submodule.mem_span_singleton_self _)⟩,
      fun z hz => ⟨(mem_iff z hz y).1 contains.2, mem_iff z hz⟩⟩
  equations H reach := by
    have exact := approximates_exactQuery P
    have mem := ((h.after ho).reach_keeps (under := .of U) hy.1 (h.deg_pos ho hy hH) exact reach).1
    refine ⟨mem, fun ξ hξ ht (S : Submodule _ _) hS small => ?_⟩
    have solves := ((h.after ho).mem_line hy.1 (h.deg_pos ho hy hH) exact hξ ht (correct_of_out hS)).2
    have mem_cut : y ∈ (pairOf P.Θ q χ G).cut ((objects U j).L.data.read H) ξ (slope S) := ⟨mem, solves⟩
    exact (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 mem_cut)
      (small.trans (finrank_span_singleton hy.1).ge)).symm
  determined w hw e := by
    have hj : 0 < 2 * j := by have := h.twelve_le; omega
    refine ((h.after ho).trials_under (under := .of U) hy.1 (h.deg_pos ho hy hH) (approximates_exactQuery P)).mono ?_
    rintro (_ | S) hS
    · trivial
    have : Submodule.span (EN 0) {y} = .span (EN 0) {pw (2 * j) w} := by
      obtain rfl | rfl := e
      exacts [rfl, by rw [← Set.neg_singleton, Submodule.span_neg]]
    obtain rfl : S = .span (EN 0) {w} := hS.trans (this ▸ under_pw hj hw.1)
    exact hw.2

omit hy hH in
/-- Example 18.5. A trial draws one sample, and Gauss reduction draws none. -/
theorem shortVectors : ShortVectors U P c cs q G χ where
  largest _ hy _ ha _ := h.largest ho hy ha
  short _ := h.short ho
  samples := by
    have trials_le := (h.after ho).trials_le (under := .of U) (approximates_exactQuery P)
    rw [card_SST_row] at trials_le
    push_cast at trials_le
    have no_sample (q : Query (EN 0)) : (rankTwo 0 q).wp (gauss.fn sampCalls) 0 0 ≤ 0 :=
      (wp_mono_fn (gauss.good_top 0) le_rfl fun q' o => (base_asks q (fun _ => False) q' o).elim).trans wp_zero.le
    refine .of_wp ((wp_answer_le (ans' := correct P.a₀) (T := 0) (ok := ⊤) (by rintro (_ | _) _ <;> trivial)
      (fun q _ => (base_sure (finrank_EN 0) q h.six_le).of_top) fun q _ => no_sample q).trans ?_)
    refine (wp_loop_wald (T := 1) ⊤ trivial (fun _ _ _ _ => trivial) fun H _ => ?_).trans
      (by rw [zero_add, one_mul]; exact trials_le)
    exact (Calculus.After.trial_wp_add (under := .of U) (y := 0) (by rintro (_ | _) <;> simp [sampCalls])
      (by simp) _ H).trans_eq (add_zero 1)

end StepInput

/-- For every `U` of degree zero, every `η` and every even `m = 2 j` with `M < m ≤ D` there are data as in Example
18.4. -/
theorem exists_stepInput_of_deg {U : LatData (EN 0) (Fin 2)} (hU : U.lat.deg = 0) {η : ℚ} (h0 : 0 < η)
    (h1 : η ≤ 1) {j : ℕ} (hM : MOf 1 2 η < 2 * j) (hD : 2 * j ≤ 16 * MOf 1 2 η) :
    ∃ c cs, StepInput (j := j) U (par 0 2 η) c cs η (MOf 1 2 η) := by
  have h : ParOk (2 ^ 0, 2, η) := ⟨le_rfl, le_rfl, h0, h1⟩
  obtain ⟨_, c, hc, -⟩ := Approx.logBounds_nonempty U (row (2 * j))
  choose _ cs hcs _ using Approx.logBounds_nonempty U
  obtain ⟨n, hn⟩ :=
    pow_unbounded_of_one_lt (max (c.s : ℝ) (hypSum j (fun a => √(cs (nu (2 * j) a)).s) * (par 0 2 η).Θ ^ 22)) one_lt_two
  refine ⟨⟨c.φ, c.G, 2 ^ n⟩, cs, ⟨h0, h1, near_MOf h, par_for h, hM, hD⟩, hU,
    ⟨hc.toTraceCond.mono (fun _ => le_rfl) (mod_cast ((le_max_left ..).trans hn.le : (c.s : ℝ) ≤ 2 ^ n)), hc.integral⟩,
    ⟨n, by simp⟩, fun a _ _ _ => hcs _, (le_div_iff₀ (by positivity)).2 ?_⟩
  exact_mod_cast (le_max_right ..).trans hn.le

/-- The text before Example 18.2, and Examples 18.4 and 18.5; for every input the algorithm of items 1 and 2 of Example
18.4 has an output. -/
theorem stepExamples {U : LatData (EN 0) (Fin 2)} (hU : U.lat.deg = 0) : StepExamples U where
  large _ _ _ _ h := h.pow_le.2.2
  step _ _ _ _ _ _ h :=
    have ⟨o, ho⟩ := Alg.exists_out nonempty_gauss (ne_top_of_le_ne_top (by finiteness)
      (h.stepIn.quadric_wp h.valid h.large (τ := 1) (x := 1) (p := 1) fun _ => le_rfl))
    ⟨h.descentStep, ⟨o, ho.mono fun _ _ _ => trivial⟩, fun (_, _, _) ho => h.shortVectors ho⟩
  inputs _ _ h0 h1 := exists_stepInput_of_deg hU h0 h1

end QL.Rank2
