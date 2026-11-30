/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sharp.Circuit.Decoder
import QL.P01.Sharp.Circuit.Numbers
import QL.Poly.Tactic.Enc.Derive
import QL.Quantum.Staged.Long.CTrial
import QL.P01.Sampler.Sizes
import QL.P01.Sharp.Circuit.Bridge
import QL.P01.Sampler.Dual
import QL.Num.Logs.Basic
import QL.P01.Sharp.Circuit.Trusted
public import QLStatement.P01.Ideals
import QL.Quantum.Staged.Long.Held
public import QL.P01.Part1Summands
public import QL.LinAlg.Matrix.Inverse

/-! # Theorem 38.3 (b), (d); the data of Theorem 38.3 (c) and Corollary 38.4 (b) -/

public section

namespace QL.Sharp

open Matrix Crypto QL.Ket QL.Regev QL.Pair QL.Ball QL.Decoder QL.Sampler
open Iso (IsDualInput IsSharpInput bigR)

section
variable {m : ℕ}

/-- `(k m)^(lg R)` -/
noncomputable abbrev leadAt (k m : ℕ) (R : ℚ) : ℝ := ((k * m : ℕ) : ℝ) ^ Real.logb 2 R

variable {G X : Matrix (Fin m) (Fin m) ℤ} {Rsq ε τ : ℚ} {Sg : Matrix (Fin m) (Fin m) ℚ} {c : Fin m → ℚ}

theorem kForm_le : kForm G ≤ m + 1 := Nat.succ_le_succ ((rankTwo_le_card G).trans_eq (Fintype.card_fin m))

/-- PAPER. Table 31.1, caption, and the proof of Corollary 38.4 (the third row): the Gram matrix of `2b` vanishes modulo
`2`; so `k = 1`. -/
theorem kForm_two_smul : kForm ((2 : ℤ) • G) = 1 := congrArg (· + 1) (rankTwo_two_mul_smul 1 G)

theorem _root_.QL.Iso.IsDualInput.isSharpInput {q : UnitsQuery} (h : IsDualInput q) (slack : 0 ≤ τ ∧ τ ≤ 1 / 2) {Sg c}
    (wide : IntLat.IsWideFor q.G Sg q.ε ((1 - τ : ℚ) * √(8 * Real.pi))) :
    IsSharpInput (kForm q.G) τ q.R q.ε (.of q.G q.W Sg c) :=
  ⟨h.rank, ⟨le_rfl, kForm_le⟩, h.form, ⟨h.one_le, h.le⟩, h.frame, h.eps, slack, (WideInput.of_Sg h.form).symm ▸ wide⟩

/-! ## Numbers -/

/-- Proof of Theorem 38.3: `R ≤ 144 m²`, with equality for `R₁ = 12 m`. -/
theorem bigR_le (hm : 1 ≤ m) (hR : Rsq ≤ (12 * m) ^ 2) :
    bigR m τ Rsq ≤ 144 * m ^ 2 ∧ bigR m τ ((12 * m) ^ 2) = 144 * m ^ 2 := by
  have : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h : (if τ = 0 then 10 * m else min (1 / τ) (10 * m) : ℚ) ≤ (12 * m) ^ 2 :=
    le_trans (b := 10 * (m : ℚ)) (by split_ifs <;> simp) (by nlinarith)
  exact ⟨(max_le hR h).trans_eq (by ring), (max_eq_left h).trans (by ring)⟩

/-- PAPER. Section 31.3: `R = (12 m)²` in the list decoder up to distance `1/2` for `R₁ = 12 m`. -/
theorem radius_half (hm : 1 ≤ m) : radius (1 / 2) ((12 * m) ^ 2) = (12 * m) ^ 2 := by
  have : (1 : ℚ) ≤ m := by exact_mod_cast hm
  exact max_eq_left (by nlinarith)

/-- The proof of Proposition 38.2 (a): `q = ⌈48 m^(3/2)⌉` for `τ = 1/2` and `R₁ = 12 m`. -/
theorem listDen_half (hm : 1 ≤ m) : listDen m (1 / 2) ((12 * m) ^ 2) = ⌈48 * (m : ℝ) ^ (3 / 2 : ℝ)⌉₊ := by
  rw [← den_eq_ceil hm, listDen,
    show (4 * m * (12 * m) ^ 2 / (1 / 2) ^ 2 : ℚ) = (48 ^ 2 * m ^ 3 : ℕ) by push_cast; ring,
    sqrtUp_eq, Nat.ceil_natCast, den]

/-- The proof of Theorem 38.3 (b): `q ≤ C m^(5/2)`. -/
theorem listDen_le_rpow (hm : 1 ≤ m) (h₀ : 1 / (10 * m) ≤ τ) (h₂ : Rsq ≤ (12 * m) ^ 2) :
    listDen m τ Rsq ≤ 240 * (m : ℝ) ^ (5 / 2 : ℝ) + 1 := by
  have pos : (0 : ℚ) < 1 / (10 * m) := by positivity
  have ⟨q_pos, big⟩ := (isLeast_listDen m pos ((12 * m) ^ 2)).1
  have le : listDen m τ Rsq ≤ listDen m (1 / (10 * m)) ((12 * m) ^ 2) :=
    (isLeast_listDen m (pos.trans_le h₀) Rsq).2 ⟨q_pos, le_trans (by gcongr) (big.trans (by gcongr))⟩
  rw [listDen_eq_ceil hm] at le
  exact (Nat.cast_le.2 le).trans (Nat.ceil_lt_add_one (by positivity)).le

/-- The numbers `q` are polynomial. -/
theorem listDen_le_cube (hm : 1 ≤ m) (h₀ : 1 / (10 * m) ≤ τ) (h₂ : Rsq ≤ (12 * m) ^ 2) :
    listDen m τ Rsq ≤ 241 * m ^ 3 := by
  logs [listDen_le_rpow hm h₀ h₂, (m : ℝ) ^ (5 / 2 : ℝ) ≤ m ^ 3, 1 ≤ m ^ 3]

private theorem radius_max (hm : 1 ≤ m) (h₀ : 0 ≤ τ) : radius (max τ (1 / (10 * m))) Rsq = bigR m τ Rsq := by
  have h : (0 : ℚ) < 1 / (10 * m) := by positivity
  rw [radius, bigR]
  congr 1
  split_ifs with e
  · rw [e, max_eq_right h.le, one_div_one_div]
  · rcases le_total τ (1 / (10 * m)) with l | l
    · rw [max_eq_right l, one_div_one_div, min_eq_right ((le_one_div (h₀.lt_of_ne' e) (by positivity)).1 l)]
    · rw [max_eq_left l, min_eq_left ((one_div_le (by positivity) (h₀.lt_of_ne' e)).1 l)]

theorem leadAt_mono {k : ℕ} {R R' : ℚ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hR : 1 ≤ R) (le : R ≤ R') :
    leadAt k m R ≤ leadAt k m R' := by logs [leadAt]

/-- The last line of the proof of Theorem 38.3: for `R₁ = 12 m` and `τ = 0` we have `R = R₁² = 144 m²`, and
`T_(k,R) ≤ T_k` up to a polynomial factor. -/
theorem leadAt_bigR_zero_le {k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hk' : k ≤ m + 1) :
    leadAt k m (bigR m 0 ((12 * m) ^ 2)) ≤ ((m + 2) ^ 24 : ℕ) * Iso.T 0 k m 1 := by
  have := rpow_lg_mul_le_T (C := 0) hm hk hk' (m.le_add_right 2) (Nat.le_add_left ..) (R := 144 * m ^ 2)
    (by positivity) le_rfl
  rw [T_eq_mul, pow_zero, mul_one, mul_comm (Iso.T ..)] at this
  rw [(bigR_le hm le_rfl).2, leadAt]
  exact_mod_cast this

/-- If the output of the decoder up to distance `1` is cut down to `b(z, z) ≤ (1 - τ)²`, it lists `ℰ_τ(t)`. -/
private theorem lists_filter {μ : PMF (List (Fin m → ℚ))} {t : Fin m → ℚ} {δ : ℝ} (H : Lists μ (errors G 1 t) δ)
    (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1 / 2) :
    Lists (μ.map (retain G (1 - τ))) (errors G (1 - τ) t) δ := by
  unfold retain passing
  have e (z) : z ∈ errors G (1 - τ) t ↔ z ∈ errors G 1 t ∧ quad (ratM G) z ≤ (1 - τ) ^ 2 :=
    ⟨fun hz => ⟨⟨hz.1, hz.2.trans (by nlinarith)⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  refine ⟨?_, ?_, H.all.trans (.trans (PMF.pr_mono _ fun l hl => ?_) (PMF.pr_map ..).ge)⟩
  · rw [PMF.support_map]
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨(H.sorted l hl).1.filter _, (H.sorted l hl).2.filter _⟩
  · rw [PMF.support_map]
    rintro _ ⟨l, hl, rfl⟩ z hz
    exact (e z).2 ((List.mem_filter.1 hz).imp (H.subset l hl z) of_decide_eq_true)
  · exact fun z => by rw [List.mem_filter, e, hl z, decide_eq_true_iff]

/-! ## Corollary 38.4: the form `2b`, the set `(χ_i/2)`, the operator `Σ/2`, the point `c/2`. The products of `χ_i/2`
and `y'` with the basis for `2b` are those of `χ_i` and `y = 2 y'` for `b` -/

/-- (Width for radius `1/√2`). -/
abbrev HalfCond {ι : Type} [Fintype ι] [DecidableEq ι] (Sg : Matrix ι ι ℝ) (ε : ℝ) : Prop :=
  TraceCond Sg ε √(4 * Real.pi)

/-- PAPER. Proof of Corollary 38.4: the dual lattice for `2 b` is half the dual lattice for `b`. -/
theorem mem_sharp_two_smul {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L : Submodule ℤ (ι → ℚ)} {y} :
    y ∈ Pair.sharp ((2 : ℚ) • S) L ↔ ∃ x ∈ Pair.sharp S L, y = (1 / 2 : ℚ) • x := by
  have doubled : y ∈ Pair.sharp ((2 : ℚ) • S) L ↔ (2 : ℚ) • y ∈ Pair.sharp S L := by
    simp [Pair.mem_sharp, bilin_apply]
  exact doubled.trans ⟨fun h => ⟨_, h, by simp [smul_smul]⟩, by rintro ⟨x, h, rfl⟩; simpa [smul_smul]⟩

private theorem ratM_double : ratM ((2 : ℤ) • G) = (2 : ℚ) • ratM G := Matrix.map_smul_ringHom ..

/-- With respect to `2b` the set `(χ_i/2)` lies in the dual lattice `Λ♯/2` and has norm at most `12 m`. -/
theorem isDualInput_double (hm : 1 ≤ m) (hG : Matrix.PosDef G) (hX : IsShortDual G X ((12 * m) ^ 2))
    (eps : SmallEps ε) :
    IsDualInput ⟨m, (2 : ℤ) • G, X, (12 * m) ^ 2, ε⟩ := by
  have hm' : (1 : ℚ) ≤ m := Nat.one_le_cast.2 hm
  have form : Matrix.PosDef ((2 : ℤ) • G) := isForm_smul hG two_pos
  have short : IsShortDual ((2 : ℤ) • G) X ((12 * m) ^ 2) := ⟨hX.det_ne, fun i => (dualSq_smul two_pos _).trans_le
    ((div_le_div_of_nonneg_right (hX.short i) (by positivity)).trans (div_le_self (by positivity) (by norm_num)))⟩
  have half i : dualRows ((2 : ℤ) • G) X i = (1 / 2 : ℚ) • dualRows G X i := by
    rw [dualRows, dualRows, ratM_double, Matrix.inv_smul_of_ne two_ne_zero, smul_mulVec, one_div]
  have mem i : dualRows ((2 : ℤ) • G) X i ∈ Pair.sharp (ratM ((2 : ℤ) • G)) (integerVectors _) := by
    rw [ratM_double]
    exact mem_sharp_two_smul.2 ⟨_, ((hX.isGsDual hG).isFrame hG).mem i, half i⟩
  exact ⟨hm, form, by nlinarith, le_rfl, { (short.isGsDual form).isFrame form with mem }, eps⟩

private theorem double_mul_half : ratM ((2 : ℤ) • G) * ((1 / 2 : ℚ) • Sg) = ratM G * Sg := by
  rw [ratM_double, smul_mul_smul_comm, mul_one_div_cancel two_ne_zero, one_smul]

theorem posDef_double (hS : (ratM G * Sg).PosDef) : (ratM ((2 : ℤ) • G) * ((1 / 2 : ℚ) • Sg)).PosDef := by
  rwa [double_mul_half]

/-- (Width for radius `1 - τ`) for `Σ/2` and `τ = 0` is (Width for radius `1/√2`). -/
theorem traceCond_half_iff :
    TraceCond (((1 / 2 : ℚ) • Sg).map (↑)) ε ((1 - 0 : ℚ) * √(8 * Real.pi)) ↔ HalfCond (Sg.map (↑)) ε := by
  have sp := spectrum.unit_smul_eq_smul (Sg.map (Rat.cast : ℚ → ℝ))⁻¹ (Units.mk0 (2 : ℝ) two_ne_zero)
  simp only [Units.smul_def, Units.val_mk0] at sp
  rw [HalfCond, TraceCond, TraceCond,
    show ((1 / 2 : ℚ) • Sg).map (Rat.cast : ℚ → ℝ) = (2⁻¹ : ℝ) • Sg.map (↑) by ext; simp,
    Matrix.inv_smul_of_ne (by norm_num), inv_inv, trace_smul, sp, Real.sSup_smul_of_nonneg zero_le_two,
    show 8 * Real.pi = 2 * (4 * Real.pi) by ring, smul_eq_mul, smul_eq_mul, mul_left_comm, sub_zero, Rat.cast_one,
    one_mul]
  simp only [Real.sqrt_mul zero_le_two, ← mul_add]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- With respect to `2b` the dual of `Λ` is `Λ♯/2`; for `y = 2 y'` we have `2b(y', e_i) = b(y, e_i)` and `2b(y' - c/2,
2 Σ⁻¹ (y' - c/2)) = b(y - c, Σ⁻¹ (y - c))`. -/
theorem gaussInts_double (hG : Matrix.PosDef G) (hS : (ratM G * Sg).PosDef) :
    gaussInts ((2 : ℤ) • G) ((1 / 2 : ℚ) • Sg) ((1 / 2 : ℚ) • c) = gaussInts G Sg c := by
  have half : (realM G * (2⁻¹ : ℝ) • Sg.map Rat.cast).PosDef := by
    simpa [cast_mul] using (Matrix.posDef_map_ratCast_iff.2 hS).smul (inv_pos.2 two_pos)
  have double := map_shrink_symm (posDef_realM hG) half two_pos ((2⁻¹ : ℝ) • fun i => (c i : ℝ))
  rw [smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero] at double
  rw [gaussInts, gaussInts, show realM ((2 : ℤ) • G) = (2 : ℝ) • realM G by ext; simp [two_smul, two_mul],
    show ((1 / 2 : ℚ) • Sg).map (Rat.cast : ℚ → ℝ) = (2⁻¹ : ℝ) • Sg.map (↑) by ext; simp,
    show (fun i => (((1 / 2 : ℚ) • c) i : ℝ)) = (2⁻¹ : ℝ) • fun i => (c i : ℝ) by ext; simp, ← double, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  rw [Function.comp, ← ints_shrink two_ne_zero ((shrink _).symm y), Equiv.apply_symm_apply]

end

theorem un_kForm {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hm : PolyU Γ m) (hG : Poly Γ G) :
    PolyU Γ fun i => kForm (G i) :=
  .of_le (poly_rankTwo hm hG).nat_succ hm.un_succ fun _ => kForm_le

theorem poly_bigR {Γ : Ctx} {m : Γ.ι → ℕ} {τ Rsq : Γ.ι → ℚ} (hm : PolyU Γ m) (hτ : Poly Γ τ) (hR : Poly Γ Rsq) :
    Poly Γ fun i => bigR (m i) (τ i) (Rsq i) := by poly [bigR]

theorem poly_halves {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {Sg : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {c : ∀ i, Fin (m i) → ℚ} (hG : Poly Γ G) (hS : Poly Γ Sg)
    (hc : Poly Γ c) :
    Poly Γ (fun i => (2 : ℤ) • G i) ∧ Poly Γ (fun i => (1 / 2 : ℚ) • Sg i) ∧ Poly Γ fun i => (1 / 2 : ℚ) • c i :=
  ⟨hG.matrix_smul ((Poly.const 2).int_mul .var), hS.matrix_smul ((Poly.const (1 / 2)).rat_mul .var),
    hc.pi_smul ((Poly.const (1 / 2)).rat_mul .var)⟩

/-! ## Parts (b) and (c) -/

/-- The range of `k`, `ε`, `τ` and `R₁²` in Theorem 38.3. -/
structure DualRange (m k : ℕ) (ε τ Rsq : ℚ) : Prop where
  eps : 0 < ε
  radius : 1 ≤ Rsq ∧ Rsq ≤ (12 * m) ^ 2
  slack : 0 ≤ τ ∧ τ ≤ 1 / 2
  two : 1 ≤ k ∧ k ≤ m + 1

/-- The range of the parameters of `𝒞₀` in Theorem 38.3 (b). -/
structure BallRange (m β k : ℕ) (ε τ Rsq : ℚ) : Prop extends DualRange m k ε τ Rsq where
  rank : 1 ≤ m ∧ m ≤ β
  bits : leafCount τ ≤ β

section
variable [Extra] {Q : QCtx} (hQ : Q.Fine) {m β k : Q.par.ι → ℕ} {ε τ Rsq : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (hβ : PolyU Q.par β) (hk : PolyU Q.par k) (hε : Poly Q.par ε) (hτ : Poly Q.par τ) (hR : Poly Q.par Rsq)
  {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ} (hG : Poly Q.all G)
  (hW : Poly Q.all W) (ht : Poly Q.all t) (h : ∀ j, Input (β (Q.π j)) (k (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j))
  (range : ∀ i, BallRange (m i) (β i) (k i) (ε i) (τ i) (Rsq i)) [Four.Sixteenth]

variable (Q m β k ε τ Rsq G W t) in
/-- `𝒞₀` has size at most `N poly(β)` and polynomial space, and it lists `ℰ_τ(t)`. -/
abbrev BallSpec (N : Q.par.ι → ℕ) : Prop :=
  CTrial Q N (fun _ => 0) (fun j =>
    ballDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j)) ∧
  ∀ j, Listing (ballDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j))
    (errors (G j) (1 - τ (Q.π j)) (t j)) (ε (Q.π j))

include hQ hm hβ hk hε hτ hR hG hW ht h range

variable [Four.Sixteenth.Ok]

/-- For `τ ≥ 1/(10 m)` the circuit `𝒞₀` is that of Proposition 38.1 (a), and `q` is polynomial. -/
private theorem ballSpec_of_le [Extra.Had] (le : ∀ i, 1 / (10 * m i) ≤ τ i) :
    BallSpec Q m β k ε τ Rsq G W t fun i => szNext (k i) (m i) (bigR (m i) (τ i) (Rsq i)) := by
  have hq : PBd Q.par fun i => 241 * m i ^ 3 := by poly
  have few i := listDen_le_cube (range i).rank.1 (le i) (range i).radius.2
  obtain ⟨row, lists⟩ := prop_listDecoder hQ hm hβ hk hε hτ hR hG hW ht h (range · |>.eps) fun i =>
    ⟨(slack_oneBits (range i).rank.1 (range i).rank.2).pos.trans_le (le i), (range i).slack.2, (range i).bits⟩
  have circ := row.gather ((hq.of_le few).mul (un_listWidth hm hε hτ hR).bd) (fun _ _ => length_of_listTrial)
    fun _ => keepsPlaces_listTrial
  simp only [BallSpec, ballDecoder, le, ite_true]
  refine ⟨(circ.absorb hq fun i => ?_).absorbSpace (.const 0) hq fun i => (few i).trans_eq (mul_one _).symm,
    fun j => (lists j).1⟩
  rw [← radius_max (range i).rank.1 (range i).slack.1, max_eq_left (le i)]
  exact Nat.mul_le_mul (few i) (Nat.le_succ _)

/-- For `τ < 1/(10 m)` it is that of Proposition 38.1 (b), followed by a filter. -/
private theorem ballSpec_of_lt [Extra.Had] (lt : ∀ i, ¬1 / (10 * m i) ≤ τ i) :
    BallSpec Q m β k ε τ Rsq G W t fun i => szNext (k i) (m i) (bigR (m i) (τ i) (Rsq i)) := by
  have hq : PBd Q.par fun i => 241 * m i ^ 3 := by poly
  have hn : PBd Q.par fun i => (2 * m i + 1) * (241 * m i ^ 3) := by poly
  have few i := listDen_le_cube (range i).rank.1 le_rfl (range i).radius.2
  obtain ⟨row, lists⟩ := prop_oneDecoder hQ hm hβ hk hε hR hG hW ht h (range · |>.eps) (range · |>.rank)
  have circ := row.gather (pbd_onePlaces hm hε hR (hq.of_le few)) (fun _ _ => length_of_oneTrial)
    fun _ => keepsPlaces_oneTrial
  simp only [BallSpec, ballDecoder, lt, ite_false]
  refine ⟨(((circ.absorb hn fun i => ?_).absorbSpace (.const 0) hq fun i => (few i).trans_eq (mul_one _).symm).map
    ?_).shown, fun j => ?_⟩
  · rw [← radius_max (range i).rank.1 (range i).slack.1, max_eq_right (not_le.1 (lt i)).le, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (few i) (Nat.le_succ _))
  · exact .retain hG.weaken (hQ.ok.poly ((Poly.const 1).rat_sub hτ)).weaken .var
  · obtain ⟨μ, law, list⟩ := lists j
    exact ⟨_, (law.map _).shown _, lists_filter list (range _).slack.1 (range _).slack.2⟩

/-- Proof of Theorem 38.3 (b): by Lemma 37.15 (a) the size of `𝒞₀` is at most `(k m)^(lg R) poly(β)`. -/
theorem ballSpec [Extra.Had] :
    BallSpec Q m β k ε τ Rsq G W t fun i => ⌊leadAt (k i) (m i) (bigR (m i) (τ i) (Rsq i))⌋₊ := by
  have test : Poly Q.par fun i => 1 / (10 * m i) ≤ τ i := by poly
  obtain ⟨circ₁, lists₁⟩ := ballSpec_of_le (hQ.extPar (fun _ => Unit) fun i _ => 1 / (10 * m i) ≤ τ i)
    (m := fun p => m p.1) (β := fun p => β p.1) (k := fun p => k p.1) (ε := fun p => ε p.1) (τ := fun p => τ p.1)
    (Rsq := fun p => Rsq p.1) hm.weaken hβ.weaken hk.weaken hε.weaken hτ.weaken hR.weaken hG.weaken hW.weaken
    ht.weaken (h ·.1) (range ·.1) (·.2.2)
  obtain ⟨circ₂, lists₂⟩ := ballSpec_of_lt (hQ.extPar (fun _ => Unit) fun i _ => ¬1 / (10 * m i) ≤ τ i)
    (m := fun p => m p.1) (β := fun p => β p.1) (k := fun p => k p.1) (ε := fun p => ε p.1) (τ := fun p => τ p.1)
    (Rsq := fun p => Rsq p.1) hm.weaken hβ.weaken hk.weaken hε.weaken hτ.weaken hR.weaken hG.weaken hW.weaken
    ht.weaken (h ·.1) (range ·.1) (·.2.2)
  have circ : CTrial Q (fun i => szNext (k i) (m i) (bigR (m i) (τ i) (Rsq i))) (fun _ => 0) fun j =>
      ballDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j) :=
    .cases hQ test (.const 0) circ₁ circ₂
  have num i : 1 ≤ k i ∧ k i ≤ 2 * m i ∧ (bigR (m i) (τ i) (Rsq i) : ℝ) ≤ (144 : ℕ) * m i ^ 2 :=
    ⟨(range i).two.1, by have := (range i).two; have := (range i).rank; omega,
      mod_cast (bigR_le (range i).rank.1 (range i).radius.2).1⟩
  have cost i : CostTwo 2 (m i) (k i) (bigR (m i) (τ i) (Rsq i)) 1 (szNext (k i) (m i) (bigR (m i) (τ i) (Rsq i))) :=
    costTwo_szNext (range i).rank.1 (range i).two.1 (le_max_of_le_left (range i).radius.1) (by simp)
  obtain ⟨size, -⟩ := CTrial.steps_two 2 144 hm.bd (.const 1) circ num cost
  exact ⟨by simpa only [leadAt, Nat.cast_mul] using size,
    fun j => (em _).elim (fun c => lists₁ ⟨j, (), c⟩) fun c => lists₂ ⟨j, (), c⟩⟩

/-- Part (b) of Theorem 38.3: a uniform circuit of size at most `(k m)^(lg R) poly(β)` and polynomial space. -/
theorem two_decoder [Extra.Had] :
    let C j := (ballDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j)).compute
      (toPoints (t j))
    CTrial Q (fun i => ⌊leadAt (k i) (m i) (bigR (m i) (τ i) (Rsq i))⌋₊) (fun _ => 0) C ∧ ∀ j,
      ∃ μ, (C j).HasLaw μ ∧ (∀ l ∈ μ.support, l.Nodup ∧ ∀ v ∈ l, v ∈ within (G j) (1 - τ (Q.π j)) (t j)) ∧
        1 - (ε (Q.π j) : ℝ) ≤ μ.prob {l | ∀ v, v ∈ l ↔ v ∈ within (G j) (1 - τ (Q.π j)) (t j)} :=
  have ⟨circ, lists⟩ := ballSpec hQ hm hβ hk hε hτ hR hG hW ht h range
  ⟨circ.compute (.toPoints ht.weaken .var), fun j =>
    have ⟨_, has, list⟩ := lists j
    ⟨_, (has.map _).shown _, list.toPoints⟩⟩

end

private theorem bits_le {k : UnaryNumber} {ε τ R : ℚ} :
    leafCount τ ≤ leafCount (k, ε, τ, R) ∧ leafCount R ≤ leafCount (k, ε, τ, R) := by
  change _ ≤ leafCount k + (leafCount ε + (leafCount τ + leafCount R)) ∧
    _ ≤ leafCount k + (leafCount ε + (leafCount τ + leafCount R))
  omega

section
variable {m β k : ℕ} {y : WideInput m} {Rsq ε τ : ℚ}

/-- The parameter `β` of `𝒞₀`, for inputs of `β₀` bits. -/
abbrev ballBits (β₀ k : ℕ) (ε τ Rsq : ℚ) : ℕ := β₀ + leafCount (UnaryNumber.mk k, ε ^ 2 / 2 ^ 8, τ, Rsq)

theorem un_ballBits {Γ : Ctx} {β₀ k : Γ.ι → ℕ} {ε τ Rsq : Γ.ι → ℚ} (hβ : PolyU Γ β₀) (hk : PolyU Γ k) (hε : Poly Γ ε)
    (hτ : Poly Γ τ) (hR : Poly Γ Rsq) : PolyU Γ fun i => ballBits (β₀ i) (k i) (ε i) (τ i) (Rsq i) :=
  have error : Poly Γ fun i => ε i ^ 2 / 2 ^ 8 := by poly
  hβ.un_add (hk.mk (error.mk (hτ.mk hR))).un_leafCount

theorem _root_.QL.Iso.IsSharpInput.input (h : IsSharpInput k τ Rsq ε y) (bits : leafCount y ≤ β) (t) :
    Input (ballBits ((wideSize m β ε).decBits β) k ε τ Rsq) k Rsq y.G y.X ((wideSize m β ε).target t) :=
  ⟨⟨h.rank, le_add_right (wideSize m β ε).le_decBits, one_pos.trans_le h.radius.1, bits_le.2.trans (Nat.le_add_left ..),
    le_add_right (WideInput.bitlen_target_le bits t), h.form, (Iso.isFrame_sharp_iff h.form).1 h.frame⟩,
    (Nat.succ_pos _).trans_le h.two.1, Nat.le_sub_one_of_lt h.two.1⟩

theorem DualRange.ballRange (h : DualRange m k ε τ Rsq) (pos : 1 ≤ m) :
    BallRange m (ballBits ((wideSize m β ε).decBits β) k ε τ Rsq) k (ε ^ 2 / 2 ^ 8) τ Rsq :=
  { h with
    eps := div_pos (pow_pos h.eps 2) (by norm_num)
    rank := ⟨pos, le_add_right (wideSize m β ε).le_decBits⟩
    bits := bits_le.1.trans (Nat.le_add_left ..) }

end

/-! ## Part (d) -/

@[instance_reducible] noncomputable instance instSigEncUnitsSig : InterfaceCode unitsSig :=
  ⟨enc, fun q => inferInstanceAs (Enc (List (Submodule ℤ (Fin q.r → ℚ))))⟩

/-- The task of part (d), for the orthogonal summands of `Λ♯` that lie in `Λ`: these are the unimodular
summands of `Λ`. -/
@[expose] def unitsTask : Task unitsSig where
  Valid := IsDualInput
  Ok q := SummandsOk (ratM q.G) (dualLat q.G) (integerVectors _)
  Good q := SummandsAll (ratM q.G) (dualLat q.G) (integerVectors _)
  eps q := q.ε

/-- The query for Theorem 31.2 (a). -/
private noncomputable abbrev _root_.QL.Sieve.UnitsQuery.call (q : UnitsQuery) : FrameQuery :=
  ⟨⟨q.r, ratM q.G, dualLat q.G, integerVectors _, q.ε⟩, dualRows q.G q.W, dualRows q.G q.W, dualRows q.G 1,
    (1 : Matrix (Fin q.r) (Fin q.r) ℚ)⟩

/-- PAPER. Proof of Theorem 38.3: the number `k` of Theorem 31.2 is `max(1, k - 1) ≤ k`. -/
theorem kOf_dualLat {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) :
    kOf (dualLat G) (integerVectors _) = max 1 (kForm G - 1) ∧ max 1 (kForm G - 1) ≤ kForm G :=
  ⟨congrArg _ (dimTwo_dualLat hG), max_le (Nat.le_add_left ..) (Nat.sub_le ..)⟩

/-- The number `R` of Theorem 31.2 is at most `R₁²`, and its number `k` is at most `k`. -/
private theorem valid_call {q : UnitsQuery} (h : unitsTask.Valid q) :
    q.call.Valid ∧ √q.call.RSq ≤ q.R ∧ kOf q.call.L q.call.N ≤ kForm q.G := by
  have : Nonempty (Fin q.r) := ⟨⟨0, h.rank⟩⟩
  have one := h.one_le
  have le := h.frame.gsNormSq_le h.form.map_intCast h.rank
  refine ⟨⟨⟨isPair_dualLat (ι := Fin q.r) h.form, h.eps⟩, h.frame.least, h.frame.least,
      Sieve.isBasis_dualRows_one h.form, isBasis_one⟩, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩,
    (kOf_dualLat h.form).1.trans_le (kOf_dualLat h.form).2⟩
  exact_mod_cast max_le (one_le_pow₀ one) ((mul_self_le_mul_self gsNormSq_nonneg le).trans_eq (sq _).symm)

/-- The dual lattice, the dual basis and the set `(χ_i)`; the Gram matrix is inverted once. -/
private theorem poly_duals {Γ : Ctx} {r : Γ.ι → ℕ} {G W : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hG : Poly Γ G)
    (hW : Poly Γ W) (form : ∀ i, Matrix.PosDef (G i)) :
    Poly Γ fun i => (dualLat (G i), dualRows (κ := Fin (r i)) (G i) 1, dualRows (G i) (W i)) := by
  have rational : Poly Γ fun i => ratM (G i) := hG.matrix_map Poly.var.rat_intCast
  have one : Poly Γ fun i => (1 : Matrix (Fin (r i)) (Fin (r i)) ℤ) := .matrix_one (.const 1) hG.enum_of_matrix
  refine rational.matrix_inv.share fun inverse => ?_
  exact (poly_dualLat inverse fun p => form p.1).mk
    ((poly_dualRows_of_inv inverse one.weaken).mk (poly_dualRows_of_inv inverse hW.weaken))

/-- Part (d) of Theorem 38.3; `t` executes the decomposition circuit. -/
theorem two_units {t} (h : split2Task.Solves t (fun q => Four.szK q.2 q.1.rank q.1.query.Rsq) fun _ => 1) :
    unitsTask.Solves (fun q => (units q).subst fun x => Alg.tick.bind fun _ => (frames x).subst t)
      (fun q => leadAt (kForm q.G) q.r q.R) fun _ => 1 := by
  obtain ⟨_, engine⟩ := solves_frames h
  have hq : Poly (.asked unitsSig unitsTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have hm := Sieve.UnitsQuery.polyU_r hq
  have hG := Sieve.UnitsQuery.poly_G hq
  have duals := poly_duals hG (Sieve.UnitsQuery.poly_W hq) (·.2.form)
  let Δ := (Ctx.asked unitsSig unitsTask.Valid).ext _ fun q =>
    (Alg.step [38, 3, 2] (dualLat q.1.G, dualRows (κ := Fin q.1.r) q.1.G 1, dualRows q.1.G q.1.W) :
      Alg runSig _).Out runLaws.ans
  have pair : Poly Δ fun p => (dualLat p.1.1.G, dualRows (κ := Fin p.1.1.r) p.1.1.G 1, dualRows p.1.1.G p.1.1.W) :=
    Poly.var.congr fun p => Alg.out_step.1 p.2.2
  have call : Poly Δ fun p => p.1.1.call :=
    FrameQuery.poly_of (PairQuery.poly_of hm.weaken hG.matrix_intCast.weaken pair.fst (poly_std (.fin hm)).weaken
      (Sieve.UnitsQuery.poly_ε hq).weaken) pair.snd.snd pair.snd.snd pair.snd.fst
      (Poly.matrix_one (.const (1 : ℚ)) hG.enum_of_matrix).rows.weaken
  have cost (q : UnitsQuery) (v : unitsTask.Valid q) :
      CostTwo 1 q.r (kForm q.G) q.R 1 (Four.szK (kOf q.call.L q.call.N) q.r q.call.RSq) :=
    have ⟨valid, R_le, k_le⟩ := valid_call v
    ⟨_, _, _, valid.toGen.one_le, valid.toGen.le, k_le.trans (one_mul _).ge, (one_mul _).ge,
      le_max_left .., R_le, by rw [Nat.cast_one, one_mul]; exact le_rfl⟩
  have num (q : UnitsQuery) (v : unitsTask.Valid q) :
      1 ≤ kForm q.G ∧ kForm q.G ≤ 2 * q.r ∧ (q.R : ℝ) ≤ (144 : ℕ) * q.r ^ 2 :=
    ⟨Nat.succ_pos _, kForm_le.trans (by have := v.rank; omega), mod_cast v.le.trans_eq (by push_cast; ring)⟩
  have steps := (TimedBy.steps_two hm.bd.weaken (M := 0) 1 144
    (((solves_frames_szK h).served.call call fun p => (valid_call p.1.2).1).by fun p => .inl (cost p.1.1 p.1.2))
    fun p => num p.1.1 p.1.2).1 fun _ => Real.rpow_nonneg (by positivity) _
  exact ⟨⟨fun _ v => .step_bind (engine.implements.sure _ (valid_call v).1),
      fun _ v => engine.implements.prob _ (valid_call v).1⟩,
    .bind (fun _ _ ⟨_, all, e⟩ => all _ e) (.step _ duals)
      ((steps.timed.mono (fun q => by rw [leadAt, Nat.cast_mul]) fun _ => le_rfl).congr
        fun p => by rw [Alg.out_step.1 p.2.2]; rfl), fun _ => trivial,
    fun _ v => v.eps.lt_one⟩

end QL.Sharp
