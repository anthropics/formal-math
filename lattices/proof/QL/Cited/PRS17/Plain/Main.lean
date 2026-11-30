/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.PRS17.Plain.Basic
public import QL.Cited.Reg09.Main
import QL.Lattice.Gauss.Tail.Width
import QL.Cited.Reg09.Eff.Basic
import QL.Cited.Reg09.Eff.LWE
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Run.Party.Texts.Lines
import QL.Algo.Problems.Unrolled
import QL.Lattice.Euclid.Sub.Primitive
import QL.Analysis.Growth.Tactic
public import QL.Crypto.Game

/-! # PRS17, Theorem 5.1: the distribution of the output; the classical algorithms are efficient -/

public section

namespace QL.PRS17

section

open Common hiding query
open Cryptography Process Real Reg09 OHCP Euclid

variable {n m q p κ : ℕ} {B : RatMatrix n n} {w α : ℚ} {ε : ℝ}

/-- The decoder of Lemma 5.4 with given samples. -/
noncomputable abbrev decoder (m q p κ : ℕ) [NeZero q] (α : ℚ) (B : RatMatrix n n) (ξ : Supply n κ) (y : RatVector n) :
    Process (distSig n m q p) (Coef n) := (decoderText m q p κ α B ξ y).party

/-- The squares of the rounded numbers `exp (i Δ)`. -/
noncomputable abbrev growths (n κ : ℕ) : Fin (imax n κ + 1) → ℚ := fun i => growth n κ i ^ 2

/-- `fillText` for a party `t`: samples of the widths `exp (i Δ) √w`, the factor rounded. -/
@[expose] noncomputable def fill {S : Interface} (n m κ : ℕ) (w : ℚ) (t : ℚ → Process S (Coef n)) :
    Process S (Lists n κ) :=
  pi fun i => times (pool n m κ) (t (growth n κ i ^ 2 * w))

/-- The algorithm of Theorem 5.1, as a party. -/
noncomputable abbrev dgs (m q κ : ℕ) (α : ℚ) (B : RatMatrix n n) (w : ℚ) : Process (stepSig n (Supply n κ)) (Coef n) :=
  (dgsText m q κ α B w).party

/-- The number of quantum steps. -/
@[expose] def steps (n m κ : ℕ) : ℕ := 3 * n * ((imax n κ + 1) * pool n m κ)

/-- The distance in Theorem 5.1. -/
@[expose] noncomputable def dgsErr (n m κ : ℕ) (ε : ℝ) : ℝ :=
  (imax n κ + 1 : ℕ) * (pool n m κ * (bootErr n + 1 / 2 ^ n)) +
    steps n m κ * (√(2 * bddErr n m κ ε) + 11 / 2 ^ n + 1 / 2 ^ κ + 1 / 2 ^ n)

theorem out_fill {S : Interface} {ans} {t : ℚ → Process S (Coef n)} {ξ} (h : (fill n m κ w t).CanReturn ans ξ) (l) :
    (ξ l).length = pool n m κ ∧ ∀ a ∈ ξ l, (t (growth n κ l ^ 2 * w)).CanReturn ans a :=
  out_times (out_pi h l)

theorem party_fillText {S : Interface} (t : ℚ → Text S (Coef n)) :
    (fillText m (growths n κ) w t).party = fill n m κ w fun v => (t v).party := by
  simp only [fillText, fill, party_pi, party_bind, party_step, ret_bind, party_times]

theorem dgs_eq : dgs m q κ α B w = (do
    let ξ ← (bootText B (fillText m (growths n κ) (width n q α w (3 * n)))).party
    let ξ ← descend (X := Fin (imax n κ + 1)) (pool n m κ) (3 * n) (fun i ξ j => query (S := stepSig n (Supply n κ))
      ⟨B, growth n κ j ^ 2 * width n q α w i, κ, width n q α w (i + 1), ξ⟩) ξ
    pure ((ξ 0).headD 0)) := by
  have old (j : ℕ) : (Fin.ofNat (3 * n + 1) (3 * n - j)).val = 3 * n - j := Nat.mod_eq_of_lt (by omega)
  have new (j : ℕ) : (Fin.ofNat (3 * n + 1) (3 * n - 1 - j)).val = 3 * n - 1 - j := Nat.mod_eq_of_lt (by omega)
  simp only [dgs, dgsText, bind_eq, party_bind, party_iter, party_step, ret_bind, party_fillText, new]
  refine congrArg (Process.bind _) (funext fun ξ => congrArg (Process.bind · _) (iter_congr fun j hj => ?_))
  rw [old, show 3 * n - j = 3 * n - 1 - j + 1 by omega]
  rfl

private theorem not_asked_start {S : Interface} {ans y} :
    ¬(bootText (S := S) B (fillText m (growths n κ) w)).party.Asked ans y := by
  intro h
  obtain ⟨_, h⟩ := asked_bootText h
  obtain ⟨_, h⟩ := asked_pi (party_fillText _ ▸ h :)
  exact not_asked_bootDraw (asked_times h)

/-- The queries. -/
theorem dgs_asked {ans x} (h : (dgs m q κ α B w).Asked ans x) : x.B = B ∧ x.k = κ ∧
    (∀ l, (x.ξ.2 l).length = pool n m κ) ∧ ∃ i < 3 * n, ∃ j ≤ imax n κ, x.w = growth n κ j ^ 2 * width n q α w i ∧
      x.ξ.1 = width n q α w (i + 1) := by
  simp only [dgs_eq, bind_eq, pure_eq, asked_bind, not_asked_ret, and_false, exists_false, or_false] at h
  rcases h with h | ⟨ξ, hξ, h⟩
  · exact (not_asked_start h).elim
  obtain ⟨_, hξ⟩ := out_bootText hξ
  rw [party_fillText] at hξ
  obtain ⟨i, hi, ξ, full, l, h⟩ := asked_descend (fun l => (out_fill hξ l).1) h
  obtain rfl := asked_query.1 h
  exact ⟨rfl, rfl, full, i, hi, l, l.is_le, rfl, rfl⟩

/-- The distribution of the lists of samples of least width `√w`. -/
@[expose] noncomputable def lists (m κ : ℕ) (B : RatMatrix n n) (w : ℚ) : PMF (Lists n κ) :=
  .pool (pool n m κ) (wide κ B √w)

theorem le_sqrt_growth (j : ℕ) (w : ℚ) : √w ≤ √(growth n κ j ^ 2 * w : ℚ) := by
  rcases le_total w 0 with hw | hw
  · rw [sqrt_eq_zero_of_nonpos (mod_cast hw)]
    exact sqrt_nonneg _
  · exact sqrt_le_sqrt (mod_cast le_mul_of_one_le_left hw (one_le_pow₀ (one_le_growth ..)))

/-- The rounding of `exp (j Δ)` changes the law of a sample by at most `2^(-n)`. -/
theorem tv_growth_wide_le (h : HasIndependentColumns B) (hn : 1 ≤ n) (hκ : 1 ≤ κ) (hw : 0 < √w)
    (j : Fin (imax n κ + 1)) :
    (Reg09.gauss B √(growth n κ j ^ 2 * w : ℚ)).totalVariation (wide κ B √w j) ≤ 1 / 2 ^ n := by
  have growth_pos : (0 : ℝ) < growth n κ j := mod_cast one_pos.trans_le (one_le_growth n κ j)
  have injective : Function.Injective fun a => toSpace (point B a) :=
    toSpace_injective.comp (point_injective h)
  push_cast
  rw [wide, sqrt_mul (sq_nonneg _), sqrt_sq growth_pos.le, ← PMF.tv_map_of_injective _ _ injective,
    gauss_map_point h (by positivity), gauss_map_point h (by positivity), ← cosetLaw_zero, ← cosetLaw_zero]
  refine (tv_cosetLaw_width_le (isLat_latP B) (by positivity) (by positivity)).trans ?_
  rw [h.rk_latP, mul_div_mul_right _ _ hw.ne']
  exact mul_abs_log_growth_div_le hn hκ _

variable [NeZero q] {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool} {ok} {K : Query n (Supply n κ) → PMF (Coef n)}

/-- PRS17 Lemma 5.4, with the samples given as lists. -/
theorem decoder_spec (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (hW : Distinguishes κ α W) (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
    (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w) :
    Decodes (dualB B) (α * q / (√2 * √w)) (bddErr n m κ ε) fun x =>
      (lists m κ B w).bind fun ξ => (decoder m q p κ α B (w, ξ) x).call W := fun x c hx => by
  have samples : (bddText m q p κ α B w x).party.Costs onRight (pool n m κ) :=
    (bdd_samples h α w x).mono (fun _ => le_rfl) (Nat.le_succ _)
  simp only [decoder, decoderText, party_fed]
  exact (congrArg (PMF.prob · {c}ᶜ) (call_feed (S := distSig n m q p) samples W _)).trans_le
    (bdd_spec h0 h1 hn hm hκ h hε hε' hr hW x c hx)

/-- The iterative step of Theorem 5.1: Lemma 5.4, then the quantum step for each width. -/
theorem fill_spec (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (hW : Distinguishes κ α W) (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
    (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / α ≤ √w)
    (hK : IsStep ok (fun ξ y => (decoder m q p κ α B ξ y).call W) K)
    (hok : ∀ j ≤ imax n κ, ∀ ξ : Lists n κ, (∀ l, (ξ l).length = pool n m κ) →
      ok ⟨B, growth n κ j ^ 2 * w, κ, width n q α w 1, ξ⟩) (j : Fin (imax n κ + 1)) :
    ((lists m κ B (width n q α w 1)).expectation fun ξ =>
      (K ⟨B, growth n κ j ^ 2 * w, κ, width n q α w 1, ξ⟩).totalVariation (wide κ B √w j)) ≤
        √(2 * bddErr n m κ ε) + 11 / 2 ^ n + 1 / 2 ^ κ + 1 / 2 ^ n := by
  have eta_pos : 0 < smoothingParameter ε (latticeOf B) :=
    (one_div_pos.2 ((isBasis_dualB h).lam_pos le_rfl hn)).trans_le (one_div_lam_le_eta h hn hε hε')
  have root_pos : 0 < √w := hr.trans_lt' (by positivity)
  have smooth : √2 * q * smoothingParameter ε (latticeOf B) ≤ √(width n q α w 1) := by
    rw [sqrt_two_mul_eq h0 hn, sqrt_width h0.le, pow_one]
    gcongr
  have radius : α * q / (√2 * √(width n q α w 1)) = √n / (√2 * √w) := radius_width_one h0 hn root_pos
  let μ := (lists m κ B (width n q α w 1)).map (width n q α w 1, ·)
  have decodes : Decodes (dualB B) (√n / (√2 * √w)) (bddErr n m κ ε) fun y =>
      μ.bind fun ξ => (decoder m q p κ α B ξ y).call W := by
    simpa only [μ, PMF.bind_map, Function.comp_def] using radius ▸ decoder_spec h0 h1 hn hm hκ hW h hε hε' smooth
  have wider : √w ≤ √(growth n κ j ^ 2 * w : ℚ) := le_sqrt_growth j w
  have allowed (ξ) (hξ : ξ ∈ μ.support) : ok ⟨B, growth n κ j ^ 2 * w, κ, ξ⟩ := by
    obtain ⟨ξ, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 hξ
    exact hok j j.is_le ξ fun l => PMF.length_of_mem_support_samples (PMF.mem_support_pi.1 drawn l)
  have unique : √n / (√2 * √(growth n κ j ^ 2 * w : ℚ)) < successiveMinimum (latticeOf (dualB B)) 1 / 2 :=
    lt_of_le_of_lt (by gcongr) (radius.symm.trans_lt (radius_lt_half h0 h1 hn h hε hε' smooth))
  have reached : √n / (2 * √(growth n κ j ^ 2 * w : ℚ)) ≤ √n / (√2 * √w) := by
    gcongr
    exact sqrt_le_self_iff.2 (.inr one_le_two)
  have quantum := hK.ex_tv_le allowed unique reached decodes
  rw [PMF.ex_map_eq] at quantum
  exact (PMF.ex_tv_le_add ..).trans (add_le_add quantum
    (tv_growth_wide_le h hn (le_trans (Nat.succ_le_of_lt (by positivity)) hκ) root_pos j))

/-- The start: samples of very large widths are drawn by [Reg09, Lemma 3.2]. -/
theorem tv_boot_wide_le (h : HasIndependentColumns B) (hn : 1 ≤ n) (hκ : 1 ≤ κ)
    (lt : 2 ^ (2 * n) * successiveMinimum (latticeOf B) n < √w) (j : Fin (imax n κ + 1)) :
    (boot B (growth n κ j ^ 2 * w)).totalVariation (wide κ B √w j) ≤ bootErr n + 1 / 2 ^ n :=
  (PMF.tv_triangle ..).trans (add_le_add (tv_boot_le h hn (lt.trans_le (le_sqrt_growth ..)))
    (tv_growth_wide_le h hn hκ (lt.trans_le' (mul_nonneg (by positivity) (lam_nonneg ..))) j))

theorem lists_map_head : (lists m κ B w).map (fun ξ => (ξ 0).headD 0) = Reg09.gauss B √w := by
  rw [← PMF.samples_map_headD (Reg09.gauss B √w) (LM09.shiftCount n n ^ 2 * (calls n κ * m)) 0]
  refine (PMF.map_comp (fun ξ : Lists n κ => ξ 0) _ (·.headD 0)).symm.trans ?_
  rw [lists, PMF.map_pi_apply, wide]
  simp [pool]

/-- PRS17 Theorem 5.1, the distribution of the output. -/
theorem dgs_spec (h0 : 0 < α) (h1 : α < 1) (hq : 2 * √n ≤ α * q) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (hW : Distinguishes κ α W) (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
    (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / α ≤ √w)
    (hK : IsStep ok (fun ξ y => (decoder m q p κ α B ξ y).call W) K)
    (hok : ∀ i < 3 * n, ∀ j ≤ imax n κ, ∀ ξ : Lists n κ, (∀ l, (ξ l).length = pool n m κ) →
      ok ⟨B, growth n κ j ^ 2 * width n q α w i, κ, width n q α w (i + 1), ξ⟩) :
    ((dgs m q κ α B w).call K).totalVariation (Reg09.gauss B √w) ≤ dgsErr n m κ ε := by
  have rounds := tv_descend_le (X := Fin (imax n κ + 1)) (K := K) (N := pool n m κ)
    (ν := fun i => wide κ B √(width n q α w i))
    (draw := fun i ξ j => query (S := stepSig n (Supply n κ))
      ⟨B, growth n κ j ^ 2 * width n q α w i, κ, width n q α w (i + 1), ξ⟩)
    (tv_boot_wide_le h hn (le_trans (Nat.succ_le_of_lt (by positivity)) hκ)
      (lt_sqrt_width h0 hn hq h1.le h (lam_div_le_eta h hn hε hε') hr))
    fun i hi j => by
      simp only [call_query (S := stepSig n (Supply n κ))]
      exact width_succ (q := q) i ▸ fill_spec h0 h1 hn hm hκ hW h hε hε'
        (hr.trans (sqrt_le_sqrt_width h0 hn hq i)) hK (width_succ (q := q) i ▸ hok i hi) j
  rw [show width n q α w 0 = w by simp [width]] at rounds
  rw [← lists_map_head (m := m) (κ := κ)]
  simp only [dgs_eq, bind_eq, pure_eq, call_bind, call_ret, ← PMF.bind_bind, party_bootText h, party_fillText, fill,
    call_pi, call_times, call_bootDraw]
  refine (PMF.tv_map_le ..).trans (rounds.trans_eq ?_)
  simp [dgsErr, steps, mul_assoc]

end

/-! ## Running times -/

open Common hiding query
open Cryptography Process Reg09 OHCP Euclid

variable {Γ : Ctx} {n m q p κ : Γ.ι → ℕ} {B D : ∀ i, RatMatrix (n i) (n i)} {a w s : Γ.ι → ℚ}

@[poly] theorem polyU_pool (hn : PolyU Γ n) (hm : PolyU Γ m) (hκ : PolyU Γ κ) :
    PolyU Γ fun i => pool (n i) (m i) (κ i) := by
  unfold pool LM09.shiftCount; poly

/-- PRS17 Lemma 2.12, the running time; the inverse of `D` and the reduced frame are given. -/
private theorem effT_babaiOn {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {y : ∀ i, RatVector (n i)} (hD : Poly Γ D) (inverse : Poly Γ fun i => (D i)⁻¹)
    (frame : Poly Γ fun i => LM09.frameOf (D i)) (h : ∀ i, HasIndependentColumns (D i)) (hy : Poly Γ y) :
    EffT Γ (fun _ => false) ans fun i => ((babaiOn (D i) (LM09.frameOf (D i)) (y i)).unfold ⊤).inside :=
  .inside (Brisk.unfold (.bind (LM09.brisk_planeOn hD.enum_of_matrix hD h hy frame)
    (.step _ (poly_latCoef inverse.weaken .var))) nofun)

/-- [LM09] Corollary 2 in front of a decoder `t`, the running time, on a prepared lattice. -/
private theorem effT_rounds [Γ.Metered] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {x : ∀ i, RatVector (n i)} {t : ∀ i, RatVector (n i) → Text (S i) (Coef (n i))}
    (hn : PolyFin Γ n) (hD : Poly Γ D) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (D i))
    (frame : Poly Γ fun i => LM09.frameOf (D i)) (lattice : Poly Γ fun i => qlat (D i))
    (small : Small (Γ.all fun i => RatVector (n i)) (fun p => Coef (n p.1)) fun p =>
      (t p.1 p.2.1).CanReturn ((ans p.1).add ⊤))
      (ht : EffT (Γ.all fun i => RatVector (n i)) (fun _ => false) (fun p => ans p.1) fun p => t p.1 p.2.1) :
    EffT Γ (fun _ => false) ans fun i => ((LM09.roundsOn (D i) (LM09.frameOf (D i)) 2 (x i)).unfold ⊤).answered
      (S := LM09.pointSig (n i)) fun y => (t i y).bind fun c => step [2017, 5, 4, 4] (some (point (D i) c)) := by
  let answers i : AllowedAnswers (LM09.pointSig (n i)) := fun y o =>
    ∀ v ∈ o, ∃ c, (t i y).CanReturn ((ans i).add ⊤) c ∧ v = point (D i) c
  have points : Small (Γ.all fun i => RatVector (n i)) (fun p => RatVector (n p.1)) fun p v =>
      ∃ c, (t p.1 p.2.1).CanReturn ((ans p.1).add ⊤) c ∧ v = point (D p.1) c := small.image (by poly)
  have short : Common.Short Γ ⊤ answers := points.option
  have rounds := LM09.brisk_roundsOn hn hD h frame lattice hx 2 short
  have unfolds i := (LM09.unfolds_roundsOn (B := D i) (k := 2) (t := x i)).anti (answers i)
  obtain ⟨K, hK, size⟩ := rounds.feas.asks
  have call : EffT (Γ.all fun i => RatVector (n i)) (fun _ => false) (fun p => ans p.1) fun p =>
      (t p.1 p.2.1).bind fun c => step [2017, 5, 4, 4] (some (point (D p.1) c)) := .bind ht (.step (by poly))
  refine (rounds.unfolds unfolds).answered (fun i y => leafCount y ≤ K i)
    (fun i y o => size i y ((unfolds i).asked.1 o))
    (fun i y _ o out v hv => ?_)
    (call.le (Ctx.Le.refl.ext.cut (Poly.var.resize (hK.weaken.of_le fun p => p.2.2)) fun _ => trivial))
  obtain ⟨c, decoded, out⟩ := out_bind.1 out
  exact ⟨c, decoded, Option.some.inj (hv.symm.trans (eq_of_out_step out))⟩

section
variable [∀ i, NeZero (q i)] {x : ∀ i, RatVector (n i)} {G : ∀ i, Coef (n i) → Prop} (hn : PolyU Γ n) (hm : PolyU Γ m)
  (hq : Poly Γ q) (hp : PolyU Γ p)
include hn hm hq hp

/-- PRS17 Lemma 5.3, the running time. -/
theorem effT_toLWE (hB : Poly Γ B) (hD : Poly Γ D) (hw : Poly Γ w) (hx : Poly Γ x)
    (hG : Small Γ (fun i => Coef (n i)) G) :
    EffT Γ (S := fun i => gaussSig (n i)) (fun _ => false) (fun i _ => G i)
      fun i => toLWEText (m i) (q i) (p i) (B i) (D i) (w i) (x i) := by
  refine .bind_do (by poly) (.bind_do (.step (by poly)) ?_)
  enter u hu drawn, y hy shifted
  refine .bind_do (.times hm (.bind (.put Poly.unit hG) ?_)) ?_ <;> poly [pack]

/-- The oracle `𝒪` in the proof of Lemma 5.4, the running time. -/
private theorem effT_oracle [Γ.Metered] {y : ∀ i, RatVector (n i) × ℕ} (hκ : PolyU Γ κ) (ha : Poly Γ a) (hB : Poly Γ B)
    (hD : Poly Γ D) (hx : Poly Γ x) (hy : Poly Γ y) (hG : Small Γ (fun i => Coef (n i)) G) :
    EffT Γ (S := fun i => bddSig (n i) (m i) (q i) (p i) (κ i)) (fun _ => false)
      (fun i => AllowedAnswers.add (S := distSig (n i) (m i) (q i) (p i)) (S' := wideSig (n i) (κ i)) ⊤ fun _ => G i)
      fun i => oracleText (m i) (q i) (p i) (κ i) (a i) (B i) (D i) (x i) (y i) := by
  have coset : Poly Γ fun i => x i - (y i).1 := hx.pi_sub hy.fst (by poly)
  have samples := effT_toLWE hn hm hq hp hB hD (w := fun i => a i ^ 2 / 2) (by poly) coset hG
  have index := Poly.fin_ofNat (imax.polyU hn hκ).toPoly.nat_succ hy.snd
  exact .bind (.answered (fun _ _ => True) samples (fun _ _ _ => trivial) (fun _ _ _ _ o => out_put.1 o)
    (.put (Poly.sigEnc_inr index.weaken) hG.weaken)) (.put (Poly.sigEnc_inl .var) Small.bool)

omit hm hq hp in
private theorem small_bddNear {A : ∀ i, AllowedAnswers (bddSig (n i) (m i) (q i) (p i) (κ i))} (hκ : PolyU Γ κ)
    (hD : Poly Γ D) (hs : Poly Γ s) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (D i)) :
    Small Γ (fun i => Coef (n i)) fun i =>
    (bddNearText (m i) (q i) (p i) (κ i) (a i) (B i) (D i) (LM09.frameOf (D i)) (s i) (x i)).CanReturn
      ((A i).add ⊤) := by
  refine ((poly_nearest hD hx h).small.or ((small_findText hn hκ hs).image (f := fun i z => nearest (D i) (x i - z))
    (poly_nearest hD.weaken (by poly) fun _ => h _))).mono fun i c o => ?_
  obtain ⟨_, first, o⟩ := out_bind.1 o
  obtain ⟨_, -, o⟩ := out_bind.1 o
  split at o
  · exact .inl (o.trans ((meets_babaiOn _ _).out_unfold first))
  · obtain ⟨z, hz, o⟩ := out_bind.1 o
    exact .inr ⟨z, (out_of_subst hz).mono (Sum.rec (fun _ _ _ => trivial) fun _ _ _ => trivial),
      (meets_babaiOn _ _).out_unfold o⟩

variable [Γ.Metered] (hκ : PolyU Γ κ) (ha : Poly Γ a) (hB : Poly Γ B)
include hκ ha hB

private theorem effT_bddNear (hD : Poly Γ D) (inverse : Poly Γ fun i => (D i)⁻¹)
    (frame : Poly Γ fun i => LM09.frameOf (D i)) (hs : Poly Γ s) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (D i))
    (hG : Small Γ (fun i => Coef (n i)) G) :
    EffT Γ (S := fun i => bddSig (n i) (m i) (q i) (p i) (κ i)) (fun _ => false)
    (fun i => AllowedAnswers.add (S := distSig (n i) (m i) (q i) (p i)) (S' := wideSig (n i) (κ i)) ⊤ fun _ => G i)
    fun i => bddNearText (m i) (q i) (p i) (κ i) (a i) (B i) (D i) (LM09.frameOf (D i)) (s i) (x i) := by
  have oracle := effT_oracle (Γ := Γ.query (fun i => sig (n i)) fun _ _ => True) hn.weaken hm.weaken hq.weaken
    hp.weaken hκ.weaken ha.weaken hB.weaken hD.weaken hx.weaken .var hG.weaken
  have search : EffT Γ (S := fun i => bddSig (n i) (m i) (q i) (p i) (κ i)) (fun _ => false)
      (fun i => AllowedAnswers.add (S := distSig (n i) (m i) (q i) (p i)) (S' := wideSig (n i) (κ i)) ⊤ fun _ => G i)
        fun i =>
        ((findText (n i) (κ i) (s i)).answered (oracleText (m i) (q i) (p i) (κ i) (a i) (B i) (D i) (x i))).bind
          fun z => ((babaiOn (D i) (LM09.frameOf (D i)) (x i - z)).unfold ⊤).inside :=
    .bind (.answered (fun _ _ => True) (effT_findText hn hκ hs) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      oracle) (effT_babaiOn hD.weaken inverse.weaken frame.weaken (fun _ => h _) (by poly))
  exact .bind_do (effT_babaiOn hD inverse frame h hx)
    (.bind_do (.step (by poly)) (.ite Poly.var.eq_true (.ret Poly.var.weaken.weakenSub) search.weaken⁺))

/-- PRS17 Lemma 5.4, the running time; the inverse of the basis of `L*` is the transpose of `B`. -/
theorem effT_bdd (hw : Poly Γ w) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (B i))
    (hG : Small Γ (fun i => Coef (n i)) G) :
    EffT Γ (S := fun i => bddSig (n i) (m i) (q i) (p i) (κ i)) (fun _ => false)
    (fun i => AllowedAnswers.add (S := distSig (n i) (m i) (q i) (p i)) (S' := wideSig (n i) (κ i)) ⊤ fun _ => G i)
    fun i => bddText (m i) (q i) (p i) (κ i) (a i) (B i) (w i) (x i) := by
  have basis i : HasIndependentColumns (dualB (B i)) := isBasis_dualB (h i)
  have inverse : Poly Γ fun i => (dualB (B i))⁻¹ :=
    (Poly.transpose hB.enum_of_matrix hB).congr fun i => (inv_dualB (h i)).symm
  refine .bind_do (.step (poly_dualB hB)) ?_
  enter D hD dual
  obtain rfl : D = fun i => dualB (B i) := funext fun i => eq_of_out_step (dual i)
  refine .bind_do (.inside ((LM09.brisk_prepare (.fin hn) hD basis).unfold nofun)) ?_
  enter F frame prepared
  obtain rfl : F = fun i => LM09.frameOf (dualB (B i)) :=
    funext fun i => (LM09.meets_prepare (basis i)).out_unfold (prepared i)
  refine .bind_do (.step (by poly [radiusSq])) ?_
  enter s hs radius
  have lattice := poly_qlat (.fin hn) hD
  exact .bind_do (effT_rounds (.fin hn) hD hx basis frame lattice
      (small_bddNear hn.weaken hκ.weaken hD.weaken hs.weaken .var fun _ => basis _)
      (effT_bddNear hn.weaken hm.weaken hq.weaken hp.weaken hκ.weaken ha.weaken hB.weaken hD.weaken inverse.weaken
        frame.weaken hs.weaken .var (fun _ => basis _) hG.weaken))
    (.step (poly_latCoef inverse.weaken (by poly)))

/-- PRS17 Lemma 5.4 with given samples, the running time. -/
theorem effT_decoder {ξ : ∀ i, Supply (n i) (κ i)} (hξ : Poly Γ ξ) (hx : Poly Γ x)
    (h : ∀ i, HasIndependentColumns (B i)) :
    EffT Γ (S := fun i => distSig (n i) (m i) (q i) (p i)) (fun _ => false) (fun _ => ⊤)
      fun i => decoderText (m i) (q i) (p i) (κ i) (a i) (B i) (ξ i) (x i) := by
  have h0 : Poly Γ fun i => (0 : Coef (n i)) := by poly
  have given : Small Γ (fun i => Coef (n i)) fun i v => v = 0 ∨ ∃ j, v ∈ (ξ i).2 j :=
    .of_le (h0.leafCount.add hξ.snd.leafCount) fun i v hv => hv.elim (fun e => e ▸ Nat.le_add_right ..)
      fun ⟨j, hj⟩ => (leafCount_le_of_mem hj).trans ((leafCount_apply_le _ j).trans (Nat.le_add_left ..))
  exact .fed hξ.snd h0 Small.bool (effT_bdd hn hm hq hp hκ ha hB hξ.fst hx h given)

end

private theorem effT_fillText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {g : ∀ i, Fin (imax (n i) (κ i) + 1) → ℚ} {t : ∀ i, ℚ → Text (S i) (Coef (n i))} (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hκ : PolyU Γ κ) (hg : Poly Γ g) (hw : Poly Γ w)
    (ht : EffT (Γ.ext (fun _ => ℚ) fun i v => ∃ j, v = g i j * w i) (fun _ => false) (fun p => ans p.1)
      fun p => t p.1 p.2.1) : EffT Γ (fun _ => false) ans fun i => fillText (m i) (g i) (w i) (t i) :=
  .pi (by poly) (.bind (.step (by poly)) (.times (polyU_pool hn hm hκ).weaken⁺
    (ht.le (Ctx.Le.refl.ext.ext.cut .var fun p => ⟨_, eq_of_out_step p.2.2⟩))))

private theorem out_fillText {n m κ : ℕ} {g : Fin (imax n κ + 1) → ℚ} {w : ℚ} {S : Interface} {ans : AllowedAnswers S}
    {t : ℚ → Text S (Coef n)} {ξ} (h : (fillText m g w t).CanReturn (ans.add ⊤) ξ) (l) :
    (ξ l).length = pool n m κ ∧ ∀ a ∈ ξ l, (t (g l * w)).CanReturn (ans.add ⊤) a := by
  obtain ⟨_, recorded, drawn⟩ := out_bind.1 (out_pi h l)
  exact eq_of_out_step recorded ▸ out_times drawn

/-- The basis, the widths and the precision of the quantum steps. -/
theorem small_heads (hn : PolyU Γ n) (hq : Poly Γ q) (hκ : PolyU Γ κ) (ha : Poly Γ a) (hB : Poly Γ B) (hw : Poly Γ w) :
    Small Γ (fun i => Query (n i) Unit) fun i y => ∃ u : UnaryNumber × UnaryNumber,
      (u.1.n ≤ 3 * n i ∧ u.2.n ≤ imax (n i) (κ i)) ∧
      y = ⟨B i, growth (n i) (κ i) u.2.n ^ 2 * width (n i) (q i) (a i) (w i) u.1.n, κ i, ()⟩ :=
  have hv : Poly (Γ.ext (fun _ => UnaryNumber × UnaryNumber) fun i u => u.1.n ≤ 3 * n i ∧ u.2.n ≤ imax (n i) (κ i))
      fun p =>
      growth (n p.1) (κ p.1) p.2.1.2.n ^ 2 * width (n p.1) (q p.1) (a p.1) (w p.1) p.2.1.1.n := by poly [width]
  (((Small.un ((PBd.const 3).mul hn.bd)).prod (.un (imax.polyU hn hκ).bd)).bind
    (poly_query (ξ := fun _ => ()) hB.weaken hv hκ.weaken .unit).small).mono fun _ _ ⟨u, h, e⟩ => ⟨u, h, e⟩

/-- PRS17 Theorem 5.1, the classical part of the running time. -/
theorem effT_dgs (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hκ : PolyU Γ κ) (ha : Poly Γ a) (hB : Poly Γ B)
    (hw : Poly Γ w) (h : ∀ i, HasIndependentColumns (B i)) :
    EffT Γ (S := fun i => stepSig (n i) (Supply (n i) (κ i))) (fun _ => false)
      (fun _ => Query.Output) fun i => dgsText (m i) (q i) (κ i) (a i) (B i) (w i) := by
  refine .bind_do (.step (by poly)) (.bind_do (.step (by poly [width])) ?_)
  enter g hg growths, r hr widths
  refine .bind (effT_boot hB h fun ready => effT_fillText hn.weaken⁺ hm.weaken⁺ hκ.weaken⁺ hg.weaken⁺ (by poly)
      ((ready.le Ctx.Le.refl.ext).effT_draw .var))
    (.bind ?_ (by poly))
  let G i (c : Coef (n i)) := ∃ u : UnaryNumber × UnaryNumber, (u.1.n ≤ 3 * n i ∧ u.2.n ≤ imax (n i) (κ i)) ∧
    Query.Output (Ξ := Unit) ⟨B i, growth (n i) (κ i) u.2.n ^ 2 * width (n i) (q i) (a i) (w i) u.1.n, κ i, ()⟩ c
  have hG : Small Γ (fun i => Coef (n i)) G := ((small_heads hn hq hκ ha hB hw).bind
    (Q := fun p => Query.Output p.2.1) (small_output (poly_head .var))).mono fun _ _ ⟨u, h, o⟩ => ⟨_, ⟨u, h, rfl⟩, o⟩
  have listed i j l {c} (o : Query.Output (Ξ := Unit) ⟨B i, g i l * r i j, κ i, ()⟩ c) : G i c :=
    ⟨(⟨j⟩, ⟨l⟩), ⟨j.is_le, l.is_le⟩, by rwa [eq_of_out_step (growths i), eq_of_out_step (widths i)] at o⟩
  refine .iter' (fun p _ ξ => ξ = p.2.1 ∨ ∀ l, (ξ l).length ≤ pool (n p.1) (m p.1) (κ p.1) ∧ ∀ c ∈ ξ l, G p.1 c)
    (by poly) .var (fun _ => .inl rfl) (fun p j ξ _ _ y o => .inr fun l =>
      ⟨(out_fillText o l).1.le, fun c hc => listed _ _ l (out_put.1 ((out_fillText o l).2 c hc))⟩)
    (.mono (.or (Poly.small .var) (Small.pi (.fin (n := fun i => imax (n i) (κ i) + 1) (by poly))
      (hG.list (polyU_pool hn hm hκ).bd)).weaken) fun _ _ ⟨_, _, h⟩ => h)
    (effT_fillText (by poly) (by poly) (by poly) (by poly) (by poly) ?_)
  refine (fun hx => .put hx (small_output (poly_head hx))) (poly_query (by poly) .var (by poly) (by poly))

end QL.PRS17
