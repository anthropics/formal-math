/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Explore.CoarsePotential
public import QL.P04.Explore.Explore
import QL.P04.Prelim.Lattice
import QL.P04.State.Smooth
import QL.Num.Logs.Basic
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Analysis.Matrix.Functions
import QL.Analysis.Operator.DetTrace

/-! # Paper 4, Proposition 5.6 -/

public section

namespace QL.P04.State

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Definition 5.4: what the operations on states preserve -/

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] [Enc 𝕜] {P : Par} {ch : Choices 𝕜 P.n}
  {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State 𝕜 P.n}

/-- `t` is a state with the index and the number `B_∞` of `s`, and its potential is not larger. -/
structure Keeps (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s t : State ℝ P.n) : Prop where
  ready : t.Ready B
  l : t.l = s.l
  inf : ∀ O, t.beeInf O = s.beeInf O
  pot : t.pot B ≤ s.pot B

theorem Ready.keeps {s : State ℝ P.n} (h : s.Ready B) : Keeps B s s := ⟨h, rfl, fun _ => rfl, le_rfl⟩

theorem Keeps.trans {s t u : State ℝ P.n} (h : Keeps B s t) (h' : Keeps B t u) : Keeps B s u :=
  ⟨h'.ready, h'.l.trans h.l, fun O => (h'.inf O).trans (h.inf O), h'.pot.trans h.pot⟩

omit [Enc 𝕜] in
theorem Pre.posDef_re_N (h : s.real.Pre B) : (re s.N).PosDef := s.real_N ▸ h.posDef_N

theorem Pre.choose {line} (hc : ch.Fine) (h : s.real.Pre B) : (s.chooseAt line).Sure ch (·.real.Valid B) := by
  rintro _ ⟨S, hS, _, -, rfl⟩
  exact ⟨{ h with },
    (congrArg (IsRoot · _) s.real_N).mpr (hc.root s.N h.posDef_re_N S hS)⟩

/-- The passage to a reduced basis of `Λ_l`. -/
theorem Ready.reduce (h : s.real.Ready B) (hc : ch.Fine) : s.reduce.Sure ch fun t =>
    Keeps B s.real t.real ∧ (∀ O, t.real.bee₀ O = s.real.bee₀ O) ∧ t.real.N.det = s.real.N.det ∧
      IsReduced t.real.N := by
  rintro _ ⟨T, chosen, _, -, rfl⟩
  obtain ⟨hT, hr⟩ := hc.red s.N h.posDef_re_N T chosen
  obtain ⟨c, bee⟩ := h.toPre.rebase hT
  have det {f : ℕ} {T : Matrix (Fin f) (Fin f) ℤ} (hT : IsUnit T.det) (N : Matrix (Fin f) (Fin f) ℝ) :
      (T.map ((↑) : ℤ → ℝ) * N * (T.map ((↑) : ℤ → ℝ))ᵀ).det = N.det := by
    rw [det_mul, det_mul, det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hT with e | e <;> simp [e]
  rw [← s.real_N] at hr
  rw [real_rebase]
  exact ⟨⟨⟨h.toValid.rebase hT, c.adm h.adm⟩, rfl, c.inf, c.pot_le h.toPre⟩, bee, c.N ▸ det hT _, c.N ▸ hr⟩

/-- A new square root is chosen after an operation. -/
private theorem Keeps.of_pre (hc : ch.Fine) {t : State 𝕜 P.n} (pre : t.real.Pre B) (adm : t.real.AdmAbove)
    (l : t.l = s.l) (inf : ∀ O, t.real.beeInf O = s.real.beeInf O) (pot : t.real.pot B ≤ s.real.pot B) :
    t.choose.Sure ch (Keeps B s.real ·.real) := by
  rintro _ o
  have valid := pre.choose hc _ o
  obtain ⟨S, -, _, -, rfl⟩ := o
  exact ⟨⟨valid, adm⟩, l, inf, pot⟩

theorem Ready.restrict (h : s.real.Ready B) (hc : ch.Fine) {j : ℕ} (hj : j ≤ s.f) (h₁ : 1 ≤ j) :
    (s.restrict hj).choose.Sure ch (Keeps B s.real ·.real) := by
  have c := (h.toPre.restrict hj h₁).1
  refine Keeps.of_pre hc ?_ ?_ rfl ?_ ?_ <;> rw [real_restrict]
  exacts [c.pre, c.adm h.adm, c.inf, c.pot_le h.toPre]

theorem Ready.trim (h : s.real.Ready B) (hc : ch.Fine) {j : ℕ} (h₀ : j ≠ 0) :
    (trim s j).Sure ch (Keeps B s.real ·.real) := by
  unfold P04.trim
  split
  exacts [h.restrict hc _ (Nat.pos_of_ne_zero h₀), .pure h.keeps]

theorem Ready.noise (h : s.real.Ready B) (hc : ch.Fine) {Δ} (hΔ : (re Δ).PosSemidef) :
    (s.noise Δ).choose.Sure ch (Keeps B s.real ·.real) := by
  obtain ⟨pre, -, inf, adm⟩ := h.toValid.noise hΔ
  refine Keeps.of_pre hc ?_ ?_ rfl ?_ ?_ <;> rw [real_noise]
  exacts [pre, fun i h₁ h₂ => adm i (h.adm i h₁ h₂), inf, h.toValid.pot_noise hΔ]

/-- The numbers of a state after a noise addition do not depend on the square root that is chosen. -/
theorem noise_choose (Δ) : (s.noise Δ).choose.Sure ch fun t => t.l = s.l ∧ t.f = s.f ∧
    (∀ O, t.real.bee₀ O = s.real.bee O (re Δ)) ∧ t.real.N.det = (s.real.noise (re Δ)).N.det ∧
      t.real.pot B = (s.real.noise (re Δ)).pot B := by
  rintro _ ⟨S, -, _, -, rfl⟩
  rw [← real_noise]
  exact ⟨rfl, rfl, fun O => (congrArg (bee₀ O) (s.real_noise Δ)).trans (bee₀_noise _), rfl, rfl⟩

/-- A descent leads to a state with bases as in Definition 5.1 for the higher blocks and with the advantage
`|a^G(x) - a^U(x)|`. -/
theorem Valid.descend_ready {B : Matrix (Fin P.n) (Fin P.n) 𝕜} (h : s.real.Valid (re B)) (hc : ch.Fine)
    (ha : P.Adm s.fam (re s.H)) (hl : s.l ≠ 1) {x} (hx : P.κ * ‖re x‖ ^ 2 ≤ 1) :
    (s.descend B x).choose.Sure ch fun t => t.real.Ready (re B) ∧ t.l + 1 = s.l ∧
      ∀ O, t.real.adv O = |s.real.aG O (re B) (re x) - s.real.aU O (re x)| := by
  intro _ o
  obtain ⟨pre, adm, bee⟩ := h.descend (have : 1 ≤ s.l := h.one_le; show 2 ≤ s.l by omega) hx
  rw [← real_descend] at pre adm bee
  have valid := pre.choose hc _ o
  obtain ⟨S, -, _, -, rfl⟩ := o
  exact ⟨⟨valid, adm ha⟩, Nat.sub_add_cancel h.one_le, fun O => by rw [← (bee O).1, ← (bee O).2]; rfl⟩

theorem ready_top {line} (hc : ch.Fine) (hB : IsUnit B.det) :
    ((top P).chooseAt line).Sure ch fun t => t.real.Ready B ∧ t.l = P.k := by
  intro _ o
  have valid := Pre.choose (B := B) hc (real_top (𝕜 := 𝕜) ▸ pre_top hB) _ o
  obtain ⟨S, -, _, -, rfl⟩ := o
  exact ⟨⟨valid, fun _ h h' => (h.not_gt h').elim⟩, rfl⟩

/-- The first state has advantage at least `1/2`. -/
theorem half_le_adv_top {line} (hP : P.Ok) {O : Oracle P.Query} (hO : P.Good O) (hθ : P.Threshold (1 / 2)) :
    ((top P).chooseAt line).Sure ch fun t => ((1 / 2 : ℚ) : ℝ) ≤ t.real.adv O := by
  rintro _ ⟨S, -, _, -, rfl⟩
  have small : (P.eps : ℝ) < 1 / 2 / 2 := by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hθ.eps_lt
  calc ((1 / 2 : ℚ) : ℝ) ≤ 3 / 4 - P.eps := by
        push_cast
        linarith
    _ ≤ (top P : State ℝ P.n).adv O := adv_top hP hO
    _ = _ := congrArg (adv O) (real_top (𝕜 := 𝕜)).symm

end QL.P04.State

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator

/-! ## Proposition 5.6 -/

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] [Enc 𝕜] {P : Par} {ch : Choices 𝕜 P.n} {θ : ℚ}
  {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State 𝕜 P.n} {est : AllowedAnswers (estSig 𝕜 P.n)}

variable (P) in
/-- The queries of the algorithms: estimates are computed with bases as in Definition 5.1. -/
abbrev Par.Askable : (stepSig 𝕜 P.n).Query → Prop := Sum.elim P.Estimable ⊤

omit [Algebra 𝕜 ℝ] in
/-- A square root costs one call. -/
theorem State.choose_meets {line R} (h : (s.chooseAt line).Sure ch R) : (s.chooseAt line).Meets ch ⊤ 1 0 R :=
  .ask trivial fun S hS => .step (h _ ⟨S, hS, Alg.out_step.2 rfl⟩)

/-! ### One round -/

/-- What steps 1 and 2 lead to. -/
private structure Cut (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s t : State ℝ P.n) : Prop extends State.Keeps B s t where
  adm : P.Adm t.fam t.H
  high : ∀ i, gsSq t.N i ≤ 2 ^ (t.f - 1 - i) * P.F ^ 2
  change : t.f = s.f ∧ t.N.det = s.N.det ∧ (∀ O, t.bee₀ O = s.bee₀ O) ∨
    t.f < s.f ∧ (P.Ok → ∀ O, |t.bee₀ O - s.bee₀ O| ≤ P.eps)

omit [Enc 𝕜] in
private theorem norms_real (s : State 𝕜 P.n) (i : Fin s.f) : algebraMap 𝕜 ℝ (gsSq s.N i) = gsSq s.real.N i :=
  s.real_N ▸ (gsSq_map _ s.N i).symm

omit [Enc 𝕜] in
private theorem cut_spec (s : State 𝕜 P.n) (i : Fin s.f) (h : P.cut (gsSq s.N) ≤ i) : P.F ≤ √(gsSq s.real.N i) :=
  norms_real s i ▸ Nat.sInf_mem (s := {j | ∀ i : Fin s.f, j ≤ i → P.F ≤ √(algebraMap 𝕜 ℝ (gsSq s.N i))})
    ⟨s.f, fun i h => absurd i.2 h.not_gt⟩ i h

omit [Enc 𝕜] in
/-- `β_(j₀) < F`, so `β_i² ≤ 2^(j₀ - i) F²`. -/
private theorem cut_high (hr : IsReduced s.real.N) (i : Fin s.f) (h : i < P.cut (gsSq s.N)) :
    gsSq s.real.N i ≤ 2 ^ (P.cut (gsSq s.N) - 1 - i) * P.F ^ 2 := by
  have := Nat.notMem_of_lt_sInf (show P.cut (gsSq s.N) - 1 < P.cut (gsSq s.N) by omega)
  simp only [Set.mem_ofPred_eq, not_forall, not_le, norms_real] at this
  obtain ⟨j, hj, hF⟩ := this
  have e : j.1 = P.cut (gsSq s.N) - 1 := by by_contra; exact hF.not_ge (cut_spec s j (by omega))
  calc _ ≤ _ := hr.gsSq_le (i := j) (j := i) (by omega : i.1 ≤ j)
    _ ≤ 2 ^ (j - i : ℕ) * P.F ^ 2 := by gcongr; exact (lt_sq_of_sqrt_lt hF).le
    _ = _ := by rw [e]

private theorem adm_of {t : State ℝ P.n} (h : t.Ready B) (h' : t.l < P.k → ∀ i, P.low t.l ≤ √(gsSq t.N i)) :
    P.Adm t.fam t.H := fun i hi => by
  rcases lt_trichotomy i t.l with hl | rfl | hl
  exacts [fun a => absurd (a.2 ▸ h.fam.le_lev a) hl.not_ge, h.admAt_iff.2 (h' hi), h.adm i hl hi]

private theorem trim_spec (hc : ch.Fine) (h : s.real.Ready B) (hr : IsReduced s.real.N) (h₀ : P.cut (gsSq s.N) ≠ 0)
    (h₁ : ¬(s.l < P.k ∧ ∃ i : Fin s.f, i < P.cut (gsSq s.N) ∧ √(algebraMap 𝕜 ℝ (gsSq s.N i)) < P.low s.l)) :
    (trim s (P.cut (gsSq s.N))).Sure ch (Cut B s.real ·.real) := by
  intro t o
  have hh := cut_high hr
  have hF := cut_spec s
  have keeps := h.trim hc h₀ t o
  simp only [norms_real, not_and, not_exists, not_lt] at h₁
  unfold trim at o
  split_ifs at o with hlt
  · obtain ⟨S, -, _, -, rfl⟩ := o
    have g (i : Fin (P.cut (gsSq s.N))) : gsSq (s.real.restrict hlt.le).N i = gsSq s.real.N (i.castLE hlt.le) :=
      (h.toPre.restrict hlt.le (Nat.pos_of_ne_zero h₀)).2 ▸ gsSq_lead ..
    have key : let t := (s.restrict hlt.le).real
        (t.l < P.k → ∀ i, P.low t.l ≤ √(gsSq t.N i)) ∧ (∀ i, gsSq t.N i ≤ 2 ^ (t.f - 1 - i) * P.F ^ 2) ∧
          (P.Ok → ∀ O, |t.bee₀ O - s.real.bee₀ O| ≤ P.eps) := by
      rw [State.real_restrict]
      exact ⟨fun hl i => g i ▸ h₁ hl _ i.2, fun i => g i ▸ hh _ i.2,
        fun hP O => h.toPre.forget_restrict hP hlt hF⟩
    obtain ⟨long, high, change⟩ := key
    exact ⟨keeps, adm_of keeps.ready long, high, .inr ⟨hlt, change⟩⟩
  · obtain rfl : t = s := o
    have e : P.cut (gsSq t.N) = t.f := (P.cut_le _).antisymm (not_lt.1 hlt)
    rw [e] at hh h₁
    exact ⟨keeps, adm_of h fun hl i => h₁ hl i i.2, fun i => hh i i.2, .inl ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- The test of step 4. -/
private abbrev Stops (P : Par) (θ : ℚ) {f : ℕ} (Θ : Matrix (Fin f) (Fin f) ℚ) : Prop :=
  ((P.τ θ : ℚ) : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -((P.τ θ : ℚ) : ℝ) • 1

/-- The quadratic forms of `Θ̂` and `Θ` differ by at most `‖Θ̂ - Θ‖ ‖z‖²`. -/
private theorem abs_quad_sub_le {f : ℕ} {Θ' Θ : Matrix (Fin f) (Fin f) ℝ} {b : ℝ} (near : ‖Θ' - Θ‖ ≤ b) (z) :
    |quad Θ' z - quad Θ z| ≤ b * (z ⬝ᵥ z) :=
  (congrArg abs (congrFun (map_sub quad Θ' Θ) z)).ge.trans
    ((abs_quad_le _ z).trans (mul_le_mul_of_nonneg_right near (dotProduct_self_nonneg z)))

/-- The end of Step 1: a noise addition in step 4 changes `B(0)` by at most `2.35 ω τ`. -/
private theorem flat_change (hθ : P.Threshold θ) {s : State ℝ P.n} {Θ' Θ} (hΘ : s.IsTheta O Θ)
    (near : ‖Θ' - Θ‖ ≤ P.τ θ / 4) {z} (flat : |quad Θ' z| ≤ 1.1 * P.τ θ * (z ⬝ᵥ z)) {c : ℝ} (hc : 0 ≤ c)
    (small : c * (z ⬝ᵥ z) ≤ P.ω θ) : |s.bee O (c • vecMulVec z z) - s.bee₀ O| ≤ 2.35 * P.ω θ * P.τ θ := by
  have hR : (P.R : ℝ) ≤ P.M := mod_cast P.R_le_M
  have τ_pos := hθ.τ_pos.1
  have nonneg := dotProduct_self_nonneg z
  have flat_exact : |quad Θ z| ≤ 1.35 * P.τ θ * (z ⬝ᵥ z) := by
    linarith [abs_quad_sub_le near z, abs_sub_abs_le_abs_sub (quad Θ z) (quad Θ' z),
      abs_sub_comm (quad Θ z) (quad Θ' z)]
  have first_order : |c * quad Θ z| ≤ 1.35 * P.ω θ * P.τ θ :=
    calc _ = c * |quad Θ z| := by rw [abs_mul, abs_of_nonneg hc]
      _ ≤ c * (1.35 * P.τ θ * (z ⬝ᵥ z)) := by gcongr
      _ = 1.35 * (c * (z ⬝ᵥ z)) * P.τ θ := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ |c * quad Θ z| + |s.bee O (c • vecMulVec z z) - s.bee₀ O - c * quad Θ z| := by
        simpa [add_comm] using abs_add_le (c * quad Θ z) (_ - c * quad Θ z)
    _ ≤ 1.35 * P.ω θ * P.τ θ + P.R ^ 2 * (c * (z ⬝ᵥ z)) ^ 2 := add_le_add first_order (hΘ.rank_one hc z)
    _ ≤ 1.35 * P.ω θ * P.τ θ + P.M ^ 2 * P.ω θ ^ 2 := by gcongr
    _ = _ := by logs [Par.ω, Par.τ, hθ.bounds.1]

/-- The noise addition in step 4. -/
private theorem flat_spec (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) {Θ : Matrix (Fin s.f) (Fin s.f) ℚ}
    (hs : Θ.IsSymm) (hΘ : ¬Stops P θ Θ) : (addFlat θ s Θ).Sure ch fun t =>
    State.Keeps B s.real t.real ∧ t.f = s.f ∧ log s.real.N.det + 0.4 * P.ω θ ≤ log t.real.N.det ∧
      (P.Adm s.fam (re s.H) → ∀ O, (measure θ s).Out (P.accurate O) Θ →
        |t.real.bee₀ O - s.real.bee₀ O| ≤ 2.35 * P.ω θ * P.τ θ) := by
  rintro t ⟨w, chosen, added⟩
  replace added := Alg.out_step_bind.1 added
  obtain ⟨z0, hz⟩ := hc.flat Θ (P.τ θ) hs (mod_cast hθ.τ_pos.1) hΘ w chosen
  set z := algebraMap 𝕜 ℝ ∘ w
  have zz : norm₂ z ^ 2 = z ⬝ᵥ z := norm₂_sq z
  have zp : 0 < z ⬝ᵥ z := (dotProduct_self_nonneg z).lt_of_ne' (mt dotProduct_self_eq_zero.1 z0)
  obtain ⟨ω0, ω1⟩ := hθ.ω_pos
  obtain ⟨c₁, c₂⟩ := powBelow_spec (div_pos ω0 (zz ▸ zp : 0 < norm₂ z ^ 2))
  set c := powBelow (P.ω θ / norm₂ z ^ 2)
  rw [zz] at c₁ c₂ hz
  have c0 : (0 : ℝ) < c := lt_trans (by positivity) c₁
  rw [div_right_comm, div_lt_iff₀ zp] at c₁
  rw [le_div_iff₀ zp] at c₂
  have eΔ := re_smul_vecMulVec c w
  obtain ⟨-, rank, bee, det, -⟩ := State.noise_choose (B := B) _ t added
  rw [eΔ] at bee det
  refine ⟨h.noise hc (eΔ ▸ posSemidef_smul_vecMulVec c0.le z) t added, rank,
    (h.toValid.phi_flat ω0 ω1 c0 c₁).trans_eq (congrArg log det.symm), fun ha O o =>
      (congrArg (|· - _|) (bee O)).trans_le ?_⟩
  obtain ⟨Θ₀, hΘ₀⟩ := State.lem_raise (O := O) h.toValid
  exact flat_change hθ hΘ₀ (measure_sure hθ h.toValid ha hΘ₀ Θ o) hz c0.le c₂

/-- Steps 1 and 2, from the reduced basis on. -/
private theorem trim_meets (hc : ch.Fine) (h : s.real.Ready B) {s₁} (reduced : s.reduce.Out ch s₁)
    (h₀ : ¬P.cut (gsSq s₁.N) = 0) : (trim s₁ (P.cut (gsSq s₁.N))).Meets ch ⊤ 1 0 fun t =>
      ¬(s₁.l < P.k ∧ ∃ i : Fin s₁.f, i < P.cut (gsSq s₁.N) ∧ √(algebraMap 𝕜 ℝ (gsSq s₁.N i)) < P.low s₁.l) →
        Cut B s.real t.real := by
  obtain ⟨keeps, bee, det, red⟩ := h.reduce hc s₁ reduced
  have rank : s₁.f = s.f := by
    obtain ⟨T, -, _, -, rfl⟩ := reduced
    rfl
  have trimmed {j} : (trim s₁ j).Meets ch ⊤ 1 0 ((trim s₁ j).Out ch) := by
    unfold trim
    split
    exacts [State.choose_meets fun _ => id, .pure rfl]
  refine trimmed.imp fun t trimmed h₁ => ?_
  have c := trim_spec hc keeps.ready red h₀ h₁ t trimmed
  exact ⟨keeps.trans c.toKeeps, c.adm, c.high, by simpa only [bee, det, rank] using c.change⟩

/-- A round returns YES in step 1 or 2, or it goes on with a state `t`. -/
private theorem round_out (hc : ch.Fine) (h : s.real.Ready B) : (exploreRound θ s).Sure (est.add ch) fun r =>
    r = .inr none ∧ (P.Ok → P.γ < minNormalizedDet (rowLat B) → ∀ O, s.real.adv O ≤ P.eps) ∨
      ∃ t : State 𝕜 P.n, Cut B s.real t.real ∧ ∃ Θ, (measure θ t).Out est Θ ∧
        (Stops P θ Θ ∧ r = .inr (some t) ∨ ¬Stops P θ Θ ∧ ∃ u, (addFlat θ t Θ).Out ch u ∧ r = .inl u) := by
  walk [exploreRound, stopOrAdd, trim_meets hc h]
  · next zero => -- step 1: `j₀ = 0`
    obtain ⟨keeps, bee, -⟩ := h.reduce hc s₁ hs₁
    refine .inl ⟨trivial, fun hP _ O => ?_⟩
    have := keeps.ready.toPre.forget_all (O := O) hP fun i => cut_spec s₁ i (zero ▸ Nat.zero_le _)
    rwa [State.adv, keeps.inf, bee] at this
  · next short => -- step 2: a Gram-Schmidt norm is small
    obtain ⟨keeps, -, -, red⟩ := h.reduce hc s₁ hs₁
    obtain ⟨hl, i, -, hi⟩ := short
    exact .inl ⟨trivial, fun _ hno => absurd (keeps.ready.toPre.low_lt hno hl red i) (norms_real s₁ i ▸ hi).not_gt⟩
  · next long stops => -- step 4: the state is returned
    exact .inr ⟨s₂, hs₂ long, Θ, hΘ, .inl ⟨stops, rfl⟩⟩
  · next long continues => -- step 4: the noise addition
    exact .inr ⟨s₂, hs₂ long, Θ, hΘ, .inr ⟨continues, t, ht, rfl⟩⟩

/-- PAPER. P04 Algorithm 5.5: a round that adds noise passes through a state after step 2, so that it is a step
`Trace.more`. -/
theorem round_split : (exploreRound θ s).Sure (est.add ch) fun r => ∀ t', r = .inl t' →
    ∃ u, Trimmed ch s u ∧ (stopOrAdd θ u).Out (est.add ch) (.inl t') := by
  refine .bind (.inr fun _ => id) fun s₁ reduced => .step_bind (.step_bind ?_)
  refine .ite (fun _ => .pure nofun) fun nonzero => .bind (.inr fun _ => id) fun u trimmed => ?_
  refine .whether (fun _ => .pure nofun) fun long r out t' e => ?_
  exact ⟨u, ⟨s₁, reduced, nonzero, trimmed, long⟩, e ▸ out⟩

private theorem add_out : (stopOrAdd θ s).Sure (est.add ch) fun r => ∀ t', r = .inl t' →
    ∃ Θ, (measure θ s).Out est Θ ∧ ¬Stops P θ Θ ∧ (addFlat θ s Θ).Out ch t' := by
  refine .bind (.inl fun _ => id) fun Θ measured => .whether (fun _ => .pure nofun) fun continues => ?_
  exact .bind (.inr fun _ => id) fun t added => .pure fun _ e => ⟨Θ, measured, continues, Sum.inl.inj e ▸ added⟩

/-- For all estimates: a round makes at most `n² + 5` calls, the estimates with bases as in Definition 5.1; the output
has bases as in Definition 5.1. -/
theorem exploreRound_meets (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) :
    (exploreRound θ s).Meets (est.add ch) P.Askable (P.n ^ 2 + 5) (P.n ^ 2 + 5)
    (Sum.elim (fun t => State.Keeps B s.real t.real)
      fun o => ∀ t ∈ o, State.Keeps B s.real t.real ∧ P.Adm t.fam (re t.H)) := by
  have outputs : (exploreRound θ s).Sure (est.add ch) (Sum.elim (fun t => State.Keeps B s.real t.real)
      fun o => ∀ t ∈ o, State.Keeps B s.real t.real ∧ P.Adm t.fam (re t.H)) := fun r o => by
    obtain ⟨rfl, -⟩ | ⟨t, ht, Θ, hΘ, ⟨-, rfl⟩ | ⟨hs, u, hu, rfl⟩⟩ := round_out hc h _ o
    · nofun
    · exact fun _ e => Option.some.inj e ▸ ⟨ht.toKeeps, ht.adm⟩
    · exact ht.toKeeps.trans (flat_spec hc hθ ht.ready (measure_symm _ hΘ) hs u hu).1
  refine (Alg.Meets.and (P := ⊤) ?_ outputs).imp fun _ => And.right
  have reduce : s.reduce.Meets ch ⊤ 1 0 (s.reduce.Out ch) :=
    .ask trivial fun T hT => .step ⟨T, hT, Alg.out_step.2 rfl⟩
  walk [exploreRound, stopOrAdd, addFlat, State.chooseAt, trim_meets hc h, measure_meets (B := B) hθ]
  · next long => exact (hs₂ long).ready.toValid
  · next long => exact (hs₂ long).adm

/-! ### The loop -/

/-- An invariant of the state and of the number of rounds that are left. -/
private theorem explore_loop {ans} {Q} (I : State 𝕜 P.n → ℕ → Prop) (h₀ : I s ⌊P.M ^ 9 / θ⌋₊) (hz : ∀ t, I t 0 → Q none)
    (h : ∀ t m, I t (m + 1) → (exploreRound θ t).Sure ans (Sum.elim (I · m) Q)) : (explore θ s).Sure ans Q := by
  refine .loop (fun p => I p.1 p.2) h₀ ?_
  rintro ⟨t, _ | m⟩ ht
  · exact .step_bind (.pure (hz t ht))
  walk [exploreBody, h t m ht]
  cases r <;> exact hr

/-- For all estimates: Algorithm 5.5 ends, and all estimates are computed with bases as in Definition 5.1. -/
theorem explore_meets (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) :
    (explore θ s).Meets (est.add ch) P.Askable ((⌊P.M ^ 9 / θ⌋₊ + 1) * (P.n ^ 2 + 5))
      ((⌊P.M ^ 9 / θ⌋₊ + 1) * (P.n ^ 2 + 6))
      fun o => ∀ t ∈ o, State.Keeps B s.real t.real ∧ P.Adm t.fam (re t.H) := by
  refine .loop_measure (fun p : State 𝕜 P.n × ℕ => State.Keeps B s.real p.1.real) (·.2) h.keeps fun p hp => ?_
  walk [exploreBody, exploreRound_meets hc hθ hp.ready]
  next left =>
    obtain t | o := r
    exacts [⟨hp.trans hr, Nat.sub_one_lt left⟩, fun t e => ⟨hp.trans (hr t e).1, (hr t e).2⟩]

theorem explore_keeps (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) {t}
    (o : (explore θ s).Out (est.add ch) (some t)) : State.Keeps B s.real t.real ∧ P.Adm t.fam (re t.H) :=
  (explore_meets hc hθ h).sure _ o t rfl

/-- PAPER. P04 Proposition 5.6, part (a). The output is a state with the same index, so it has an operator `Θ`
(`State.lem_raise`). -/
theorem pe_stop (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) :
    (explore θ s).Sure ((P.accurate O).add ch) fun o => ∀ t ∈ o, (t.real.Ready B ∧ t.l = s.l) ∧
      t.real.Definite O (3 / 4 * P.τ θ) ∧ (t.l < P.k → P.AdmAt t.fam (re t.H) t.l) := by
  refine fun o out t ht => ⟨?_, ?_⟩
  · have keeps := (explore_keeps hc hθ h (Option.mem_def.1 ht ▸ out)).1
    exact ⟨keeps.ready, keeps.l⟩
  revert o t
  refine explore_loop (fun t _ => t.real.Ready B) h (by simp) fun s _ h r o => ?_
  rcases round_out hc h _ o with ⟨rfl, -⟩ | ⟨t, ht, Θ, hΘ, ⟨hs, rfl⟩ | ⟨hs, u, hu, rfl⟩⟩
  · simp
  · rintro _ ⟨⟩
    refine ⟨fun Θ₀ hΘ₀ => ?_, ht.adm _⟩
    have near z := abs_le.1 (abs_quad_sub_le (measure_sure hθ ht.ready.toValid ht.adm hΘ₀ Θ hΘ) z)
    refine hs.imp (fun lower => le_of_quad (isSymm_one.smul _) hΘ₀.1 fun z => ?_)
      fun upper => le_of_quad hΘ₀.1 (isSymm_one.smul _) fun z => ?_
    · have estimate := quad_mono lower z
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, quad_one] at estimate ⊢
      linarith [near z]
    · have estimate := quad_mono upper z
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, quad_one] at estimate ⊢
      linarith [near z]
  · exact (flat_spec hc hθ ht.ready (measure_symm _ hΘ) hs u hu).1.ready

/-- A round that adds noise continues a sequence in the sense of 5.6 (b). -/
private theorem Trace.round {s₀ t t' c d} (h : Trace θ ch O s₀ t c d)
    (o : (exploreRound θ t).Out ((P.accurate O).add ch) (.inl t')) :
    ∃ d', Trace θ ch O s₀ t' (c + 1) d' ∧ |t'.real.bee₀ O - t.real.bee₀ O| ≤ d' - d := by
  obtain ⟨u, trimmed, added⟩ := round_split _ o t' rfl
  exact ⟨_, h.more trimmed added, (abs_sub_le _ (u.real.bee₀ O) _).trans (by linarith)⟩

/-- A run of Algorithm 5.5 continues a sequence in the sense of 5.6 (b), and `d - d₀` bounds the change of `B(0)`. -/
theorem explore_trace {s₀ c₀ d₀} (h : Trace θ ch O s₀ s c₀ d₀) : (explore θ s).Sure ((P.accurate O).add ch) fun o =>
    ∀ t ∈ o, ∃ c d, Trace θ ch O s₀ t c d ∧ |t.real.bee₀ O - s.real.bee₀ O| ≤ d - d₀ := by
  refine explore_loop (fun t _ => ∃ c d, Trace θ ch O s₀ t c d ∧ |t.real.bee₀ O - s.real.bee₀ O| ≤ d - d₀)
    ⟨_, _, h, by simp⟩ (by simp) ?_
  rintro t - ⟨c, d, ht, hd⟩ (r | _ | r) o
  · obtain ⟨d', trace, change⟩ := ht.round o
    exact ⟨_, d', trace, (abs_sub_le _ (t.real.bee₀ O) _).trans (by linarith)⟩
  · simp
  · rintro _ ⟨⟩
    exact ⟨_, _, ht.stop o, (abs_sub_le _ (t.real.bee₀ O) _).trans (by linarith)⟩

/-- Steps 1 to 3 along a sequence; `c₁` is the number of noise additions since the last restriction. -/
private structure Along (O : Oracle P.Query) (B : Matrix (Fin P.n) (Fin P.n) ℝ) (θ : ℚ) (t : State ℝ P.n) (c d c₁ : ℝ) :
    Prop where
  ready : t.Ready B
  stay : c₁ ≤ P.stay θ
  phi : 0.4 * P.ω θ * c₁ ≤ log t.N.det - 2 * t.f * log (P.e t.l * P.γi t.l / √2)
  count : c ≤ (P.n - t.f) * P.stay θ + c₁
  change : d ≤ 2.35 * P.ω θ * P.τ θ * c + (P.n - t.f) * P.eps

private theorem one_le_stay (hθ : P.Threshold θ) : 1 ≤ P.stay θ := by
  have := log_nonneg (Par.one_le_ratio (P := P))
  have := hθ.ω_pos.1
  exact le_add_of_nonneg_right (by positivity)

private theorem Along.cut (hP : P.Ok) (hθ : P.Threshold θ) (hno : P.γ < minNormalizedDet (rowLat B))
    {s t : State ℝ P.n} {c d c₁} (h : Along O B θ s c d c₁) (ht : Cut B s t) :
    ∃ c₁, Along O B θ t c (d + |t.bee₀ O - s.bee₀ O|) c₁ := by
  rcases ht.change with ⟨rank, det, bee⟩ | ⟨hf, hε⟩
  · refine ⟨c₁, ht.ready, h.stay, ?_, rank ▸ h.count, by simpa [rank, bee] using h.change⟩
    rw [det, ht.l, rank]
    exact h.phi
  · have hf' : (t.f : ℝ) + 1 ≤ s.f := mod_cast hf
    have := one_le_stay hθ
    have : (0 : ℝ) ≤ P.eps := by positivity
    exact ⟨0, ht.ready, by linarith, by simpa using ht.ready.le_phi hno, by nlinarith [h.count, h.stay],
      by nlinarith [h.change, hε hP O]⟩

private theorem Trace.along (hP : P.Ok) (hc : ch.Fine) (hθ : P.Threshold θ)
    (hno : P.γ < minNormalizedDet (rowLat B)) (h : s.real.Ready B) {t c d} (ht : Trace θ ch O s t c d) :
    ∃ c₁, Along O B θ t.real c d c₁ := by
  have ω0 := hθ.ω_pos.1
  induction ht with
  | refl =>
    have hf : (0 : ℝ) ≤ P.n - s.real.f := sub_nonneg.2 (mod_cast h.f_pos.2)
    have := one_le_stay hθ
    exact ⟨0, h, by linarith, by simpa using h.le_phi hno, by simp only [Nat.cast_zero]; positivity,
      by simpa using mul_nonneg hf (mod_cast Par.eps_pos.le)⟩
  | @more t u t' c d _ trimmed o ih =>
    obtain ⟨c₁, ih⟩ := ih
    obtain ⟨s₁, reduced, nonzero, trimmed, long⟩ := trimmed
    have hu := (trim_meets hc ih.ready reduced nonzero).sure u trimmed long
    obtain ⟨Θ, hΘ, hs, added⟩ := add_out _ o t' rfl
    obtain ⟨c₂, a⟩ := ih.cut hP hθ hno hu
    obtain ⟨keeps, rank, gain, change⟩ := flat_spec hc hθ hu.ready (measure_symm _ hΘ) hs _ added
    have rank : t'.real.f = u.real.f := rank
    refine ⟨c₂ + 1, keeps.ready, ?_, ?_, ?_, ?_⟩
    · rw [Par.stay, add_comm, add_le_add_iff_left, le_div_iff₀' (by positivity)]
      exact a.phi.trans (hu.ready.phi_le hP hu.high)
    · rw [keeps.l, show (t'.real.f : ℝ) = u.real.f from congrArg _ rank]
      linarith [a.phi]
    · rw [rank]
      push_cast
      linarith [a.count]
    · rw [rank]
      push_cast
      linarith [a.change, change hu.adm O hΘ]
  | stop _ o ih =>
    obtain ⟨c₁, ih⟩ := ih
    rcases round_out hc ih.ready _ o with ⟨⟨⟩, -⟩ | ⟨u, hu, Θ, hΘ, ⟨-, ⟨⟩⟩ | ⟨-, _, -, ⟨⟩⟩⟩
    exact ih.cut hP hθ hno hu
  | noise Δ _ hΔ o ih =>
    obtain ⟨c₁, ih⟩ := ih
    have ready := (ih.ready.noise hc hΔ _ o).ready
    obtain ⟨-, -, -, det, -⟩ := State.noise_choose (B := B) Δ _ o
    have phi := (ih.ready.phi_noise hΔ).trans_eq (congrArg log det.symm)
    obtain ⟨S, -, _, -, rfl⟩ := o
    exact ⟨c₁, ready, ih.stay, ih.phi.trans (sub_le_sub_right phi _), ih.count, ih.change⟩

/-- Steps 3 and 4: the number of noise additions and the total change of `B(0)`. -/
private theorem Trace.small (hP : P.Ok) (hc : ch.Fine) (hθ : P.Threshold θ) (hno : P.γ < minNormalizedDet (rowLat B))
    (h : s.real.Ready B) {t c d} (ht : Trace θ ch O s t c d) : c < P.M ^ 9 / θ ∧ d < θ / 4 := by
  obtain ⟨c₁, along⟩ := ht.along hP hc hθ hno h
  have rank : (1 : ℝ) ≤ t.real.f := mod_cast along.ready.f_pos.1
  have stay := one_le_stay hθ
  have few : (c : ℝ) < P.M ^ 9 / θ :=
    calc (c : ℝ) ≤ (P.n - t.real.f) * P.stay θ + P.stay θ := by linarith [along.count, along.stay]
      _ ≤ P.n * P.stay θ := by nlinarith
      _ < _ := hθ.stay_lt
  refine ⟨mod_cast few, ?_⟩
  calc d ≤ 2.35 * P.ω θ * P.τ θ * c + (P.n - t.real.f) * P.eps := along.change
    _ ≤ 2.35 * P.ω θ * P.τ θ * c + P.n * P.eps := by
      gcongr
      linarith
    _ < _ := hθ.change_lt few

/-- PAPER. P04 Proposition 5.6, part (b), last assertion, for one run that continues a sequence with `c` noise
additions: `t 0, …, t m` are the states at the beginning of its rounds. The bound for the number of rounds is not
reached, and the last round returns a state or adds noise if the advantage exceeds `ε`. -/
theorem pe_run (hP : P.Ok) (hc : ch.Fine) (hθ : P.Threshold θ) (hno : P.γ < minNormalizedDet (rowLat B))
    (h : s.real.Ready B) {t : ℕ → State 𝕜 P.n} {c d} (ht : Trace θ ch O s (t 0) c d) {m : ℕ}
    (run : ∀ i < m, (exploreRound θ (t i)).Out ((P.accurate O).add ch) (.inl (t (i + 1)))) :
    c + m < ⌊P.M ^ 9 / θ⌋₊ ∧ (P.eps < (t m).real.adv O →
      ¬(exploreRound θ (t m)).Out ((P.accurate O).add ch) (.inr none)) := by
  have ⟨d', last⟩ : ∃ d', Trace θ ch O s (t m) (c + m) d' := by
    induction m with
    | zero => exact ⟨_, ht⟩
    | succ m ih =>
      obtain ⟨_, earlier⟩ := ih fun i hi => run i (by omega)
      exact (earlier.round (run m (by omega))).imp fun _ => And.left
  have few := (last.small hP hc hθ hno h).1
  rw [← hθ.floor, Nat.cast_lt] at few
  refine ⟨few, fun adv o => ?_⟩
  obtain ⟨_, along⟩ := last.along hP hc hθ hno h
  rcases round_out hc along.ready _ o with ⟨-, small⟩ | ⟨u, -, Θ, -, ⟨-, ⟨⟩⟩ | ⟨-, _, -, ⟨⟩⟩⟩
  exact absurd (small hP hno O) adv.not_ge

/-- PAPER. P04 Proposition 5.6, part (b): `t` is a state of a sequence that starts at `s`, `c` is the number of noise
additions of the runs so far, and `d` is the sum of the changes of `B(0)` in them. A run on `t` returns YES only after
rounds that lead to a state with advantage at most `ε` (for one given run: `pe_run`). -/
theorem pe_no (hP : P.Ok) (hc : ch.Fine) (hθ : P.Threshold θ) (hno : P.γ < minNormalizedDet (rowLat B))
    (h : s.real.Ready B) {t c d} (ht : Trace θ ch O s t c d) : c < P.M ^ 9 / θ ∧ d < θ / 4 ∧
      (explore θ t).Sure ((P.accurate O).add ch) fun o =>
        o = none → ∃ u, Rounds θ ch O t u ∧ u.real.adv O ≤ P.eps := by
  obtain ⟨few, change⟩ := ht.small hP hc hθ hno h
  have current {u c d} (hu : Trace θ ch O s u c d) := pe_run hP hc hθ hno h (t := fun _ => u) hu (m := 0) nofun
  refine ⟨few, change, explore_loop (fun u m => Rounds θ ch O t u ∧
    ∃ c d, Trace θ ch O s u c d ∧ ⌊P.M ^ 9 / θ⌋₊ ≤ c + m) ⟨.refl, c, d, ht, by omega⟩ ?_ ?_⟩
  · rintro u ⟨-, c, d, hu, reached⟩ -- the bound for the number of rounds is not reached
    exact absurd reached (current hu).1.not_ge
  · rintro u m ⟨run, c, d, hu, left⟩ (u' | _ | u') round
    · obtain ⟨d', trace, -⟩ := hu.round round
      exact ⟨run.tail round, _, d', trace, by omega⟩
    · exact fun _ => ⟨u, run, not_lt.1 fun large => (current hu).2 large round⟩
    · nofun

/-- A run on a state with advantage at least `3θ/4 - d`, where `d` is the change so far, returns a state (proofs of
6.3 (b) and 7.13 (b)). -/
theorem explore_no (hP : P.Ok) (hc : ch.Fine) (hθ : P.Threshold θ)
    (hno : P.γ < minNormalizedDet (rowLat B)) {s₀ : State 𝕜 P.n} (h₀ : s₀.real.Ready B) {c d}
    (ht : Trace θ ch O s₀ s c d) (hadv : 3 / 4 * θ - d ≤ s.real.adv O) :
    (explore θ s).Sure ((P.accurate O).add ch) fun o => ∃ t ∈ o, ∃ c' d', Trace θ ch O s₀ t c' d' ∧
      s.real.adv O + d - d' ≤ t.real.adv O := by
  obtain ⟨_, along⟩ := ht.along hP hc hθ hno h₀
  have kept {t : State ℝ P.n} {d'} (inf : t.beeInf O = s.real.beeInf O) (near : |t.bee₀ O - s.real.bee₀ O| ≤ d' - d) :
      s.real.adv O + d - d' ≤ t.adv O := by
    simp only [State.adv, inf]
    linarith [abs_sub_le (s.real.bee₀ O) (t.bee₀ O) (s.real.beeInf O), abs_sub_comm (t.bee₀ O) (s.real.bee₀ O)]
  have rounds {u} (run : Rounds θ ch O s u) : State.Keeps B s.real u.real ∧
      ∃ c' d', Trace θ ch O s₀ u c' d' ∧ |u.real.bee₀ O - s.real.bee₀ O| ≤ d' - d := by
    induction run with
    | refl => exact ⟨along.ready.keeps, c, d, ht, by simp⟩
    | @tail u u' _ round ih =>
      obtain ⟨keeps, c', d', trace, near⟩ := ih
      obtain ⟨d'', trace', change⟩ := trace.round round
      exact ⟨keeps.trans ((exploreRound_meets hc hθ keeps.ready).sure _ round), _, d'', trace',
        (abs_sub_le _ (u.real.bee₀ O) _).trans (by linarith)⟩
  rintro (_ | t) o
  · obtain ⟨u, run, small⟩ := (pe_no hP hc hθ hno h₀ ht).2.2 _ o rfl
    obtain ⟨keeps, c', d', trace, near⟩ := rounds run
    refine absurd small (not_le.2 ?_)
    calc (P.eps : ℝ) < θ / 2 := hθ.eps_lt
      _ ≤ s.real.adv O + d - d' := by linarith [(pe_no hP hc hθ hno h₀ trace).2.1]
      _ ≤ _ := kept (keeps.inf O) near
  · obtain ⟨c', d', trace, near⟩ := explore_trace ht _ o t rfl
    exact ⟨t, rfl, c', d', trace, kept ((explore_keeps hc hθ along.ready o).1.inf O) near⟩

/-- PAPER. P04, after Algorithm 5.5: the vector `z` of step 4 exists, even with 1 for 1.1: an eigenvector for an
eigenvalue in `[-τ, τ]`, or a linear combination of two eigenvectors for eigenvalues of different signs. -/
theorem exists_flat {ι : Type} [Fintype ι] [DecidableEq ι] {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) {τ : ℝ} (hτ : 0 < τ)
    (h : ¬(τ • 1 ≤ Θ ∨ Θ ≤ -τ • 1)) : ∃ z, z ≠ 0 ∧ |quad Θ z| ≤ τ * norm₂ z ^ 2 := by
  obtain ⟨O, d, hs⟩ := hΘ.exists_spectral
  simp only [hs.smul_le_iff, hs.le_smul_iff, not_or, not_forall, not_le] at h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  by_cases hi : ∃ i, |d i| ≤ τ
  · obtain ⟨i, hi⟩ := hi
    exact ⟨O.col i, fun e => by simpa [e] using col_dotProduct_self hs.left i,
      by rwa [hs.quad_col, norm₂_sq, col_dotProduct_self hs.left, mul_one]⟩
  simp only [not_exists, not_le, lt_abs] at hi
  have a0 : 0 < -d a := hτ.trans ((hi a).resolve_left ha.not_gt)
  have b0 : 0 < d b := hτ.trans ((hi b).resolve_right (by linarith))
  have ne : a ≠ b := fun e => by rw [e] at a0; linarith
  have coord (x : ι → ℝ) : Oᵀ *ᵥ O *ᵥ x = x := by rw [mulVec_mulVec, hs.left, one_mulVec]
  refine ⟨O *ᵥ (Pi.single a √(d b) + Pi.single b √(-d a)), fun e => ?_,
    le_of_eq_of_le ?_ (mul_nonneg hτ.le (sq_nonneg _))⟩
  · have := congrFun (coord (Pi.single a √(d b) + Pi.single b √(-d a))) a
    simp only [e, mulVec_zero, Pi.zero_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, add_zero] at this
    exact (sqrt_pos.2 b0).ne this
  · rw [abs_eq_zero, hs.quad_eq, coord, Fintype.sum_eq_add a b ne fun c hc => by simp [hc.1, hc.2]]
    simp [ne, ne.symm, sq_sqrt a0.le, sq_sqrt b0.le, mul_comm]

/-- PAPER. P04, after Definition 4.2: one may take `Φ = N^(1/2)`. -/
theorem isRoot_sqrt {f : ℕ} {N : Matrix (Fin f) (Fin f) ℝ} (hN : N.PosDef) :
    IsUnit (CFC.sqrt N).det ∧ IsRoot N (CFC.sqrt N) := by
  rw [IsRoot, hN.posSemidef.sqrt_mul_transpose]
  exact ⟨hN.isUnit_det_sqrt, (smul_le_smul_of_nonneg_right (by norm_num) hN.posSemidef.nonneg).trans (one_smul ℝ N).le,
    le_rfl⟩

/-- The choices exist; with `c = 1`, `ς = 0` these are the printed algorithms. -/
theorem exists_choices (P : Par) : ∃ ch : Choices ℝ P.n, ch.Coarse P 1 0 ∧ ∀ q, ∃ a, ch q a := by
  have re_eq {ι κ : Type} (A : Matrix ι κ ℝ) : re A = A := rfl
  have red f (G : Matrix (Fin f) (Fin f) ℝ) : ∃ T : Matrix (Fin f) (Fin f) ℤ, G.PosDef →
      IsUnit T.det ∧ IsReduced (T.map (↑) * G * (T.map (↑))ᵀ) := by
    by_cases h : G.PosDef
    exacts [(exists_reduced h).imp fun _ h _ => h, ⟨0, fun h' => absurd h' h⟩]
  have flat f (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) : ∃ z : Fin f → ℝ, Θ.IsSymm → 0 < τ →
      ¬((τ : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -(τ : ℝ) • 1) → z ≠ 0 ∧ |quad (re Θ) z| ≤ 1.1 * τ * norm₂ z ^ 2 := by
    by_cases h : Θ.IsSymm ∧ 0 < τ ∧ ¬((τ : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -(τ : ℝ) • 1)
    · have τ0 : (0 : ℝ) < τ := mod_cast h.2.1
      obtain ⟨z, ne, small⟩ := exists_flat (h.1.map _) τ0 h.2.2
      exact ⟨z, fun _ _ _ => ⟨ne, small.trans (by gcongr; linarith)⟩⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  have dich f (Q : Op P.n f ℚ) : ∃ x : Matrix (Fin f) (Fin f) ℝ ⊕ Op P.n f ℝ, Dims P.n f P.h → (re Q).PosSemidef →
      x.elim (fun Z => Dual P.h (re Q) Z) fun S => Primal P.h (re Q) S := by
    by_cases h : Dims P.n f P.h ∧ (re Q).PosSemidef
    · rcases prop_dichotomy h.1 h.2 with ⟨S, h⟩ | ⟨Z, h⟩
      exacts [⟨.inr S, fun _ _ => h⟩, ⟨.inl Z, fun _ _ => h⟩]
    · exact ⟨.inl 0, fun a b => absurd ⟨a, b⟩ h⟩
  choose red hred using red
  choose flat hflat using flat
  choose dich hdich using dich
  let pick : ∀ q, (pickSig ℝ P.n).Answer q
    | .inl x => red _ x.2
    | .inr (.inl x) => (CFC.sqrt x.2 : Matrix _ _ ℝ)
    | .inr (.inr (.inl x)) => flat _ x.2.1 x.2.2
    | .inr (.inr (.inr (.inl x))) => dich _ x.2
    | .inr (.inr (.inr (.inr (.inl x)))) =>
      if ‖ups (re x.2.1) x.2.2‖ < bst x.1 P.h then none else some (stretch P.h (re x.2.1) x.2.2)
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => (P.s / 8 / ‖x.2‖ : ℝ)
    | .inr (.inr (.inr (.inr (.inr (.inr _))))) => (0 : ℕ)
  refine ⟨fun q a => a = pick q, ⟨⟨fun G hG _ e => e ▸ hred _ G hG, fun N hN _ e => e ▸ ?_,
    fun Θ τ a b c _ e => e ▸ hflat _ Θ τ a b c⟩, fun Q a b _ e => e ▸ hdich _ Q a b,
      fun Q Z hd hQ hZ _ e => e ▸ ?_, fun Q S v hd hQ hS hv _ e => e ▸ ?_⟩, fun q => ⟨_, rfl⟩⟩
  · exact (isRoot_sqrt hN).2
  · dsimp only [pick]
    split_ifs with small
    · exact small
    · exact ⟨(one_mul _).trans_le (not_lt.1 small), (lo_dim hd hQ hZ).2.1, le_rfl, by simp [re_eq]⟩
  · have := norm_pos_iff.2 (hv.ne_zero hd hQ hS)
    have s0 : (0 : ℝ) < P.s := mod_cast Par.s_pos
    simp only [re_eq, pick] at this ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ this.ne']
    exact ⟨by linarith, le_rfl⟩

end QL.P04
