/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Coarse.Rung
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Text.Alg.Runs.History
import QL.P04.Prelim.Lattice
import QL.P04.Explore.CoarseDefinite
import QL.P04.State.Flat
import QL.Num.Logs.Basic
import QL.Analysis.Operator.DetTrace

/-! # Paper 4, Section 7.3: Proposition 7.13 -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator

variable {P : Par}

/-! ## The numbers of updates and of noise additions -/

/-- The display in part (a): fewer than `M³` updates, each with `|⟨v, g_j⟩| ≤ η M⁻⁴`. -/
private theorem updates_small {r f : ℕ} (h : r < P.M ^ 3) (hf : f ≤ P.n) {η : ℝ} (hη : 0 < η) :
    r * (4 * f * P.s ^ 2 / η ^ 2 * (η / P.M ^ 4) ^ 2) ≤ 1 / (2 * tt P.h ^ 2) :=
  calc _ ≤ P.M ^ 3 * (4 * f * P.s ^ 2 / η ^ 2 * (η / P.M ^ 4) ^ 2) := by gcongr; exact_mod_cast h.le
    _ ≤ 1 / P.M ^ 3 := by logs [Par.four_le hf]
    _ ≤ _ := by logs [P.eight_le_h, P.h_le_M, P.le_M', tt]

/-- A noise addition in step 5 multiplies the potential by at most `1 - P.decay`. -/
private noncomputable def Par.decay (P : Par) : ℝ := 0.16 / (P.h * P.χ ^ 2)

@[sign] private theorem Par.one_le_χ : (1 : ℝ) ≤ P.χ := by logs [P.eight_le_h, χ]

private theorem Par.decay_le_one : P.decay ≤ 1 := by logs [P.eight_le_h, decay]

/-- The number of noise additions in step 5. -/
private theorem moves_lt {j : ℕ} (h : 0.48 / (P.χ : ℝ) ≤ 3 * P.h * P.n * P.χ * (1 - P.decay) ^ j) :
    j + 1 < P.W / 32 := by
  have eight := P.eight_le_h
  have n_le := P.n_le_pow_h
  grw [Real.one_sub_pow_le_exp P.decay_le_one j] at h
  have exponent : j * P.decay ≤ log (7 * P.h * P.n * P.χ ^ 2) := by logs
  have log_le : log (7 * P.h * P.n * P.χ ^ 2) ≤ 20 * P.h := by logs [Par.χ]
  have count : (j + 1 : ℝ) ≤ 126 * 10 ^ 18 * P.h ^ 12 :=
    calc (j + 1 : ℝ) ≤ 1 + P.h * P.χ ^ 2 / 0.16 * log (7 * P.h * P.n * P.χ ^ 2) := by
          rw [add_comm, ← inv_div, ← Par.decay, add_le_add_iff_left, le_inv_mul_iff₀' (by rw [Par.decay]; positivity)]
          exact exponent
      _ ≤ 1 + P.h * P.χ ^ 2 / 0.16 * (20 * P.h) := by gcongr
      _ = 1 + 125 * 10 ^ 18 * P.h ^ 12 := by
        rw [Par.χ]
        push_cast
        ring
      _ ≤ _ := by linarith [show (1 : ℝ) ≤ P.h ^ 12 from one_le_pow₀ (by num)]
  have le_W := P.le_W
  norm_cast at count
  omega

variable {𝕜 : Type} {s : State 𝕜 P.n}

private theorem quad_updated (p : Op P.n s.f ℚ × ℕ) (g) (v : Matrix (Fin P.n) (Fin s.f) ℝ) :
    quad (re (updated s p g).1) (vec v) =
      quad (re p.1) (vec v) + 4 * s.f * P.s ^ 2 / P.η s.l ^ 2 * frobIp (re g) v ^ 2 := by
  rw [re_updated, map_add quad, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul, quad_vecMulVec, frobIp]

section
variable {g x : ℕ → Matrix (Fin P.n) (Fin s.f) ℝ} {r : ℕ}

variable (s) in
/-- The operator `Q` after the updates with `g_0, …, g_(r-1)`. -/
private noncomputable def accu (g : ℕ → Matrix (Fin P.n) (Fin s.f) ℝ) (r : ℕ) : Op P.n s.f ℝ :=
  (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℝ) • ∑ l ∈ Finset.range r, vecMulVec (vec (g l)) (vec (g l))

variable (s) in
/-- The hypotheses of Lemma 7.6 on an update of `Q` with `g` at `x`. -/
private structure Accounted (Q : Op P.n s.f ℝ) (g x : Matrix (Fin P.n) (Fin s.f) ℝ) : Prop where
  grad : frob g ≤ 3
  point : ‖x‖ ≤ P.s / 8
  good : quad Q (vec x) ≤ 48 * frob x ^ 2
  large : P.η s.l / 2 ≤ |frobIp g x|

/-- One more update, with `g'` at `x'`. -/
private theorem accounted_snoc (h : ∀ i < r, Accounted s (accu s g i) (g i) (x i)) {g' x'}
    (h' : Accounted s (accu s g r) g' x') :
    (∀ i < r + 1, Accounted s (accu s (Function.update g r g') i) (Function.update g r g' i)
      (Function.update x r x' i)) ∧
      accu s (Function.update g r g') (r + 1) =
        accu s g r + (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℝ) • vecMulVec (vec g') (vec g') := by
  have old {i} (hi : i ≤ r) : accu s (Function.update g r g') i = accu s g i := congrArg _ <|
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne ((Finset.mem_range.1 hl).trans_le hi).ne]
  refine ⟨fun i hi => ?_, by rw [← old le_rfl, accu, accu, Finset.sum_range_succ, Function.update_self, smul_add]⟩
  rw [old (Nat.le_of_lt_succ hi)]
  obtain rfl | lt := (Nat.le_of_lt_succ hi).eq_or_lt
  · rwa [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne lt.ne, Function.update_of_ne lt.ne]
    exact h i lt

/-- The number of updates of `Q`. -/
private theorem updates_lt (hP : P.Ok) (level : P.Level s.l) (hd : Dims P.n s.f P.h)
    (hg : ∀ i < r, Accounted s (accu s g i) (g i) (x i)) : r < P.M ^ 3 := by
  have sum_eq (i : Fin r) : ∑ l ∈ Finset.Iio i, vecMulVec (vec (g l)) (vec (g l)) =
      ∑ l ∈ Finset.range i, vecMulVec (vec (g l)) (vec (g l)) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    rfl
  have by_rank : logb 2 (1 / P.η s.l ^ 2) ≤ P.M :=
    calc logb 2 (1 / P.η s.l ^ 2) ≤ P.lg := by logs [P.eps_real.ge.trans level.eps_le, P.le_M']
      _ ≤ P.M := by logs [hP.lg_le, P.n_le_M]
  have s_pos : (0 : ℝ) < P.s := mod_cast P.s_pos
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow]
  calc (r : ℝ) ≤ 2 * P.n * s.f * logb 2 (20 / (P.η s.l ^ 2 / (4 * s.f * P.s ^ 2))) :=
        lem_accu hd level.η_pos level.η_le_one (mod_cast P.s_pos) (fun i : Fin r => g i) (fun i => x i)
          (fun i => (hg i i.2).grad) (fun i => (hg i i.2).point)
          (fun i => by rw [inv_div, sum_eq]; exact (hg i i.2).good) fun i => (hg i i.2).large
    _ ≤ 2 * P.n ^ 2 * logb 2 (80 * P.n * P.s ^ 2 / P.η s.l ^ 2) := by
        logs [hd.le, hd.one_le, level.η_le_one, P.three_le_s]
    _ = 2 * P.n ^ 2 * (logb 2 (20 * (4 * P.n * P.s ^ 2)) + logb 2 (1 / P.η s.l ^ 2)) := by
        rw [← logb_mul (by positivity) (by positivity)]
        ring_nf
    _ ≤ 2 * P.n ^ 2 * (P.M + P.M) := by
        gcongr
        logs [Par.four_le (P := P) le_rfl, P.le_M']
    _ < P.M ^ 3 := by logs [P.n_le_M]

end

/-! ## The runs of the steps -/

variable [Field 𝕜] [Algebra 𝕜 ℝ] {ch : Choices 𝕜 P.n} {c ς : ℝ} {O : Oracle P.Query}
  {B : Matrix (Fin P.n) (Fin P.n) 𝕜}

theorem add_le_candOk {a₁ : AllowedAnswers (stepSig 𝕜 P.n)} {a₂ : AllowedAnswers (candSig 𝕜 P.n)}
    (h : ∀ q o, a₂ q o → P.candOk q o) :
    ∀ q a, a₁.add a₂ q a → a₁.add P.candOk q a
  | .inl _, _, e => e
  | .inr q, o, e => h q o e

/-- The states `t` that Algorithm 5.5 returns for the index `l`, with the inequalities (7.6). -/
private structure Adjusted (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (l : ℕ) (t : State 𝕜 P.n) : Prop extends Probed B t where
  level : t.l = l
  γi_le : P.γi t.l ≤ t.real.ndl (re B)
  lt_dmin : 1 / P.F < dminG t.real.N⁻¹
  det_lt : ndG ((2 / (P.e t.l : ℝ) ^ 2) • t.real.N) / t.real.ndl (re B) < 2 ^ P.h
  ndl_lt : t.real.ndl (re B) / P.γi t.l < 2 ^ P.h

/-- The first step of the proof of Proposition 7.13. -/
private theorem adjusted_of [CharZero 𝕜] [Enc 𝕜] (hS : Setting P c ς ch) (hB : Based P (re B)) (h : s.real.Ready (re B))
    {t} (o : (explore (P.θc s.l) s).Out ((P.accurate O).add ch) (some t))
    (high : ¬(t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ)) : Adjusted B s.l t := by
  have hθ := (hS.coarse.threshold h.one_le).1
  obtain ⟨probed, level⟩ := probed_of_explore hS.ch.toFine hθ hB h o
  have γi_le := probed.valid.γi_le_ndl high
  have definite : t.real.Definite O (3 / 4 * P.τ (P.θc t.l)) := level ▸ (pe_stop hS.ch.toFine hθ h _ o t rfl).2.1
  obtain ⟨lt_dmin, det_lt, ndl_lt⟩ := probed.valid.eq_after hS.ok hS.coarse definite γi_le
  exact ⟨probed, level, γi_le, lt_dmin, det_lt, ndl_lt⟩

/-! ## Part (a) -/

section
variable {𝒰 : Set (EuclideanSpace ℝ (Fin P.n))} {𝓕 : Submodule ℝ (Fin s.f → ℝ)} {p : Op P.n s.f ℚ × ℕ}

/-- What Proposition 7.13 (a) asserts of the output, for the directions in `𝒰`. -/
@[expose] def Mild (ς : ℝ) (𝒰 : Set (EuclideanSpace ℝ (Fin P.n))) (o : RungOut 𝕜 P.n) : Prop :=
  o ≠ .inl false ∧ ∀ P', o = .inr (.inl P') →
    ∀ u ∈ 𝒰, norm₂ (re P' *ᵥ u.ofLp) ^ 2 ≤ (1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2) * ‖u‖ ^ 2

/-- After `p.2` updates, `Q` is small on the matrices `u zᵀ`. -/
private def SmallOn (𝒰 : Set (EuclideanSpace ℝ (Fin P.n))) (𝓕 : Submodule ℝ (Fin s.f → ℝ))
    (p : Op P.n s.f ℚ × ℕ) : Prop :=
  ∀ u ∈ 𝒰, ∀ z ∈ 𝓕, frob (vecMulVec u.ofLp z) = 1 → quad (re p.1) (vec (vecMulVec u.ofLp z)) ≤
    p.2 * (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 * (P.η s.l / P.M ^ 4) ^ 2)

/-- The matrix `g_j` is almost orthogonal to the directions in which `a^G` is constant. -/
private theorem gradient_flat [CharZero 𝕜] (hC : P.Coarse) (h : Probed B s) {x} (hx : ‖re x‖ ≤ P.s / 8) {j}
    (hj : j ≤ P.js s.l) {g} (out : (gradient B s x j).Out (P.accurate O) g) {v} (hv : frob v = 1)
    (flat : ∀ y, ∀ ξ : ℝ, |s.real.aG O (re B) (y + ξ • v) - s.real.aG O (re B) y| ≤ P.eps) :
    |frobIp (re g) v| ≤ P.η s.l / P.M ^ 4 := by
  have analytic := (State.lem_smooth (O := O) h.valid).1
  set μ' := dirD 1 (s.real.aG O (re B)) ((j / P.js s.l : ℝ) • re x) v
  have near : |frobIp (re g) v - μ'| ≤ P.η s.l / 2 / P.M ^ 4 := by
    grw [analytic.abs_frobIp_sub_le, hv, mul_one, (gr_error hC h hx hj g out).1]
  have small : |μ'| ≤ P.η s.l / 4 / P.M ^ 4 :=
    calc |μ'| ≤ 3 * √P.eps := analytic.deriv_small _ hv (by positivity) (flat _)
      _ ≤ _ := by logs [(hC.level (l := s.l) h.valid.one_le).eps_le, P.le_M']
  calc |frobIp (re g) v| ≤ |frobIp (re g) v - μ'| + |μ'| := by simpa using abs_add_le (frobIp (re g) v - μ') μ'
    _ ≤ P.η s.l / 2 / P.M ^ 4 + P.η s.l / 4 / P.M ^ 4 := add_le_add near small
    _ ≤ _ := by
      rw [← add_div]
      gcongr
      linarith [(hC.level (l := s.l) h.valid.one_le).η_pos]

variable (hS : Setting P c ς ch) (h𝒰 : ∀ u ∈ 𝒰, ∀ a : ℝ, a • u ∈ 𝒰) (h0 : ∃ u ∈ 𝒰, u ≠ 0)
include hS h𝒰 h0

/-- The case (Dual): Lemma 7.5 (b). -/
private theorem dual_mild (h : Probed B s) (hp : Updated p) (hd : (s.f : ℝ) / P.h < Module.finrank ℝ 𝓕)
    (hQ : SmallOn 𝒰 𝓕 p) {Z o} (found : (pickDich p.1).Out ch (.inl Z)) (out : (pickDual p.1 Z).Out ch o) :
    Mild ς 𝒰 (o.elim (.inl false) fun P' => .inr (.inl P')) := by
  obtain ⟨dual, step⟩ := h.dual hS hp found out
  have d₁_le : d₁ s.f P.h ≤ Module.finrank ℝ 𝓕 := Nat.ceil_le.2 ((Rat.cast_le (K := ℝ)).1 (by simpa using hd.le))
  have short (u) (hu : u ∈ 𝒰) (ne : u ≠ 0) : bst s.f P.h ≤ ‖ups (re p.1) (re Z)‖ ∧
      norm₂ (stretch P.h (re p.1) (re Z) *ᵥ (‖u‖⁻¹ • u).ofLp) ^ 2 ≤ 1 + 12 / tt P.h ^ 2 :=
    have unit : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ne
    lo_short h.dims hp.psd dual unit 𝓕 d₁_le fun z hz norm_v =>
      (hQ _ (h𝒰 u hu _) z hz norm_v).trans (updates_small hp.lt h.valid.f_pos.2 (by positivity))
  rcases o with _ | P'
  · obtain ⟨u, hu, ne⟩ := h0
    exact absurd step (short u hu ne).1.not_gt
  refine ⟨nofun, fun _ restart u hu => ?_⟩
  obtain rfl : P' = _ := by simpa using restart
  obtain rfl | ne := eq_or_ne u 0
  · simp
  obtain ⟨-, -, -, near⟩ := step.restart h.dims hp.psd dual hS.half_lt
  calc norm₂ (re P' *ᵥ u.ofLp) ^ 2 = norm₂ (re P' *ᵥ (‖u‖⁻¹ • u).ofLp) ^ 2 * ‖u‖ ^ 2 := by
        rw [WithLp.ofLp_smul, mulVec_smul, norm₂_smul, mul_pow, sq_abs]
        field_simp
    _ ≤ ((1 + ς) * norm₂ (stretch P.h (re p.1) (re Z) *ᵥ (‖u‖⁻¹ • u).ofLp)) ^ 2 * ‖u‖ ^ 2 := by
        gcongr
        exact near _
    _ ≤ _ := by grw [mul_pow, (short u hu ne).2]

/-- Steps 2 to 6 in part (a): `Q` stays small on the matrices `u zᵀ`. -/
private theorem inner_yes [CharZero 𝕜] [Enc 𝕜] (h : Probed B s) (hd : (s.f : ℝ) / P.h < Module.finrank ℝ 𝓕)
    (flat : ∀ x, ∀ z ∈ 𝓕, ∀ u ∈ 𝒰, |s.real.aG O (re B) (x + vecMulVec u.ofLp z) - s.real.aG O (re B) x| ≤ P.eps) :
    (Alg.loop (innerBody B s) (0, 0)).Sure (((P.accurate O).add ch).add P.candOk)
      (Sum.elim (·.real.Ready (re B)) (Mild ς 𝒰)) := by
  have yes : Mild ς 𝒰 (.inl true : RungOut 𝕜 P.n) := ⟨nofun, nofun⟩
  refine .loop (fun p => Updated p ∧ SmallOn 𝒰 𝓕 p) ⟨updated_zero, by simp [SmallOn, re_zero, quad_apply]⟩
    fun p ⟨hp, hQ⟩ => innerBody_sure (fun Z o => dual_mild hS h𝒰 h0 h hp hd hQ) (fun _ _ _ => yes)
      fun S v a found drawn scaled => probe_sure fun _ _ _ _ => ?_
  have exit (x) : (exitAt B s x).Sure ch (Mild ς 𝒰) := by
    unfold exitAt
    exact .ite (fun _ => .pure yes) fun _ => .bind (fun _ => id) fun _ _ => .pure ⟨nofun, nofun⟩
  refine ⟨fun _ => exit _, fun _ => exit _, fun _ _ _ => (h.move hS.ch.toFine _).mono fun _ moved => moved.1.ready,
    fun _ => update_sure (fun _ _ _ => yes) fun j hj g computed _ => ⟨fun _ => yes, fun more => ?_⟩⟩
  refine ⟨hp.next g more, fun u hu z hz norm_v => ?_⟩
  have orthogonal : |frobIp (re g) (vecMulVec u.ofLp z)| ≤ P.η s.l / P.M ^ 4 :=
    gradient_flat hS.coarse h (h.scale hS hp found drawn scaled).2 hj computed norm_v
      fun y ξ => smul_vecMulVec ξ u.ofLp z ▸ flat y z hz _ (h𝒰 u hu ξ)
  grw [quad_updated, hQ u hu z hz norm_v, ← sq_abs (frobIp _ _), orthogonal]
  exact le_of_eq (by simp [updated, add_mul])

end

/-- Proposition 7.13 (a), for a set `𝒰` of directions in which `a^G` is constant. -/
theorem rg_yes_of_flat [CharZero 𝕜] [Enc 𝕜] {𝒰 : Set (EuclideanSpace ℝ (Fin P.n))} (hS : Setting P c ς ch)
    (hB : Based P (re B)) (h : s.real.Ready (re B)) (h𝒰 : ∀ u ∈ 𝒰, ∀ a : ℝ, a • u ∈ 𝒰) (h0 : ∃ u ∈ 𝒰, u ≠ 0)
    (hflat : ∀ t : State ℝ P.n, t.Valid (re B) → 1 / P.F < dminG t.N⁻¹ → P.γi t.l ≤ t.ndl (re B) →
      ∃ 𝓕 : Submodule ℝ (Fin t.f → ℝ), (t.f : ℝ) / P.h < Module.finrank ℝ 𝓕 ∧
        ∀ x, ∀ z ∈ 𝓕, ∀ u ∈ 𝒰, |t.aG O (re B) (x + vecMulVec u.ofLp z) - t.aG O (re B) x| ≤ P.eps) :
    (rung B s).Sure (((P.accurate O).add ch).add P.candOk) (Mild ς 𝒰) := by
  have yes : Mild ς 𝒰 (.inl true : RungOut 𝕜 P.n) := ⟨nofun, nofun⟩
  refine .loop (fun p => p.1.real.Ready (re B)) h fun p hp =>
    rungBody_sure (fun _ => yes) (fun _ _ _ => yes) fun t adjusted high => ?_
  have state := adjusted_of hS hB hp adjusted high
  obtain ⟨𝓕, dim, flat⟩ := hflat _ state.valid state.lt_dmin state.γi_le
  exact (inner_yes hS h𝒰 h0 state.toProbed dim flat).mono fun
    | .inl _, ready => ⟨fun _ => yes, fun _ => ready⟩
    | .inr _, mild => mild

/-- P04 Proposition 7.13, part (a), also for the choices of Appendix A.3; `ς = 0` for the printed algorithm
(`rg_yes_exact`). -/
theorem rg_yes [CharZero 𝕜] [Enc 𝕜] (hS : Setting P c ς ch) (hB : Based P (re B))
    (h : s.real.Ready (re B)) (hyes : successiveMinimum (rowLat (re B)) 1 ≤ 2) :
    (rung B s).Sure (((P.accurate O).add ch).add P.candOk) fun o => o ≠ .inl false ∧ ∀ P', o = .inr (.inl P') →
      ∀ u ∈ rowLat (re B), 0 < ‖u‖ → ‖u‖ ≤ 2 →
        norm₂ (re P' *ᵥ WithLp.ofLp u) ^ 2 ≤ (1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2) * ‖u‖ ^ 2 := by
  let 𝒰 := {u | ∃ u₀ ∈ rowLat (re B), 0 < ‖u₀‖ ∧ ‖u₀‖ ≤ 2 ∧ u ∈ ℝ ∙ u₀}
  have mem {u} (hu : u ∈ rowLat (re B)) (pos : 0 < ‖u‖) (le : ‖u‖ ≤ 2) : u ∈ 𝒰 :=
    ⟨u, hu, pos, le, Submodule.mem_span_singleton_self u⟩
  have gram := posDef_mul_transpose hB.unit
  obtain ⟨u, ⟨hu, ne⟩, shortest⟩ := (isLeast_lam_one (isLat_rowLat gram).1 (rowLat_ne_bot gram)).1
  refine (rg_yes_of_flat hS hB h (𝒰 := 𝒰) ?_ ⟨u, mem hu (norm_pos_iff.2 ne) (shortest.trans_le hyes), ne⟩ ?_).mono
    fun o ⟨notNo, restart⟩ => ⟨notNo, fun P' e u hu pos le => restart P' e u (mem hu pos le)⟩
  · exact fun _ ⟨u, hu, pos, le, line⟩ b => ⟨u, hu, pos, le, Submodule.smul_mem _ b line⟩
  · intro t valid lt_dmin γi_le
    obtain ⟨𝓕, hd, flat⟩ := valid.flatspace (O := O) hS.ok lt_dmin γi_le
    exact ⟨𝓕, hd, fun x z hz _ ⟨u, hu, pos, le, line⟩ => flat x z hz u hu pos le _ line⟩

/-! ## Part (b) -/

/-- A restart does not decrease `nd_min`. -/
theorem dmin_le_stretch {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {B₀ A : Matrix ι ι ℝ}
    (hB : IsUnit (B₀ * Aᵀ).det) (hA : 1 ≤ Aᵀ * A) :
    minNormalizedDet (rowLat B₀) ≤ minNormalizedDet (rowLat (B₀ * Aᵀ)) := by
  have unit : IsUnit B₀.det := isUnit_of_mul_isUnit_left (det_mul B₀ Aᵀ ▸ hB)
  rw [rowLat_mul_transpose]
  have expands : 1 ≤ (op A).adjoint ∘L op A := by
    rw [adjoint_op, ← op_mul, ← op_one, ← add_sub_cancel 1 (Aᵀ * A), map_add]
    exact le_add_of_nonneg_right (le_iff.1 hA).op_nonneg
  exact nd_expand (P := op A) (isLat_rowLat (posDef_mul_transpose unit)).1 expands

section
variable (hS : Setting P c ς ch) (h : Probed B s) {p : Op P.n s.f ℚ × ℕ} {x : Matrix (Fin P.n) (Fin s.f) 𝕜}
  {B₀ A : Matrix (Fin P.n) (Fin P.n) ℝ}
include hS h

/-- The case (Dual): the expanded space is small in comparison with `n_small`. -/
private theorem dual_progress (hp : Updated p) (e : re B = B₀ * Aᵀ) (hA : 1 ≤ Aᵀ * A)
    (hno : P.γ < minNormalizedDet (rowLat B₀)) (ndl_lt : s.real.ndl (re B) / P.γi s.l < 2 ^ P.h) {Z o}
    (found : (pickDich p.1).Out ch (.inl Z)) (out : (pickDual p.1 Z).Out ch o) :
    Progress c ς O A s.l (o.elim (.inl false) fun P' => .inr (.inl P')) := by
  have hd := h.dims
  obtain ⟨dual, step⟩ := h.dual hS hp found out
  rcases o with _ | P'
  · rfl
  obtain ⟨-, -, one_le, -⟩ := step.restart hd hp.psd dual hS.half_lt
  have dim_le := (lo_dim hd hp.psd dual).1
  have eight : (8 : ℝ) ≤ P.h := mod_cast hd.eight
  have below : s.l < P.k := h.valid.le_k.lt_of_ne fun top => by
    have one_le_f := (Nat.one_le_cast.2 one_le).trans dim_le
    rw [show s.f = 1 from (h.valid.top top).1, le_div_iff₀ (by positivity), Nat.cast_one] at one_le_f
    linarith
  have many : (s.f : ℝ) - nsmall P.h A < s.f / 12 := h.valid.small_le below e hno hA ndl_lt
  refine ⟨_, _, _, hd, hp.psd, dual, step, one_le, dim_le.trans ?_⟩
  calc (s.f : ℝ) / (50 * P.h) = 9 / 10 * s.f / (45 * P.h) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith [s.f.cast_nonneg (α := ℝ)]

/-- The matrix `x` of step 3 inherits the properties (7.4) of `v`. -/
private theorem scaled_good (hp : Updated p) {S v} (found : (pickDich p.1).Out ch (.inr S))
    (hv : P.candOk ⟨s.f, p.1, S⟩ (some v)) (a : 𝕜) : quad (re p.1) (vec (re (a • v))) ≤ 48 * frob (re (a • v)) ^ 2 ∧
      s.f * ‖re (a • v)‖ ^ 2 / (10 ^ 7 * P.h ^ 5) ≤ frob (re (a • v)) ^ 2 := by
  obtain ⟨good, spread⟩ := (lem_high h.dims hp.psd (h.drawable hS hp found).primal).2 _ (hv v rfl)
  rw [re_smul_left, frob_smul, mul_pow, sq_abs, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  constructor
  · exact (quad_smul_vec _ _ (vec (re v))).trans_le (by grw [good, mul_left_comm])
  · grw [← spread, mul_left_comm, mul_div_assoc]

variable [CharZero 𝕜]

omit hS in
/-- The estimates of `a^G(x)` and `a^G(0)` differ as these numbers do, up to `4 ε`. -/
private theorem aG_gap (hx : P.κ * ‖re x‖ ^ 2 ≤ 1) {a b} (ha : (estBoth B s 0).Out (P.accurate O) a)
    (hb : (estBoth B s x).Out (P.accurate O) b) :
    |(|(b.1 : ℝ) - a.1|) - (|s.real.aG O (re B) (re x) - s.real.aG O (re B) 0|)| ≤ 4 * P.eps := by
  have near_zero := re_zero (𝕜 := 𝕜) ▸ (h.estBoth_sure κ_zero a ha).1
  grw [abs_abs_sub_abs_le_abs_sub, sub_sub_sub_comm, abs_sub, near_zero, (h.estBoth_sure hx b hb).1]
  linarith

/-- Step 5: the noise addition by `κ xᵀ x` changes `B(0)` by less than `4 η`. -/
private theorem move_near (hx : P.κ * ‖re x‖ ^ 2 ≤ 1) {a b} (ha : (estBoth B s 0).Out (P.accurate O) a)
    (hb : (estBoth B s x).Out (P.accurate O) b) (atZero : |a.1 - a.2| < P.η s.l) (atPoint : |b.1 - b.2| < P.η s.l)
    (between : |b.1 - a.1| < P.η s.l) : |s.real.aU O (re x) - s.real.bee₀ O| < 4 * P.η s.l := by
  have start : s.real.aU O 0 = s.real.bee₀ O := by rw [h.valid.aU_eq, Matrix.mul_zero, smul_zero, State.bee_zero]
  have true_lt {u v : ℚ} {y : ℝ} (gap : |(|(u : ℝ) - v|) - y| ≤ 4 * P.eps) (lt : |u - v| < P.η s.l) :
      y < P.η s.l + 4 * P.eps := by
    have lt : |(u : ℝ) - v| < P.η s.l := mod_cast lt
    linarith [(abs_le.1 gap).1]
  have close_zero := true_lt (re_zero (𝕜 := 𝕜) ▸ h.estBoth_gap κ_zero ha) atZero
  have close_point := true_lt (h.estBoth_gap hx hb) atPoint
  have close_between := true_lt (aG_gap h hx ha hb) between
  rw [← start]
  rw [abs_sub_comm] at close_point
  calc _ ≤ |s.real.aU O (re x) - s.real.aG O (re B) (re x)| + (|s.real.aG O (re B) (re x) - s.real.aG O (re B) 0| +
          |s.real.aG O (re B) 0 - s.real.aU O 0|) := by grw [← abs_sub_le, ← abs_sub_le]
    _ < 3 * P.η s.l + 12 * P.eps := by linarith
    _ ≤ 4 * P.η s.l := by linarith [hS.coarse.eps_le h.valid.one_le, (hS.coarse.level h.valid.one_le).η_pos]

variable [Enc 𝕜]

/-- Step 4: the advantage after the descent. -/
private theorem exit_progress (hno : P.γ < minNormalizedDet (rowLat (re B))) (hx : P.κ * ‖re x‖ ^ 2 ≤ 1) {a}
    (ha : (estBoth B s x).Out (P.accurate O) a) (differ : P.η s.l ≤ |a.1 - a.2|) :
    (exitAt B s x).Sure ch (Progress c ς O A s.l) := by
  have eps_le := hS.coarse.eps_le h.valid.one_le
  have eps_pos : (0 : ℝ) < P.eps := by positivity
  have differ : (P.η s.l : ℝ) ≤ |(a.1 : ℝ) - a.2| := mod_cast differ
  have gap : P.η s.l - 4 * P.eps ≤ |s.real.aG O (re B) (re x) - s.real.aU O (re x)| := by
    linarith [(abs_le.1 (h.estBoth_gap hx ha)).2]
  unfold exitAt
  split_ifs with bottom
  · exact absurd (State.lem_zero (O := O) hS.ok h.valid hno bottom hx) (by linarith)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, -, adv⟩ := h.descend hx hS.ch.toFine bottom t ht
    have η_eq : (P.η s.l : ℝ) = 2 * P.θc (s.l - 1) := by simp [Par.η]
    calc (P.θc (s.l - 1) : ℝ) ≤ P.η s.l - 4 * P.eps := by linarith
      _ ≤ |s.real.aG O (re B) (re x) - s.real.aU O (re x)| := gap
      _ = t.real.adv O := (adv O).symm

end

variable [CharZero 𝕜] [Enc 𝕜] {B₀ A : Matrix (Fin P.n) (Fin P.n) ℝ}

variable (ch O B s) in
/-- The invariant of steps 1 to 6 on a NO instance, for a run from the state `s`, after `p.2` noise additions. -/
private structure Running (p : State 𝕜 P.n × ℕ) : Prop where
  ready : p.1.real.Ready (re B)
  level : p.1.l = s.l
  count : p.2 < P.W / 32
  adv : ∃ c d, Trace (P.θc s.l) ch O s p.1 c d ∧ P.θc s.l - d - 4 * P.η s.l * p.2 ≤ p.1.real.adv O
  pot : p.1.real.pot (re B) ≤ 3 * P.h * P.n * P.χ * (1 - P.decay) ^ p.2

section
variable (hS : Setting P c ς ch) (hB : Based P (re B)) (e : re B = B₀ * Aᵀ) (hA : 1 ≤ Aᵀ * A)
  (hno : P.γ < minNormalizedDet (rowLat B₀))
include hS hB e hA hno

/-- Steps 2 to 6 in part (b): they end with a noise addition that changes `B(0)` little and decreases the potential, or
with one of the outputs that part (b) allows. -/
private theorem inner_no {l} (h : Adjusted B l s) :
    (Alg.loop (innerBody B s) (0, 0)).Sure (((P.accurate O).add ch).add P.candSome) (Sum.elim
      (fun t => ∃ x, (moveAt s x).Out ch t ∧ |t.real.bee₀ O - s.real.bee₀ O| ≤ 4 * P.η s.l ∧
        t.real.pot (re B) ≤ s.real.pot (re B) - 0.48 * s.f / P.χ) (Progress c ς O A s.l)) := by
  have hno' : P.γ < minNormalizedDet (rowLat (re B)) := hno.trans_le (e ▸ dmin_le_stretch (e ▸ hB.unit) hA)
  have hd := h.dims
  refine .loop (fun p => Updated p ∧ ∃ g x : ℕ → _, re p.1 = accu s g p.2 ∧
      ∀ i < p.2, Accounted s (accu s g i) (g i) (x i))
    ⟨updated_zero, 0, 0, by simp [accu, re_zero], nofun⟩ fun p ⟨hp, g, x, hQ, past⟩ => ?_
  refine innerBody_sure (fun Z o => dual_progress hS h.toProbed hp e hA hno h.ndl_lt)
    (fun S found missed => absurd rfl (missed.2 (h.drawable hS hp found))) fun S v z found drawn scaled => ?_
  obtain ⟨lower, upper⟩ := h.scale hS hp found drawn.1 scaled
  obtain ⟨good, spread⟩ := scaled_good hS h.toProbed hp found drawn.1 z
  refine probe_sure fun a b ha hb => ⟨exit_progress hS h.toProbed hno' κ_zero ha,
    exit_progress hS h.toProbed hno' (κ_le upper) hb, fun atZero atPoint between t moved => ?_,
    fun differ => update_sure (fun l collected small => ?_) fun j hj g' computed large => ?_⟩
  · obtain ⟨-, bee, pot⟩ := h.move hS.ch.toFine _ t moved
    exact ⟨_, moved, bee O ▸ (move_near hS h.toProbed (κ_le upper) ha hb atZero atPoint between).le,
      pot ▸ h.valid.pot_move h.det_lt lower upper spread⟩
  · have differ : (P.η s.l : ℝ) ≤ |(b.1 : ℝ) - a.1| := mod_cast differ
    have far : P.η s.l - 4 * P.eps ≤ |s.real.aG O (re B) (re (z • v)) - s.real.aG O (re B) 0| := by
      linarith [(abs_le.1 (aG_gap h.toProbed (κ_le upper) ha hb)).2]
    obtain ⟨g', hg', large⟩ := gr_large hS.coarse h.toProbed upper far l collected
    exact absurd large (small g' hg').not_ge
  have grad := (gr_error hS.coarse h.toProbed upper hj g' computed).2
  obtain ⟨now, sum⟩ := accounted_snoc past ⟨grad, upper, hQ ▸ good, large⟩
  exact ⟨fun last => absurd last (updates_lt (s := s) hS.ok (hS.coarse.level h.valid.one_le) hd now).ne,
    fun more => ⟨hp.next g' more, _, _, (re_updated g').trans (hQ ▸ sum.symm), now⟩⟩

/-- From step 1 to the next noise addition in step 5, in part (b). -/
private theorem rungBody_no (h : s.real.Ready (re B)) {p} (hp : Running s ch O B p) :
    (rungBody B p).Sure (((P.accurate O).add ch).add P.candSome)
    (Sum.elim (Running s ch O B) (Progress c ς O A s.l)) := by
  have hθ := (hS.coarse.threshold h.one_le).1
  have hno' : P.γ < minNormalizedDet (rowLat (re B)) := hno.trans_le (e ▸ dmin_le_stretch (e ▸ hB.unit) hA)
  obtain ⟨c₀, d₀, trace₀, adv₀⟩ := hp.adv
  have moves : 4 * P.η s.l * (p.2 : ℝ) ≤ P.θc s.l / 4 :=
    calc 4 * P.η s.l * (p.2 : ℝ) = P.η s.l * (32 * p.2 : ℕ) / 8 := by push_cast; ring
      _ ≤ P.η s.l * P.W / 8 := by gcongr; linarith [Nat.div_mul_le_self P.W 32, hp.count]
      _ = P.θc s.l / 4 := by rw [P.η_eq_div h.one_le h.le_k]; field
  have advantage : 3 / 4 * P.θc s.l - d₀ ≤ p.1.real.adv O := by linarith
  have explored := explore_no hS.ok hS.ch.toFine hθ hno' h trace₀ advantage
  have inner {t : State 𝕜 P.n} (adjusted : (explore (P.θc p.1.l) p.1).Out ((P.accurate O).add ch) (some t))
      (high : ¬(t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ)) :
      (Alg.loop (innerBody B t) (0, 0)).Sure (((P.accurate O).add ch).add P.candSome)
        (Sum.elim (fun t' => Running s ch O B (t', p.2 + 1)) (Progress c ς O A s.l)) := by
    obtain ⟨_, ⟨⟩, c₁, d₁, trace, adv⟩ := explored _ (hp.level ▸ adjusted)
    have keeps := (explore_keeps hS.ch.toFine (hp.level ▸ hθ) hp.ready adjusted).1
    have state := adjusted_of hS hB hp.ready adjusted high
    have level : t.l = s.l := state.level.trans hp.level
    refine (inner_no hS hB e hA hno state).mono fun
      | .inr _, progress => level ▸ progress
      | .inl t', ⟨x, moved, bee, drop⟩ => ?_
    obtain ⟨ready', level', beeInf, -⟩ := (state.move hS.ch.toFine x t' moved).1
    have before : t.real.pot (re B) ≤ 3 * P.h * P.n * P.χ * (1 - P.decay) ^ p.2 := keeps.pot.trans hp.pot
    have χ_pos : (0 : ℝ) < P.χ := one_pos.trans_le P.one_le_χ
    have count : p.2 + 1 < P.W / 32 := moves_lt <|
      calc 0.48 / (P.χ : ℝ) ≤ 0.48 * t.f / P.χ := by
            gcongr
            exact le_mul_of_one_le_right (by norm_num) (mod_cast state.valid.f_pos.1)
        _ ≤ t.real.pot (re B) := by linarith [ready'.pot_range.1]
        _ ≤ _ := before
    refine ⟨ready', level'.trans level, count, ⟨c₁, d₁, trace.noise _ Probed.psd_move moved, ?_⟩, ?_⟩
    · rw [level, abs_sub_comm] at bee
      simp only [State.adv, beeInf] at adv₀ adv ⊢
      push_cast
      linarith [abs_sub_le (t.real.bee₀ O) (t'.real.bee₀ O) (t.real.beeInf O)]
    · have share : P.decay * t.real.pot (re B) ≤ 0.48 * t.f / P.χ := by
        grw [Par.decay, state.valid.pot_range.2]
        exact le_of_eq (by have := P.eight_le_h; field)
      calc t'.real.pot (re B) ≤ t.real.pot (re B) * (1 - P.decay) := by linarith
        _ ≤ _ := by grw [before, pow_succ, mul_assoc]; exact sub_nonneg.2 P.decay_le_one
  refine rungBody_sure (fun stuck => absurd (explored _ (hp.level ▸ stuck)) (by simp))
    (fun t adjusted ⟨below, low⟩ => ?_) fun t adjusted high => (inner adjusted high).mono fun
      | .inl _, moved => ⟨fun last => absurd last moved.count.ne, fun _ => moved⟩
      | .inr _, progress => progress
  have dense := (explore_keeps hS.ch.toFine (hp.level ▸ hθ) hp.ready adjusted).1.ready.dmin_le_ndl below
  linarith [dense.1, dense.2]

end

/-- P04 Proposition 7.13, part (b), also for the choices of Appendix A.3 (`rg_no_exact` for the printed algorithm);
`Λ⁽⁰⁾` has the basis `B₀`. -/
theorem rg_no (hS : Setting P c ς ch) (hB : Based P (re B)) (h : s.real.Ready (re B)) (e : re B = B₀ * Aᵀ)
    (hA : 1 ≤ Aᵀ * A) (hno : P.γ < minNormalizedDet (rowLat B₀)) (hadv : P.θc s.l ≤ s.real.adv O) :
    (rung B s).Sure (((P.accurate O).add ch).add P.candSome) (Progress c ς O A s.l) := by
  refine .loop (Running s ch O B) ⟨h, rfl, ?_, ⟨0, 0, .refl _, by simpa using hadv⟩, ?_⟩
    fun _ => rungBody_no hS hB e hA hno h
  · have W_large := P.pow_le_W
    omega
  · grw [h.pot_range.2, pow_zero, mul_one, h.f_pos.2]

/-! ## The trusted statements -/

section
variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α}

theorem atMost {𝒪 : S.Oracle} {N : ℕ} (hO : ∀ h q, 𝒪 h q ∈ Laws.on ans q) (le : t.events (.on ans) ≤ N) :
    AtMost t 𝒪 N := fun _ x hx => by
  have cost : (x.history.length + x.rounds : ℝ≥0∞) ≤ x.cost 1 1 0 := by simp [Run.cost]
  have cost_le : x.cost 1 1 0 ≤ N := (Alg.cost_le_wp hO 1 1 0 hx).trans (by simpa using le)
  exact_mod_cast cost.trans cost_le

private theorem returns {ok c e} {Q Q' : α → Prop} (ends : t.Meets ans ok c e Q) (output : t.Sure ans Q') :
    Returns t ans Q' :=
  ⟨⟨_, fun _ answers => atMost (ans := fun q a => t.Asked ans q → ans q a) (fun h q a ha o => answers h q o a ha)
    ((Alg.events_le_of_asked fun _ o _ allowed => allowed o).trans ends.events)⟩, output⟩

end

omit [CharZero 𝕜] in
/-- PAPER. P04 Algorithm 5.5: the output, for all estimates. -/
theorem explore_returns {θ B} (hc : ch.Fine) (hθ : P.Threshold θ) (h : s.real.Ready B) :
    Returns (explore θ s) (AllowedAnswers.add ⊤ ch) fun o => ∀ t ∈ o, t.real.Ready B ∧ t.l = s.l :=
  have ends := explore_meets hc hθ h
  returns ends (ends.sure.mono fun _ kept t e => ⟨(kept t e).1.ready, (kept t e).1.l⟩)

section
variable [Enc ℝ] {ch : Choices ℝ P.n} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- PAPER. P04 Algorithm 7.11: the output, for all estimates. -/
theorem rung_returns (hP : P.Ok) (coarse : P.Coarse) (choices : ch.Coarse P 1 0) (hB : Based P (re B))
    (h : s.real.Ready (re B)) : Returns (rung B s) ((AllowedAnswers.add ⊤ ch).add P.candOk) (Returned B s.l) :=
  have ends := rung_meets (.exact hP coarse choices) hB h
  returns ends ends.sure

/-- PAPER. P04 Proposition 7.13, part (a). -/
theorem rg_yes_exact (hP : P.Ok) (coarse : P.Coarse) (choices : ch.Coarse P 1 0) (hB : Based P (re B))
    (h : s.real.Ready (re B)) (hyes : Euclid.successiveMinimum (rowLat (re B)) 1 ≤ 2) :
    (rung B s).Sure (((P.accurate O).add ch).add P.candOk) fun o => o ≠ .inl false ∧
      ∀ P', o = .inr (.inl P') → ∀ u ∈ rowLat (re B), 0 < ‖u‖ → ‖u‖ ≤ 2 →
        norm₂ (re P' *ᵥ u.ofLp) ^ 2 ≤ (1 + 12 / tt P.h ^ 2) * ‖u‖ ^ 2 := by
  simpa using rg_yes (O := O) (.exact hP coarse choices) hB h hyes

/-- PAPER. P04 Proposition 7.13, part (b). The lattice `Λ⁽⁰⁾` has the basis `B₀`, and `A` is the map `P`. The output
determines `dim 𝒜` (`finrank_above_eq`). -/
theorem rg_no_exact (hP : P.Ok) (coarse : P.Coarse) (choices : ch.Coarse P 1 0) (hB : Based P (re B))
    (h : s.real.Ready (re B)) {B₀ A : Matrix (Fin P.n) (Fin P.n) ℝ} (e : re B = B₀ * Aᵀ) (hA : 1 ≤ Aᵀ * A)
    (hno : P.γ < minNormalizedDet (rowLat B₀)) (hadv : P.θc s.l ≤ s.real.adv O) :
    Returns (rung B s) (((P.accurate O).add ch).add P.candSome) fun o => Returned B s.l o ∧ Progress 1 0 O A s.l o :=
  have hS := Setting.exact hP coarse choices
  have ends := (rung_meets hS hB h).anti (add_le_candOk fun _ _ => And.left)
  returns ends fun o out => ⟨ends.sure o out, rg_no hS hB h e hA hno hadv o out⟩

end

end QL.P04
