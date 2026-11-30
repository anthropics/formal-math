/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
public import QL.P04.Machine.Bits.Bound
import QL.P04.Coarse.Coarse
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.LinAlg.Matrix.Denominator
public import QL.P04.Coarse.Rung
import QL.P04.Machine.Rational
import QL.Analysis.Matrix.Functions
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Reduce.Reduced

/-! # Paper 4, Appendices A.2 and A.3: invariants along Algorithms 5.5, 6.2, 7.11 and 7.14

They bound norms and denominators, and they show that the precision suffices for every choice that is asked for. -/

public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {P : Par} {ν w t l β : ℕ} {c₀ : ℝ} {θ : ℚ} {B L₀ : Matrix (Fin P.n) (Fin P.n) ℚ} {s : State ℚ P.n}

/-! ## Appendix A.2: the operations on states -/

/-- A common denominator of `B`, of `e_i²`, `e_i/s`, `κ`, and of the matrices `𝖲` and `x` that the machine chooses. -/
@[expose] def grain (P : Par) (ν : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) : ℕ :=
  2 ^ ν * (2 * max P.lg 1) * ∏ i, ∏ j, (B i j).den

/-- The precision suffices; the basis of `Λ` has passed step 1, and its vectors have squared norms at most `2^w`. -/
structure Frame (P : Par) (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) : Prop extends Based P (re B) where
  room : P.Room ν w
  rows : ∀ i, (re B * (re B)ᵀ) i i ≤ 2 ^ w

/-- A state after at most `t` operations; the entries of `𝖧` have a common denominator that is fixed in advance
(Appendix A.2). -/
structure Tame (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (t : ℕ) (s : State ℚ P.n) : Prop where
  ready : s.real.Ready (re B)
  bound : s.real.Bound (re B) w t
  den : MDen (grain P ν B ^ 5) s.H
  grid : MDen (grain P ν B) s.S

theorem Tame.mono (h : Tame ν w B t s) {t'} (ht : t ≤ t') : Tame ν w B t' s :=
  { h with bound := h.bound.mono h.ready.toPre ht }

theorem Tame.probed (h : Tame ν w B t s) (hB : Frame P ν w B) (adm : P.Adm s.fam (re s.H)) : Probed B s :=
  ⟨hB.toBased, h.ready.toValid, adm⟩

private theorem two_pow_dvd_grain : 2 ^ ν ∣ grain P ν B := (dvd_mul_right ..).mul_right _

private theorem mden_grain : MDen (grain P ν B) B := fun i j =>
  Den.of_dvd ⟨(B i j).num, by simp⟩ ((B.den_apply_dvd_prod i j).mul_left _)

private theorem Tame.den_raised (h : Tame ν w B t s) {Δ} (hΔ : MDen (grain P ν B ^ 3) Δ) :
    MDen (grain P ν B ^ 5) (s.raised Δ) :=
  h.den.add (.blocks (((h.grid.mul hΔ).mul h.grid.transpose).congr (by ring)) .zero .zero .zero)

section
variable (hB : Frame P ν w B)
include hB

/-- The square root can be chosen with entries in `2^(-ν) ℤ`. -/
private theorem tame_choose {line} (ht : t ≤ P.ops) (pre : s.real.Pre (re B))
    (ready : (s.chooseAt line).Sure (ratChoices P ν) (·.real.Ready (re B))) (bound : s.real.Bound (re B) w t)
    (den : MDen (grain P ν B ^ 5) s.H) : (s.chooseAt line).Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B t) := by
  have lower := (bound.mono pre ht).le_N hB.room.wide pre hB.long
  rw [s.real_N] at lower
  have rank_le : s.f ≤ P.n := pre.f_pos.2
  refine .ask ⟨_, lower, le_trans (by gcongr) hB.room.root⟩ fun S chosen => .step ?_
  exact {
    ready := ready _ ⟨S, chosen, Alg.out_step.2 rfl⟩
    bound := { bound with }
    den := den
    grid := (root_rat (P := P) s.N S chosen).2.of_dvd two_pow_dvd_grain }

private theorem tame_top {line} :
    ((State.top P).chooseAt line).Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B 0) := by
  refine tame_choose hB (Nat.zero_le _) ?_ ((State.ready_top ratChoices_fine hB.unit).mono fun _ => And.left) ?_ ?_
  · exact State.real_top (𝕜 := ℚ) ▸ State.pre_top hB.unit
  · exact State.real_top (𝕜 := ℚ) ▸ State.bound_top hB.room.wide
  · refine (MDen.smul (hB.room.den_sq _) (.one (D := 1))).of_dvd ?_
    rw [mul_one]
    exact dvd_pow two_pow_dvd_grain (by norm_num)

/-- The matrix `κ xᵀ x` by which the noise is raised at `x`. -/
private theorem den_move {f : ℕ} {x : Matrix (Fin P.n) (Fin f) ℚ} (hx : MDen (grain P ν B) x) :
    MDen (grain P ν B ^ 3) (((P.κ : ℚ) : ℚ) • (xᵀ * x)) :=
  (MDen.smul (hB.room.den_κ.of_dvd two_pow_dvd_grain) (hx.transpose.mul hx)).congr (by ring)

variable (h : Tame ν w B t s)
include h

/-- A noise addition by `Δ ⪯ I`. -/
private theorem Tame.noise (ht : t + 1 ≤ P.ops) {Δ} (psd : (re Δ).PosSemidef) (le_one : re Δ ≤ 1)
    (den : MDen (grain P ν B ^ 3) Δ) :
    (s.noise Δ).choose.Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B (t + 1)) := by
  refine tame_choose hB ht ?_ ((h.ready.noise ratChoices_fine psd).mono fun _ => (·.ready)) ?_ (h.den_raised den)
  · exact s.real_noise Δ ▸ (h.ready.toValid.noise psd).1
  · exact s.real_noise Δ ▸ h.bound.noise hB.room.wide h.ready.toValid psd le_one

private theorem Tame.den_ext {x} (hx : MDen (grain P ν B) x) : MDen (grain P ν B ^ 5) (s.ext B x) := by
  have corner : MDen (grain P ν B ^ 5) ((P.e (s.l - 1) ^ 2 : ℚ) • (B * Bᵀ)) :=
    (MDen.smul ((hB.room.den_sq _).of_dvd two_pow_dvd_grain) (mden_grain.mul mden_grain.transpose)).of_dvd
      ⟨grain P ν B ^ 2, by ring⟩
  have cross : MDen (grain P ν B ^ 5) ((P.e (s.l - 1) / P.s : ℚ) • (B * x * s.Sᵀ)) :=
    (MDen.smul ((hB.room.den_div _).of_dvd two_pow_dvd_grain) ((mden_grain.mul hx).mul h.grid.transpose)).of_dvd
      ⟨grain P ν B, by ring⟩
  rw [State.ext_eq]
  exact .blocks corner (cross.cols .zero) (cross.cols .zero).transpose (h.den_raised (den_move hB hx))

/-- A descent at `x`; the index falls by one. -/
private theorem Tame.descend (ht : t + 1 ≤ P.ops) (adm : P.Adm s.fam (re s.H)) (hl : s.l ≠ 1) {x}
    (small : P.κ * ‖re x‖ ^ 2 ≤ 1) (den : MDen (grain P ν B) x) :
    (s.descend B x).choose.Abides (ratChoices P ν) (P.Fits ν) fun u => u.l + 1 = s.l ∧ Tame ν w B (t + 1) u := by
  have level_pos : 1 ≤ s.l := h.ready.one_le
  have level : 2 ≤ s.l := by omega
  have next := (h.probed hB adm).descend small (ratChoices_fine (ν := ν)) hl
  refine ((tame_choose hB ht ?_ (next.mono fun _ => And.left) ?_ fun _ _ => h.den_ext hB den _ _).and next).imp
    fun _ ⟨tame, _, lower, _⟩ => ⟨lower, tame⟩
  · exact State.real_descend B s x ▸ (h.ready.toValid.descend level small).1
  · exact State.real_descend B s x ▸ h.bound.descend hB.room.wide h.ready.toValid level hB.rows small

private theorem Tame.reduce : s.reduce.Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B (t + 1)) := by
  refine .ask h.ready.posDef_re_N fun T chosen => .step ?_
  obtain ⟨unimodular, isReduced⟩ := (ratChoices_fine (P := P) (ν := ν)).red s.N h.ready.posDef_re_N T chosen
  rw [← s.real_N] at isReduced
  have change : MDen 1 (fromBlocks (T.map (↑)) 0 0 (1 : Matrix (Fin s.r) (Fin s.r) ℚ)) :=
    .blocks (.int _) .zero .zero .one
  have out : s.reduce.Out (ratChoices P ν) (s.rebase T) := by
    unfold State.reduce
    exact ⟨T, chosen, Alg.out_step.2 rfl⟩
  exact {
    ready := (h.ready.reduce ratChoices_fine _ out).1.ready
    bound := s.real_rebase _ ▸ h.bound.rebase hB.room.wide h.ready.toPre unimodular isReduced
    den := ((change.mul h.den).mul change.transpose).congr (by ring)
    grid := ((MDen.int _).mul h.grid).congr (one_mul _) }

private theorem Tame.trim (ht : t ≤ P.ops) {j : ℕ} (ne : j ≠ 0) :
    (trim s j).Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B t) := by
  unfold P04.trim
  split
  · refine tame_choose hB ht ?_ ?_ ?_ fun _ _ => h.den _ _
    · exact s.real_restrict _ ▸ (h.ready.toPre.restrict _ ne.pos).1.pre
    · exact (h.ready.restrict ratChoices_fine _ ne.pos).mono fun _ => (·.ready)
    · exact s.real_restrict _ ▸ h.bound.restrict _
  · exact .pure h

end

/-! ## Algorithm 5.5 -/

private theorem measure_le (hθ : P.Threshold θ) :
    (measure θ s).Sure P.estAns fun Θ => ∀ i j, |Θ i j| ≤ 2 ^ (P.lg + 1) := by
  rintro _ ⟨b₀, base, b, table, _, -, rfl⟩ i j
  have δ_pos : 0 < P.δ θ := mod_cast hθ.τ_pos.2
  have ψ_le (i j : Fin s.f) (hij : i ≤ j) : |(b (i, j) - b₀) / P.δ θ| ≤ 2 ^ P.lg := by
    have entry := Alg.out_tab table (i, j)
    rw [ite_eq_left hij] at entry
    have diff_le : |b (i, j) - b₀| ≤ 1 :=
      abs_sub_le_of_nonneg_of_le (estAns_mem entry).1 (estAns_mem entry).2 (estAns_mem base).1 (estAns_mem base).2
    grw [abs_div, abs_of_pos δ_pos, diff_le, Par.δ, one_div_div, hθ.div_le (by norm_num)]
  simp only [thetaHat, of_apply]
  rw [pow_succ]
  have first := abs_le.1 (ψ_le i i le_rfl)
  have second := abs_le.1 (ψ_le j j le_rfl)
  have mixed := abs_le.1 (ψ_le _ _ (min_le_max (a := i) (b := j)))
  split <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith

/-- The power of 2 in step 4 is a multiple of `2^(-ν)`, for `‖z‖ = y`. -/
private theorem den_powBelow (hθ : P.Threshold θ) (hν : P.lg + 3 ≤ ν) {y : ℝ} (y_pos : 0 < y) (y_le : y ≤ 2) :
    Den (2 ^ ν) (powBelow (P.ω θ / y ^ 2)) := by
  have ω_pos : (0 : ℝ) < P.ω θ := hθ.ω_pos.1
  refine Den.zpow ((Rat.cast_le (K := ℝ)).1 (le_trans ?_ (powBelow_spec (x := P.ω θ / y ^ 2) (by positivity)).1.le))
  logs [hθ.div_le (j := 6) (by norm_num), hθ.bounds.1, Par.ω]

private theorem Tame.flat (h : Tame ν w B t s) (hB : Frame P ν w B) (hθ : P.Threshold θ) (ht : t + 1 ≤ P.ops) {Θ}
    (measured : (measure θ s).Out P.estAns Θ)
    (going : ¬(((P.τ θ : ℚ) : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -((P.τ θ : ℚ) : ℝ) • 1)) :
    (addFlat θ s Θ).Abides (ratChoices P ν) (P.Fits ν) (Tame ν w B (t + 1)) := by
  have enough : 100 * P.lg ≤ ν := hB.room.le
  have lg_ge : 32 ≤ P.lg := Par.le_lgM.trans hB.room.ok.lgM_le
  have entries (i j) : |(Θ i j : ℝ)| ≤ (2 ^ P.lg) ^ 2 := by logs [measure_le hθ _ measured i j]
  have large : (1 : ℝ) ≤ P.τ θ * 2 ^ P.lg := by logs [hθ.div_le (j := 4) (by norm_num), hθ.bounds.1, Par.τ]
  refine .ask ⟨hB.room.ok.prec enough, h.ready.f_pos.2, measure_symm _ measured, entries, large, going⟩
    fun y chosen => .step_bind ?_
  have flat := flat_rat (P := P) Θ (P.τ θ) y chosen
  set z : Fin s.f → ℝ := algebraMap ℚ ℝ ∘ y
  obtain ⟨ω_pos, ω_le⟩ := hθ.ω_pos
  have z_pos : 0 < norm₂ z := one_half_pos.trans_le flat.lo
  obtain ⟨lower, upper⟩ := powBelow_spec (x := P.ω θ / norm₂ z ^ 2) (by positivity)
  have real := re_smul_vecMulVec (powBelow (P.ω θ / norm₂ z ^ 2)) y
  have psd := posSemidef_smul_vecMulVec (lower.le.trans' (by positivity)) z
  refine h.noise hB ht (real ▸ psd) (real ▸ ?_) ?_
  · have le_trace := Matrix.le_trace_smul .one psd
    rw [inv_one, Matrix.one_mul, trace_smul, trace_vecMulVec, ← norm₂_sq, smul_eq_mul] at le_trace
    rw [le_div_iff₀ (by positivity)] at upper
    exact le_trace.trans ((smul_le_smul_of_nonneg_right (by linarith) PosSemidef.one.nonneg).trans_eq (one_smul ..))
  · have grid (i) : Den (2 ^ ν) (y i) := .grid (flat.grid i)
    refine (MDen.smul (den_powBelow (ν := ν) hθ (by omega) z_pos flat.hi)
      (.vecMulVec grid grid)).of_dvd ?_
    rw [← pow_three]
    exact pow_dvd_pow_of_dvd two_pow_dvd_grain 3

/-- The answers of the machines to the calls. -/
abbrev Par.ratAns (P : Par) (ν : ℕ) : AllowedAnswers (stepSig ℚ P.n) := P.estAns.add (ratChoices P ν)

/-- The precision suffices for the choices. -/
abbrev Par.Fitting (P : Par) (ν : ℕ) : (stepSig ℚ P.n).Query → Prop := Sum.elim ⊤ (P.Fits ν)

private theorem such_abides {α : Type} [Enc α] (line : List ℕ) (p : α → Bool) (l : List α) :
    (such line p l).inr.Abides (P.ratAns ν) (P.Fitting ν) (Chosen p l) := (such_meets trivial).toAbides.inr

private theorem round_tame (hB : Frame P ν w B) (hθ : P.Threshold θ) (ht : t + 2 ≤ P.ops) (h : Tame ν w B t s) :
    (exploreRound θ s).Abides (P.ratAns ν) (P.Fitting ν)
      (Sum.elim (Tame ν w B (t + 2)) fun o => ∀ u ∈ o, Tame ν w B (t + 1) u) := by
  have yes : ∀ u ∈ (none : Option (State ℚ P.n)), Tame ν w B (t + 1) u := nofun
  refine (h.reduce hB).inr.bind fun _ reduced => .step_bind (.step_bind (.ite (fun _ => .pure yes) fun ne => ?_))
  refine (reduced.trim hB (by omega) ne).inr.bind fun u trimmed => .whether (fun _ => .pure yes) fun _ => ?_
  refine (Alg.Abides.of_sure fun _ => id).inl.bind fun Θ measured => .whether (fun _ => .pure ?_) fun going => ?_
  · rintro _ ⟨⟩
    exact trimmed
  · exact (trimmed.flat hB hθ ht measured going).inr.map fun _ => id

/-- The invariant of the loop for the index `l`; `t` operations preceded the run. -/
structure ExploreInv (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (θ : ℚ) (t l : ℕ) (p : State ℚ P.n × ℕ) : Prop where
  rounds : p.2 ≤ ⌊P.M ^ 9 / θ⌋₊
  level : p.1.l = l
  state : Tame ν w B (t + 2 * (⌊P.M ^ 9 / θ⌋₊ - p.2)) p.1

/-- A state that Algorithm 5.5 returns for the index `l`; `t` operations preceded the run. -/
structure Explored (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (t l : ℕ) (u : State ℚ P.n) : Prop where
  level : u.l = l
  adm : P.Adm u.fam (re u.H)
  state : Tame ν w B (t + 2 * 2 ^ P.lg) u

theorem exploreInv_start (h : Tame ν w B t s) : ExploreInv ν w B θ t s.l (s, ⌊P.M ^ 9 / θ⌋₊) :=
  ⟨le_rfl, rfl, by simpa using h⟩

section
variable (hB : Frame P ν w B) (hθ : P.Threshold θ) (ht : t + 2 * 2 ^ P.lg ≤ P.ops)
include hB hθ ht

omit hB in
theorem ExploreInv.tame {p} (h : ExploreInv ν w B θ t l p) : Tame ν w B P.ops p.1 :=
  h.state.mono (by have := hθ.rounds_le; omega)

/-- The states inside a round. -/
theorem ExploreInv.stages {p} (h : ExploreInv ν w B θ t l p) (left : p.2 ≠ 0) :
    p.1.reduce.Sure (ratChoices P ν) fun u =>
      Tame ν w B P.ops u ∧ ∀ j ≠ 0, (trim u j).Sure (ratChoices P ν) (Tame ν w B P.ops) := by
  refine (h.state.reduce hB).sure.mono fun u hu => ?_
  have tame : Tame ν w B P.ops u := hu.mono (by have := hθ.rounds_le; have := h.rounds; omega)
  exact ⟨tame, fun _ ne => (tame.trim hB le_rfl ne).sure⟩

theorem exploreBody_tame {p} (h : ExploreInv ν w B θ t l p) : (exploreBody θ p).Abides (P.ratAns ν) (P.Fitting ν)
    (Sum.elim (ExploreInv ν w B θ t l) fun o => ∀ u ∈ o, Explored ν w B t l u) := by
  obtain ⟨rounds, level, state⟩ := h
  have few : ⌊P.M ^ 9 / θ⌋₊ ≤ 2 ^ P.lg := hθ.rounds_le
  refine .step_bind (.ite (fun _ => .pure (by simp)) fun left => ?_)
  refine ((round_tame hB hθ (by omega) state).and (exploreRound_meets ratChoices_fine hθ state.ready).sure).map ?_
  rintro (_ | _) ⟨tame, keeps⟩
  · exact ⟨(Nat.sub_le ..).trans rounds, keeps.l.trans level, tame.mono (by dsimp only; omega)⟩
  · exact fun u hu => ⟨(keeps u hu).1.l.trans level, (keeps u hu).2, (tame u hu).mono (by omega)⟩

theorem explore_tame (h : Tame ν w B t s) :
    (explore θ s).Abides (P.ratAns ν) (P.Fitting ν) fun o => ∀ u ∈ o, Explored ν w B t s.l u :=
  .loop _ (exploreInv_start h) fun _ => exploreBody_tame hB hθ ht

end

/-! ## Algorithm 6.2 -/

/-- The invariant of the loops over the indices. -/
@[expose] def LevelInv (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (s : State ℚ P.n) : Prop :=
  Tame ν w B ((P.k - s.l) * P.levelOps) s

private theorem explore_lt_levelOps : 2 * 2 ^ P.lg + 1 ≤ P.levelOps := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem LevelInv.le_ops (h : LevelInv ν w B s) : (P.k - s.l) * P.levelOps + P.levelOps ≤ P.ops := by
  have level_pos : 1 ≤ s.l := h.ready.one_le
  have level_le : s.l ≤ P.k := h.ready.le_k
  rw [← add_one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem LevelInv.explore_le (h : LevelInv ν w B s) : (P.k - s.l) * P.levelOps + 2 * 2 ^ P.lg + 1 ≤ P.ops :=
  (Nat.add_le_add_left explore_lt_levelOps _).trans h.le_ops

theorem LevelInv.tame (h : LevelInv ν w B s) : Tame ν w B P.ops s :=
  h.mono (le_self_add.trans h.le_ops)

private theorem LevelInv.next (h : LevelInv ν w B s) {u} (lower : u.l + 1 = s.l)
    (hu : Tame ν w B t u) (ht : t ≤ (P.k - s.l) * P.levelOps + P.levelOps) : LevelInv ν w B u := by
  have level_le : s.l ≤ P.k := h.ready.le_k
  refine hu.mono ?_
  rwa [show P.k - u.l = P.k - s.l + 1 by omega, add_one_mul]

theorem levelInv_top {line} (hB : Frame P ν w B) :
    ((State.top P).chooseAt line).Abides (ratChoices P ν) (P.Fits ν) (LevelInv ν w B) :=
  (tame_top hB).imp fun _ h => h.mono (Nat.zero_le _)

/-- P04, Appendix A.2, representation: in Section 6, the entries of `x` are multiples of `1/(2J)`. -/
theorem den_of_mem_points {n f J : ℕ} {x} (hx : x ∈ points ℚ n f J) : MDen (2 * J) x := by
  simp only [points, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain rfl | ⟨p, -, i, hi, c, hc, rfl⟩ := hx
  · exact .zero
  have J_pos : 0 < J := by omega
  have factor : Den (2 * J) (c * (i + 1) / (2 * J)) := by
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, c = z := by
      rcases hc with rfl | rfl | h
      exacts [⟨1, rfl⟩, ⟨-1, rfl⟩, by simp at h]
    exact ⟨z * (i + 1), by push_cast; field_simp⟩
  have unit (u v : Fin (n * f)) : Den 1 ((Pi.single u 1 : _ → ℚ) v) := by
    rw [Pi.single_apply]
    split
    exacts [.one, .zero]
  refine (MDen.smul (D' := 1) factor fun a b => ?_).congr (mul_one _)
  simp only [ofPairs_apply, unitSum]
  split
  exacts [unit .., (unit ..).add (unit ..)]

private theorem den_points (hP : P.Ok) {f : ℕ} {x} (hx : x ∈ points ℚ P.n f P.J) : MDen (grain P ν B) x := by
  have lg_pos : 1 ≤ P.lg := le_trans (by norm_num) (Par.le_lgM.trans hP.lgM_le)
  refine (den_of_mem_points hx).of_dvd ?_
  rw [grain, max_eq_left lg_pos]
  exact (dvd_mul_left ..).mul_right _

theorem fineBody_tame (hF : P.Fine) (hB : Frame P ν w B) (h : LevelInv ν w B s) :
    (fineBody B s).Abides (P.ratAns ν) (P.Fitting ν) (Sum.elim (LevelInv ν w B) ⊤) := by
  refine .step_bind ((explore_tame hB (hF.threshold h.ready.one_le) (Nat.le_of_succ_le h.explore_le) h).bind ?_)
  rintro (_ | u) explored
  · exact .pure trivial
  obtain ⟨level, adm, tame⟩ := explored u rfl
  refine .whether (fun _ => .pure trivial) fun _ => (Alg.Abides.of_sure fun _ => out_compare).inl.bind ?_
  refine fun l ⟨compared, _⟩ => (such_abides ..).bind ?_
  rintro (_ | y) chosen
  · exact .pure trivial
  have point : y.1 ∈ points ℚ P.n u.f P.J := compared ▸ List.mem_map_of_mem chosen.1
  refine .ite (fun _ => .pure trivial) fun ne => ?_
  refine (tame.descend hB h.explore_le adm ne (κ_points point) (den_points hB.room.ok point)).inr.map ?_
  exact fun _ ⟨lower, tame'⟩ => h.next (lower.trans level) tame' (Nat.add_le_add_left explore_lt_levelOps _)

/-! ## Algorithm 7.11 -/

theorem Par.Room.setting (hr : P.Room ν w) (hC : P.Coarse) : Setting P 0.8 P.eps (ratChoices P ν) :=
  ⟨hr.ok, hC, ratChoices_coarse, le_rfl, mod_cast Par.eps_pos.le, le_rfl⟩

/-- What step 3 returns. -/
@[expose] def candAns (P : Par) (ν : ℕ) : AllowedAnswers (candSig ℚ P.n) := fun x o =>
  ∀ v ∈ o, GoodV P.h (re x.Q) (re x.S) (re v) ∧ drawAns ν P.n x v

/-- The operator `Q = p.1` after `p.2` updates. -/
structure InnerInv (P : Par) {f : ℕ} (p : Op P.n f ℚ × ℕ) : Prop where
  updated : Updated p
  den : MDen (2 ^ (6 * P.lg + 2)) p.1
  entries : ∀ a b, |p.1 a b| ≤ p.2 * 2 ^ (6 * P.lg + 2)

theorem innerInv_start {f : ℕ} : InnerInv P ((0, 0) : Op P.n f ℚ × ℕ) := ⟨updated_zero, .zero, by simp⟩

/-- The coordinates of `g_j` are at most `1/(2δ')`. -/
private theorem gradient_le {x j g} (o : (gradient B s x j).Out P.estAns g) (a : Fin P.n × Fin s.f) :
    |vec g a| ≤ 1 / (2 * P.δ' s.l) := by
  obtain ⟨g, table, _, -, rfl⟩ := o
  obtain ⟨_, plus, _, minus, quotient⟩ := Alg.out_tab table a
  have δ_pos : 0 < P.δ' s.l := by unfold Par.δ'; positivity
  have diff_le := abs_sub_le_of_nonneg_of_le (estAns_mem plus).1 (estAns_mem plus).2 (estAns_mem minus).1
    (estAns_mem minus).2
  grw [show vec (Matrix.ofPairs g) a = _ from quotient, abs_div, diff_le, abs_of_pos (by positivity)]

private theorem inv_δ' : 1 / P.δ' l = (P.M ^ 3 * P.W ^ (P.k - (l - 1)) : ℕ) := by
  rw [Par.δ', Par.η_eq]
  push_cast
  field

private theorem gradient_tame (hC : P.Coarse) {x j g} (o : (gradient B s x j).Out P.estAns g) (a : Fin P.n × Fin s.f) :
    Den (2 ^ (3 * P.lg + 1)) (vec g a) ∧ |vec g a| ≤ 2 ^ P.lg := by
  constructor
  · obtain ⟨g, table, _, -, rfl⟩ := o
    obtain ⟨_, ⟨u, -, rfl⟩, _, ⟨v, -, rfl⟩, quotient⟩ := Alg.out_tab table a
    refine .grid ⟨(u - v) * (P.M ^ 3 * P.W ^ (P.k - (s.l - 1)) : ℕ), ?_⟩
    rw [show vec (Matrix.ofPairs g) a = _ from quotient, Int.cast_mul, Int.cast_natCast, ← inv_δ']
    push_cast
    ring
  · calc |vec g a| ≤ 1 / (2 * P.δ' s.l) := gradient_le o a
      _ = (P.M ^ 3 * P.W ^ (P.k - (s.l - 1)) : ℕ) / 2 := by rw [← inv_δ']; ring
      _ ≤ (P.M ^ 3 * P.W ^ (P.k - (s.l - 1)) : ℕ) := half_le_self (Nat.cast_nonneg _)
      _ ≤ 2 ^ P.lg := mod_cast hC.pow_le (by norm_num) (by omega)

private theorem InnerInv.next (hC : P.Coarse) (hf : s.f ≤ P.n) {p : Op P.n s.f ℚ × ℕ} (hp : InnerInv P p) {g}
    (hg : ∀ a, Den (2 ^ (3 * P.lg + 1)) (vec g a) ∧ |vec g a| ≤ 2 ^ P.lg) (going : p.2 + 1 ≠ P.M ^ 3) :
    InnerInv P (P04.updated s p g) := by
  obtain ⟨c, factor, c_le⟩ : ∃ c : ℕ, (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℚ) = c ∧ c ≤ 2 ^ P.lg := by
    have four_le : 4 * s.f * P.s ^ 2 ≤ P.M ^ 2 := mod_cast Par.four_le hf
    refine ⟨4 * s.f * P.s ^ 2 * P.W ^ (2 * (P.k - (s.l - 1))), ?_,
      (Nat.mul_le_mul_right _ four_le).trans (hC.pow_le (by norm_num) (by omega))⟩
    rw [Par.η_eq]
    push_cast
    rw [pow_mul']
    field_simp
  refine ⟨hp.updated.next g going, hp.den.add ?_, fun a b => ?_⟩
  · rw [factor]
    exact (MDen.smul (D := 1) (.intCast c) (.vecMulVec (fun a => (hg a).1) fun a => (hg a).1)).congr (by ring)
  simp only [P04.updated, factor, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  grw [abs_add_le, abs_mul, abs_mul, Nat.abs_cast, hp.entries, (hg a).2, (hg b).2,
    show (c : ℚ) * (2 ^ P.lg * 2 ^ P.lg) ≤ 2 ^ (6 * P.lg + 2) by logs, Nat.cast_succ, add_one_mul]

private theorem InnerInv.modest (hr : P.Room ν w) (hC : P.Coarse) {f : ℕ} (hd : Dims P.n f P.h) {p : Op P.n f ℚ × ℕ}
    (hp : InnerInv P p) : P.Modest ν p.1 := by
  have trace_le : p.1.trace ≤ 2 ^ (P.lg * 9) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (le_abs_self _).trans (hp.entries a a)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    logs [hd.le, hp.updated.lt, @Par.n_le_M P, hC.pow_le (a := 5) (b := 0) (by norm_num) (Nat.zero_le _)]
  refine ⟨hr.ok.prec hr.le, hd, hp.updated.psd, ?_⟩
  rw [← cast_trace, ← pow_mul]
  exact_mod_cast trace_le

/-- The answers of the machine to the calls of Algorithm 7.11. -/
abbrev Par.rungAns (P : Par) (ν : ℕ) : AllowedAnswers (rungSig ℚ P.n) := (P.ratAns ν).add (candAns P ν)

/-- The precision suffices for the choices and for the sampling in step 3. -/
abbrev Par.RungFitting (P : Par) (ν : ℕ) : (rungSig ℚ P.n).Query → Prop :=
  Sum.elim (P.Fitting ν) fun x => P.Modest ν x.Q ∧ Primal P.h (re x.Q) (re x.S)

/-- The matrix `P̂` of a restart. -/
structure Stretch (ν : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Prop where
  one_le : 1 ≤ re A
  norm_le : ‖re A‖ ≤ 3
  grid : MDen (2 ^ ν) A

/-- The outputs of Algorithm 7.11 for the index `l`. -/
@[expose] def RungOk (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (t l : ℕ) : RungOut ℚ P.n → Prop :=
  Sum.elim ⊤ (Sum.elim (Stretch ν) fun u => u.l + 1 = l ∧ Tame ν w B t u)

/-- The case (Dual): the matrix of a restart. -/
private theorem stretch_of_dual {f : ℕ} {Q : Op P.n f ℚ} {Z : Matrix (Fin f) (Fin f) ℚ} {A} (hQ : P.Modest ν Q)
    (hZ : Dual P.h (re Q) (re Z)) (step : DualStep 0.8 P.eps P.h (re Q) (re Z) (some (re A))) (grid : MDen (2 ^ ν) A) :
    Stretch ν A := by
  refine ⟨(step.restart hQ.dims hQ.psd hZ (by norm_num)).1, ?_, grid⟩
  obtain ⟨-, -, one_le, -⟩ := lo_dim hQ.dims hQ.psd hZ
  obtain ⟨-, -, -, near⟩ := step
  have psd := (posSemidef_ups (re Q) (re Z)).smul (inv_pos.2 hQ.dims.bst_pos).le
  have part_le := (isSymm_one.sub psd.isSymm).posPart_le zero_le_one (by simpa using psd.nonneg)
  have exact_le : ‖stretch P.h (re Q) (re Z)‖ ≤ 2 := by
    rw [(PosDef.one.of_le one_le).posSemidef.norm_le_iff zero_le_two, two_smul]
    exact add_le_add_right (part_le.trans_eq (one_smul ..)) _
  calc ‖re A‖ ≤ ‖stretch P.h (re Q) (re Z)‖ + ‖re A - stretch P.h (re Q) (re Z)‖ := norm_le_norm_add_norm_sub' ..
    _ ≤ 2 + 1 := add_le_add exact_le (near.trans (mod_cast Par.eps_le_one))
    _ = 3 := by norm_num

/-- Step 6. -/
private theorem update_tame (hC : P.Coarse) (h : Tame ν w B t s) {p : Op P.n s.f ℚ × ℕ} (hp : InnerInv P p) {x} :
    (update B s x p).Abides (P.ratAns ν) (P.Fitting ν) fun o => ∀ p' ∈ o, InnerInv P p' := by
  refine (Alg.Abides.of_sure fun _ => id).inl.bind fun l collected => (such_abides ..).bind ?_
  rintro (_ | g) chosen
  · exact .pure nofun
  obtain ⟨j, -, out⟩ := Alg.mem_collect collected chosen.1
  refine .ite (fun _ => .pure nofun) fun going => .step ?_
  rintro _ ⟨⟩
  exact hp.next hC h.ready.f_pos.2 (gradient_tame hC out) going

section
variable (hC : P.Coarse) (hB : Frame P ν w B) (ht : t + 1 ≤ P.ops) (h : Tame ν w B t s)
  (adm : P.Adm s.fam (re s.H)) {p : Op P.n s.f ℚ × ℕ} (hp : InnerInv P p)
include hC hB ht h adm hp

private theorem probe_tame {x} (small : P.κ * ‖re x‖ ^ 2 ≤ 1) (grid : MDen (grain P ν B) x) :
    (probe B s x p).Abides (P.ratAns ν) (P.Fitting ν) (Sum.elim (InnerInv P)
      (Sum.elim (fun u => u.l = s.l ∧ Tame ν w B (t + 1) u) (RungOk ν w B (t + 1) s.l))) := by
  have exit {x} (small : P.κ * ‖re x‖ ^ 2 ≤ 1) (grid : MDen (grain P ν B) x) :
      (exitAt B s x).Abides (ratChoices P ν) (P.Fits ν) (RungOk ν w B (t + 1) s.l) :=
    .ite (fun _ => .pure trivial) fun hl => (h.descend hB ht adm hl small grid).map fun _ => id
  have move : (moveAt s x).Abides (ratChoices P ν) (P.Fits ν) fun u => u.l = s.l ∧ Tame ν w B (t + 1) u :=
    ((h.noise hB ht Probed.psd_move (Probed.re_move.trans_le (Par.κ_smul_le_one small)) (den_move hB grid)).and
      ((h.probed hB adm).move ratChoices_fine x)).imp fun _ ⟨tame, keeps, _⟩ => ⟨keeps.l, tame⟩
  have estimated (y) : (estBoth B s y).inl.Abides (P.ratAns ν) (P.Fitting ν) ⊤ :=
    (Alg.Abides.of_sure fun _ _ => trivial).inl
  refine (estimated 0).bind fun a _ => (estimated x).bind fun b _ => (such_abides ..).bind ?_
  rintro (_ | y) compared
  · refine .whether (fun _ => move.inr.map fun _ => id) fun _ => (update_tame hC h hp).bind ?_
    rintro (_ | p') updated
    exacts [.pure trivial, .pure (updated p' rfl)]
  · obtain rfl | rfl := List.mem_pair.1 compared.1
    exacts [(exit κ_zero .zero).inr.map fun _ => id, (exit small grid).inr.map fun _ => id]

theorem innerBody_tame : (innerBody B s p).Abides (P.rungAns ν) (P.RungFitting ν) (Sum.elim (InnerInv P)
    (Sum.elim (fun u => u.l = s.l ∧ Tame ν w B (t + 1) u) (RungOk ν w B (t + 1) s.l))) := by
  have setting : Setting P 0.8 P.eps (ratChoices P ν) := hB.room.setting hC
  have probed : Probed B s := h.probed hB adm
  have modest : P.Modest ν p.1 := hp.modest hB.room hC probed.dims
  refine .step_bind (.ask modest ?_)
  rintro (Z | S) found
  · have dual : Dual P.h (re p.1) (re Z) := setting.ch.dich _ modest.dims modest.psd _ found
    refine .ask ⟨modest, dual⟩ ?_
    rintro (_ | A) chosen
    · exact .pure trivial
    · obtain ⟨step, grid⟩ := dual_rat (P := P) p.1 Z _ chosen
      exact .pure (stretch_of_dual modest dual step (grid A rfl))
  have primal : Primal P.h (re p.1) (re S) := (probed.drawable setting hp.updated found).primal
  refine .ask ⟨modest, primal⟩ ?_
  rintro (_ | v) drawn
  · exact .pure trivial
  obtain ⟨good, grid, -⟩ := drawn v rfl
  refine .ask ⟨modest.prec, _, _, modest.dims, modest.psd, primal, good⟩ fun c chosen =>
    .step_bind (.inl (probe_tame hC hB ht h adm hp (κ_le ?_) ?_))
  · exact (probed.scale setting hp.updated found (fun v' e => (drawn v' e).1) chosen).2
  · exact (grid.scaled (scale_rat (P := P) v c chosen).2).of_dvd two_pow_dvd_grain

end

/-- The invariant of the outer loop for the index `l`; `t` operations preceded the run. -/
structure RungInv (ν w : ℕ) (B : Matrix (Fin P.n) (Fin P.n) ℚ) (t l : ℕ) (p : State ℚ P.n × ℕ) : Prop where
  moves : p.2 < P.W / 32
  level : p.1.l = l
  state : Tame ν w B (t + p.2 * (2 * 2 ^ P.lg + 1)) p.1

theorem rungInv_start (h : Tame ν w B t s) : RungInv ν w B t s.l (s, 0) :=
  ⟨Nat.div_pos (le_trans (by norm_num) P.pow_le_W) (by norm_num), rfl, by simpa using h⟩

theorem RungInv.moves_lt (hC : P.Coarse) {p} (h : RungInv ν w B t l p) : p.2 < 2 ^ P.lg := by
  have W_le : P.W ≤ 2 ^ P.lg := by simpa using hC.pow_le (a := 0) (b := 1) (by norm_num) (by linarith [P.one_le_k])
  exact h.moves.trans_le ((Nat.div_le_self ..).trans W_le)

theorem RungInv.ops_le (hC : P.Coarse) {p} (h : RungInv ν w B t l p) :
    t + p.2 * (2 * 2 ^ P.lg + 1) + 2 * 2 ^ P.lg + 1 ≤ t + P.levelOps :=
  calc _ = t + (p.2 + 1) * (2 * 2 ^ P.lg + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.moves_lt hC)) _

theorem rungBody_tame (hC : P.Coarse) (hB : Frame P ν w B) (ht : t + P.levelOps ≤ P.ops) {p}
    (h : RungInv ν w B t l p) : (rungBody B p).Abides (P.rungAns ν) (P.RungFitting ν)
      (Sum.elim (RungInv ν w B t l) (RungOk ν w B (t + P.levelOps) l)) := by
  have ops_le := h.ops_le hC
  obtain ⟨moves, rfl, state⟩ := h
  refine .step_bind ((explore_tame hB (hC.threshold state.ready.one_le).1 (by omega) state).inl.bind ?_)
  rintro (_ | u) explored
  · exact .pure trivial
  obtain ⟨level, adm, tame⟩ := explored u rfl
  refine .whether (fun _ => .pure trivial) fun _ =>
    (Alg.Abides.loop _ innerInv_start fun _ => innerBody_tame hC hB (ops_le.trans ht) tame adm).bind ?_
  rintro (moved | _ | A | lower) out
  · refine .ite (fun _ => .pure trivial) fun going => .pure ?_
    exact ⟨lt_of_le_of_ne moves going, out.1.trans level, out.2.mono (le_of_eq (by ring))⟩
  · exact .pure trivial
  · exact .pure out
  · exact .pure ⟨out.1.trans level, out.2.mono ops_le⟩

/-! ## Algorithm 7.14, and the basis of `Λ` (end of Appendix A.3) -/

theorem levelBody_tame (hC : P.Coarse) (hB : Frame P ν w B) (h : LevelInv ν w B s) :
    (levelBody B s).Abides (P.rungAns ν) (P.RungFitting ν)
      (Sum.elim (LevelInv ν w B) (Sum.elim ⊤ fun B' => ∃ A, Stretch ν A ∧ B' = B * Aᵀ)) := by
  refine .step_bind ((Alg.Abides.loop _ (rungInv_start h) fun _ => rungBody_tame hC hB h.le_ops).bind ?_)
  rintro (_ | A | u) hu
  exacts [.pure trivial, .pure ⟨A, hu, rfl⟩, .pure (h.next hu.1 hu.2 le_rfl)]

/-- The lattice with the basis `B` contains `n` linearly independent vectors, with the coordinates `X`, whose squared
norms are at most `c`. -/
def Spans {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℤ, X.det ≠ 0 ∧ ∀ i, (X.map ((↑) : ℤ → ℝ) * B * (X.map ((↑) : ℤ → ℝ) * B)ᵀ) i i ≤ c

/-- The number of restarts so far, if `left` iterations are left. -/
@[expose] noncomputable def Par.restarts (P : Par) (left : ℕ) : ℕ := 24 * P.h ^ 2 + 1 - left

/-- The basis `p.1` of `Λ` when `p.2` iterations are left; `L₀` is the basis, and `c₀` bounds the squared norms, at the
beginning. After `j` restarts, `Λ` contains `n` independent vectors of squared norms at most `9^j c₀`, the images of
the first basis under the product of the operators `P̂`. -/
structure BaseInv (P : Par) (ν β : ℕ) (L₀ : Matrix (Fin P.n) (Fin P.n) ℚ) (c₀ : ℝ)
    (p : Matrix (Fin P.n) (Fin P.n) ℚ × ℕ) : Prop where
  start : c₀ ≤ 2 ^ (P.n + 4 * β)
  left : p.2 ≤ 24 * P.h ^ 2 + 1
  unit : IsUnit (re p.1).det
  spans : Spans (re p.1) (9 ^ P.restarts p.2 * c₀)
  rows : ∀ i, (re p.1 * (re p.1)ᵀ) i i ≤ 2 ^ P.n * (9 ^ P.restarts p.2 * 2 ^ (P.n + 4 * β))
  den : MDen (L₀.den * 2 ^ (P.restarts p.2 * ν)) p.1

private theorem rows_scaled_le {L : Matrix (Fin P.n) (Fin P.n) ℚ} {d : ℚ} (hd : d ≠ 0) (hL : leafCount L ≤ β)
    (hβ : leafCount d ≤ β) (i) : (re (d⁻¹ • L) * (re (d⁻¹ • L))ᵀ) i i ≤ 2 ^ (P.n + 4 * β) := by
  have inv_le : |d⁻¹| ≤ 2 ^ β := by
    rw [abs_inv, inv_le_comm₀ (abs_pos.2 hd) (by positivity)]
    exact le_trans (by gcongr; exact one_le_two) (inv_two_pow_leafCount_lt_abs hd).le
  have entry_le (i j) : |re (d⁻¹ • L) i j| ≤ 2 ^ β * 2 ^ β := by
    rw [re_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    gcongr
    exacts [mod_cast inv_le, mod_cast rat_abs_le_of_leafCount ((leafCount_entry_le L i j).trans hL)]
  calc _ ≤ _ := (le_abs_self _).trans (abs_dotProduct_le_card_mul (entry_le i) (entry_le i))
    _ ≤ _ := by
        rw [Fintype.card_fin]
        logs

private theorem diag_stretch {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ ≤ 3) {B : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {i} (hB : (B * Bᵀ) i i ≤ c) : (B * Aᵀ * (B * Aᵀ)ᵀ) i i ≤ 9 * c := by
  have gram_le : Aᵀ * A ≤ (3 : ℝ) ^ 2 • 1 := (transpose_mul_le_iff (by norm_num)).2 hA
  calc _ = (B * (Aᵀ * A) * Bᵀ) i i := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ ≤ (B * ((3 : ℝ) ^ 2 • 1) * Bᵀ) i i := diag_mono (conj_mono gram_le B) i
    _ = 9 * (B * Bᵀ) i i := by simp; norm_num
    _ ≤ 9 * c := by gcongr

private theorem rows_reduced {line} {ch : Choices ℚ P.n} (fine : ch.Fine) (hB : IsUnit (re B).det) {c : ℝ}
    (hc : Spans (re B) c) : (reduced line B).Sure ch fun B' =>
      Spans (re B') c ∧ ∀ i, (re B' * (re B')ᵀ) i i ≤ 2 ^ P.n * c := by
  intro _ out
  have posDef := posDef_mul_transpose ((reduced_spec fine hB).sure _ out).1
  obtain ⟨T, chosen, _, -, rfl⟩ := out
  obtain ⟨unimodular, isReduced⟩ := fine.red (B * Bᵀ) (re_mul_transpose B B ▸ posDef_mul_transpose hB) T chosen
  rw [re_mul_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc _ (re B)ᵀ, ← transpose_mul] at isReduced
  rw [re_intCast_mul] at posDef ⊢
  obtain ⟨X, independent, short⟩ := hc
  have independent' : (X * T⁻¹).det ≠ 0 :=
    det_mul X T⁻¹ ▸ mul_ne_zero independent (isUnit_nonsing_inv_det _ unimodular).ne_zero
  have same : (X * T⁻¹).map (↑) * (T.map (↑) * re B) = X.map (↑) * re B := by
    rw [← Matrix.mul_assoc]
    refine congrArg (· * re B) ((Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans ?_)
    rw [nonsing_inv_mul_cancel_right _ _ unimodular]
    rfl
  rw [← same] at short
  refine ⟨⟨_, independent', short⟩, diag_le_of_reduced posDef isReduced independent' fun j => ?_⟩
  refine le_of_eq_of_le ?_ (short j)
  rw [transpose_mul ((X * T⁻¹).map _), ← Matrix.mul_assoc _ _ ((X * T⁻¹).map _)ᵀ, Matrix.mul_assoc ((X * T⁻¹).map _),
    quad_apply, dotProduct_mulVec]
  rfl

/-- After `j` restarts, the norms of the vectors of the reduced basis are at most `2^(n/2) 3^j` times those at the
beginning, by (A.1). -/
theorem BaseInv.rows_le {line p} (h : BaseInv P ν β L₀ c₀ p) : (reduced line p.1).Sure (ratChoices P ν) fun B' =>
    ∀ i, √((re B' * (re B')ᵀ) i i) ≤ 2 ^ (P.n / 2 : ℝ) * 3 ^ P.restarts p.2 * √c₀ := by
  intro _ out i
  have row := (rows_reduced ratChoices_fine h.unit h.spans _ out).2 i
  refine (sqrt_le_sqrt row).trans_eq ?_
  rw [sqrt_mul (by positivity), sqrt_mul (by positivity), mul_assoc, show (9 : ℝ) = 3 ^ 2 by norm_num,
    pow_right_comm, sqrt_sq (by positivity), sqrt_eq_rpow (2 ^ P.n), ← rpow_natCast 2, ← rpow_mul zero_le_two,
    mul_one_div]

private theorem MDen.reduced {ch : Choices ℚ P.n} {line B D} (h : MDen D B) : (reduced line B).Sure ch (MDen D) := by
  rintro _ ⟨T, -, _, -, rfl⟩
  exact ((MDen.int _).mul h).congr (one_mul _)

/-- The reduced basis is multiplied by an operator of norm at most 3. -/
private theorem Spans.restart {ch : Choices ℚ P.n} {line c} {B B' A : Matrix (Fin P.n) (Fin P.n) ℚ} (h : Spans (re B) c)
    (fine : ch.Fine) (unit : IsUnit (re B).det) (reduces : (reduced line B).Out ch B') (norm_le : ‖re A‖ ≤ 3) :
    Spans (re (B' * Aᵀ)) (9 * c) := by
  obtain ⟨⟨X, independent, short⟩, -⟩ := rows_reduced fine unit h _ reduces
  refine ⟨X, independent, fun i => ?_⟩
  rw [re_mul_transpose, ← Matrix.mul_assoc]
  exact diag_stretch norm_le (short i)

theorem Par.pow_restarts_le (left : ℕ) {y : ℕ} (start : c₀ ≤ 2 ^ y) :
    (2 : ℝ) ^ P.n * (9 ^ P.restarts left * c₀) ≤ 2 ^ (P.n + (4 * (24 * P.h ^ 2 + 1) + y)) := by
  grw [start]
  logs [Par.restarts]

/-- Step 1 of Algorithms 6.2 and 7.14. -/
theorem BaseInv.reduced (hr : P.Room ν (P.wide β)) {line p} (h : BaseInv P ν β L₀ c₀ p) :
    (reduced line p.1).Abides (ratChoices P ν) (P.Fits ν) fun B' =>
      (reduced line p.1).Out (ratChoices P ν) B' ∧ (P.Long (re B') → Frame P ν (P.wide β) B') := by
  have gram : (re (p.1 * p.1ᵀ)).PosDef := re_mul_transpose p.1 p.1 ▸ posDef_mul_transpose h.unit
  refine .ask gram fun T chosen => .step ?_
  have out : (P04.reduced line p.1).Out (ratChoices P ν) (T.map (↑) * p.1) := ⟨T, chosen, Alg.out_step.2 rfl⟩
  refine ⟨out, fun long => ⟨⟨((reduced_spec ratChoices_fine h.unit).sure _ out).1, long⟩, hr, fun i => ?_⟩⟩
  calc _ ≤ (2 ^ (P.n / 2 : ℝ) * 3 ^ P.restarts p.2 * √c₀) ^ 2 := (sqrt_le_iff.1 (h.rows_le _ out i)).2
    _ ≤ (2 ^ (P.n / 2 : ℝ) * 3 ^ P.restarts p.2 * √(2 ^ (P.n + 4 * β))) ^ 2 := by grw [h.start]
    _ ≤ 2 ^ (P.n + (4 * (24 * P.h ^ 2 + 1) + (P.n + 4 * β))) := by logs [Par.restarts]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (by unfold Par.wide; nlinarith)

/-- A restart: the reduced basis `B₁` is multiplied by `P̂`. -/
private theorem BaseInv.restart {p} (h : BaseInv P ν β L₀ c₀ p) (left : p.2 ≠ 0) {line B₁ A}
    (reduces : (P04.reduced line p.1).Out (ratChoices P ν) B₁) (hA : Stretch ν A) :
    BaseInv P ν β L₀ c₀ (B₁ * Aᵀ, p.2 - 1) := by
  have count : P.restarts (p.2 - 1) = P.restarts p.2 + 1 := by
    have := h.left
    unfold Par.restarts
    omega
  have rows := (rows_reduced ratChoices_fine h.unit h.spans _ reduces).2
  refine ⟨h.start, (Nat.sub_le ..).trans h.left, ?_, ?_, fun i => ?_, ?_⟩
  · exact isUnit_restart ((reduced_spec ratChoices_fine h.unit).sure _ reduces).1 hA.one_le
  · rw [count, pow_succ', mul_assoc]
    exact h.spans.restart ratChoices_fine h.unit reduces hA.norm_le
  · rw [count, re_mul_transpose]
    grw [diag_stretch hA.norm_le (rows i), h.start]
    exact le_of_eq (by ring)
  · rw [count, add_one_mul, pow_add, ← mul_assoc]
    exact (h.den.reduced _ reduces).mul hA.grid.transpose

/-- PAPER. P04 Appendix A.3: `B i` is the basis after `i` restarts with operators `A i` of norm at most 3 whose entries
are multiples of `2^(-ν)`, and `B' i` is the reduced basis. After at most `24 h²` restarts the norms are at most
`2^(n/2) 3^(24 h²)` times those at the beginning, and the least common denominator has been multiplied by at most
`2^(24 h² ν)`. Along a run of the machine: `BaseInv`. -/
theorem after_restarts {ch : Choices ℚ P.n} (fine : ch.Fine) {B B' A : ℕ → Matrix (Fin P.n) (Fin P.n) ℚ} {j ν : ℕ}
    {c : ℝ} (few : j ≤ 24 * P.h ^ 2) (unit : ∀ i ≤ j, IsUnit (re (B i)).det)
    (reduces : ∀ i ≤ j, (reduced [7, 14, 1, 1] (B i)).Out ch (B' i)) (restart : ∀ i < j, B (i + 1) = B' i * (A i)ᵀ)
    (norm_le : ∀ i < j, ‖re (A i)‖ ≤ 3) (grid : ∀ i < j, ∀ a b, ∃ z : ℤ, 2 ^ ν * A i a b = z)
    (start : ∀ a, √((re (B 0) * (re (B 0))ᵀ) a a) ≤ c) :
    (∀ a, √((re (B' j) * (re (B' j))ᵀ) a a) ≤ 2 ^ (P.n / 2 : ℝ) * 3 ^ (24 * P.h ^ 2) * c) ∧
      (B' j).den ≤ 2 ^ (24 * P.h ^ 2 * ν) * (B 0).den := by
  have c_nonneg : 0 ≤ c := (sqrt_nonneg _).trans (start ⟨0, two_pos.trans_le P.two_le_n⟩)
  have invariant (i) (hi : i ≤ j) : Spans (re (B i)) (9 ^ i * c ^ 2) ∧ MDen ((B 0).den * 2 ^ (i * ν)) (B i) := by
    induction i with
    | zero =>
      refine ⟨⟨1, by simp, fun a => by simpa using sqrt_le_iff.1 (start a) |>.2⟩, ?_⟩
      rw [zero_mul, pow_zero, mul_one]
      exact fun a b => ⟨_, (cast_num ..).symm⟩
    | succ i ih =>
      obtain ⟨spans, den⟩ := ih (Nat.le_of_succ_le hi)
      have multiples : MDen (2 ^ ν) (A i) := fun a b => (grid i hi a b).imp fun z e => by simpa using e
      have out := reduces i (Nat.le_of_succ_le hi)
      rw [restart i hi, pow_succ', mul_assoc, add_one_mul, pow_add, ← mul_assoc (B 0).den]
      exact ⟨spans.restart fine (unit i (Nat.le_of_succ_le hi)) out (norm_le i hi),
        (den.reduced _ out).mul multiples.transpose⟩
  obtain ⟨spans, den⟩ := invariant j le_rfl
  refine ⟨fun a => ?_, ?_⟩
  · calc _ ≤ √(2 ^ P.n * (9 ^ j * c ^ 2)) :=
          sqrt_le_sqrt ((rows_reduced fine (unit j le_rfl) spans _ (reduces j le_rfl)).2 a)
      _ = 2 ^ (P.n / 2 : ℝ) * 3 ^ j * c := by
          rw [sqrt_mul (by positivity), sqrt_mul (by positivity), mul_assoc, show (9 : ℝ) = 3 ^ 2 by norm_num,
            pow_right_comm, sqrt_sq (by positivity), sqrt_sq c_nonneg, sqrt_eq_rpow (2 ^ P.n), ← rpow_natCast 2,
            ← rpow_mul zero_le_two, mul_one_div]
      _ ≤ _ := by gcongr; norm_num
  · calc (B' j).den ≤ (B 0).den * 2 ^ (j * ν) :=
          Nat.le_of_dvd (Nat.mul_pos (den_pos _) (by positivity))
            ((B' j).den_dvd_iff_int.2 (den.reduced _ (reduces j le_rfl)))
      _ ≤ _ := by grw [mul_comm, few]

theorem coarseBody_tame (hr : P.Room ν (P.wide β)) (hC : P.Coarse) {p} (h : BaseInv P ν β L₀ c₀ p) :
    (coarseBody p).Abides (P.rungAns ν) (P.RungFitting ν) (Sum.elim (BaseInv P ν β L₀ c₀) ⊤) := by
  refine .step_bind (.ite (fun _ => .pure trivial) fun left =>
    .bind (P := Sum.elim ⊤ fun B' => BaseInv P ν β L₀ c₀ (B', p.2 - 1)) ?_ ?_)
  · refine (h.reduced hr).inr.inl.bind fun B₁ ⟨reduces, frame⟩ => .whether (fun _ => .pure trivial) fun long => ?_
    replace frame := frame (not_not.1 long)
    refine (levelInv_top frame).inr.inl.bind fun _ top =>
      (Alg.Abides.loop _ top fun _ => levelBody_tame hC frame).imp ?_
    rintro (_ | _) out
    · trivial
    · obtain ⟨A, stretch, rfl⟩ := out
      exact h.restart left reduces stretch
  · rintro (_ | _) out
    exacts [.pure trivial, .pure out]

/-- The hypotheses of Proposition A.1 on an input of at most `β` bits; `α` is given by `a = α²`. -/
structure Par.Posed (P : Par) (a : ℚ) (β : ℕ) (L : Matrix (Fin P.n) (Fin P.n) ℚ) (d : ℚ) : Prop where
  ok : P.Ok
  sq : (a : ℝ) = P.α ^ 2
  unit : IsUnit L.det
  pos : 0 < d
  le : leafCount L ≤ β ∧ leafCount d ≤ β ∧ leafCount a ≤ β ∧ leafCount P.q ≤ β

/-- The largest squared norm of a row of `B`. -/
@[expose] noncomputable def longest {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℝ := ⨆ i, (re B * (re B)ᵀ) i i

private theorem le_longest {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (i) : (re B * (re B)ᵀ) i i ≤ longest B :=
  le_ciSup (f := fun i => (re B * (re B)ᵀ) i i) (Set.finite_range _).bddAbove i

private theorem spans_longest {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Spans (re B) (longest B) :=
  ⟨1, by simp, by simpa using le_longest B⟩

namespace Par.Posed

variable {a d : ℚ} {L : Matrix (Fin P.n) (Fin P.n) ℚ} (h : P.Posed a β L d)
include h

theorem unit_re : IsUnit (re L).det := isUnit_det_re h.unit

theorem pos_re : 0 < algebraMap ℚ ℝ d := by simpa using h.pos

theorem room : P.Room (P.prec β) (P.wide β) :=
  have ⟨_, _, _, q_le⟩ := h.le
  Par.room h.ok ((lt_two_pow_leafCount _).trans_le (Nat.pow_le_pow_right two_pos q_le))

theorem base : BaseInv P (P.prec β) β (d⁻¹ • L) (longest (d⁻¹ • L)) (d⁻¹ • L, 24 * P.h ^ 2 + 1) := by
  obtain ⟨L_le, d_le, -⟩ := h.le
  have rows := rows_scaled_le h.pos.ne' L_le d_le
  refine ⟨ciSup_le rows, le_rfl, (scaled_spec h.unit_re h.pos_re).1, ?_, fun i => (rows i).trans ?_, ?_⟩
  · simpa [Par.restarts] using spans_longest (d⁻¹ • L)
  · rw [Par.restarts, Nat.sub_self, pow_zero, one_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  · rw [Par.restarts, Nat.sub_self, zero_mul, pow_zero, mul_one]
    exact fun i j => ⟨_, (cast_num ..).symm⟩

theorem fine_fits (hF : P.Fine) : (fine L d).Asks (P.ratAns (P.prec β)) (P.Fitting (P.prec β)) := by
  refine Alg.Abides.asks (P := ⊤) ((h.base.reduced h.room).inr.bind fun _ ⟨_, frame⟩ => ?_)
  refine .whether (fun _ => .pure trivial) fun long => ?_
  replace frame := frame (not_not.1 long)
  exact (levelInv_top frame).inr.bind fun _ top => .loop _ top fun _ => fineBody_tame hF frame

theorem coarseText_fits (hC : P.Coarse) : (coarseText L d).Asks (P.rungAns (P.prec β)) (P.RungFitting (P.prec β)) :=
  (Alg.Abides.loop _ h.base fun _ => coarseBody_tame h.room hC).asks

end Par.Posed

end QL.P04
