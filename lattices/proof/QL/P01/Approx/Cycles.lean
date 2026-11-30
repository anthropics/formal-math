/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Relaxed
public import QL.P01.Approx.Stages
public import QL.Text.Alg.Records.Log
import QL.Text.Alg.Semantics.Walk
import QL.P01.Boot.Params
import QL.Lattice.Slope.PolygonOf
import QL.P01.Boot.Slack

/-! # The outer iterations (Construction 17.15, part 2), Step 2 of the proof of Theorem 17.16, and their cost -/

public section

open Finset
open scoped ENNReal

namespace QL.Approx

open Boot Alg

variable {δ : ℕ} {R : Kit δ} [R.Coded] [R.Plain] {D : ℕ}

/-! ## The cost of the two stages, if a call costs at most T and a round of a loop costs τ -/

section Cost

variable {τ T : ℝ≥0∞}

theorem firstStage_spends {ans L} (M : ℕ) (O C : R.Tab D) (W A) :
    Spends ans ⊤ L (fun _ => T) τ (firstStage M O C W A) ((1 + δ * (2 + D)) * (τ + T)) ⊤ := by
  have step (g i G) : Spends ans ⊤ L (fun _ => T) τ (ascentStep O C (R.polygon W) A g i G) T ⊤ :=
    (plain_ascentData ..).spends_bind <| (Spends.call trivial).finish fun | .inl _, _ | .inr _, _ => .pure trivial
  have row (g G) : Spends ans ⊤ L (fun _ => T) τ (forEachUntil (List.range' (M / 2) (D / 2 - M / 2)) G
      (ascentStep O C (R.polygon W) A g)) (D * (T + τ) + τ) (Sum.elim ⊤ ⊤) :=
    .forEachUntil ⊤ trivial (fun _ i _ G _ _ => (step g i G).imp (by rintro (_ | _) _ <;> trivial))
      (mod_cast by rw [List.length_range']; omega)
  refine (Kit.Plain.polygon ..).spends_bind ((Spends.forEachUntil (N := (δ : ℝ≥0∞)) ⊤ trivial
    (fun _ g _ G _ _ => (row g G).imp (by rintro (_ | _) _ <;> trivial)) (by simp)).mono (P := Sum.elim ⊤ ⊤) ?_
      fun _ _ => trivial)
  calc _ ≤ δ * (D * (T + τ) + (τ + T) + (τ + T)) + (τ + T) := by gcongr <;> exact le_self_add
    _ = _ := by ring

theorem secondStage_spends {ans L} (hD : 1 ≤ D) (O C G : R.Tab D) :
    Spends ans ⊤ L (fun _ => T) τ (secondStage O C G) ((1 + D * (2 + (R.shapes D).length)) * (τ + T)) ⊤ := by
  have step (ν C') : Spends ans ⊤ L (fun _ => T) τ (rootStep O C ν C') T ⊤ :=
    .step_bind <| (plain_rootIn ..).spends_bind <| (Spends.call trivial).map fun _ _ => trivial
  have row (l C') : Spends ans ⊤ L (fun _ => T) τ (rootRow O C l C') ((R.shapes D).length * (T + τ) + τ) ⊤ :=
    .forEach ⊤ trivial (fun _ ν _ C' _ _ => step ν C') (mod_cast List.length_filter_le ..)
  have top : Spends ans ⊤ L (fun _ => T) τ (topRows G) ((R.shapes D).length * (T + τ) + τ) ⊤ :=
    .forEach ⊤ trivial (fun _ ν _ C' _ _ => (plain_topStep G ν C').spends.imp fun _ _ => trivial)
      (mod_cast List.length_filter_le ..)
  refine (top.bind fun C' _ => .forEach (l := (List.range' 1 (D / 2)).reverse) (s := C') (N := ((D / 2 : ℕ) : ℝ≥0∞))
    ⊤ trivial fun _ l _ C' _ _ => row l C').le ?_
  calc _ ≤ (R.shapes D).length * (T + τ) + (τ + T) + (τ + T) +
        ((D / 2 : ℕ) * ((R.shapes D).length * (T + τ) + (τ + T) + (τ + T)) + (τ + T)) := by
        gcongr <;> exact le_self_add
    _ = (1 + (D / 2 + 1 : ℕ) * (2 + (R.shapes D).length)) * (τ + T) := by push_cast; ring
    _ ≤ _ := by gcongr; omega

end Cost

namespace Model

variable {K : Consts} {N : ℕ} {η : ℚ} {α : Type} [Lattice α] [BoundedOrder α] {P : Setting K N δ η} {Dg : Degree α}
  (X : Model R P Dg) {O C : R.Tab P.D} {W : List R.Sub} {A : ℚ}

/-- The answers that Proposition 17.9 allows. -/
@[expose] def ans : AllowedAnswers (R.descSig ⊞ R.rootSig) := X.descAns.add X.rootAns

/-- The state at the beginning of an execution of the first stage: 𝒲 is a chain of terms, and the family satisfies
(Shape bound) for A and p_𝒲. -/
structure Inv (O C : R.Tab P.D) (W : List R.Sub) (A : ℚ) : Prop extends X.StageIn O C W A where
  term : ∀ Y ∈ W, Dg.IsTerm (X.sat Y)
  increasing : W.Pairwise (R.rank · < R.rank ·)

variable {X}

section
omit [R.Coded] [R.Plain]

/-- A chain of terms has at most δ + 1 members. -/
theorem Inv.length_le (I : X.Inv O C W A) : W.length ≤ δ + 1 := by
  have ranks : (W.map R.rank).toFinset ⊆ range (δ + 1) := fun g hg => by
    obtain ⟨Y, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
    exact mem_range_succ_iff.2 ((X.rank_eq Y).trans_le ((Dg.rk_le_top _).trans X.rk_top.le))
  have nodup : (W.map R.rank).Nodup := List.pairwise_map.2 (I.increasing.imp ne_of_lt)
  simpa [List.toFinset_card_of_nodup nodup] using card_le_card ranks

/-- 𝒲 contains no term of the rank of a new term W, as deg W' = p_U(rk W') = p_𝒲(rk W') for its members W'. -/
private theorem Inv.rank_ne (I : X.Inv O C W A) {Y : R.Sub} (h : X.NewTerm W Y) {Z} (hZ : Z ∈ W) :
    R.rank Y ≠ R.rank Z := fun same => h.lt.ne <| by
  have rk_eq : Dg.rk (X.sat Z) = Dg.rk (X.sat Y) := by rw [← X.rank_eq, ← X.rank_eq, same]
  calc X.p W (Dg.rk (X.sat Y)) = X.p W (Dg.rk (X.sat Z)) := by rw [rk_eq]
    _ = Dg.deg (X.sat Z) := Dg.polygonOf_of_isTerm I.bot I.top (mem_chainOf.2 ⟨Z, hZ, rfl⟩) (I.term Z hZ)
    _ = Dg.polygon (Dg.rk (X.sat Z)) := (I.term Z hZ).polygon_rk.symm
    _ = Dg.deg (X.sat Y) := by rw [rk_eq, h.term.polygon_rk]

/-- A new term is added to 𝒲; the polygon p_𝒲 does not decrease. -/
theorem Inv.adjoin (I : X.Inv O C W A) {Y : R.Sub} (h : X.NewTerm W Y) : X.Inv O C (R.adjoin Y W) A := by
  have perm : (R.adjoin Y W).Perm (Y :: W) := List.perm_orderedInsert ..
  have subset : chainOf X.sat W ⊆ chainOf X.sat (R.adjoin Y W) := fun _ mem =>
    mem_chainOf.2 ((mem_chainOf.1 mem).imp fun _ hZ => ⟨perm.symm.subset (.tail _ hZ.1), hZ.2⟩)
  have : Std.Total fun Y Z : R.Sub => R.rank Y ≤ R.rank Z := ⟨fun _ _ => le_total ..⟩
  have : IsTrans R.Sub fun Y Z => R.rank Y ≤ R.rank Z := ⟨fun _ _ _ => le_trans⟩
  have sorted : (R.adjoin Y W).Pairwise (R.rank · ≤ R.rank ·) := (I.increasing.imp le_of_lt).orderedInsert Y W
  have distinct : (R.adjoin Y W).Pairwise (R.rank · ≠ R.rank ·) := (perm.pairwise_iff Ne.symm).2
    (List.pairwise_cons.2 ⟨fun _ => I.rank_ne h, I.increasing.imp ne_of_lt⟩)
  exact {
    I with
    bot := subset I.bot
    top := subset I.top
    slack := I.slack.mono_left fun _ hg => Dg.polygonOf_mono I.bot I.top subset (hg.trans X.rk_top.ge)
    term Z hZ := (List.mem_cons.1 (perm.subset hZ)).elim (· ▸ h.term) (I.term Z)
    increasing := (sorted.and distinct).imp fun both => lt_of_le_of_ne both.1 both.2 }

end

theorem _root_.QL.Approx.cast_astar : ((η / (4 * tau δ) : ℚ) : ℝ) = P.Astar := by
  push_cast
  rfl

theorem test_iff : η / (4 * tau δ) < A ↔ P.Astar < A := by rw [← cast_astar, Rat.cast_lt]

theorem cast_next : ((max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * A) : ℚ) : ℝ) = max P.Astar (P.Abar A) := by
  push_cast
  rfl

variable (hK : K.Good) (I : X.Inv O C W A)
include hK I

theorem Inv.stageRound_abides : Abides X.descAns (X.DescIn A) (stageRound P.M O C A W)
    (Sum.elim (fun W' => X.Inv O C W' A ∧ W'.length = W.length + 1) fun r => r.1 = W ∧ X.Forms W A r.2) := by
  refine (firstStage_spec hK I.toStageIn).bind ?_
  rintro (G | Y) h
  exacts [.pure ⟨rfl, h⟩, .step_bind (.pure ⟨I.adjoin h, List.orderedInsert_length ..⟩)]

theorem Inv.stages_abides : Abides X.descAns (X.DescIn A) (loop (stageRound P.M O C A) W)
    fun r => X.Inv O C r.1 A ∧ X.Forms r.1 A r.2 := by
  refine .loop (X.Inv O C · A) I fun W I => (I.stageRound_abides hK).imp ?_
  rintro (W' | ⟨_, G⟩)
  · exact And.left
  · rintro ⟨rfl, forms⟩
    exact ⟨I, forms⟩

/-- Theorem 17.16, Step 2: an outer iteration keeps the invariant, and decreases the bound for the number of outer
iterations that remain. -/
theorem Inv.outerRound_abides : Abides X.ans (Sum.elim (X.DescIn A) X.RootOk) (outerRound P.M η O (W, A, C))
    (Sum.elim (fun s => X.Inv O s.2.2 s.1 s.2.1 ∧ X.Roots s.2.2 ∧ s.2.1 < A ∧ P.left s.2.1 < P.left A)
      fun r => r = (W, C) ∧ (A : ℝ) ≤ P.Astar) := by
  refine .step_bind (.ite (fun test => ?_) fun test =>
    .pure ⟨rfl, not_lt.1 (mt (test_iff (P := P)).2 (mt decide_eq_true test))⟩)
  have Astar_lt : P.Astar < A := test_iff.1 (of_decide_eq_true test)
  refine .bind (.inl (I.stages_abides hK)) fun r ⟨I', forms⟩ => ?_
  refine .bind (.inr (secondStage_spec I'.toStageIn hK forms)) ?_
  rintro C' ⟨family, roots, slack⟩
  have next := cast_next (P := P) (A := A)
  have inv : X.Inv O C' r.1 (max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * A)) :=
    { I' with
      family
      le := next ▸ le_max_left _ _
      slack := slack.mono (next ▸ le_max_right _ _) }
  have next_lt : max P.Astar (P.Abar A) < A := max_lt Astar_lt (P.Abar_lt (P.Astar_pos.trans Astar_lt))
  exact .step_bind <| .pure ⟨inv, roots, (Rat.cast_lt (K := ℝ)).1 (next ▸ next_lt), next ▸ Setting.left_lt Astar_lt⟩

/-- Theorem 17.16, Steps 2 and 3: at the end the family satisfies (Shape bound) for A_* and p_𝒲, and its forms
with at most D/2 columns are those of (Square root). -/
theorem Inv.cycles_sure (hA : P.Astar < A) : Sure X.ans (cycles P.M η O C W A) fun r =>
    X.Inv O r.2 r.1 (η / (4 * tau δ)) ∧ X.Roots r.2 := by
  refine .loop (fun s => X.Inv O s.2.2 s.1 s.2.1 ∧ (P.Astar < s.2.1 ∨ X.Roots s.2.2)) ⟨I, .inl hA⟩ ?_
  rintro ⟨W, A, C⟩ ⟨I, first_or_roots⟩
  refine (I.outerRound_abides hK).sure.mono ?_
  rintro (s | r)
  · exact fun ⟨I', roots, _⟩ => ⟨I', .inr roots⟩
  · rintro ⟨rfl, le⟩
    obtain rfl : A = η / (4 * tau δ) := Rat.cast_injective ((le.antisymm I.le).trans cast_astar.symm)
    exact ⟨I, first_or_roots.resolve_left le.not_gt⟩

/-- The states at the beginning of the outer iterations. -/
theorem Inv.reach {s} (h : Reach X.ans (outerRound P.M η O) (W, A, C) s) : X.Inv O s.2.2 s.1 s.2.1 ∧ s.2.1 ≤ A := by
  refine h.inv (I := fun s => X.Inv O s.2.2 s.1 s.2.1 ∧ s.2.1 ≤ A) ⟨I, le_rfl⟩ fun s s' ⟨I, le⟩ out => ?_
  obtain ⟨I', -, lt, -⟩ := (I.outerRound_abides hK).sure (.inl s') out
  exact ⟨I', lt.le.trans le⟩

/-- The improvement procedure and the square-root step are executed on inputs as in Proposition 17.9, and
Ω_in - Ω_sum ≤ A₀ + c(2) + c_Q + 2. -/
theorem Inv.cycles_asks : Asks X.ans (cycles P.M η O C W A) (Sum.elim (X.DescIn A) X.RootOk) := by
  rintro q ⟨s, reach, asked⟩
  obtain ⟨I', le⟩ := I.reach hK reach
  have ok := (I'.outerRound_abides hK).asks q asked
  rcases q with q | q
  · exact ⟨ok.ok, ok.sub_le.trans (by gcongr)⟩
  · exact ok

/-! ## The numbers and the cost of the iterations, when the calls are executed by `h` -/

variable {S : Interface} {ans : AllowedAnswers S}
  {h : ∀ q : (R.descSig ⊞ R.rootSig).Query, Alg S ((R.descSig ⊞ R.rootSig).Answer q)}
  (hh : ∀ q, (h q).Sure ans (X.ans q))
include hh

/-- Theorem 17.16, Step 2: the number of outer iterations. -/
theorem Inv.counts_enter :
    ((cycles P.M η O C W A).subst h).Counts ans (stagesInCycles, .enter) (P.left A) 0 := by
  refine Counts.body (s := (W, A, C)) (fun s => X.Inv O s.2.2 s.1 s.2.1) (fun s => P.left s.2.1) I
    (fun _ _ I o => (Sure.subst hh (I.outerRound_abides hK).sure _ o).1) ?_
  rintro ⟨W, A, C⟩ I
  have H := Sure.subst hh (I.outerRound_abides hK).sure
  refine Counts.step ?_
  simp only [decide_eq_true_eq]
  split_ifs with hA
  · have pos : 0 < P.left A := (Nat.zero_le _).trans_lt (Setting.left_lt ((test_iff (P := P)).1 hA))
    refine .first (g := fun _ => P.left A - 1) (.enter pos fun _ _ => Nat.sub_one_lt pos.ne') fun r o y o' => ?_
    have round : ((outerRound P.M η O (W, A, C)).subst h).Out ans y := by
      refine ⟨_, out_step.2 rfl, ?_⟩
      dsimp only
      rw [ite_eq_left (decide_eq_true hA)]
      exact ⟨r, o, o'⟩
    cases y
    exacts [Nat.le_sub_one_of_lt (H _ round).2.2.2, Nat.zero_le _]
  · exact .pure (Nat.zero_le _)

/-- Theorem 17.16, Step 2: the number of executions of the first stage that return a submodule. -/
theorem Inv.counts_again :
    ((cycles P.M η O C W A).subst h).Counts ans (stagesInCycles, .again) (δ + 1 - W.length) 0 := by
  refine Counts.body (s := (W, A, C)) (fun s => X.Inv O s.2.2 s.1 s.2.1) (fun s => δ + 1 - s.1.length) I
    (fun _ _ I o => (Sure.subst hh (I.outerRound_abides hK).sure _ o).1) ?_
  rintro ⟨W, A, C⟩ I
  refine Counts.step ?_
  dsimp only
  split_ifs
  · refine .first (g := fun r => δ + 1 - r.1.length)
      (.again (X.Inv O C · A) (δ + 1 - ·.length) I fun W I => ?_) ?_
    · refine (Sure.subst hh (.inl (I.stageRound_abides hK).sure)).mono ?_
      rintro (W' | r) H
      exacts [⟨H.1, by have := H.1.length_le; have := H.2; omega⟩, H.1 ▸ le_rfl]
    · rintro r - _ ⟨_, -, _, -, rfl⟩; exact le_rfl
  · exact .pure (Nat.zero_le _)

omit hK I hh [R.Plain] in
/-- An outer iteration begins with the loop of the first stages. -/
private theorem enter_mem {s l s'} (hl : ((outerRound P.M η O s).subst h).Logs ans l (some (.inl s'))) :
    ([.rest, .first], .enter) ∈ l := by
  obtain ⟨_, -, -, ⟨⟩⟩ | ⟨_, test, l, -, afterTest, rfl⟩ := hl
  cases test
  · cases afterTest.2 _ rfl
  · obtain ⟨_, -, -, ⟨⟩⟩ | ⟨_, _, _, ⟨_, -, rfl⟩, -, rfl⟩ := afterTest
    simp [Alg.under]

section Cost

variable {E : Fn S} {τ T : ℝ≥0∞} {n n' : ℕ} (hE : E.Good ans)
  (hT : ∀ q, Sum.elim (X.DescIn A) X.RootOk q → (h q).wp E τ 0 ≤ T)
include hE hT

omit hK I [R.Coded] [R.Plain] in
private theorem wp_le_priced {β} {t : Alg (R.descSig ⊞ R.rootSig) β}
    (asks : t.Asks X.ans (Sum.elim (X.DescIn A) X.RootOk)) :
    (t.subst h).wp E τ 0 ≤ t.wp ((Laws.on X.ans).fn fun _ => T) τ 0 :=
  wp_subst_le_on hE (fun q _ => hh q) (fun q hq => hT q (asks q hq)) _

/-- The cost of the loop of the first stages, from the number of its rounds. -/
private theorem Inv.stages_wp (again : ((loop (stageRound P.M O C A) W).inl.subst h).Counts ans ([], .again) n' 0) :
    ((loop (stageRound P.M O C A) W).inl.subst h).wp E τ 0 ≤ (n' + 1) * (τ + (1 + δ * (2 + P.D)) * (τ + T)) := by
  refine again.wp_loop hE fun V reach => ?_
  have I' : X.Inv O C V A := reach.inv (I := (X.Inv O C · A)) I fun _ V I o =>
    (Sure.subst hh (.inl (I.stageRound_abides hK).sure) (.inl V) o).1
  refine (wp_le_priced hh hE hT (.inl (I'.stageRound_abides hK).asks)).trans
    (Spends.cost (B := ℝ≥0∞) (ans := X.ans) (ok := ⊤) (P := ⊤) (.inl ((firstStage_spends ..).finish ?_)))
  rintro (_ | _) -
  exacts [.pure trivial, .step_bind (.pure trivial)]

/-- The cost of the second stage. -/
private theorem Inv.secondStage_wp {G} (forms : X.Forms W A G) :
    ((secondStage O C G).inr.subst h).wp E τ 0 ≤ (1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T) := by
  exact (wp_le_priced hh hE hT (.inr (secondStage_spec I.toStageIn hK forms).asks)).trans
    (Spends.cost (B := ℝ≥0∞) (ans := X.ans) (ok := ⊤)
      (.inr (secondStage_spends (by linarith [P.M_pos, P.M_le_D]) ..)))

/-- The cost of an outer iteration. -/
private theorem Inv.outerRound_wp (again : η / (4 * tau δ) < A →
      ((loop (stageRound P.M O C A) W).inl.subst h).Counts ans ([], .again) n' 0) :
    ((outerRound P.M η O (W, A, C)).subst h).wp E τ 0 ≤
      ((n' + 1) * (2 + δ * (2 + P.D)) + 1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T) := by
  change ((Alg.step _ _).bind _).wp E τ 0 ≤ _
  rw [wp_bind, wp_step]
  simp only [decide_eq_true_eq]
  split_ifs with test
  swap
  · exact zero_le
  refine (wp_le_add (t := (loop (stageRound P.M O C A) W).inl.subst h) (g := 0) hE
    (c := (1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T)) fun r o => ?_).trans ?_
  · obtain ⟨I', forms⟩ := Sure.subst hh (.inl (I.stages_abides hK).sure) r o
    exact wp_bind_le hE (I'.secondStage_wp hK hh hE hT forms) fun _ _ => le_rfl
  · calc _ ≤ (1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T) +
        (n' + 1) * ((τ + T) + (1 + δ * (2 + P.D)) * (τ + T)) := by
          grw [I.stages_wp hK hh hE hT (again test)]
          gcongr
          exact le_self_add
      _ = _ := by ring

/-- Proof of D.4, Step 4: the expected cost of part 2, if there are at most `n` outer iterations and `n'` executions of
the first stage that return a submodule, a round of a loop costs `τ`, and an execution of the improvement procedure or a
square-root step on an input as in Proposition 17.9 costs at most `T`. -/
theorem Inv.cycles_wp (enter : ((cycles P.M η O C W A).subst h).Counts ans (stagesInCycles, .enter) n 0)
    (again : ((cycles P.M η O C W A).subst h).Counts ans (stagesInCycles, .again) n' 0) :
    ((cycles P.M η O C W A).subst h).wp E τ 0 ≤
      (n + 1) * ((n' + 1) * (2 + δ * (2 + P.D)) + 2 + P.D * (2 + (R.shapes P.D).length)) * (τ + T) := by
  refine ((Counts.again_of_body enter fun _ _ _ => enter_mem).wp_loop hE
    (r := ((n' + 1) * (2 + δ * (2 + P.D)) + 1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T)) ?_).trans ?_
  · rintro ⟨W', A', C'⟩ reach
    obtain ⟨I', le⟩ := reach.inv (I := fun s => X.Inv O s.2.2 s.1 s.2.1 ∧ s.2.1 ≤ A) ⟨I, le_rfl⟩ fun s s' ⟨I, le⟩ out =>
      have H := Sure.subst hh (I.outerRound_abides hK).sure (.inl s') out; ⟨H.1, H.2.2.1.le.trans le⟩
    refine I'.outerRound_wp hK hh hE (fun q ok => hT q ?_) fun test => again.part (p := stagesInCycles) (q := []) ?_
    · cases q
      exacts [⟨ok.ok, ok.sub_le.trans (by gcongr)⟩, ok]
    · refine ⟨_, reach, part_step.2 ?_⟩
      dsimp only
      rw [ite_eq_left (decide_eq_true test)]
      rfl
  · calc _ ≤ (n + 1) * ((τ + T) +
          ((n' + 1) * (2 + δ * (2 + P.D)) + 1 + P.D * (2 + (R.shapes P.D).length)) * (τ + T)) := by
          gcongr
          exact le_self_add
      _ = _ := by ring

end Cost

omit hh in
/-- The number of calls and of rounds of loops, whatever the improvement procedure and the square-root steps return. -/
theorem Inv.cycles_events : (cycles P.M η O C W A).events (.on X.ans) ≤
    (P.left A + 1) * ((δ + 2) * (2 + δ * (2 + P.D)) + 2 + P.D * (2 + (R.shapes P.D).length)) * 2 := by
  have same (q) : Sure X.ans (.ask q) (X.ans q) := fun _ o => o
  refine (wp_subst _ _ .ask ..).ge.trans ((I.cycles_wp hK same (T := 1) (good_on _ 1) (fun _ _ => by simp [Laws.fn])
    (I.counts_enter hK same) (I.counts_again hK same)).trans ?_)
  have returns : ((δ + 1 - W.length : ℕ) + 1 : ℝ≥0∞) ≤ δ + 2 := mod_cast by omega
  rw [one_add_one_eq_two]
  grw [returns]

end Model

end QL.Approx
