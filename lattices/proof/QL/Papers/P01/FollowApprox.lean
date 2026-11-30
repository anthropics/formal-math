/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowStages
import QL.Papers.P01.FollowCycles
import QL.P01.Boot.Params
import QL.P01.Boot.Slack
import QL.P01.Counts.Sizes.Sizes
public import QL.Host.Device.Held
public import QL.Tree.Bits

/-! # Constructions 17.12, 17.13 and 17.15 of `PaperDetails`: outputs, iterations, and the text of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Approx Procedure

variable {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {x : WrittenLattice (2 ^ k) δ} (codes : Codes U x)
  {𝒪 : Oracles (2 ^ k)} {η : ℚ} (ok : ParOk (2 ^ k, δ, η))

/-! ## Numbers -/

section Numbers

variable {m M : ℕ} {Θ A : ℚ} {b : ℕ}

private theorem exponent_iff : IsPowerOfTwoNear m (3400 * δ ^ 2 * log (2 * δ * (2 ^ k : ℕ) / η) / η) ↔
    Near m (Boot.mcBound Const.Cm (2 ^ k) δ η) := by
  rw [near_iff, Boot.mcBound, Const.values.2.2.2.2.1, Rat.cast_natCast]
  rfl

private theorem theta_iff : IsPowerOfTwoNear Θ ((2 ^ δ ^ 2 * (2 ^ k : ℕ) * logb 2 (16 * (δ ^ 2 / 4) * M : ℕ)) ^ 182) ↔
    Near Θ (Delta (2 ^ k) δ (16 * tau δ * M) ^ Const.CTheta) := by
  rw [near_iff, Const.values.2.2.1]
  rfl

include ok in
theorem isAllowed_iff {p : ApproxNumbers δ} : p.IsAllowed (2 ^ k) η ↔ Numbers k η p.m p.M p.Θ p.a₀ p.w := by
  have columns : IsPowerOfTwoNear p.M (exp (27700000 * (log (2 * (2 ^ k : ℕ)) + δ ^ 2 + log (1 / η)))) ↔
      Near p.M (exp (Const.CM * Boot.bigL (2 ^ k) δ η)) := by simp [near_iff, Boot.bigL, Const.values]
  have plane : IsPowerOfTwoNear p.a₀ (2 ^ 880 * roundingFactor (2 ^ k : ℕ) ^ 4) ↔ Part3.IsA0 k p.a₀ := by
    simp [near_iff, Part3.IsA0, roundingFactor, Theta0, Const.cast_Ca, sq, mul_assoc]
  exact ⟨fun h => ⟨ok, exponent_iff.1 h.m, columns.1 h.M, theta_iff.1 h.Θ, plane.1 h.a₀, h.w⟩, fun n =>
    ⟨columns.2 n.columns, exponent_iff.2 n.exponent, theta_iff.2 n.theta, plane.2 n.plane, n.weights⟩⟩

variable (k δ η) in
/-- The numbers of the library. -/
@[expose] noncomputable def numbersOf : ApproxNumbers δ :=
  ⟨MOf (2 ^ k) δ η, mcOf (2 ^ k) δ η, (par k δ η).Θ, RankTwo.a0 (2 ^ k), weight δ⟩

include ok in
theorem isAllowed_numbersOf : (numbersOf k δ η).IsAllowed (2 ^ k) η := (isAllowed_iff ok).2
  ⟨ok, near_mcOf ok, near_MOf ok, (par_for ok).theta, (par_for ok).a₀, fun _ _ => isWeight_weight ok.two_le⟩

include codes in
private theorem scale_iff : IsLeast {b : ℕ | 1 ≤ b ∧ U.lat.HasIntegralValues
    ((b : EN k) • x.2.map (thetaBasis k).equivFun.symm)} b ↔ b = U.lat.denScale U.T := by
  rw [codes.gram]
  exact ⟨fun h => h.unique ⟨U.lat.denScale_spec U.T, fun _ => Nat.sInf_le⟩,
    fun e => e ▸ ⟨U.lat.denScale_spec U.T, fun _ => Nat.sInf_le⟩⟩

private theorem bound_eq (ν : Shape δ) : finrank ℚ (flagSpan δ (columnLength ν) ℚ) *
      exp (2 * weightedSum ν (polygonOf U.lat ({⊥, ⊤} : Set U.lat.Saturated)) +
    A * weightedSum ν fun g => g * (δ - g)) =
      dimV ν * exp (2 * ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) + A * ν.f) := by
  have ends : ({⊥, ⊤} : Set U.lat.Saturated) = {Y | Y ∈ [⊥, ⊤].map U.lat.saturatedCut} :=
    Set.ext fun _ => by simp [HermitianLattice.saturatedCut_bot, HermitianLattice.saturatedCut_top]
  rw [weightedSum_excess, (congrArg (polygonOf U.lat) ends).trans (polygonOf_map
    (mem_chainOf.2 ⟨⊥, by simp, HermitianLattice.saturatedCut_bot⟩)
    (mem_chainOf.2 ⟨⊤, by simp, HermitianLattice.saturatedCut_top⟩)), eval_eq]
  rfl

end Numbers

/-! ## Part 1 -/

variable {mc M : ℕ} {Θ a₀ : ℚ} {w : ∀ g j, EvenPartition δ g j → ℝ} {fine : Event → Prop}

private theorem ones_keeps (n : Numbers k η mc M Θ a₀ w) (samples : ∀ I, (𝒪.sample I).Keeps fine ⊤) :
    ((List.range' 1 n.setting.D).foldlM (rankOneRound (thetaBasis k) U.lat 𝒪) fun _ => ⟨0, 0, 0⟩).Keeps fine
      fun O => (n.model U).Ones (n.tab U O) := by
  have hδ : 0 < δ := two_pos.trans_le n.ok.two_le
  let filled (i : ℕ) (O : Family (EN k) δ) := ∀ l, 1 ≤ l → l < i → (n.model U).Maj ((n.tab U O).get (l • ω δ δ)) ∧
    (n.model U).lb ((n.tab U O).get (l • ω δ δ)) ≤ 2 * l * U.lat.degree.deg ⊤ + cphi (2 ^ k)
  refine (Keeps.forRange' filled (fun l _ _ => by omega) fun i pos lt O h => .map ((Keeps.computes samples).imp
    fun (c : MForm (EN k) (SST (i • ω δ δ))) out l l_pos l_lt => ?_)).imp fun O h l pos le => h l pos (by omega)
  refine (table_update O (i • ω δ δ) c).symm.subst (motive := fun T : (kit U n.sums).Tab _ =>
    (n.model U).Maj (T.get _) ∧ (n.model U).lb (T.get _) ≤ _) ?_
  obtain rfl | lt := (Nat.le_of_lt_succ l_lt).eq_or_lt
  · rw [(table _ U n.sums O).get_set_self c (smul_ω_ne_zero l_pos hδ le_rfl) (by rw [cols_smul_ω hδ le_rfl]; omega)]
    exact ⟨majorized_iff.1 out.1, out.2.trans_eq (by rw [log_roundingFactor_eq]; rfl)⟩
  · rw [(table _ U n.sums O).get_set_ne c fun e => lt.ne' (smul_ω_inj hδ le_rfl hδ le_rfl pos e).2]
    exact h l l_pos lt

include codes in
open Classical in
/-- Theorem 17.16, Step 1. -/
private theorem state_start (n : Numbers k η mc M Θ a₀ w) {O C : Family (EN k) δ} (ones : (n.model U).Ones (n.tab U O))
    {A : ℚ} {b : ℕ} (scale : b = U.lat.denScale U.T) (slack : Near A (max 1 (log b - 2 * U.lat.slopeOfLattice)))
    (family : ∀ l ν, 1 ≤ l → l ≤ 16 * (δ ^ 2 / 4) * M → IsReducedShape l ν → ∃ T,
      IsRestriction ν (x.2.map (thetaBasis k).equivFun.symm) T ∧
      IsRestriction ν ((b : EN k) • x.2.map (thetaBasis k).equivFun.symm) (C ν).φ ∧ (C ν).G = ((C ν).s : EN k) • T ∧
      IsPowerOfTwoNear (C ν).s (finrank ℚ (flagSpan δ (columnLength ν) ℚ) *
        exp (2 * weightedSum ν (polygonOf U.lat ({⊥, ⊤} : Set U.lat.Saturated)) +
          A * weightedSum ν fun g => g * (δ - g)))) :
    n.State U O ([⊥, ⊤], A, C) ∧ n.setting.Astar < A := by
  let member (ν : Shape δ) := ν.IsReduced ∧ ν ≠ 0 ∧ ν.cols ≤ n.setting.D
  have given (ν : Shape δ) (h : member ν) := family _ ν (cols_pos.2 h.2.1) h.2.2 (isReducedShape_iff.2 ⟨h.1, rfl⟩)
  let s (ν : Shape δ) : ℚ := if member ν then (C ν).s else boundOf U A ν
  obtain ⟨I, lt⟩ := inv_start ones (scale ▸ (U.lat.denScale_spec U.T).1) (scale ▸ (U.lat.denScale_spec U.T).2) slack
    (s := s) fun ν => by
      unfold s
      split_ifs with h
      exacts [bound_eq ν ▸ near_iff.1 (given ν h).choose_spec.2.2.2, near_boundOf U A ν]
  have same (ν : Shape δ) (h : member ν) : (n.tab U C).get ν = (initTab U n.setting.D b s).get ν := by
    obtain ⟨T, metric, form, scaled, -⟩ := given ν h
    rw [codes.gram] at metric form
    obtain rfl := isRestriction_iff.1 metric
    rw [get_table C h.2.1 h.2.2, Kit.Tab.get_eq _ h.2.1 h.2.2, initTab, dite_eq_left ⟨h.1, h.2.1⟩,
      show s ν = (C ν).s from ite_eq_left h]
    exact MForm.ext (isRestriction_iff.1 form) scaled rfl
  refine ⟨⟨_, map_ends.symm, { I with
    family ν reduced ne le := same ν ⟨reduced, ne, le⟩ ▸ I.family ν reduced ne le
    slack := ⟨I.slack.nonneg, fun ν reduced ne le => le_of_eq_of_le ?_ (I.slack.le ν reduced ne le)⟩ }⟩, lt⟩
  rw [Model.H_of_isReduced reduced, Model.H_of_isReduced reduced, same ν ⟨reduced, ne, le⟩]

/-! ## Part 3 -/

/-- The entries that are returned. -/
private theorem written_eq {sb D m} (hδ : 0 < δ) (pos : 0 < m) (le : m ≤ D) (W : List (Span k δ))
    (C : Family (EN k) δ) : (⟨W.map U.written, m, fun _ => (C _).φ.map (thetaBasis k).equivFun,
      ((C (fundamentalWeight δ 1)).φ.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm).map
        (thetaBasis k).equivFun, (C (fundamentalWeight δ 1)).s, fun _ => inferInstance⟩ : Approximation (2 ^ k) δ) =
      writtenOutput (output U m W (table D U sb C)) := by
  have last : (table D U sb C).get (ω δ 1) = C (ω δ 1) :=
    get_table C (one_smul ℕ (ω δ 1) ▸ smul_ω_ne_zero one_pos one_pos hδ)
      ((cols_ω one_pos hδ).trans_le (pos.trans_le le))
  have rows (g : Inner δ) : (table D U sb C).get (m • ω δ g.1) = C (m • ω δ g.1 :) :=
    get_table C (smul_ω_ne_zero pos g.2 g.1.2.le) ((cols_smul_ω g.2 g.1.2.le m).trans_le le)
  simp only [writtenOutput, output, last, rows]
  rfl

private theorem Numbers.exponent_mem (n : Numbers k η mc M Θ a₀ w) : 0 < mc ∧ mc ≤ n.setting.D :=
  ⟨mod_cast n.exponent.pos, (n.setting.large Const.boot_good).mc_le.trans
    ((Nat.le_mul_of_pos_left _ (by norm_num)).trans n.setting.M_le_D)⟩

include codes

section

variable {p : ApproxNumbers δ} (n : Numbers k η p.m p.M p.Θ p.a₀ p.w)
include n

/-- Theorem 17.16, first sentence, for all oracles. -/
theorem approx_keeps {fine : Event → Prop} (samples : ∀ I, (𝒪.sample I).Keeps fine ⊤)
    (planes : ∀ q, (𝒪.plane q).Keeps fine ⊤) (start : fine (.approx p.D))
    (outer : fine .outerIteration) (found : fine .newSubmodule) (step : fine .descentStep) :
    (approx (thetaBasis k) x U.lat 𝒪 η p).Keeps fine fun o => ∃ o' : Output U, o = writtenOutput o' ∧
      Part3.Approximates Const.CR U η o' ∧
      log o'.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o'.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2 := by
  refine (Keeps.mark start).bind fun _ _ => .any_bind fun b scale => .any_bind fun A slack =>
    (ones_keeps n samples).bind fun O ones => .any_bind fun C family => ?_
  obtain ⟨state, lt⟩ := state_start codes n ones ((scale_iff codes).1 scale) (near_iff.1 slack) family
  refine (cycles_keeps codes ⟨samples, planes, step⟩ outer found state lt).bind ?_
  rintro ⟨_, C⟩ ⟨⟨W, rfl, I⟩, roots⟩
  refine .any_bind fun chain listed => .any_bind fun F form => .pure ?_
  obtain rfl := codes.chain_iff.1 listed
  obtain rfl := (onLattice_iff (two_pos.trans_le n.ok.two_le)).1 form
  exact ⟨_, written_eq _ n.exponent_mem.1 n.exponent_mem.2 W C, approximates I roots, log_scale_le I⟩

/-- A count for part 2 is a count for Approx. -/
private theorem approx_spends (calm : Calm 𝒪 fun e => e ≠ .outerIteration ∧ e ≠ .newSubmodule) {e}
    (counted : e = .outerIteration ∨ e = .newSubmodule) {bound : ℕ}
    (cycles : ∀ {O A C}, n.State U O ([⊥, ⊤], A, C) →
      Near A (max 1 (log (U.lat.denScale U.T) - 2 * U.lat.slopeOfLattice)) →
      (loop (outerRound (thetaBasis k) x U.lat 𝒪 η p.M p.a₀ p.Θ p.w O) ([⊥, ⊤], A, C)).Spends e bound 0) :
    (approx (thetaBasis k) x U.lat 𝒪 η p).Spends e bound 0 := by
  have chosen {α β} {good : α → Prop} {t : α → Procedure β} {rest} :
      (∀ a, good a → (t a).Spends e bound rest) → (any good >>= t).Spends e bound rest := .quiet_bind (.any fun _ => id)
  refine .quiet_bind (.mark (by obtain rfl | rfl := counted <;> nofun)) fun _ _ => chosen fun b scale =>
    chosen fun A slack => ?_
  refine .quiet_bind (ones_keeps n fun I => (calm.samples I).mono (fun _ h => ?_) fun _ => id) fun O ones =>
    chosen fun C family => ?_
  · obtain rfl | rfl := counted
    exacts [h.1, h.2]
  obtain rfl := (scale_iff codes).1 scale
  exact .bind (cycles (state_start codes n ones rfl (near_iff.1 slack) family).1 (near_iff.1 slack))
    (P := ⊤) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) fun _ _ =>
      .of_keeps (.any_bind fun _ _ => .any_bind fun _ _ => .pure le_rfl)

/-- Theorem 17.16: at most `δ - 1` executions of the first stage return submodules. -/
theorem approx_found (calm : Calm 𝒪 fun e => e ≠ .outerIteration ∧ e ≠ .newSubmodule) {l o}
    (run : approx (thetaBasis k) x U.lat 𝒪 η p l o) : l.count .newSubmodule ≤ δ - 1 :=
  (approx_spends codes n calm (.inr rfl) fun state _ => cycles_found codes calm state).count_le run

end

omit codes in
/-- Theorem 17.16: the number of outer iterations. -/
theorem approx_outer : ∃ C : ℕ, ∀ {k δ} {U : LatData (EN k) (Fin δ)} {x}, Codes U x → ∀ {𝒪 : Oracles (2 ^ k)} {η : ℚ}
    {p : ApproxNumbers δ}, Numbers k η p.m p.M p.Θ p.a₀ p.w →
    Calm 𝒪 (fun e => e ≠ .outerIteration ∧ e ≠ .newSubmodule) → ∀ β : ℕ, bitSize (x, η) ≤ β →
    ∀ l o, approx (thetaBasis k) x U.lat 𝒪 η p l o → l.count .outerIteration ≤ C * δ ^ 2 * log (2 * β / η) := by
  obtain ⟨C, start⟩ := exists_startOf_le
  refine ⟨2 * (C + 5), fun {k δ U x} codes 𝒪 η p n calm β short l o run => ?_⟩
  have ok := n.ok
  have written : 2 * leafCount (U, η) ≤ β + 1 := by
    rw [← length_bitsOf, bitsOf, show enc (U, η) = enc (x, η) from congrArg (BinaryTree.cons · _) codes.string]
    exact Nat.succ_le_succ short
  have long : 2 ≤ β := ModuleLattices.two_le_bitSize.trans short
  have few : (bits (U, η) : ℝ) ≤ 2 * β := mod_cast (BitsLe.le _).trans (by omega)
  have two : (2 : ℝ) ≤ β := mod_cast long
  have large : (2 : ℝ) ≤ 2 * β / η := (le_div_iff₀ ok.cast_pos).2 (by linarith [ok.cast_le_one])
  have logs : log (2 * (2 * β) / η) ≤ 2 * log (2 * β / η) := by
    rw [mul_div_assoc, log_mul two_ne_zero (two_pos.trans_le large).ne']
    linarith [log_le_log two_pos large]
  refine (Nat.le_floor_iff (mul_nonneg (by positivity) (log_nonneg (one_le_two.trans large)))).1
    ((approx_spends codes n calm (.inl rfl) fun {_ A _} state near =>
      (cycles_outer codes calm state).mono (Nat.le_floor ?_)).count_le run)
  have small : (A : ℝ) ≤ (2 * β) ^ (C + 2) :=
    calc (A : ℝ) ≤ 4 * startOf U (U.lat.denScale U.T) := near.le_four.trans (by gcongr; exact (near_startOf U _).le)
      _ ≤ (2 * β) ^ 2 * (2 * β) ^ C := mul_le_mul (by nlinarith) ((start ⟨k, δ, U, η, ok⟩).trans (by gcongr))
          (near_startOf U _).pos.le (by positivity)
      _ = _ := by ring
  refine (Boot.Setting.left_le_of_pow (P := n.setting) (le_trans (mod_cast (Input.le_bits ⟨k, δ, U, η, ok⟩).1) few)
    ((le_max_left _ _).trans near.le) small).trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left logs (show (0 : ℝ) ≤ (C + 5) * δ ^ 2 by positivity)]

include ok

omit codes in
private theorem ones_refines {V} (sees : Sees V 𝒪) : Refines ((ones U η (DOf (2 ^ k) δ η)).inl.Shown V)
    ((List.range' 1 (DOf (2 ^ k) δ η)).foldlM (rankOneRound (thetaBasis k) U.lat 𝒪) fun _ => ⟨0, 0, 0⟩)
    fun O O' => O = tabOf U η O' ∧ (modelOf U ok).Ones O := by
  have quiet := sees.samples.toQuiet
  refine .and ?_ fun _ O run => Alg.Sure.inl (ones_sure U ok) O (run.out fun _ _ _ _ => trivial)
  rw [show (ones U η _).inl.Shown V = _ from Alg.shown_subst]
  refine List.map_id (List.range' 1 _) ▸ .forEach (φ := id) quiet (fun _ => (· = tabOf U η ·)) rfl ?_
  rintro _ l _ _ O - rfl
  refine .plain_bind quiet (Weyl.plain_latText U) (.bind (R := Eq) (sees.samples.computes
    (LatData.rankOne_onInstance _) ((U.rule_one l).mono fun c out => ⟨c, ⟨majorized_iff.2 out.1, ?_⟩, rfl⟩)) ?_)
  · exact out.2.trans_eq (by rw [log_roundingFactor_eq]; rfl)
  · rintro c _ rfl
    exact .pure quiet .pure (table_update O (l • ω δ δ) c).symm

/-- The text of the library follows the construction. -/
theorem approx_refines {V} (sees : Sees V 𝒪) : Refines ((Approx.approx U η).Shown V)
    (approx (thetaBasis k) x U.lat 𝒪 η (numbersOf k δ η)) fun o o' => o' = writtenOutput o := by
  have hδ : 0 < δ := two_pos.trans_le ok.two_le
  have n := (isAllowed_iff ok).1 (isAllowed_numbersOf ok)
  have quiet := sees.toQuiet
  refine .step_mark quiet ?_ ⟨_, _, _, rfl⟩
  refine .any_bind _ ((scale_iff codes).2 rfl) (.any_bind _ (near_iff.2 (near_startOf U _)) ?_)
  refine .plain_bind quiet (Test.plain_scale ..) (.plain_bind quiet (plain_slackText ..) ?_)
  refine .bind (ones_refines ok sees) ?_
  rintro _ O ⟨rfl, ones⟩
  obtain ⟨C, family⟩ : ∃ C, C = familyOf (D := DOf (2 ^ k) δ η) (initTab (sb := sumOf (2 ^ k) δ (MOf (2 ^ k) δ η)
    (par k δ η).Θ) U _ (U.lat.denScale U.T) (boundOf U (startOf U (U.lat.denScale U.T)))) := ⟨_, rfl⟩
  have start := (inv_approx U ok ones).1
  refine .plain_bind quiet ((plain_initText ..).congr ((congrArg (tabOf U η) family).trans (table_familyOf _)).symm)
    (.any_bind C (fun l ν pos le shape => ?_) (.bind (cycles_refines codes ok sees
      (((congrArg (tabOf U η) family).trans (table_familyOf _)).symm.subst (motive := ((modelOf U ok).Inv _ · _ _))
        start)) ?_))
  · obtain ⟨ν, rfl⟩ : ∃ μ : Shape δ, ⇑μ = ν := ⟨⟨ν, shape.1⟩, rfl⟩
    obtain ⟨reduced, rfl⟩ := isReducedShape_iff.1 shape
    rw [codes.gram, bound_eq, family, familyOf_apply (D := DOf (2 ^ k) δ η) _ le, initTab,
      dite_eq_left ⟨reduced, cols_pos.1 pos⟩]
    exact ⟨_, isRestriction_iff.2 rfl, isRestriction_iff.2 rfl, rfl, near_iff.2 (near_boundOf ..)⟩
  rintro ⟨W, _⟩ ⟨_, C⟩ ⟨rfl : _ = List.map _ W, rfl : _ = tabOf U η C⟩
  exact .any_bind _ (codes.chain_iff.2 rfl) (.any_bind _ ((onLattice_iff hδ).2 rfl)
    (.pure quiet .step (written_eq hδ n.exponent_mem.1 n.exponent_mem.2 W C)))

end QL.P01
