/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowDescent
public import QL.Papers.P01.FollowFamilies
import QL.P01.Boot.Params
import QL.P01.Boot.Slack
import QL.P01.Boot.Main

/-! # The two stages and the outer iterations of `PaperDetails` (Proposition 17.14; Theorem 17.16, Step 2) -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Approx Boot Procedure

/-! ## Loops over intervals -/

namespace Procedure.Keeps

variable {α σ : Type} {ok : Event → Prop} {P : α → Prop} {a n : ℕ} {s : σ}

theorem untilRange' {f : ℕ → σ → Procedure (σ ⊕ α)} (inv : ℕ → σ → Prop) (start : inv a s)
    (round : ∀ i, a ≤ i → i < a + n → ∀ s, inv i s → (f i s).Keeps ok (Sum.elim (inv (i + 1)) P)) :
    (Procedure.forEachUntil f (List.range' a n) s).Keeps ok (Sum.elim (inv (a + n)) P) := by
  induction n generalizing a s with
  | zero => exact pure start
  | succ n ih =>
    refine (round a le_rfl (by omega) s start).bind ?_
    rintro (s' | b) h
    exacts [Nat.succ_add_eq_add_succ a n ▸ ih h fun i _ _ => round i (by omega) (by omega), pure h]

theorem forRange' {f : σ → ℕ → Procedure σ} (inv : ℕ → σ → Prop) (start : inv a s)
    (round : ∀ i, a ≤ i → i < a + n → ∀ s, inv i s → (f s i).Keeps ok (inv (i + 1))) :
    ((List.range' a n).foldlM f s).Keeps ok (inv (a + n)) := by
  induction n generalizing a s with
  | zero => exact pure start
  | succ n ih =>
    exact (round a le_rfl (by omega) s start).bind fun s' h =>
      Nat.succ_add_eq_add_succ a n ▸ ih h fun i _ _ => round i (by omega) (by omega)

theorem forDown {f : σ → ℕ → Procedure σ} (inv : ℕ → σ → Prop) (start : inv n s)
    (round : ∀ i < n, ∀ s, inv (i + 1) s → (f s (i + 1)).Keeps ok (inv i)) :
    ((List.range' 1 n).reverse.foldlM f s).Keeps ok (inv 0) := by
  induction n generalizing s with
  | zero => exact pure start
  | succ n ih =>
    rw [List.range'_1_concat, List.reverse_concat, add_comm 1 n]
    exact (round n n.lt_succ_self s start).bind fun s' h => ih h fun i _ => round i (by omega)

end Procedure.Keeps

/-! ## The numbers -/

variable {k δ : ℕ} {η : ℚ} {mc M : ℕ} {Θ a₀ : ℚ} {w : ∀ g j, EvenPartition δ g j → ℝ}

/-- The exponent in part 3 of Construction 17.12. -/
theorem exponent_eq {p : ℕ → ℝ} {A : ℚ} {g j : ℕ} (hg : g < δ) :
    2 * (2 * j) * p g + (1 - 1 / (2 * (δ ^ 2 / 4 : ℕ))) * A * (g * (δ - g)) * (2 * j) + A * M / 2 +
      (4 * log (roundingFactor (2 ^ k : ℕ)) + 38 * δ ^ 2 * (1 + log M)) - 22 * log Θ - 2 =
    2 * (2 * j : ℕ) * p g + (1 - 1 / (2 * tau δ)) * A * tg δ g * (2 * j : ℕ) + A * M / 2 +
      cErr Const.Cc (2 ^ k) δ M - 22 * log Θ - 2 := by
  rw [log_roundingFactor_eq, cErr, Const.values.2.1, tg, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hg.le]
  rfl

variable (k η mc M Θ a₀ w) in
/-- Numbers as Convention 17.6 allows them. -/
structure Numbers : Prop where
  ok : ParOk (2 ^ k, δ, η)
  exponent : Near mc (mcBound Const.Cm (2 ^ k) δ η)
  columns : Near M (exp (Const.CM * bigL (2 ^ k) δ η))
  theta : Near Θ (Delta (2 ^ k) δ (16 * tau δ * M) ^ Const.CTheta)
  plane : Part3.IsA0 k a₀
  weights : ∀ g j α, EvenPartition.IsWeight α (w g j α)

namespace Numbers

variable (n : Numbers k η mc M Θ a₀ w)

/-- The numbers of Section 16.2. -/
noncomputable abbrev setting : Setting Const.boot (2 ^ k) δ η :=
  Const.setting n.ok.one_le n.ok.two_le n.ok.cast_pos n.ok.cast_le_one n.exponent n.columns n.theta

/-- The numbers of the improvement procedure. -/
noncomputable abbrev par : Descent.Par :=
  ⟨Θ, a₀, n.theta.pow, mod_cast (log_nonneg_iff n.theta.pow.pos).1 (nonneg_of_mul_nonneg_right n.setting.cQ_nonneg
    (by norm_num))⟩

/-- The least of the numbers `e^(Ω_sum)` that are allowed. -/
@[expose] noncomputable def sums (_ : Numbers k η mc M Θ a₀ w) (P : List (ℕ × ℚ)) (A : ℚ) (g m : ℕ) : ℚ :=
  least (exp (yOf (2 ^ k) δ M Θ P A g m))

open Classical in
/-- The numbers `ε_α` behind the weights. -/
noncomputable def eps (g j : ℕ) (α : Shape δ) : ℝ :=
  if h : α ∈ Pset δ g j then ((EvenPartition.isWeight_iff.1 (n.weights g j ((partitions δ g j).symm ⟨α, h⟩))).choose :)
  else Square.epsNear δ g (2 * j) α

theorem isEps (g j : ℕ) (pos : 0 < j) : IsEps δ g (2 * j) (n.eps g j) := fun α mem => by
  unfold eps
  split
  · exact (EvenPartition.isWeight_iff.1 (n.weights ..)).choose_spec.1
  · exact Square.isEps_epsNear n.ok.two_le (by omega) α mem

theorem wOf_eps {g j : ℕ} (α : EvenPartition δ g j) : wOf δ g j (n.eps g j) α.toShape = w g j α := by
  rw [(EvenPartition.isWeight_iff.1 (n.weights g j α)).choose_spec.2, wOf, wOf, eps,
    dite_eq_left (show α.toShape ∈ _ from (partitions δ g j α).2)]
  rfl

/-- The meaning of the data. -/
noncomputable abbrev model (U : LatData (EN k) (Fin δ)) : Model (kit U n.sums) n.setting U.lat.degree :=
  Approx.model U n.setting n.eps n.isEps fun _ _ _ _ h₀ h₁ hg => by
    rw [sums, yOf, heightAt_chain h₀ h₁ hg]
    exact (least_spec (exp_pos _)).1

/-- The entries that are read. -/
noncomputable abbrev tab (U : LatData (EN k) (Fin δ)) (C : Family (EN k) δ) : (kit U n.sums).Tab n.setting.D :=
  table _ U _ C

end Numbers

/-- The oracles and the improvement steps show events that are `fine`. -/
structure Calm (𝒪 : Oracles (2 ^ k)) (fine : Event → Prop) : Prop where
  samples : ∀ I, (𝒪.sample I).Keeps fine ⊤
  planes : ∀ q, (𝒪.plane q).Keeps fine ⊤
  step : fine .descentStep

theorem Calm.called : Calm (.called (2 ^ k)) fun e => e ≠ .outerIteration ∧ e ≠ .newSubmodule :=
  have bits (e : Event) (bit : e.isBit) : e ≠ .outerIteration ∧ e ≠ .newSubmodule := by
    cases e <;> simp_all [Event.isBit]
  ⟨Oracles.called_sample bits, fun _ => Oracles.called_plane bits ⟨nofun, nofun⟩, nofun, nofun⟩

variable {U : LatData (EN k) (Fin δ)} {x : WrittenLattice (2 ^ k) δ} (codes : Codes U x) {𝒪 : Oracles (2 ^ k)}
  {n : Numbers k η mc M Θ a₀ w} {fine : Event → Prop} {O C G : Family (EN k) δ}
  {W : List (Span k δ)} {A : ℚ}

/-! ## The first stage -/

section Stages

variable (calm : Calm 𝒪 fine) (I : (n.model U).StageIn (n.tab U O) (n.tab U C) W A)
include codes calm I

private theorem ascentRound_keeps {g i : ℕ} (h0 : 0 < g) (hg : g < δ) (hM : M ≤ 2 * i) (hD : 2 * (i + 1) ≤ n.setting.D)
    (h : (n.model U).Reached W A (n.tab U G) g (2 * i)) :
    (ascentRound (thetaBasis k) x U.lat 𝒪 M a₀ Θ w O C ((n.model U).p W) A g (i + 1) G).Keeps fine
      (Sum.elim (fun G' => (n.model U).Reached W A (n.tab U G') g (2 * (i + 1)))
        fun Y => (n.model U).NewTerm W Y.span) := by
  refine .any_bind fun odd product => ?_
  have filled : (n.model U).Reached W A (n.tab U (Function.update G _ odd)) g (2 * i + 1) :=
    ((table_update G ((2 * i + 1) • ω δ g) odd).trans (congrArg _ ((odd_iff O C G h0 hg hD).1 product))).symm.subst
      (motive := ((n.model U).Reached W A · g _)) (h.fillOdd I h0 hg hM hD)
  dsimp only
  generalize Function.update G _ odd = G' at filled ⊢
  have input := (filled.descIn Const.boot_good I h0 hg hM hD).ok
  refine .any_bind fun c product => .any_bind fun forms products => .any_bind fun y near => ?_
  obtain rfl := (even_iff (U := U) (sb := n.sums) O C G' h0 hg hD).1 product
  replace near : Near y (exp (n.setting.B ((n.model U).p W) A g (2 * (i + 1)) - n.setting.cQ - 2)) :=
    near_iff.1 (exponent_eq (j := i + 1) hg ▸ near :)
  have least : (kit U n.sums).sumBound W A g (2 * (i + 1)) ≤ y := by
    refine (congrArg (n.sums · A g _) (polygon_kit I.bot I.top)).trans_le ((least_spec (exp_pos _)).2 ?_)
    rwa [yOf, heightAt_chain I.bot I.top hg]
  have small : AreSmallForms (thetaBasis k) U.lat (w g (i + 1)) forms y := by
    have piece (α) {ν} (e : ν = ⇑(nuOf g (2 * (i + 1)) α.toShape)) (f : Triple (EN k) ν)
        (h : IsProduct (onVectors ((n.tab U O).piece (n.tab U C) (n.tab U G') g (2 * (i + 1)) α.toShape)) f) :
        IsMajorized (thetaBasis k) U.lat (writeForm (thetaBasis k) f) ∧ √f.s = exp (MForm.logBound
          (((n.tab U O).descIn (n.tab U C) (n.tab U G') W A g i).2.2.1 (partitions δ g (i + 1) α)) / 2) := by
      subst e
      obtain rfl := (isProduct_iff_eq (Kit.Tab.shape_piece ..)).1 h
      have maj := input.pieces (partitions δ g (i + 1) α)
      exact ⟨majorized_iff.2 maj, ((exp_half _).trans (congrArg _ maj.exp_logBound)).symm⟩
    have pieces α := piece α (congrFun (shape_eq hg) α) (forms α) (piece_eq O C G' h0 hg hD α ▸ products α)
    refine ⟨fun α => (pieces α).1, le_trans (le_of_eq ?_) (input.hyp.trans (Rat.cast_le.2 least))⟩
    exact Fintype.sum_equiv (partitions δ g (i + 1)) _ _ fun α => congrArg₂ _ (n.wOf_eps α).symm (pieces α).2
  have pos : (0 : ℝ) < y := near.pos
  refine .map ((descent_keeps codes (P := n.par) ⟨n.theta, n.plane⟩ ⟨h0, hg⟩ input.four_le hD input.maj (mod_cast pos)
    small calm.samples (fun _ _ => calm.planes _) calm.step).imp ?_)
  rintro (c | Y) out
  · have large := n.theta.pow.pos
    have logs : log c.s ≤ log (Θ ^ 22 * y) := log_le_log (mod_cast out.1.s_pos) (mod_cast out.2.2)
    rw [log_mul (by positivity) pos.ne', log_pow, add_comm] at logs
    exact (table_update G' ((2 * (i + 1)) • ω δ g) c).symm.subst (motive := ((n.model U).Reached W A · g _))
      (filled.set h0 hg out.1 (.of_le Const.boot_good I.slack.nonneg (Setting.le_B_of_near near logs)))
  · refine Model.newTerm Const.boot_good I h0 hg hM hD ((congrArg _ Y.saturatedCut_span).trans out.1) ?_
    exact (log_le_log (I.near hg _).pos (Rat.cast_le.2 least)).trans (out.2.trans_eq
      (congrArg₂ (2 * · * U.lat.degree.deg ·) (Nat.cast_mul 2 _).symm Y.saturatedCut_span.symm))

private theorem firstStage_keeps :
    (firstStage (thetaBasis k) x U.lat 𝒪 M a₀ Θ w O C (W.map U.lat.saturatedCut) A).Keeps fine
      (Sum.elim (fun G => (n.model U).Forms W A (n.tab U G)) fun Y => (n.model U).NewTerm W Y.span) := by
  have two_le : 2 ≤ δ := n.ok.two_le
  have even_M : M % 2 = 0 := Nat.even_iff.1 (n.setting.even_M Const.boot_good)
  have le_D : 16 * M ≤ 16 * (δ ^ 2 / 4) * M := n.setting.M_le_D
  have columns : n.setting.D = 16 * (δ ^ 2 / 4) * M ∧ n.setting.M = M := ⟨rfl, rfl⟩
  have even_D : n.setting.D % 2 = 0 := Nat.even_iff.1 n.setting.even_D
  let found (Y : U.lat.Saturated) := (n.model U).NewTerm W Y.span
  rw [firstStage, polygonOf_map I.bot I.top]
  refine (Keeps.untilRange' (P := found) (fun g G => (n.model U).Reached W A (n.tab U G) g M)
    (Model.reached_start Const.boot_good I) fun g lower upper G h => ?_).imp ?_
  · refine (Keeps.untilRange' (P := found) (fun j G => (n.model U).Reached W A (n.tab U G) g (2 * (j - 1)))
      (by rwa [show 2 * (M / 2 + 1 - 1) = M by omega]) ?_).imp ?_
    · rintro (_ | i) above below G h
      · omega
      exact ascentRound_keeps codes calm I lower (by omega) (by omega) (by omega) h
    · rintro (G | Y) out
      exacts [fun g' h0 hg i one_le le filled => out g' h0 hg i one_le le (by omega), out]
  · rintro (G | Y) out
    exacts [fun g h0 hg i one_le le => out g h0 hg i one_le le (by omega), out]

/-! ## The second stage -/

omit codes in
private theorem rootRound_keeps {C' : Family (EN k) δ} {ν : Shape δ} (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ n.setting.D)
    (h : (n.model U).RebuiltAbove (n.tab U O) (n.tab U C) (n.tab U G) (n.tab U C') ν.cols) :
    (rootRound (thetaBasis k) U.lat 𝒪 O C ν.cols C' ν).Keeps fine fun C'' => ∃ c, n.tab U C'' = (n.tab U C').set ν c ∧
      (n.model U).Rebuilt (n.tab U O) (n.tab U C) (n.tab U G) (n.tab U C'') ν := by
  refine .any_bind fun forms products => .map ((Keeps.computes calm.samples).imp fun c out => ?_)
  refine ⟨c, table_update .., (table_update C' ν c).symm.subst (motive := ((n.model U).Rebuilt _ _ _ · ν))
    (Model.rebuilt_root I h0 hD h fun ok => ?_)⟩
  have given α := (given_eq (U := U) (sb := n.sums) O C C' hD α).1 (products α)
  have root Ω (le : ∀ α, log (forms α).s ≤ Ω) := isSquareRoot_iff.1 (out Ω fun α =>
    ⟨given α ▸ (majorized_iff (ν := Path.shape ⟨α.1, α.2⟩)).2 (ok.2.2 (Path.member ⟨α.1, α.2⟩)), le α⟩)
  obtain ⟨Ω, le⟩ := Finite.exists_le fun α : Path ν ν => log (forms ⟨α.tab, α.dominant⟩).s
  obtain ⟨maj, G_eq, lower, upper, -⟩ := root Ω fun α => le ⟨α.1, α.2⟩
  exact ⟨maj, ⟨G_eq, lower, upper⟩, fun Ω le => (root Ω fun α => given α ▸ le (Path.member ⟨α.1, α.2⟩)).log_le⟩

private theorem secondStage_keeps (hG : (n.model U).Forms W A (n.tab U G)) :
    (secondStage (thetaBasis k) x U.lat 𝒪 M O C G).Keeps fine fun C' => (n.model U).Family (n.tab U C') ∧
      (n.model U).Roots (n.tab U C') ∧ n.setting.Slack ((n.model U).p W) ((n.model U).H (n.tab U O) (n.tab U C'))
        (n.setting.Abar A) := by
  let rebuilt (C' : Family (EN k) δ) := (n.model U).Rebuilt (n.tab U O) (n.tab U C) (n.tab U G) (n.tab U C')
  let above (l : ℕ) (C' : Family (EN k) δ) :=
    (n.model U).RebuiltAbove (n.tab U O) (n.tab U C) (n.tab U G) (n.tab U C') l
  refine .any_bind fun C' top => (Keeps.forDown above (n := n.setting.D / 2) (fun ν reduced lt le => ?_)
    fun l lt C' h => .any_bind fun shapes listed => ?_).imp fun C' h => ?_
  · have wide : n.setting.D < 2 * ν.cols := by omega
    have ne : ν ≠ 0 := cols_pos.1 (by omega)
    obtain ⟨T, c, metric, product, entry⟩ := top _ ν wide le (isReducedShape_iff.2 ⟨reduced, rfl⟩)
    obtain rfl := isRestriction_iff.1 (codes.gram ▸ metric)
    obtain rfl := (isProduct_iff_eq (U := U) (sb := n.sums) (Kit.Tab.shape_rows ..)).1 (rows_eq G le ▸ product)
    have same : (n.tab U C').get ν = (n.tab U G).top.get ν := by
      rw [get_table C' ne le, Kit.Tab.get_eq _ ne le, entry]
      exact (normalization_eq ..).trans ((normal_eq ..).symm.trans (.symm (ite_eq_left ⟨reduced, wide⟩)))
    have done := Model.rebuilt_top (O := n.tab U O) (C := n.tab U C) hG reduced le wide
    exact ⟨same ▸ done.maj, same ▸ done.top, fun h => by omega⟩
  · refine (Keeps.foldlM (fun u C' => above (l + 1) C' ∧ ∀ μ : Shape δ, ⇑μ ∈ u → μ.cols = l + 1 → rebuilt C' μ)
      ⟨h, nofun⟩ fun u ν v C' e now => ?_).imp fun C' out μ reduced lt le => ?_
    · have shape := (listed.2 ν).1 (by simp [e])
      obtain ⟨ν, rfl⟩ : ∃ μ : Shape δ, ⇑μ = ν := ⟨⟨ν, shape.1⟩, rfl⟩
      have cols := (isReducedShape_iff.1 shape).2
      rw [← cols] at now ⊢
      refine (rootRound_keeps calm I (cols_pos.1 (by omega)) (by omega) now.1).imp ?_
      rintro C'' ⟨c, entry, done⟩
      refine ⟨by simpa only [above, entry] using now.1.set le_rfl c, fun μ mem same => ?_⟩
      obtain rfl | ne := eq_or_ne ν μ
      · exact done
      · simpa only [rebuilt, entry] using (now.2 μ (by simpa [ne.symm] using mem) same).set ne same.ge c
    · obtain same | lt := show μ.cols = l + 1 ∨ l + 1 < μ.cols by omega
      exacts [out.2 μ ((listed.2 μ).2 (isReducedShape_iff.2 ⟨reduced, same⟩)) same, out.1 μ reduced lt le]
  · have done (μ : Shape δ) (reduced : μ.IsReduced) (ne : μ ≠ 0) := h μ reduced (cols_pos.2 ne)
    have family : (n.model U).Family (n.tab U C') := fun μ reduced ne le => (done μ reduced ne le).maj
    have half {μ : Shape δ} (le : 2 * μ.cols ≤ n.setting.D) : μ.cols ≤ n.setting.D := by omega
    refine ⟨family, fun μ reduced ne le => ((done μ reduced ne (half le)).root le).1, ?_⟩
    refine Setting.rebuild Const.boot_good (Model.concave_p I.bot I.top) (Model.p_zero I.bot I.top) I.rankOne
      (family.rankOne I.ones (Model.p_top I.bot I.top)) I.le I.slack (γ := (n.model U).γ (n.tab U G))
      (fun g h0 hg i one_le le => (hG g h0 hg i one_le le).bound) (fun μ reduced ne le lt => ?_)
      fun μ reduced ne le => ?_ <;> rw [Model.H_of_isReduced reduced]
    exacts [(done μ reduced ne le).top lt, ((done μ reduced ne (half le)).root le).2]

end Stages

/-! ## The outer iterations -/

variable (n U O) in
/-- The state `(𝒲, A, 𝒞)` at the beginning of an outer iteration. -/
@[expose] def Numbers.State (s : List U.lat.Saturated × ℚ × Family (EN k) δ) : Prop :=
  ∃ W : List (Span k δ), s.1 = W.map U.lat.saturatedCut ∧ (n.model U).Inv (n.tab U O) (n.tab U s.2.2) W s.2.1

variable (n U O) in
/-- The state at the end. -/
@[expose] def Numbers.Final (r : List U.lat.Saturated × Family (EN k) δ) : Prop :=
  n.State U O (r.1, η / (4 * tau δ), r.2) ∧ (n.model U).Roots (n.tab U r.2)

variable (x 𝒪 M a₀ Θ w O C A) in
/-- One execution of the first stage. -/
@[expose] noncomputable def stageRound (𝒲 : List U.lat.Saturated) :
    Procedure (List U.lat.Saturated ⊕ List U.lat.Saturated × Family (EN k) δ) :=
  firstStage (thetaBasis k) x U.lat 𝒪 M a₀ Θ w O C 𝒲 A >>= Sum.elim (fun G => pure (.inr (𝒲, G))) fun W =>
    mark .newSubmodule >>= fun _ => pure (.inl (𝒲.orderedInsert (moduleRank ·.1 ≤ moduleRank ·.1) W))

theorem outerRound_eq {𝒲} : outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O (𝒲, A, C) =
    if η / (4 * tau δ) < A then mark .outerIteration >>= fun _ => loop (stageRound M Θ a₀ w x 𝒪 O C A) 𝒲 >>= fun r =>
      secondStage (thetaBasis k) x U.lat 𝒪 M O C r.2 >>= fun C' =>
        pure (.inl (r.1, max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * A), C'))
    else pure (.inr (𝒲, C)) := by
  refine ite_congr rfl (fun _ => congrArg (mark _ >>= fun _ => loop · 𝒲 >>= _) (funext fun _ => congrArg _ ?_))
    fun _ => rfl
  exact funext fun | .inl _ | .inr _ => rfl

variable (n U O C A) in
/-- After the first stage has returned forms. -/
private def Numbers.Staged (r : List U.lat.Saturated × Family (EN k) δ) : Prop :=
  ∃ W : List (Span k δ), r.1 = W.map U.lat.saturatedCut ∧ (n.model U).Inv (n.tab U O) (n.tab U C) W A ∧
    (n.model U).Forms W A (n.tab U r.2)

private theorem state_insert (I : (n.model U).Inv (n.tab U O) (n.tab U C) W A) {Y : U.lat.Saturated}
    (h : (n.model U).NewTerm W Y.span) :
    n.State U O ((W.map U.lat.saturatedCut).orderedInsert (moduleRank ·.1 ≤ moduleRank ·.1) Y, A, C) :=
  ⟨_, by rw [map_adjoin, Y.saturatedCut_span], I.adjoin h⟩

theorem Numbers.State.length_le {s} (h : n.State U O s) : s.1.length ≤ δ + 1 :=
  have ⟨_, e, I⟩ := h
  (e ▸ List.length_map _ :).trans_le I.length_le

include codes

private theorem stageRound_keeps (calm : Calm 𝒪 fine) (found : fine .newSubmodule) {𝒲} (h : n.State U O (𝒲, A, C)) :
    (stageRound M Θ a₀ w x 𝒪 O C A 𝒲).Keeps fine (Sum.elim (fun 𝒲 => n.State U O (𝒲, A, C)) (n.Staged U O C A)) := by
  obtain ⟨W, rfl, I⟩ := h
  refine (firstStage_keeps codes calm I.toStageIn).bind ?_
  rintro (G | Y) out
  exacts [.pure ⟨W, rfl, I, out⟩, (Keeps.mark found).bind fun _ _ => .pure (state_insert I out)]

private theorem afterStages_keeps (calm : Calm 𝒪 fine) (lt : n.setting.Astar < A) {r} (h : n.Staged U O C A r) :
    (secondStage (thetaBasis k) x U.lat 𝒪 M O C r.2).Keeps fine fun C' =>
      n.State U O (r.1, max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * A), C') ∧ (n.model U).Roots (n.tab U C') ∧
        n.setting.left (max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * A) : ℚ) < n.setting.left A := by
  obtain ⟨W, e, I, forms⟩ := h
  have next := Model.cast_next (P := n.setting) (A := A)
  exact (secondStage_keeps codes calm I.toStageIn forms).imp fun C' ⟨family, roots, slack⟩ =>
    ⟨⟨W, e, { I with family, le := next ▸ le_max_left _ _, slack := slack.mono (next ▸ le_max_right _ _) }⟩, roots,
      next ▸ Setting.left_lt lt⟩

private theorem outerRound_keeps (calm : Calm 𝒪 fine) (outer : fine .outerIteration) (found : fine .newSubmodule) {s}
    (h : n.State U O s) : (outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O s).Keeps fine
      (Sum.elim (fun s' => n.State U O s' ∧ (n.model U).Roots (n.tab U s'.2.2))
        fun r => r = (s.1, s.2.2) ∧ (s.2.1 : ℝ) ≤ n.setting.Astar) := by
  obtain ⟨𝒲, A, C⟩ := s
  rw [outerRound_eq]
  split_ifs with test
  · refine (Keeps.mark outer).bind fun _ _ => (Keeps.loop (fun 𝒲 => n.State U O (𝒲, A, C)) h
      fun _ => stageRound_keeps codes calm found).bind fun r staged => ?_
    exact (afterStages_keeps codes calm (Model.test_iff.1 test) staged).bind fun _ out => .pure ⟨out.1, out.2.1⟩
  · exact .pure ⟨rfl, not_lt.1 (mt (Model.test_iff (P := n.setting)).2 test)⟩

/-- Theorem 17.16, Steps 2 and 3. -/
theorem cycles_keeps (calm : Calm 𝒪 fine) (outer : fine .outerIteration) (found : fine .newSubmodule) {s}
    (h : n.State U O s) (lt : n.setting.Astar < s.2.1) :
    (loop (outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O) s).Keeps fine (n.Final U O) := by
  refine .loop (fun s => n.State U O s ∧ (n.setting.Astar < s.2.1 ∨ (n.model U).Roots (n.tab U s.2.2))) ⟨h, .inl lt⟩ ?_
  rintro ⟨𝒲, A, C⟩ ⟨h, first_or_roots⟩
  refine (outerRound_keeps codes calm outer found h).imp ?_
  rintro (s | r)
  · exact fun ⟨h, roots⟩ => ⟨h, .inr roots⟩
  · rintro ⟨rfl, le⟩
    obtain rfl : A = η / (4 * tau δ) := Rat.cast_injective ((le.antisymm h.choose_spec.2.le).trans cast_astar.symm)
    exact ⟨h, first_or_roots.resolve_left le.not_gt⟩

variable (calm : Calm 𝒪 fun e => e ≠ .outerIteration ∧ e ≠ .newSubmodule)
  {s : List U.lat.Saturated × ℚ × Family (EN k) δ} (h : n.State U O s)
include calm h

omit codes h in
private theorem Calm.mono {fine} (le : ∀ e, e ≠ .outerIteration ∧ e ≠ .newSubmodule → fine e) : Calm 𝒪 fine :=
  ⟨fun I => (calm.samples I).mono le fun _ => id, fun q => (calm.planes q).mono le fun _ => id, le _ calm.step⟩

omit h in
private theorem rounds_keep (s) (h : n.State U O s) :
    (outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O s).Keeps ⊤ (Sum.elim (n.State U O) ⊤) :=
  (outerRound_keeps codes (calm.mono fun _ _ => trivial) trivial trivial h).imp fun
    | .inl _ => And.left
    | .inr _ => fun _ => trivial

/-- Theorem 17.16, Step 2: the number of outer iterations. -/
theorem cycles_outer : (loop (outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O) s).Spends .outerIteration
    (n.setting.left s.2.1) 0 := by
  refine .loop (n.State U O) (fun s => n.setting.left s.2.1) h (rounds_keep codes calm) ?_
  rintro ⟨𝒲, A, C⟩ h
  have quiet : Calm 𝒪 (· ≠ .outerIteration) := calm.mono fun _ => And.left
  rw [outerRound_eq]
  split_ifs with test
  · have lt : n.setting.Astar < A := Model.test_iff.1 test
    obtain ⟨m, left⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (Setting.left_lt lt))
    refine left ▸ Spends.mark.bind (.mark trivial) fun _ _ => .of_keeps ((Keeps.loop (fun 𝒲 => n.State U O (𝒲, A, C)) h
      fun _ => stageRound_keeps codes quiet nofun).bind fun r staged => ?_)
    exact (afterStages_keeps codes quiet lt staged).bind fun _ out => .pure (Nat.le_of_lt_succ (out.2.2.trans_eq left))
  · exact .of_keeps (.pure (Nat.zero_le _))

/-- Theorem 17.16, Step 2: the number of submodules that are returned. -/
theorem cycles_found : (loop (outerRound (thetaBasis k) x U.lat 𝒪 η M a₀ Θ w O) s).Spends .newSubmodule
    (δ + 1 - s.1.length) 0 := by
  refine .loop (n.State U O) (fun s => δ + 1 - s.1.length) h (rounds_keep codes calm) ?_
  rintro ⟨𝒲, A, C⟩ h
  have quiet : Calm 𝒪 (· ≠ .newSubmodule) := calm.mono fun _ => And.right
  have stage {𝒲} (h : n.State U O (𝒲, A, C)) :=
    stageRound_keeps codes (calm.mono (fine := ⊤) fun _ _ => trivial) trivial h
  rw [outerRound_eq]
  split_ifs with test
  · refine .quiet_bind (.mark nofun) fun _ _ => .bind (rest := fun r => δ + 1 - r.1.length)
      (.loop (fun 𝒲 => n.State U O (𝒲, A, C)) (fun 𝒲 => δ + 1 - 𝒲.length) h (fun _ h => (stage h).imp ?_) ?_)
      (.loop (fun 𝒲 => n.State U O (𝒲, A, C)) h fun _ => stage) fun r staged => .of_keeps
        ((afterStages_keeps codes quiet (Model.test_iff.1 test) staged).bind fun _ _ => .pure le_rfl)
    · rintro (_ | _) out
      exacts [out, trivial]
    · rintro _ ⟨W, rfl, I⟩
      refine .quiet_bind (firstStage_keeps codes quiet I.toStageIn) ?_
      rintro (G | Y) out
      · exact .of_keeps (.pure le_rfl)
      · have short := (state_insert I out).length_le
        rw [List.orderedInsert_length] at short
        refine (Spends.mark.bind (.mark trivial) fun _ _ => .of_keeps (.pure le_rfl)).mono ?_
        simp only [Sum.elim_inl, List.orderedInsert_length]
        omega
  · exact .of_keeps (.pure (Nat.zero_le _))

end QL.P01
