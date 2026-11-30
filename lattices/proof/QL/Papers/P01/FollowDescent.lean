/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowTests
import QL.P01.DescentSetup.Forms
import QL.Num.Logs.Basic

/-! # Constructions 22.10 and 22.16 of `PaperDetails`: outputs, steps, and the text of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Descent Procedure Square _root_.QL.RankTwo

variable {k δ g j D : ℕ} {U : LatData (EN k) (Fin δ)} {x : WrittenLattice (2 ^ k) δ} {𝒪 : Oracles (2 ^ k)} {P : Par}
  {w : EvenPartition δ g j → ℝ} {forms : ∀ α : EvenPartition δ g j, Triple (EN k) α.shape}
  {c : MForm (EN k) (SST ((2 * j) • ω δ g))} {y : ℚ}

/-! ## The parts of a trial in the words of the library -/

private theorem fintype_eq {a b} : @Subtype.fintype (Tableau ((2 * j) • fundamentalWeight δ g)) IsSemistandard a b =
    (inferInstance : Fintype (SST ((2 * j) • ω δ g))) := Subsingleton.elim ..

private theorem query_eq (t : EN k) : planeQuery (thetaBasis k) (P.Θ ^ 11)
    (roundCoordinates (thetaBasis k) (1 / (2 ^ 4 * ((2 ^ k : ℕ) * P.Θ ^ 11))) t) (P.Θ ^ 4) =
      writeQuery (P.query t) := by
  rw [Nat.cast_pow]
  rfl

private theorem tested_iff {q : Query (EN k)} {a₀ : ℚ} {a} : (∃ M, IsPlaneQuery (thetaBasis k) (writeQuery q) M ∧
    IsCorrectAnswer (thetaBasis k) a₀ (writeQuery q) M (writeAnswer q a)) ↔ q.Correct a₀ a := by
  refine ⟨fun ⟨M, posed, right⟩ => ?_, fun h => ⟨_, isPlaneQuery q, correct_iff.2 h⟩⟩
  obtain ⟨q', same, rfl⟩ := eq_writeQuery posed
  obtain rfl : q = q' :=
    Enc.Injective.inj ((writeQuery_spec q).1.symm.trans ((congrArg enc same).trans (writeQuery_spec q').1))
  exact correct_iff.1 right

private theorem mem_flagLine {W : U.lat.Saturated} (rank : moduleRank W.1 = g) {z : SST ((2 * j) • ω δ g) → EN k} :
    (∃ v ∈ tensorSpanOfFamily fun i => exteriorPowerModule (columnLength ((2 * j) • fundamentalWeight δ g) i) W.1,
      semistandard v = z) ↔ z ∈ flagLineFull ((2 * j) • ω δ g) fun _ => W := by
  refine ⟨?_, fun mem => ⟨_, mem, funext (yMat_mulVec_apply z)⟩⟩
  rintro ⟨v, mem, rfl⟩
  exact (yMat_mulVec_coord ((isFlagFor_const (2 * j) rank).isSat.le mem).2).symm.subst
    (motive := (· ∈ flagLine ((2 * j) • ω δ g) fun _ => W)) mem

variable (mem : g ∈ Set.Ioo 0 δ) (two : 2 ≤ j)

local notation "𝒞" => calculus U mem j

include two in
private theorem lineTest_iff {s : ℚ} (pos : 0 < s) {J : Submodule (EN k) (SST ((2 * j) • ω δ g) → EN k)} :
    (log s ≤ 2 * (𝒞).L.metric.degree ((𝒞).L.intersection J) ∧
      ∃ y₀ ∈ flagSpan δ (columnLength ((2 * j) • fundamentalWeight δ g)) (EN k),
        y₀ ≠ 0 ∧ J = .span _ {semistandard y₀} ∧ IsPure y₀) ↔
      (𝒞).LineTest s J ((𝒞).L.intersection J) := by
  have degree := Test.degGe_iff (𝒞).L.over ((𝒞).L.fg_of_le ((𝒞).L.intersection_le J)) pos
  refine ⟨fun ⟨le, y₀, inside, ne, span, killed⟩ => ?_, fun h => ⟨degree.1 h.le_deg, ?_⟩⟩
  · have back := yMat_mulVec_coord (ν := (2 * j) • ω δ g) inside
    have ne' : semistandard y₀ ≠ 0 := fun zero => ne (back.symm.trans ((congrArg _ zero).trans (mulVec_zero _)))
    have line : finrank (EN k) J = 1 := span ▸ finrank_span_singleton ne'
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (span.le ((𝒞).L.data.head_rows_written J fun zero =>
      zero_ne_one ((finrank_bot ..).symm.trans (zero ▸ line))).1)
    exact ⟨line, degree.2 le, e ▸ ((isPure_iff mem two).1 (back.symm ▸ killed)).smul a⟩
  · obtain ⟨z, ne, rfl⟩ := exists_eq_span_singleton h.finrank_eq
    exact ⟨_, yMat_mulVec_mem z, fun zero => ne (yMat_injective (zero.trans (mulVec_zero _).symm)),
      congrArg (Submodule.span _ {·}) (funext (yMat_mulVec_apply z)).symm,
      (isPure_iff mem two).2 (h.pure z (Submodule.mem_span_singleton_self z))⟩

private theorem start_eq {a b} : @normalization _ _ _ _ (thetaBasis k) (SST ((2 * j) • ω δ g)) a b
    (ssForm ((2 * j) • ω δ g) U.T) c = c.normalization (U.weylN ((2 * j) • ω δ g)).T := normalization_eq ..

/-! ## Outputs -/

variable (U P c) in
/-- The outputs of an improvement step (Proposition 22.11). -/
private def StepOut : MForm (EN k) (SST ((2 * j) • ω δ g)) ⊕ U.lat.Saturated → Prop :=
  Sum.elim (fun c' => Normalized (U.weylN _) c' ∧ c'.s = c.s / P.Θ ^ 2)
    fun W => moduleRank W.1 = g ∧ log (expOmega P.Θ c) ≤ 2 * (2 * j) * U.lat.metric.degree W.1

variable {mem} {ok : Event → Prop} {μ : ℚ} {χ ξ : SST ((2 * j) • ω δ g) → EN k}
  {q G : Matrix (SST ((2 * j) • ω δ g)) (SST ((2 * j) • ω δ g)) (EN k)}

private theorem afterLine_keeps (J) :
    (afterLine U.lat P.Θ (𝒞).L.toHermitianLattice c J).Keeps ok (Sum.elim ⊤ (StepOut U P c)) := by
  unfold afterLine
  rw [fintype_eq]
  dsimp only
  split_ifs with _ passed
  rotate_right
  iterate 2 exact .pure trivial
  refine .any_bind fun W ⟨rank, line⟩ => .pure ⟨rank, ?_⟩
  have flag := isFlagFor_const (2 * j) rank
  have same : (𝒞).L.intersection J = flagLineFull ((2 * j) • ω δ g) fun _ => W :=
    Submodule.ext fun z => (line z).trans (mem_flagLine rank)
  have degree : (𝒞).L.metric.degree ((𝒞).L.intersection J) = (2 * j : ℕ) * U.lat.metric.degree W.1 := by
    rw [same, ← deg_flagLine_const _ rank, flag.deg_flagLine, ← flag.deg_flagLineFull, ← U.lat_weyl]
    rfl
  refine le_of_eq_of_le (by simp [expOmega]) (passed.1.trans_eq ((congrArg (2 * ·) degree).trans ?_))
  push_cast
  ring

private theorem afterAnswer_form {ξ₀ J} {p : Query (EN k)} {F} (right : p.Correct P.a₀ (.inl F)) :
    afterAnswer (thetaBasis k) U.lat P.Θ P.a₀ (𝒞).L.toHermitianLattice (𝒞).L.T c μ q G χ J ξ ξ₀ (writeQuery p)
      (writeAnswer p (.inl F)) =
      pure (.inr (.inl ((P.pullback μ (pairOf P.Θ q χ G) G ξ ξ₀ F).normalize (𝒞).L.T (c.s / P.Θ ^ 2)))) := by
  unfold afterAnswer
  rw [ite_eq_left (tested_iff.2 right), fintype_eq]
  simp only [writeAnswer, Sum.map_inl, map_coord_map]
  exact congrArg (fun c => pure (Sum.inr (Sum.inl c))) (normalize_eq ..)

private theorem afterAnswer_keeps (h : (𝒞).After P μ c q χ G) (pow : IsPow2 c.s)
    (dual : ξ ∈ dualModule (𝒞).L.carrierModule) (passed : (𝒞).SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ) (J a) :
    (afterAnswer (thetaBasis k) U.lat P.Θ P.a₀ (𝒞).L.toHermitianLattice (𝒞).L.T c μ q G χ J ξ
      ((pairOf P.Θ q χ G).circ ξ) (writeQuery (P.query ((pairOf P.Θ q χ G).t ξ))) a).Keeps ok
      (Sum.elim ⊤ (StepOut U P c)) := by
  by_cases right : ∃ M, IsPlaneQuery (thetaBasis k) (writeQuery (P.query ((pairOf P.Θ q χ G).t ξ))) M ∧
    IsCorrectAnswer (thetaBasis k) P.a₀ (writeQuery (P.query ((pairOf P.Θ q χ G).t ξ))) M a
  swap
  · unfold afterAnswer
    rw [ite_eq_right right]
    exact .pure trivial
  obtain F | rows := a
  swap
  · unfold afterAnswer
    rw [ite_eq_left right]
    exact .any_bind fun _ _ => afterLine_keeps _
  obtain ⟨F, rfl⟩ : ∃ F' : Matrix _ _ (EN k), F'.map coord = F :=
    ⟨_, Matrix.ext fun _ _ => (thetaBasis k).equivFun.apply_symm_apply _⟩
  replace right := (tested_iff (a := .inl F)).1 right
  obtain ⟨-, majorized, bound⟩ := h.form P.approximates_query dual passed right
  obtain ⟨m, hm⟩ := pow
  obtain ⟨n, hn⟩ := P.pow.pow 2
  have pow : IsPow2 (c.s / P.Θ ^ 2 : ℚ) := ⟨m - n, by push_cast; rw [hm, hn, zpow_sub₀ two_ne_zero]⟩
  refine (afterAnswer_form right).symm.subst (motive := (Keeps · ok _)) (.pure ⟨?_, rfl⟩)
  exact normalized_iff.2 ⟨_, majorized, pow, bound, rfl⟩

include two in
private theorem trial_keeps (samples : ∀ I, (𝒪.sample I).Keeps ok ⊤)
    (planes : ∀ q, P.IsQuery q → (𝒪.plane (writeQuery q)).Keeps ok ⊤) (h : (𝒞).After P μ c q χ G) (pow : IsPow2 c.s)
    {n} {e : Fin n → _} (basis : IsZBasis (sharpMod (𝒞).L.carrierModule) e) (Φ J) :
    (trial (thetaBasis k) U.lat 𝒪 P.Θ P.a₀ (𝒞).L.toHermitianLattice (𝒞).L.T c μ q G χ (pairOf P.Θ q χ G).u e Φ
      J).Keeps ok (Sum.elim ⊤ (StepOut U P c)) := by
  unfold trial
  rw [fintype_eq]
  refine (samples _).bind fun z _ => .any_bind
    fun (ξ : SST ((2 * j) • ω δ g) → EN k) ⟨⟨a, integral, values⟩, reduced⟩ => ?_
  have dual : ξ ∈ dualModule (𝒞).L.carrierModule := by
    have sum : ξ + a • χ = ofCoordsOn e z :=
      basis.trVal_injective (values.trans (basis.trVal_ofCoordsOn z).symm)
    rw [eq_sub_of_add_eq sum]
    exact sub_mem (basis.ofCoordsOn_mem z) (Submodule.smul_mem _ (⟨a, integral⟩ : 𝓞 _) h.quadric.mem)
  dsimp only
  split_ifs with small
  · rw [query_eq]
    exact (planes _ (P.isQuery_query _ fun i => abs_le.2 ⟨(reduced i).1.le, (reduced i).2⟩)).bind fun a _ =>
      afterAnswer_keeps h pow dual ((isSmallOnHalf_iff mem two).1 small) J a
  · exact .pure trivial

section

variable (mem) (numbers : P.For k δ D) (four : 4 ≤ 2 * j) (le : 2 * j ≤ D)
  (small : AreSmallForms (thetaBasis k) U.lat w forms y)

include numbers four le in
private theorem large : (𝒞).Valid ∧ (𝒞).Large P.a₀ P.Θ :=
  have valid := valid_calculus U mem j (by omega)
  ⟨valid, large_of_near Nat.one_le_two_pow mem.1 mem.2 four le (one_le_two.trans valid.two_le_card) valid.card_le
    numbers.a₀ numbers.theta⟩

include mem numbers four le small in
/-- An improvement step is its mark and a procedure with the outputs of Proposition 22.11. -/
private theorem descentStep_keeps (samples : ∀ I, (𝒪.sample I).Keeps ok ⊤)
    (planes : ∀ q, P.IsQuery q → (𝒪.plane (writeQuery q)).Keeps ok ⊤) (normal : Normalized (U.weylN _) c)
    (lt : P.Θ ^ 22 * y < c.s) :
    ∃ t, descentStep (thetaBasis k) U.lat 𝒪 P.Θ P.a₀ w forms (U.weylN ((2 * j) • ω δ g)).toHermitianLattice
      (ssForm ((2 * j) • ω δ g) U.T) c = (mark .descentStep >>= fun _ => t) ∧ t.Keeps ok (StepOut U P c) := by
  obtain ⟨valid, large⟩ := large mem numbers four le (U := U)
  have := valid.nonempty
  have two : 2 ≤ j := by omega
  have Θ_pos : 0 < P.Θ := one_pos.trans_le P.one_le
  refine ⟨_, rfl, .any_bind fun μ near => (Keeps.computes samples).bind fun ⟨q, χ, G⟩ quadric => ?_⟩
  have root : Near μ √(P.Θ * expOmega P.Θ c) := by simpa [expOmega] using near_iff.1 near
  have h : (𝒞).After P μ c q χ G := ⟨valid, large, root, (isQuadric_iff mem two Θ_pos (mod_cast root.pos)).1
    (quadric (majorized_iff.2 normal.isMajorized) (isPow2_iff.2 normal.pow)
      ⟨small.1, small.2.trans (mod_cast (le_div_iff₀' (pow_pos Θ_pos 22)).2 lt.le)⟩)⟩
  refine Keeps.any_bind fun u axis => .any_bind fun e basis => .loop ⊤ trivial fun J _ => ?_
  rw [fintype_eq, Nat.cast_pow] at axis
  obtain rfl := h.pair.eq_u_iff.2 axis
  exact trial_keeps two samples planes h normal.pow basis _ J

end

section

variable (codes : Codes U x) (numbers : P.For k δ D) (inner : g ∈ Set.Ioo 0 δ) (four : 4 ≤ 2 * j) (le : 2 * j ≤ D)
  (majorized : (U.weylN _).IsMajorized c) (pos : 0 < y) (small : AreSmallForms (thetaBasis k) U.lat w forms y)
include codes numbers inner four le majorized pos small

/-- (Improvement) of Proposition 17.9, for all oracles; the rank-two oracle is called on inputs as in `Par.IsQuery`. -/
theorem descent_keeps {ok : Event → Prop} (samples : ∀ I, (𝒪.sample I).Keeps ok ⊤)
    (planes : ∀ q, P.IsQuery q → (𝒪.plane (writeQuery q)).Keeps ok ⊤) (step : ok .descentStep) :
    (descent (thetaBasis k) x U.lat 𝒪 P.Θ P.a₀ w forms c y).Keeps ok (Sum.elim
      (fun c' => (U.weylN ((2 * j) • ω δ g)).IsMajorized c' ∧ Normalized (U.weylN ((2 * j) • ω δ g)) c' ∧
        c'.s ≤ P.Θ ^ 22 * y)
      fun W => moduleRank W.1 = g ∧ log y ≤ 2 * (2 * j) * U.lat.metric.degree W.1) := by
  have := (large inner numbers four le (U := U)).1.nonempty
  refine .any_bind fun ⟨S, _⟩ weyl => ?_
  obtain ⟨rfl, rfl⟩ := (codes.isWeylEncoding_iff (ν := (2 * j) • ω δ g)).1 weyl
  refine .loop (Normalized (U.weylN _)) (start_eq.symm.subst (motive := Normalized _) (.normalization majorized))
    fun c normal => ?_
  split_ifs with lt
  · obtain ⟨t, e, keeps⟩ := descentStep_keeps inner numbers four le small samples planes normal lt
    refine .map (e ▸ (Keeps.mark step).bind fun _ _ => keeps.imp ?_)
    rintro (c' | W) out
    exacts [out.1, out.imp_right (log_le_log (mod_cast pos)
      (mod_cast (le_div_iff₀' (pow_pos (one_pos.trans_le P.one_le) 22)).2 lt.le)).trans]
  · exact .pure ⟨normal.isMajorized, normal, not_lt.1 lt⟩

/-- Theorem 22.4: the number of improvement steps. -/
theorem descent_count (samples : ∀ I, (𝒪.sample I).Keeps (· ≠ .descentStep) ⊤)
    (planes : ∀ q, P.IsQuery q → (𝒪.plane (writeQuery q)).Keeps (· ≠ .descentStep) ⊤) {l o}
    (run : descent (thetaBasis k) x U.lat 𝒪 P.Θ P.a₀ w forms c y l o) :
    l.count .descentStep ≤ 2 + max 0 (log c.s - log y) := by
  obtain ⟨valid, large⟩ := large inner numbers four le (U := U)
  have := valid.nonempty
  suffices spends : (descent (thetaBasis k) x U.lat 𝒪 P.Θ P.a₀ w forms c y).Spends .descentStep
      ⌈log c.s - log y⌉₊ 0 by
    have ceil : (⌈log c.s - log y⌉₊ : ℝ) ≤ max 0 (log c.s - log y) + 1 :=
      (Nat.cast_le.2 (Nat.ceil_mono (le_max_right ..))).trans (Nat.ceil_lt_add_one (le_max_left ..)).le
    linarith [(Nat.cast_le (α := ℝ)).2 (spends.count_le run)]
  refine .quiet_bind (.any fun _ => id) fun ⟨S, _⟩ weyl => ?_
  obtain ⟨rfl, rfl⟩ := (codes.isWeylEncoding_iff (ν := (2 * j) • ω δ g)).1 weyl
  refine (Spends.loop (Normalized (U.weylN _)) (fun c => ⌈log c.s - log y - 3⌉₊)
    (start_eq.symm.subst (motive := Normalized _) (.normalization majorized)) (fun c normal => ?_)
    fun c normal => ?_).mono (Nat.ceil_mono ?_)
  · split_ifs with lt
    · obtain ⟨t, e, keeps⟩ := descentStep_keeps inner numbers four le small samples planes normal lt
      refine .map (e ▸ (Keeps.mark trivial).bind fun _ _ => keeps.mono (fun _ _ => trivial) ?_)
      rintro (c' | W) out
      exacts [out.1, trivial]
    · exact .pure trivial
  · split_ifs with lt
    swap
    · exact .of_keeps (.pure (Nat.zero_le _))
    obtain ⟨t, e, keeps⟩ := descentStep_keeps inner numbers four le small samples planes normal lt
    have three : 3 ≤ 22 * log P.Θ := by logs [large.two_pow_le]
    have one : 1 ≤ 2 * log P.Θ := by logs [large.two_pow_le]
    have above : log y + 22 * log P.Θ < log c.s := by logs [large.pos]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (show 0 < log c.s - log y - 3 by linarith)).ne'
    have ceil : (⌈log c.s - log y - 3⌉₊ : ℝ) = n + 1 := mod_cast hn
    have free {α : Type} {t : Procedure α} : t.Keeps ⊤ ⊤ := fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    rw [hn, e]
    refine .bind (.bind .mark free fun _ _ => .of_keeps (keeps.imp ?_)) free fun _ _ => .of_keeps (.pure le_rfl)
    rintro (c' | W) out
    · have step : log c'.s = log c.s - 2 * log P.Θ := by logs [large.pos, normal.pow.pos, out.2]
      exact Nat.ceil_le.2 (show log c'.s - log y - 3 ≤ n by linarith [Nat.le_ceil (log c.s - log y - 3), ceil])
    · exact n.zero_le
  · have grows : log _ ≤ log c.s + 3 := majorized.normalization.2
    exact (congrArg (fun c : MForm _ _ => log c.s - log y - 3) start_eq).trans_le (by linarith)

end

/-! ## The text of the library -/

section

variable {V : Display (Two (EN k)) Event} (sees : Sees V 𝒪)

variable (U mem) in
/-- The results of a trial. -/
private abbrev Alike : List (List ℤ) ⊕ Result k (SST ((2 * j) • ω δ g)) (Fin δ) (under := .of U) →
    Submodule (EN k) (SST ((2 * j) • ω δ g) → EN k) ⊕ MForm (EN k) (SST ((2 * j) • ω δ g)) ⊕ U.lat.Saturated → Prop :=
  Sum.LiftRel (fun H J => J = (𝒞).L.data.read H) (Sum.LiftRel Eq fun S W => W = U.lat.saturatedCut S)

include two sees in
private theorem afterLine_refines (pos : 0 < expOmega P.Θ c) {J} {t : Alg (Two (EN k)) _}
    (plain : t.Plain ((𝒞).lineResult (under := .of U) P c J)) (free : t.Notes ⊤ Uncounted := by uncounted) :
    Refines (t.Shown V) (afterLine U.lat P.Θ (𝒞).L.toHermitianLattice c J) (Alike U mem) := by
  have quiet := sees.toQuiet
  have test := lineTest_iff mem two pos (U := U) (J := J)
  rw [show (expOmega P.Θ c : ℝ) = c.s / P.Θ ^ 22 by simp [expOmega]] at test
  unfold afterLine
  rw [fintype_eq]
  dsimp only
  split_ifs with wide passed
  · exact .pure quiet (plain.congr (ite_eq_left wide)) (.inl ((𝒞).L.data.read_written _).symm) free
  · replace passed := test.1 passed
    have rank := ((valid_calculus U mem j two).lineTest pos passed).1
    have line := cut_eq_flagLine mem two passed
    exact .any_bind (U.lat.saturatedCut ((𝒞).under J))
      ⟨rank, fun z => (SetLike.ext_iff.1 line z).trans (mem_flagLine rank).symm⟩
      (.pure quiet (plain.congr ((ite_eq_right wide).trans (ite_eq_left passed))) (.inr (.inr rfl)) free)
  · exact .pure quiet (plain.congr ((ite_eq_right wide).trans (ite_eq_right (mt test.2 passed))))
      (.inl ((𝒞).L.data.read_written _).symm) free

include two sees in
private theorem afterAnswer_refines (pos : 0 < expOmega P.Θ c) (H ξ₀ t a) :
    Refines (((𝒞).afterAnswer (under := .of U) P μ c (pairOf P.Θ q χ G) G H ξ ξ₀ (P.query t) a).Shown V)
      (afterAnswer (thetaBasis k) U.lat P.Θ P.a₀ (𝒞).L.toHermitianLattice (𝒞).L.T c μ q G χ ((𝒞).L.data.read H) ξ ξ₀
        (writeQuery (P.query t)) (writeAnswer (P.query t) a)) (Alike U mem) := by
  by_cases right : (P.query t).Correct P.a₀ a
  swap
  · unfold afterAnswer
    rw [ite_eq_right (mt tested_iff.1 right)]
    refine .pure sees.toQuiet (a := .inl H) ((Test.plain_correct ..).bind (by simpa [right] using .pure)) (.inl ?_)
    rfl
  obtain F | S := a
  · exact (afterAnswer_form right).symm.subst (motive := (Refines _ · _))
      (.pure sees.toQuiet (Calculus.plain_form (under := .of U) right) (.inr (.inl rfl)))
  unfold afterAnswer
  rw [ite_eq_left (tested_iff.2 right), fintype_eq]
  refine .any_bind (slope S) ?_ (afterLine_refines two sees pos (Calculus.plain_line (under := .of U) right))
  rw [← (writeQuery_spec _).2]
  exact ((P.query t).data.read_written S).ge
    ((span_slope (one_le_pow₀ P.one_le) right).ge (Submodule.mem_span_singleton_self _))

include two sees in
private theorem trial_refines (h : (𝒞).After P μ c q χ G) (H) :
    Refines (((𝒞).trial (under := .of U) P P.query μ c (pairOf P.Θ q χ G) G H).Shown V)
      (trial (thetaBasis k) U.lat 𝒪 P.Θ P.a₀ (𝒞).L.toHermitianLattice (𝒞).L.T c μ q G χ (pairOf P.Θ q χ G).u
        (𝒞).L.sharpBasis (pairOf P.Θ q χ G).Φ ((𝒞).L.data.read H)) (Alike U mem) := by
  have quiet := sees.toQuiet
  have asked (z) (center : ((pairOf P.Θ q χ G).inst (𝒞).L.toHermitianLattice).c = z) :
      let I := ofGiven ((pairOf P.Θ q χ G).inst (𝒞).L.toHermitianLattice)
      Refines (V.call (.inl (.inl _))) (𝒪.sample ⟨I.rank, I.gram, I.form, z, true⟩) Eq := center ▸ sees.sample _
  unfold trial
  rw [fintype_eq]
  refine .bind (asked 0 (funext fun _ => by simp [trVal, Pair.inst, HermitianLattice.inst, instOn])) ?_
  rintro z _ rfl
  refine .plain_bind quiet (Calculus.plain_sampled z) <| .step_bind quiet <| .step_bind quiet <| .step_bind quiet <|
    .plain_bind quiet (Test.plain_absLe₁ ..) <| .any_bind ((pairOf P.Θ q χ G).reduce ((𝒞).L.ofCoords z))
      ⟨⟨_, isIntegral_nearestInt ((pairOf P.Θ q χ G).t ((𝒞).L.ofCoords z)), ?_⟩, h.pair.coord_t_reduce _⟩ ?_
  · exact (congrArg (trVal · _) ((sub_add_cancel ..).trans ((𝒞).L.ofCoords_eq z))).trans
      ((𝒞).L.isZBasis_sharpBasis.trVal_ofCoordsOn z)
  have test := (Calculus.sampleTest_iff h.valid.net.symm (Θ := P.Θ) (μ := μ) (d := pairOf P.Θ q χ G)
    (ξ := (pairOf P.Θ q χ G).reduce ((𝒞).L.ofCoords z))).trans (isSmallOnHalf_iff mem two).symm
  dsimp only
  split_ifs with passed small small
  · rw [query_eq]
    refine .step_bind quiet (.bind (sees.plane _) ?_)
    rintro a _ rfl
    exact afterAnswer_refines two sees h.expOmega_pos H _ _ a
  · exact (small (test.1 (by simpa only [decide_eq_true_eq] using! passed))).elim
  · exact (passed (by simpa only [decide_eq_true_eq] using! test.2 small)).elim
  · refine .pure quiet .pure (.inl ?_)
    rfl

include two sees in
private theorem descentStep_refines (valid : (𝒞).Valid) (large : (𝒞).Large P.a₀ P.Θ) {cs}
    (input : (𝒞).StepIn P.Θ c cs) {n} (dimension : (𝒞).DimLe n) :
    Refines (((𝒞).descentStep (under := .of U) P P.query cs c).Shown V)
      (descentStep (thetaBasis k) U.lat 𝒪 P.Θ P.a₀ w forms (𝒞).L.toHermitianLattice (𝒞).L.T c)
      (Sum.LiftRel Eq fun S W => W = U.lat.saturatedCut S) := by
  have quiet := sees.toQuiet
  have root := (input.numbers valid large).root
  unfold descentStep
  rw [fintype_eq]
  refine .step_mark quiet ?_ ⟨_, rfl⟩
  refine
    .any_bind (lamRoot P.Θ c) (near_iff.2 (by simpa [expOmega] using root)) <| .bind
      (sees.computes (R := fun o o' => o = o' ∧ (𝒞).After P (lamRoot P.Θ c) c o.1 o.2.1 o.2.2)
      (input.quadric_asks valid large dimension) ((input.quadric_sure valid large).mono fun o h => ⟨o, fun _ _ _ =>
        (isQuadric_iff mem two (one_pos.trans_le P.one_le) (mod_cast root.pos)).2 h, rfl, valid, large, root, h⟩)) ?_
  rintro ⟨q, χ, G⟩ _ ⟨rfl, h⟩
  dsimp only
  rw [Nat.cast_pow]
  exact .step_bind quiet <| .step_bind quiet <| .step_bind quiet <| .plain_bind quiet (Test.plain_instText ..) <|
    .step_bind quiet <| .step_bind quiet <| .any_bind _ (h.pair.eq_u_iff.1 rfl) <|
    .any_bind ⟨_, (𝒞).L.sharpBasis⟩ (𝒞).L.isZBasis_sharpBasis <|
    .loop (fun H J => J = (𝒞).L.data.read H) ((𝒞).L.data.read_written _).symm fun H _ same =>
      same ▸ trial_refines two sees h H

end

/-- The text of the library follows the construction. -/
theorem descent_refines (codes : Codes U x) (numbers : P.For k δ D) {V} (sees : Sees V 𝒪) {cs}
    (input : Input U D g j c cs y) :
    Refines ((descentOn U P g j c cs y).Shown V) (descent (thetaBasis k) x U.lat 𝒪 P.Θ P.a₀ w forms c y)
      (Sum.LiftRel Eq fun S W => W = U.lat.saturatedCut S) := by
  have quiet := sees.toQuiet
  have four := input.four_le
  rw [input.descentOn_eq]
  refine .plain_bind quiet (plain_calculusText U input.mem) <| .plain_bind quiet (c.plain_normalizationText _) <|
    .any_bind (_, _) ((codes.isWeylEncoding_iff (ν := (2 * j) • ω δ g)).2 ⟨rfl, rfl⟩) <|
    .loop (fun s s' => s = s' ∧ Normalized (U.weylN _) s) ⟨start_eq.symm, .normalization input.maj⟩ ?_
  rintro c _ ⟨rfl, normal⟩
  refine .step_bind quiet ?_
  simp only [decide_eq_true_eq]
  split_ifs with lt
  swap
  · exact .pure quiet .pure (.inr (.inl rfl))
  have := input.valid.nonempty
  have ready : (calculus U input.mem j).StepIn P.Θ c (onEven input.mem cs) := ⟨⟨input.onEven.maj,
    input.onEven.sum_le.trans (mod_cast (le_div_iff₀' (pow_pos (one_pos.trans_le P.one_le) 22)).2 lt.le)⟩,
    normal.isMajorized, normal.pow⟩
  refine .bind ((descentStep_refines (by omega) sees input.valid (input.large numbers) ready
    (Input.dimLe_of input.mem input.le)).and fun _ a run => ready.descentStep_sure (under := .of U) input.valid
      (input.large numbers) P.approximates_query a (run.out fun _ _ _ _ => trivial)) ?_
  rintro _ _ ⟨rfl | rel, out⟩
  exacts [.pure quiet .pure (.inl ⟨rfl, out.2.1⟩), .pure quiet .pure (.inr (.inr rel))]

end QL.P01
