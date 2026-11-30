/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowStages
import QL.P01.Boot.Params
import QL.P01.Maps.Root

/-! # The two stages and the outer iterations of the library follow those of `PaperDetails` -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Approx Procedure Alg

/-- A text that makes no call returns a value that the procedure allows. -/
theorem Refines.of_asks {S : Interface} {V : Display S Event} (quiet : Quiet V) {α α' : Type} {t : Alg S α}
    {good : α' → Prop} {R : α → α' → Prop} (asks : t.Asks ⊤ ⊥) (sure : t.Sure ⊤ fun a => ∃ a', good a' ∧ R a a')
    (free : t.Notes ⊤ Uncounted := by uncounted) : Refines (t.Shown V) (Procedure.any good) R := fun l o run => by
  obtain rfl := quiet.nil asks free run
  obtain _ | a := o
  · exact ⟨[], none, ⟨rfl, nofun⟩, rfl, .none⟩
  · obtain ⟨a', fine, rel⟩ := sure a (run.out fun _ _ _ _ => trivial)
    exact ⟨[], some a', ⟨rfl, fun _ e => Option.some.inj e ▸ fine⟩, rfl, .some rel⟩

variable {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {x : WrittenLattice (2 ^ k) δ} (codes : Codes U x)
  {𝒪 : Oracles (2 ^ k)} {η : ℚ} (ok : ParOk (2 ^ k, δ, η)) {w : ∀ g j, EvenPartition δ g j → ℝ}
  {O C G : Family (EN k) δ}

variable (U η) in
/-- The entries that are read. -/
noncomputable abbrev tabOf (C : Family (EN k) δ) : (kitOf U η).Tab (DOf (2 ^ k) δ η) := table _ U _ C

variable (U) in
/-- The chain contains `0` and `U`. -/
private def Spans (W : List (Span k δ)) (𝒲 : List U.lat.Saturated) : Prop :=
  𝒲 = W.map U.lat.saturatedCut ∧ ⊥ ∈ chainOf U.lat.saturatedCut W ∧ ⊤ ∈ chainOf U.lat.saturatedCut W

local notation "sums" => sumOf (2 ^ k) δ (MOf (2 ^ k) δ η) (Descent.Par.Θ (par k δ η))

include ok

section First

variable {V : Display (kitOf U η).descSig Event} (quiet : Quiet V)
  (descends : ∀ q forms, Refines (V.call q) (descent (thetaBasis k) x U.lat 𝒪 (par k δ η).Θ (par k δ η).a₀
    (w q.1.1 q.1.2) forms q.2.1 q.2.2.2) (Sum.LiftRel Eq fun S Y => Y = U.lat.saturatedCut S))
include quiet descends

private theorem ascentRound_refines {W 𝒲} (spans : Spans U W 𝒲) {A g i} (h0 : 0 < g) (hg : g < δ)
    (hD : 2 * (i + 1) ≤ DOf (2 ^ k) δ η) :
    Refines ((ascentStep (tabOf U η O) (tabOf U η C) ((kitOf U η).polygon W) A g i (tabOf U η G)).Shown V)
      (ascentRound (thetaBasis k) x U.lat 𝒪 (MOf (2 ^ k) δ η) (par k δ η).a₀ (par k δ η).Θ w O C
        (U.lat.polygonOf (chainOf U.lat.saturatedCut W)) A g (i + 1) G)
      (Sum.LiftRel (· = tabOf U η ·) fun S Y => Y = U.lat.saturatedCut S) := by
  let G' := Function.update G ((2 * i + 1) • ω δ g :) ((kitOf U η).product _
    ((tabOf U η G).factor ((2 * i) • ω δ g) ++ (tabOf U η O).factors (tabOf U η C) (ω δ g)))
  have filled : (tabOf U η O).fillOdd (tabOf U η C) (tabOf U η G) g i = tabOf U η G' := (table_update ..).symm
  have data := filled ▸ plain_ascentData (tabOf U η O) (tabOf U η C) (tabOf U η G) W A g i
  have piece (α : EvenPartition δ g (i + 1)) {ν} (e : ν = ⇑(nuOf g (2 * (i + 1)) α.toShape)) : ∃ f : Triple (EN k) ν,
      IsProduct (onVectors ((tabOf U η O).piece (tabOf U η C) (tabOf U η G') g (2 * (i + 1)) α.toShape)) f :=
    e ▸ ⟨_, (isProduct_iff_eq (Kit.Tab.shape_piece ..)).2 rfl⟩
  choose forms products using fun α => piece α (congrFun (shape_eq hg) α)
  refine .plain_bind quiet data (.any_bind _ ((odd_iff (U := U) (sb := sums) O C G h0 hg hD).2 rfl)
    (.any_bind _ ((even_iff (U := U) (sb := sums) O C G' h0 hg hD).2 rfl) (.any_bind forms
    (fun α => (piece_eq O C G' h0 hg hD α).symm.subst (motive := (IsProduct · _)) (products α))
    (.any_bind _ ((exponent_eq hg).symm.subst (motive := (IsPowerOfTwoNear _ <| exp ·))
      (near_iff.2 ((modelOf U ok).near W A g _ spans.2.1 spans.2.2 hg))) (.bind (descends ⟨(g, i + 1), _⟩ forms) ?_)))))
  rintro _ _ (rfl | rfl)
  exacts [.pure quiet .pure (.inl (table_update G' ((2 * (i + 1)) • ω δ g) _).symm), .pure quiet .pure (.inr rfl)]

private theorem stageRound_refines {W 𝒲} (spans : Spans U W 𝒲) {A} :
    Refines ((Approx.stageRound (MOf (2 ^ k) δ η) (tabOf U η O) (tabOf U η C) A W).Shown V)
      (stageRound (MOf (2 ^ k) δ η) (par k δ η).Θ (par k δ η).a₀ w x 𝒪 O C A 𝒲)
      (Sum.LiftRel (Spans U) fun r r' => Spans U r.1 r'.1 ∧ r.2 = tabOf U η r'.2) := by
  have first : Refines ((Approx.firstStage (MOf (2 ^ k) δ η) (tabOf U η O) (tabOf U η C) W A).Shown V)
      (firstStage (thetaBasis k) x U.lat 𝒪 (MOf (2 ^ k) δ η) (par k δ η).a₀ (par k δ η).Θ w O C 𝒲 A)
      (Sum.LiftRel (· = tabOf U η ·) fun S Y => Y = U.lat.saturatedCut S) := by
    rw [firstStage, spans.1, polygonOf_map spans.2.1 spans.2.2, ← List.map_id (List.range' 1 (δ - 1)),
      add_comm (_ / 2) 1, ← List.map_add_range']
    refine .plain_bind quiet (Kit.Plain.polygon ..) (.forEachUntil quiet (fun _ => (· = tabOf U η ·)) rfl ?_)
    rintro _ g _ _ G rows rfl
    obtain ⟨h0, hg⟩ := List.mem_range'_1.1 (rows ▸ List.mem_append_right _ List.mem_cons_self : g ∈ _)
    refine .forEachUntil quiet (fun _ => (· = tabOf U η ·)) rfl ?_
    rintro _ i _ _ G rounds rfl
    obtain ⟨above, below⟩ := List.mem_range'_1.1 (rounds ▸ List.mem_append_right _ List.mem_cons_self : i ∈ _)
    exact add_comm i 1 ▸ ascentRound_refines ok quiet descends spans h0 (by omega) (by omega)
  refine .bind first ?_
  rintro _ _ (rfl | @⟨Y, _, rfl⟩)
  · exact .pure quiet .pure (.inr ⟨spans, rfl⟩)
  have more : chainOf U.lat.saturatedCut W ⊆ chainOf U.lat.saturatedCut ((kitOf U η).adjoin Y W) := fun _ mem =>
    mem_chainOf.2 ((mem_chainOf.1 mem).imp fun _ h => ⟨(List.perm_orderedInsert ..).symm.subset (.tail _ h.1), h.2⟩)
  refine .step_mark quiet ?_ ⟨_, rfl⟩
  exact .pure quiet .pure (.inl ⟨spans.1 ▸ (map_adjoin ..).symm, more spans.2.1, more spans.2.2⟩)

end First

section Second

variable {V : Display (kitOf U η).rootSig Event} (quiet : Quiet V)
  (roots : ∀ (q : (kitOf U η).rootSig.Query) (good : Triple (EN k) q.1 → Prop),
    (∀ c, (∀ Ω, (∀ α : Path q.1 q.1, log (q.2 α.member).s ≤ Ω) → Square.IsRoot U (2 ^ k) Ω c) → good c) →
      Refines (V.call q) (𝒪.computes good) Eq)
include codes quiet roots

omit ok codes in
private theorem rootRound_refines {C' ν} (hD : 2 * ν.cols ≤ DOf (2 ^ k) δ η) :
    Refines ((rootStep (tabOf U η O) (tabOf U η C) ν (tabOf U η C')).Shown V)
      (rootRound (thetaBasis k) U.lat 𝒪 O C ν.cols C' ν) (· = tabOf U η ·) := by
  refine .step_bind quiet (.plain_bind quiet (plain_rootIn ..) (.any_bind _
    (fun α => (given_eq (U := U) (sb := sums) O C C' hD α).2 rfl) (.bind (roots _ _ fun c out Ω given => ?_) ?_)))
  · exact isSquareRoot_iff.2 (out Ω fun α => (given ⟨α.tab, α.dominant⟩).2)
  · rintro c _ rfl
    exact .pure quiet .pure (table_update ..).symm

private theorem secondStage_refines : Refines ((Approx.secondStage (tabOf U η O) (tabOf U η C) (tabOf U η G)).Shown V)
    (secondStage (thetaBasis k) x U.lat 𝒪 (MOf (2 ^ k) δ η) O C G) (· = tabOf U η ·) := by
  refine .bind (R := (· = tabOf U η ·)) (.of_asks quiet (topRows_asks _)
    ((topRows_sure _ ((modelOf U ok).mem_shapes _)).mono ?_)) ?_
  · rintro _ rfl
    refine ⟨familyOf (tabOf U η G).top, fun l ν wide le shape => ?_, (table_familyOf _).symm⟩
    obtain ⟨ν, rfl⟩ : ∃ μ : Shape δ, ⇑μ = ν := ⟨⟨ν, shape.1⟩, rfl⟩
    obtain ⟨reduced, rfl⟩ := isReducedShape_iff.1 shape
    exact ⟨_, _, codes.gram ▸ isRestriction_iff.2 rfl,
      (rows_eq G le).symm.subst (motive := (IsProduct · _)) ((isProduct_iff_eq (Kit.Tab.shape_rows ..)).2 rfl),
      (familyOf_apply _ le).trans ((ite_eq_left ⟨reduced, wide⟩).trans
        ((normal_eq ..).trans (normalization_eq ..).symm))⟩
  rintro _ C' rfl
  rw [← List.map_id (List.range' 1 (16 * _ * _ / 2)).reverse]
  refine .forEach quiet (fun _ => (· = tabOf U η ·)) rfl ?_
  rintro _ l _ _ C' rows rfl
  obtain ⟨pos, lt⟩ :=
    List.mem_range'_1.1 (List.mem_reverse.1 (rows ▸ List.mem_append_right _ List.mem_cons_self : l ∈ _))
  let shapes := (Shape.list δ (DOf (2 ^ k) δ η)).filter fun ν => ν.IsReduced ∧ ν.cols = l
  refine .any_bind (shapes.map DFunLike.coe)
    ⟨?_, fun ν => ⟨fun mem => ?_, fun shape => List.mem_map.2 ⟨⟨ν, shape.1⟩, List.mem_filter.2
      ⟨mem_list.2 (shape.2.2.trans_le (show l ≤ _ by omega)), decide_eq_true shape.2⟩, rfl⟩⟩⟩
    (.forEach (l := shapes) quiet (fun _ => (· = tabOf U η ·)) rfl ?_)
  · exact ((nodup_list ..).filter _).map DFunLike.coe_injective
  · obtain ⟨μ, listed, rfl⟩ := List.mem_map.1 mem
    exact isReducedShape_iff.2 (of_decide_eq_true (List.mem_filter.1 listed).2)
  · rintro _ ν _ _ C' listed rfl
    obtain ⟨-, rfl⟩ := of_filter_eq listed
    exact rootRound_refines quiet roots (by omega)

end Second

include codes in
/-- Construction 17.15, part 2. -/
theorem cycles_refines {V} (sees : Sees V 𝒪) {A} (I : (modelOf U ok).Inv (tabOf U η O) (tabOf U η C) (ends U) A) :
    Refines (((cycles (MOf (2 ^ k) δ η) η (tabOf U η O) (tabOf U η C) (ends U) A).subst (calls U η)).Shown V)
      (loop (outerRound (thetaBasis k) x U.lat 𝒪 η (MOf (2 ^ k) δ η) (par k δ η).a₀ (par k δ η).Θ w O) ([⊥, ⊤], A, C))
      fun r r' => r'.1 = List.map U.lat.saturatedCut r.1 ∧ r.2 = tabOf U η r'.2 := by
  let valid := Sum.elim (modelOf U ok).DescOk (modelOf U ok).RootOk
  let V' : Display ((kitOf U η).descSig ⊞ (kitOf U η).rootSig) Event :=
    ⟨fun q l o => (calls U η q).Shown V l o ∧ (valid q ∨ l = [] ∧ o = none), V.note⟩
  have quiet : Quiet V' := ⟨sees.note, fun _ => ⟨Shown.start sees.starts _, .inr ⟨rfl, rfl⟩⟩,
    fun _ _ _ call => ⟨sees.shorter call.1, .inl (call.2.resolve_right nofun)⟩⟩
  have called {q β} {p : Procedure β} {R} (start : p [] none) (h : valid q → Refines ((calls U η q).Shown V) p R) :
      Refines (V'.call q) p R := by
    rintro _ _ ⟨run, fine | ⟨rfl, rfl⟩⟩
    exacts [h fine _ _ run, ⟨[], none, start, rfl, .none⟩]
  have left {α} (t : Alg _ α) : t.inl.Shown V' = t.Shown (V'.withCalls fun q => V'.call (.inl q)) := shown_subst
  have right {α} (t : Alg _ α) : t.inr.Shown V' = t.Shown (V'.withCalls fun q => V'.call (.inr q)) := shown_subst
  refine Refines.anti (B := (cycles _ η (tabOf U η O) (tabOf U η C) (ends U) A).Shown V') ?_ fun _ _ run =>
    Shown.of_subst (D := V) (h := calls U η) rfl
      (fun q _ a call => calls_sure U ok q a (call.1.out fun _ _ _ _ => trivial))
      (fun q asked _ _ shown => ⟨shown, .inl ?_⟩) run
  swap
  · have := I.cycles_asks Const.boot_good q asked
    cases q
    exacts [this.ok, this]
  refine .loop (fun s s' => Spans U s.1 s'.1 ∧ s.2.1 = s'.2.1 ∧ s.2.2 = tabOf U η s'.2.2)
    ⟨⟨map_ends.symm, I.bot, I.top⟩, rfl, rfl⟩ ?_
  rintro ⟨W, _, _⟩ ⟨𝒲, A, C⟩ ⟨spans, rfl : _ = A, rfl : _ = tabOf U η C⟩
  rw [outerRound_eq, Approx.outerRound]
  split_ifs with test
  swap
  · rw [decide_eq_false test]
    exact .line_bind quiet not_isLine_failed (.pure quiet .pure (.inr ⟨spans.1, rfl⟩))
  rw [decide_eq_true test]
  refine .step_mark quiet ?_ rfl
  refine .bind (R := fun r r' => Spans U r.1 r'.1 ∧ r.2 = tabOf U η r'.2) ?_ ?_
  · rw [left]
    exact .loop (Spans U) spans fun _ _ spans => stageRound_refines ok
      ⟨quiet.note, fun q => quiet.call (.inl q), fun q => quiet.ends (.inl q)⟩
      (fun q forms => called (q := .inl q) (.inl ⟨⟨rfl, nofun⟩, rfl⟩)
        fun fine => .tick_bind sees.toQuiet (descent_refines codes (par_for ok) sees (input fine))) spans
  rintro ⟨W, _⟩ ⟨𝒲, G⟩ ⟨spans, rfl⟩
  refine .bind (R := (· = tabOf U η ·)) ?_ ?_
  · rw [right]
    exact secondStage_refines codes ok ⟨quiet.note, fun q => quiet.call (.inr q), fun q => quiet.ends (.inr q)⟩
      fun q _ le => called (q := .inr q) (.within (.inl ⟨⟨rfl, nofun⟩, rfl⟩)) fun fine => .tick_bind sees.toQuiet
        (sees.computes (rootCall_asks U ok fine) fun c out =>
          ⟨c, le c (Square.root_sure (rootInput fine) ok.two_le fine.1 c out), rfl⟩)
  · rintro _ C' rfl
    exact .step_bind quiet (.pure quiet .pure (.inl ⟨spans, rfl, rfl⟩))

end QL.P01
