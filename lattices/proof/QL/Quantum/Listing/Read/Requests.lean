/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.GateSets.Templates.Letters
import QL.Poly.Tactic.Reuse.Keep
import QL.Comb.List.Blocks
public import QL.Quantum.Listing.Trusted.Template

/-! # Queries are read as templates in polynomial time -/

public section

namespace QL.P03

open Crypto QL.Common QL.BinaryTree

variable {G : Type} [Gates G]

theorem length_hgates [Spelling G] {w r : ℕ} (l : List (Template.Step w r G)) :
    (l.flatMap Template.Step.hgates).length ≤ 2 * l.length :=
  (List.length_flatMap_le_mul fun s _ => by cases s <;> simp [Template.Step.hgates, Placed.length_hgates]).trans_eq
    (mul_comm ..)

section
variable [Enc G] {Γ : Ctx} {X Y : Γ.ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (Y i)] {n w r : Γ.ι → ℕ}

variable [Enc.Injective G] in
private theorem reads_step [Gates.Readable G] (hw : Poly Γ w) (hr : Poly Γ r) :
    Reads Γ fun i => Template.Step (w i) (r i) G := by
  have W := Reads.fin hw
  have R := Reads.fin hr
  refine ⟨inferInstance,
    (((Gates.Readable.placed (G := G) hw).tagged 0).or (((Reads.bool.prod (W.list.prod (W.list.prod R))).tagged 1).or
    (((R.prod W).tagged 2).or ((W.prod (R.prod R)).tagged 3)))).congr_iff fun p => ⟨?_, ?_⟩⟩
  · rintro (⟨⟨_, g⟩, e, rfl⟩ | ⟨⟨_, b, ins, outs, k⟩, e, rfl⟩ | ⟨⟨_, k, t⟩, e, rfl⟩ | ⟨⟨_, c, k, k'⟩, e, rfl⟩)
    exacts [⟨.gate g, e, trivial⟩, ⟨.call b ins outs k, e, trivial⟩, ⟨.zero k t, e, trivial⟩,
      ⟨.swap c k k', e, trivial⟩]
  · rintro ⟨_ | _ | _ | _, e, -⟩
    exacts [.inl ⟨_, e, rfl⟩, .inr (.inl ⟨_, e, rfl⟩), .inr (.inr (.inl ⟨_, e, rfl⟩)), .inr (.inr (.inr ⟨_, e, rfl⟩))]

/-- The encodings of templates are recognized. -/
theorem reads_template [Enc.Injective G] [Gates.Readable G] : Reads Γ fun _ => Template G := by
  have units (x : List Unit) : unary x.length = x := (List.eq_replicate_length.2 fun _ _ => rfl).symm
  refine Reads.of_codes (X := fun _ => Σ w r : List Unit, List (ℕ × List (Template.Step w.length r.length G)))
    (Reads.unit.list.sigma (Reads.unit.list.sigma
      (Reads.nat.prod (reads_step Poly.var.weaken.list_length Poly.var.list_length).list).list))
    (P := fun _ _ => True) (.const _)
    (fun i ⟨w, r, l⟩ _ => ⟨⟨_, _, l⟩, congrArg₂ (fun x y : List Unit => enc x ⫶ enc y ⫶ enc l) (units w) (units r)⟩) ?_
  rintro - ⟨w, r, l⟩
  obtain ⟨w, rfl⟩ : ∃ x : List Unit, x.length = w := ⟨unary w, by simp⟩
  obtain ⟨r, rfl⟩ : ∃ x : List Unit, x.length = r := ⟨unary r, by simp⟩
  exact ⟨⟨w, r, l⟩, trivial, congrArg₂ (fun x y : List Unit => enc x ⫶ enc y ⫶ enc l) (units w).symm (units r).symm⟩

variable {s : ∀ i, Template.Step (w i) (r i) G} {T : Γ.ι → Template G} {a o : Γ.ι → ℕ}

theorem poly_hgates [Spelling G] [Spelling.Polys G] (h : Poly Γ s) : Poly Γ fun i => (s i).hgates :=
  (Poly.sum_elim (f := fun _ g => g.hgates) (g := fun _ => Sum.elim (fun x => [.call x.1 x.2.1 x.2.2.1 x.2.2.2])
    (Sum.elim (fun x => [.zero x.1 x.2]) fun x => [.swap x.1 x.2.1 x.2.2])) (poly_template_view h)
    Poly.var.placed_hgates
    (by poly)).congr fun i => by cases s i <;> rfl

private theorem poly_formed (ha : Poly Γ a) (ho : Poly Γ o) (h : Poly Γ s) :
    Poly Γ fun i => (s i).Formed (a i) (o i) :=
  (Poly.sum_elim (f := fun _ _ => True) (g := fun i => Sum.elim
    (fun x => x.2.1.length = a i ∧ x.2.2.1.length = o i ∧ (x.2.1 ++ x.2.2.1).Nodup)
    (Sum.elim (fun _ => True) fun x => x.2.1 ≠ x.2.2)) (poly_template_view h) .true (by poly)).congr fun i => by
      cases s i <;> rfl

theorem poly_template_wf (ha : Poly Γ a) (ho : Poly Γ o) (h : Poly Γ T) :
    Poly Γ fun i => (T i).WellFormed (a i) (o i) := by
  refine (Poly.list_forall (P := fun i b => b.1 = 0 ∨ ∀ s ∈ b.2, s.Formed (a i) (o i)) (poly_blocks h)
    (by poly [poly_formed])).congr_iff fun i => ?_
  rw [Template.WellFormed]
  simp only [Template.steps, List.mem_flatMap, List.mem_flatten, List.mem_replicate]
  exact ⟨fun H s ⟨b, hb, l, ⟨h₀, e⟩, hs⟩ => (H b hb).resolve_left h₀ s (e ▸ hs),
    fun H b hb => or_iff_not_imp_left.2 fun h₀ s hs => H s ⟨b, hb, _, ⟨h₀, rfl⟩, hs⟩⟩

theorem poly_template_size (h : Poly Γ T) : Poly Γ fun i => (T i).size :=
  ((((Poly.const 2).nat_mul (polyU_template_w h).toPoly).nat_add (polyU_template_r h).toPoly).nat_add
    ((poly_blocks h).list_map (f := fun _ b => b.1 * b.2.length) (by poly)).nat_list_sum).congr
    fun i => by simp [Template.size, Template.steps, List.length_flatMap]

theorem poly_template_job [Spelling G] [Spelling.Polys G] (h : Poly Γ T) (hs : PBd Γ fun i => (T i).size) :
    Poly Γ fun i => (T i).job := by
  have e i : HCirc.unroll ((T i).blocks.map fun b => (b.1, b.2.flatMap Template.Step.hgates)) =
      (T i).steps.flatMap Template.Step.hgates :=
    (List.flatMap_map ..).trans
      ((List.flatMap_congr fun _ _ => Hole.flatten_replicate_flatMap ..).trans List.flatMap_assoc.symm)
  exact .hjob_mk (polyU_template_w h) (polyU_template_r h) (.hcirc_of (.congr (.hcirc_unroll
    ((poly_blocks h).list_map (f := fun _ b => (b.1, b.2.flatMap Template.Step.hgates))
      (Poly.var.fst.mk (Poly.var.snd.list_flatMap (poly_hgates .var))))
    (((PBd.const 2).mul hs).of_le fun i => (e i ▸ length_hgates _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))))
      e))

end

/-- The elementary gates of a unit are read off its template. -/
theorem poly_unit_of_template [Phase] {Γ : Ctx} {a o a' o' : Γ.ι → ℕ} {U : ∀ i, HUnit (a' i) (o' i)}
    (h : Poly Γ fun i => (U i).template) (ha : PolyU Γ a') (ho : PolyU Γ o')
    (wf : ∀ i, (U i).WF (mode := .plain) (a i) (o i)) : Poly Γ fun i => (U i).expand := by
  refine h.once ?_
  keep h
  let _ := HMode.plain
  have numbered : Poly Γ fun i => (U i).expand.job.gates := by
    refine ((poly_blocks h).list_map (f := fun _ b => (b.1, b.2.flatMap Template.Step.hgates))
      (Poly.var.fst.mk (Poly.var.snd.list_flatMap (poly_hgates .var)))).congr fun i => ?_
    refine (List.map_map ..).trans (.trans (List.map_congr_left fun b hb => ?_) (List.map_id (U i).expand.job.gates))
    refine Prod.ext rfl (?_ : (b.2.flatMap _).flatMap _ = b.2)
    refine List.flatMap_assoc.trans ((List.flatMap_congr fun g hg => ?_).trans (List.flatMap_singleton' b.2))
    exact HGate.hgates_steps ((wf i).expand.job b hb g hg) (HCirc.elem_on HUnit.elem_expand _ _ b hb g hg)
  have gates : Poly Γ fun i => (U i).expand.gates := by
    refine (numbered.hcirc_on (e := fun i => (Hole.wires (a' i) (o' i) (U i).expand.w).symm) (f := fun _ => id)
      (.hole_wires_symm ha.toPoly.weaken ho.toPoly.weaken .var) .var).congr fun i => ?_
    simp only [HUnit.job, HCirc.on_on, Equiv.symm_apply_apply, id_eq, HCirc.on_id]
  have width : PolyU Γ fun i => (U i).expand.w :=
    ((polyU_template_w h).un_sub (ha.un_add ho)).congr fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel_left ..)
  exact gates.share fun gates => .hunit_mk ha.weaken ho.weaken width.weaken (polyU_template_r h).weaken gates

section
variable {a o : ℕ} {T : Template G}

theorem cost_job_le [Spelling G] (h : T.WellFormed a o) : T.job.cost ≤ T.size * (a + o + 2) := by
  have (l : List (Template.Step T.qubits T.registerCount G)) (h : ∀ s ∈ l, s.Formed a o) :
      ((l.flatMap Template.Step.hgates).map HGate.cost).sum ≤ l.length * (a + o + 2) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      have : (s.hgates.map HGate.cost).sum ≤ a + o + 2 := by
        have := h s (by simp)
        cases s with
        | gate g => exact (g.cost_hgates).trans (Nat.le_add_left ..)
        | call => simp [Template.Step.hgates, HGate.cost, this.1, this.2.1]
        | _ => simp [Template.Step.hgates, HGate.cost]
      have := ih fun s hs => h s (by simp [hs])
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.add_mul]; omega
  have := this T.steps h
  simp only [HJob.cost, Template.job, HCirc.cost, HCirc.unroll_of, Template.size]
  nlinarith [Nat.zero_le ((2 * T.qubits + T.registerCount) * (a + o + 1))]

theorem flags_job [Spelling G] (T : Template G) : T.job.gates.flags = T.directions := by
  simp only [Template.job, HCirc.flags, HCirc.unroll_of, Template.directions]
  induction T.steps with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    cases s with
    | gate g => exact congrArg (· ++ _) (List.filterMap_eq_nil_iff.2 fun _ h =>
      HGate.flag_of_regs (g.mem_hgates h).2.1)
    | _ => rfl

theorem length_directions (T : Template G) : T.directions.length = T.calls := by
  rw [Template.directions, Template.calls, List.length_filterMap_eq_countP]
  exact congrArg (List.countP · _) (funext fun s => by cases s <;> rfl)

theorem calls_le_size (T : Template G) : T.calls ≤ T.size := List.countP_le_length.trans (Nat.le_add_left ..)

end

/-- The directions of the calls in a block. -/
private def blockDirections {w r : ℕ} (l : List (Template.Step w r G)) : List Bool :=
  l.filterMap fun | .call inv .. => some inv | _ => none

private theorem directions_eq (T : Template G) :
    T.directions = T.blocks.flatMap fun b => (List.replicate b.1 (blockDirections b.2)).flatten := by
  simp only [Template.directions, Template.steps, List.filterMap_flatMap, List.filterMap_flatten, List.map_replicate]
  exact List.flatMap_congr fun b _ => congrArg (fun f => (List.replicate b.1 (b.2.filterMap f)).flatten)
    (funext fun s => by cases s <;> rfl)

variable [Enc G] {Γ : Ctx} {T : Γ.ι → Template G} (h : Poly Γ T)

private theorem poly_blockDirections {w r : Γ.ι → ℕ} {l : ∀ i, List (Template.Step (w i) (r i) G)} (hl : Poly Γ l) :
    Poly Γ fun i => blockDirections (l i) :=
  hl.list_filterMap ((Poly.sum_elim (f := fun _ _ => none) (g := fun _ => Sum.elim (fun x => some x.1) fun _ => none)
    (poly_template_view .var) .none (by poly)).congr fun p => by cases p.2.1 <;> rfl)

include h

theorem poly_template_calls : Poly Γ fun i => (T i).calls :=
  ((poly_blocks h).list_map (f := fun _ b => b.1 * (blockDirections b.2).length)
    (Poly.var.fst.nat_mul (poly_blockDirections Poly.var.snd).list_length)).nat_list_sum.congr fun i => by
      simp [← length_directions, directions_eq, List.length_flatMap]

theorem poly_template_directions (calls : PBd Γ fun i => (T i).calls) : Poly Γ fun i => (T i).directions :=
  ((poly_blocks h).list_flatMap (.list_repeat Poly.var.fst (poly_blockDirections Poly.var.snd)
    (calls.weaken.of_le fun p => (List.sublist_flatten_of_mem (List.mem_map_of_mem
      (f := fun b : ℕ × List _ => (List.replicate b.1 (blockDirections b.2)).flatten) p.2.2)).length_le.trans_eq
      ((congrArg _ (directions_eq _).symm).trans (length_directions _))))).congr fun _ => (directions_eq _).symm

end QL.P03
