/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Unfold
import QL.Comb.Fun
import QL.Comb.List.Basic
public import QL.Quantum.Stages.Rules.Ext

/-! # The steps of a term as gates on cells of bounded width -/

public section

namespace QL

open QL.BinaryTree

attribute [local instance] Sockets.allowed

/-- The first `b` positions of all cells. -/
abbrev Slot (b : ℕ) : Type := (Zone × ℕ) × Fin b

namespace Slot

variable {b : ℕ}

/-- The wire. -/
@[expose] def site (s : Slot b) : Site := (s.1, s.2)

theorem site_injective : (site (b := b)).Injective := fun ⟨_, _⟩ ⟨_, _⟩ e => by simpa [site, Fin.ext_iff] using e

theorem narrow_iff (y : Site → Bool) :
    Function.extend (site (b := b)) (y ∘ site) (fun _ => false) = y ↔ ∀ c k, b ≤ k → y (c, k) = false := by
  rw [site_injective.extend_eq_iff]
  refine ⟨fun h c k hk => (h.2 _ fun s e => by cases e; exact s.2.2.not_ge hk).symm, fun h => ⟨rfl, fun s hs => ?_⟩⟩
  exact (h _ _ (not_lt.1 fun hk => hs (s.1, ⟨s.2, hk⟩) rfl)).symm

/-- All wires of a cell. -/
@[expose] def row (c : Zone × ℕ) : List (Slot b) := (List.finRange b).map (c, ·)

/-- One cell is added to another. -/
@[expose] def add (c c' : Zone × ℕ) : Gate (Slot b) := .xor .id 1 (row c) (row c')

theorem wf_add [Extra] [Sockets] {c c' : Zone × ℕ} (h : c ≠ c') : (add (b := b) c c').WF :=
  ⟨(List.nodup_finRange b).map fun _ _ e => congrArg Prod.snd e, by simp [row, List.disjoint_left, h.symm]⟩

theorem act_add [Extra] (c c' : Zone × ℕ) (ψ : Amp (Slot b)) (y : Slot b → Bool) :
    (add c c').act ψ y = ψ fun s => y s ^^ (decide (s.1 = c') && y (c, s.2)) := by
  rw [add, Gate.act_xor]
  refine congrArg ψ (funext fun ⟨a, k⟩ => ?_)
  rw [Gate.flip, Eval.id.answer_eq, unbits_bits]
  by_cases h : a = c'
  · subst h
    rw [row, row, List.idxOf_map (Prod.mk_right_injective a)]; simp
  · simp [row, h, Ne.symm h]

end Slot

namespace Ins

variable {b : ℕ}

/-- The gates of a step. -/
@[expose] def circ (b : ℕ) [NeZero b] : Ins → ℕ → Circ (Slot b)
  | gates C, _ => C.on fun w => ((.loc, w.tape), .ofNat b w.pos)
  | swap z t, x => [Slot.add (.loc, t) (cell x z), Slot.add (cell x z) (.loc, t), Slot.add (.loc, t) (cell x z)]
  | move _, _ => []
  | observe, x => [.probe (Slot.row (.trash, x))]

/-- The first `b` wires of a cell. -/
@[expose] def row (b : ℕ) (c : Cell) : List Site := (List.range b).map (c, ·)

/-- The same gates on the sites. -/
@[expose] def spelt (b : ℕ) : Option Ins → ℕ → Circ Site
  | some (gates C), _ => C.on Wire.loc
  | some (swap z t), x =>
    let A := row b (.loc, t); let B := row b (cell x z)
    [.xor .id 1 A B, .xor .id 1 B A, .xor .id 1 A B]
  | some observe, x => [.probe (row b (.trash, x))]
  | _, _ => []

/-- A step or a pause, the head, and the number of trash cells that have been visited. -/
abbrev At : Type := Option Ins × ℕ × ℕ

/-- The head after a step or a pause. -/
@[expose] def after (o : Option Ins) (x : ℕ) : ℕ := o.elim x (·.next x)

/-- The steps with the places at which they are taken. -/
@[expose] def track : List (Option Ins) → (x top : ℕ) → List At
  | [], _, _ => []
  | o :: l, x, top => (o, x, top) :: track l (after o x) (max top (x + 1))

/-- The gates of a step, after a gate on no qubit, so that a move is an operation. -/
@[expose] def At.circ (b : ℕ) [NeZero b] (a : At) : Circ (Slot b) := .probe [] :: a.1.elim [] (Ins.circ b · a.2.1)

/-- The step uses `u` local tapes. -/
@[expose] def UsesTapes (u : ℕ) : Option Ins → Prop
  | some (gates C) => ∀ w ∈ C.wires, w.tape < u
  | some (swap _ t) => t < u
  | _ => True

/-- The head lies among the last `W` cells that have been visited, or on the next one. -/
@[expose] def Tidy (W : ℕ) : List (Option Ins) → (x top : ℕ) → Prop
  | [], _, _ => True
  | o :: l, x, top => (x ≤ top ∧ max top (x + 1) ≤ x + W) ∧ Tidy W l (after o x) (max top (x + 1))

theorem length_track (o x top) : (track o x top).length = o.length := by
  induction o generalizing x top <;> simp [track, *]

/-- The head and the number of visited cells after the steps. -/
@[expose] def reached (o : List (Option Ins)) (p : ℕ × ℕ) : ℕ × ℕ :=
  o.foldl (fun p i => (after i p.1, max p.2 (p.1 + 1))) p

theorem track_append (o o' x top) :
    track (o ++ o') x top = track o x top ++ track o' (reached o (x, top)).1 (reached o (x, top)).2 := by
  induction o generalizing x top with
  | nil => rfl
  | cons i o ih => exact congrArg (_ :: ·) (ih ..)

theorem after_le (o x) : after o x ≤ x + 1 := by
  rcases o with _ | _ | _ | ⟨_ | _⟩ | _ <;> simp only [after, next, Option.elim, _root_.cond] <;> omega

theorem reached_le (o p) : (reached o p).1 ≤ max p.1 p.2 + o.length ∧ (reached o p).2 ≤ max p.1 p.2 + o.length := by
  induction o generalizing p with
  | nil => exact ⟨le_max_left .., le_max_right ..⟩
  | cons i o ih =>
    have := after_le i p.1
    have := ih (after i p.1, max p.2 (p.1 + 1))
    simp only [reached, List.foldl_cons, List.length_cons] at *
    omega

private theorem cell_ne (x z t) : (Zone.loc, t) ≠ cell x z := by cases z <;> simp [cell]

theorem Like.next_eq [Extra] {i i' : Ins} (h : i.Like i') : i'.next = i.next := by
  cases i <;> cases i' <;> first | rfl | cases h <;> rfl

private theorem Like.inside [Extra] [Sockets] {i i' : Ins} (h : i.Like i') {e x} (hi : i.Inside e x) :
    i'.Inside e x ∧ Op.ops.act (i.op x) = Op.ops.act (i'.op x) := by
  cases i <;> cases i' <;> try (cases h <;> exact ⟨hi, rfl⟩)
  refine ⟨(h.1 _ hi).1, LinearMap.ext fun ψ => funext fun y => ?_⟩
  simp [op, Op.ops, Circ.act_on Wire.loc_injective, (h.1 _ hi).2]

theorem Spelled.tidy [Extra] {l o} (h : Spelled b l o) {D lo top top' x : ℕ} (above : Above D l x lo top)
    (hs : x ≤ top' ∧ top' ≤ max top x + 1) : Tidy (D + 2) o x top' := by
  induction h generalizing x lo top top' with
  | nil => trivial
  | @skip l _ _ ih =>
    have now : top ≤ x + D := by cases l; exacts [above.2, above.1.2]
    exact ⟨by omega, ih above (by simp only [after, Option.elim]; omega)⟩
  | @cons i i' l _ a n _ ih =>
    have now := above.1.2
    have := after_le (some i') x
    refine ⟨by omega, ih (x := i'.next x) (a.next_eq ▸ above.2) ?_⟩
    simp only [after, Option.elim] at this
    omega

/-- The wires of the steps. -/
theorem Spelled.wires [Extra] [Sockets] {l o} (h : Spelled b l o) {e u x : ℕ} (k : Keeps e l x)
    (low : ∀ i ∈ o, UsesTapes u i) (top) :
    ∀ a ∈ track o x top, ∀ w ∈ (spelt b a.1 a.2.1).wires, w.2 < b ∧
      (w.1.1 = .loc ∧ w.1.2 < u ∨ w.1.1 = .work ∧ w.1.2 < e ∨ w.1 = (.trash, a.2.1)) := by
  induction h generalizing x top with
  | nil => nofun
  | skip _ ih => exact List.forall_mem_cons.2 ⟨nofun, ih k (fun i hi => low i (.tail _ hi)) _⟩
  | @cons _ i' _ _ a n _ ih =>
    refine List.forall_mem_cons.2 ⟨fun w hw => ?_,
      ih (x := i'.next x) (a.next_eq ▸ k.2) (fun i hi => low i (.tail _ hi)) _⟩
    have inside := (a.inside k.1).1
    have below := low _ (.head _)
    rcases i' with C | ⟨_ | c, t⟩ | _ | _
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (Circ.wires_on .. ▸ hw)
      exact ⟨n v hv, .inl ⟨rfl, below v hv⟩⟩
    all_goals simp [spelt, Circ.wires, Gate.wires, Gate.probe, row, cell, UsesTapes, Inside] at hw below inside <;>
      grind

variable [NeZero b]

private theorem wf_circ [Extra] [Sockets] {i : Ins} {e x} (hi : i.Inside e x) (n : i.Narrow b) : (i.circ b x).WF := by
  cases i with
  | gates C =>
    refine Circ.WF.on_of_wires hi (e := fun s => ⟨s.1.2, s.2⟩) fun w hw => ?_
    simp [Fin.ofNat, Nat.mod_eq_of_lt (n w hw)]
  | swap z t => simp [circ, Slot.wf_add (cell_ne x z t), Slot.wf_add (cell_ne x z t).symm]
  | move => exact Circ.wf_nil
  | observe => exact List.forall_mem_singleton.2 (Gate.wf_probe _)

private theorem act_ext [Extra] {i : Ins} (n : i.Narrow b) (x) (ψ : Amp (Slot b)) :
    Op.ops.act (i.op x) (Amp.ext Slot.site ψ) = Amp.ext Slot.site ((i.circ b x).act ψ) := by
  cases i with
  | gates C =>
    change (C.on Wire.loc).act _ = _
    rw [Amp.ext, ← Circ.act_on_push Slot.site_injective, circ, Circ.on_on, Circ.on_congr fun w hw => ?_]
    simp [Fin.ofNat, Nat.mod_eq_of_lt (n w hw), Slot.site, Wire.loc]
  | swap z t =>
    funext y
    have ne := cell_ne x z t
    generalize hc : cell x z = c at ne
    have e : (y ∘ Prod.map (Equiv.swap (.loc, t) c) _root_.id) ∘ Slot.site =
      (y ∘ Slot.site (b := b)) ∘ Prod.map (Equiv.swap (.loc, t) c) _root_.id := rfl
    classical
    change Amp.ext Slot.site ψ (y ∘ Prod.map (Equiv.swap (.loc, t) (cell x z)) _root_.id) = _
    rw [Amp.ext_apply Slot.site_injective, Amp.ext_apply Slot.site_injective, Slot.narrow_iff, Slot.narrow_iff]
    simp only [circ, hc, e, Circ.act_cons, Circ.act_nil, Slot.act_add]
    refine if_congr ⟨fun h c' k hk => by simpa using h (Equiv.swap (.loc, t) c c') k hk, fun h _ k hk => h _ k hk⟩
      (congrArg ψ (funext fun ⟨a, k⟩ => ?_)) rfl
    by_cases h₁ : a = (.loc, t)
    · simp [h₁, ne, Bool.xor_left_comm]
    · by_cases h₂ : a = c
      · simp [h₂, ne, ne.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  | move => rfl
  | observe => exact congrArg (Amp.ext Slot.site) (Gate.act_probe _ ψ).symm

private theorem circ_on {i : Ins} (n : i.Narrow b) (x : ℕ) : (i.circ b x).on Slot.site = spelt b (some i) x := by
  have row c : (Slot.row (b := b) c).map Slot.site = row b c := by
    simp [Slot.row, row, ← List.map_coe_finRange_eq_range, Slot.site]
  rcases i with C | ⟨z, t⟩ | _ | _
  · rw [spelt, circ, Circ.on_on]
    exact Circ.on_congr fun w hw => by simp [Slot.site, Wire.loc, Fin.ofNat, Nat.mod_eq_of_lt (n w hw)]
  · simp only [spelt, circ, Circ.on, List.map_cons, List.map_nil, Gate.map, Slot.add, row]
  · rfl
  exact congrArg ([Gate.probe ·]) (row _)

/-- The gates do what the steps do. -/
theorem Spelled.unroll [Extra] [Sockets] {l o} (h : Spelled b l o) {e x} (k : Keeps e l x) (top) :
    (∀ a ∈ track o x top, (a.circ b).WF ∧ (a.circ b).on Slot.site = .probe [] :: spelt b a.1 a.2.1) ∧
      ∀ ψ, run l x (.ext Slot.site ψ) = .ext Slot.site (Circ.act ((track o x top).flatMap (At.circ b)) ψ) := by
  have pad {C : Circ (Slot b)} (wf : C.WF) : Circ.WF (.probe [] :: C) := List.forall_mem_cons.2 ⟨Gate.wf_probe _, wf⟩
  induction h generalizing x top with
  | nil => exact ⟨nofun, fun _ => rfl⟩
  | skip _ ih =>
    exact (ih k _).imp (List.forall_mem_cons.2 ⟨⟨pad Circ.wf_nil, rfl⟩, ·⟩) fun h ψ => (h ψ).trans (by
      simp [track, At.circ, Gate.act_probe, after])
  | @cons i i' _ _ a n _ ih =>
    obtain ⟨w, h⟩ := ih (a.next_eq ▸ k.2) (max top (x + 1))
    obtain ⟨ins, eq⟩ := a.inside k.1
    refine ⟨List.forall_mem_cons.2 ⟨⟨pad (wf_circ ins n), congrArg (_ :: ·) (circ_on n x)⟩, w⟩, fun ψ => ?_⟩
    refine (congrArg (run _ _) ((LinearMap.congr_fun eq _).trans (act_ext n ..))).trans ?_
    rw [← a.next_eq, h]
    simp [track, At.circ, Gate.act_probe, after, Circ.act_append]

end Ins

end QL
