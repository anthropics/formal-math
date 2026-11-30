/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Basic
import QL.Quantum.Stages.Rules.Family
import QL.Quantum.Registers.Raw

/-! # A term is unfolded with a short stack -/

public section

namespace QL

/-- A term; whether it is to be inverted, and whether it is a part of a term that is inverted; by how many tapes it is
moved up and by how many cells to the right. -/
abbrev Frame : Type := Tm × (Bool × Bool) × UnaryNumber × ℕ

namespace Tm

/-- The program and the argument that give the term by which a call is replaced. -/
@[expose] def job : Tm → BinaryTree × BinaryTree
  | call c x => (c, c ⫶ x)
  | t => (.id, enc t)

/-- What replaces the top of the stack; `r` is the result of the call. -/
@[expose] def push (r : Tm) : Frame → List Frame
  | (seq s t, rev, u) => bif rev.1 then [(t, rev, u), (s, rev, u)] else [(s, rev, u), (t, rev, u)]
  | (adj t, rev, u) => [(t, (!rev.1, true), u)]
  | (lift s t, rev, u) => [(t, rev, ⟨s.1.n + u.1.n⟩, u.2 + s.2)]
  | (call .., rev, u) => [(r, rev, u)]
  | _ => []

/-- The step that the top of the stack spells. -/
@[expose] def emit : Frame → Option Ins
  | (gates C, rev, u) => some (.gates ((bif rev.1 then C.adj else C).on (Wire.tapes (· + u.1.n))))
  | (swap z, _, u) => some (.swap (z.map (u.2 + ·)) (u.1.n + 1))
  | (move fwd, rev, _) => some (.move (fwd ^^ rev.1))
  | (observe, rev, _) => some (bif rev.1 || rev.2 then .move !rev.1 else .observe)
  | _ => none

/-- The gates lie on the first `v` places of the first `u` local tapes. -/
@[expose] def Low (u v : ℕ) : Tm → Prop
  | gates C => ∀ w ∈ C.wires, w.tape < u ∧ w.pos < v
  | _ => True

/-- The stack is short: a term has at most `b` bits, all have at most `W` bits, none is moved up by more than `u` nor
to the right by more than `O`. -/
@[expose] def Short (b W u O : ℕ) (st : List Frame) : Prop :=
  (st.map fun f => leafCount f.1).sum ≤ W ∧ ∀ f ∈ st, leafCount f.1 ≤ b ∧ f.2.2.1.n ≤ u ∧ f.2.2.2 ≤ O

/-- From one stack to another, and the steps spelled on the way. -/
inductive Walk (τ b v W u O : ℕ) : List Frame → List (Option Ins) → List Frame → Prop
  | refl {st} : Walk τ b v W u O st [] st
  | step {f st r o st'} : Short b W u O (f :: st) → f.1.Low u v → Eval f.1.job.1 f.1.job.2 (enc r) (τ + 1) →
      leafCount r ≤ b → Walk τ b v W u O (push r f ++ st) o st' → Walk τ b v W u O (f :: st) (emit f :: o) st'

theorem Walk.trans {τ b v W u O s o t o' t'} (h : Walk τ b v W u O s o t) (h' : Walk τ b v W u O t o' t') :
    Walk τ b v W u O s (o ++ o') t' := by
  induction h with
  | refl => exact h'
  | step a w e r _ ih => exact .step a w e r (ih h')

end Tm

namespace Ins

/-- The second step does what the first does, with no other foreign gates. -/
@[expose] def Like [Extra] : Ins → Ins → Prop
  | gates C, gates C' => (∀ al, C.WF (al := al) → C'.WF (al := al) ∧ C.act = C'.act) ∧
      ∀ w ∈ C'.flatMap Gate.targets, w ∈ C.flatMap Gate.targets
  | i, i' => i = i'

/-- The gates lie at positions below `b`. -/
@[expose] def Narrow (b : ℕ) : Ins → Prop
  | gates C => ∀ w ∈ C.wires, w.pos < b
  | _ => True

/-- The list `o` spells `l`, with pauses. -/
inductive Spelled [Extra] (b : ℕ) : List Ins → List (Option Ins) → Prop
  | nil : Spelled b [] []
  | skip {l o} : Spelled b l o → Spelled b l (none :: o)
  | cons {i i' l o} : Like i i' → Narrow b i' → Spelled b l o → Spelled b (i :: l) (some i' :: o)

theorem _root_.QL.Circ.mem_targets_adj {ι : Type} {C : Circ ι} {w} :
    w ∈ C.adj.flatMap Gate.targets ↔ w ∈ C.flatMap Gate.targets := by
  have one (γ : Gate ι) : γ.inv.flatMap Gate.targets = γ.targets := by cases γ <;> simp [Gate.inv, Gate.targets]
  simp only [Circ.adj, List.flatMap_assoc, one, List.mem_flatMap, List.mem_reverse]

theorem Like.refl [Extra] (i : Ins) : i.Like i := by cases i <;> simp [Like]

theorem Like.trans [Extra] {i j k : Ins} (h : i.Like j) (h' : j.Like k) : i.Like k := by
  cases i <;> cases j <;> cases k <;> simp_all [Like, -List.mem_flatMap]

private theorem wf_of_adj {C : Circ Wire} {al : Allowed} (h : C.adj.WF (al := al)) :
    C.WF (al := ⟨fun f b => al.ok f (!b)⟩) := fun g hg => by
  have inverse : Circ.WF g.inv := fun g' hg' => h g' (List.mem_flatMap.2 ⟨g, List.mem_reverse.2 hg, hg'⟩)
  cases g
  all_goals exact inverse _ (.head _)

/-- The step without a measurement. -/
private def plain : Ins → Ins
  | observe => move true
  | i => i

private theorem plain_inv (i : Ins) : i.inv.plain = i.inv := by cases i <;> rfl

private theorem like_mute [Extra] (i : Ins) : i.mute.Like i.plain := by
  cases i with
  | gates C =>
    exact ⟨fun _ h => ⟨(wf_of_adj (wf_of_adj h)).le (by simp), C.act_adj_adj⟩,
      fun _ h => Circ.mem_targets_adj.2 (Circ.mem_targets_adj.2 h)⟩
  | _ => simp [mute, inv, plain, Like]

theorem Spelled.append [Extra] {b l o l' o'} (h : Spelled b l o) (h' : Spelled b l' o') :
    Spelled b (l ++ l') (o ++ o') := by
  induction h with
  | nil => exact h'
  | skip _ ih => exact .skip ih
  | cons a n _ ih => exact .cons a n ih

private theorem Spelled.mute [Extra] {b} {l : List Ins} {o} (h : Spelled b (l.map plain) o) :
    Spelled b (l.map mute) o := by
  generalize e : l.map plain = l' at h
  induction h generalizing l with
  | nil => exact List.map_eq_nil_iff.1 e ▸ .nil
  | skip _ ih => exact .skip (ih e)
  | cons a n _ ih =>
    obtain ⟨i, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e
    exact .cons ((like_mute i).trans a) n (ih rfl)

private theorem lift_inv (u o : ℕ) (i : Ins) : lift u o i.inv = (lift u o i).inv := by
  cases i <;> simp [onto, inv, Circ.adj_on]

/-- The steps moved by `u` tapes and `o` cells, inverted if `rev` holds, else without measurements if `under` holds. -/
private def turn (rev under : Bool) (u o : ℕ) (l : List Ins) : List Ins :=
  bif rev then adj (l.map (lift u o)) else bif under then (l.map (lift u o)).map plain else l.map (lift u o)

end Ins

namespace Tm

private theorem mem_wires {C : Circ Wire} {rev : Bool} {u v : ℕ} {w : Wire} (low : ∀ w ∈ C.wires, w.pos < v)
    (h : w ∈ ((bif rev then C.adj else C).on (Wire.tapes (· + u))).wires) : w.pos < v := by
  rw [Circ.wires_on] at h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
  cases rev
  exacts [low w hw, low w (Circ.mem_wires_adj hw)]

/-- One more frame on the stack. -/
private theorem more {b W U O : ℕ} {t : Tm} {rev u a st x y z} (ht : leafCount t ≤ b) (hs : Short b W U O st)
    (hl : (st.map fun f => leafCount f.1).sum + leafCount t + x ≤ W) (hu : u + y ≤ U) (ha : a + z ≤ O) :
    Short b W U O ((t, rev, ⟨u⟩, a) :: st) :=
  ⟨by simp only [List.map_cons, List.sum_cons]; omega,
    List.forall_mem_cons.2 ⟨⟨ht, le_of_add_le_left hu, le_of_add_le_left ha⟩, hs.2⟩⟩

/-- The term is unfolded on top of the stack `st`. -/
private theorem Unf.walk_onto [Extra] {τ b v W U O d x y t l n} (h : Unf τ b v d x y t l n) {rev under u a st}
    (ht : leafCount t ≤ b) (hs : Short b W U O st) (hl : (st.map fun f => leafCount f.1).sum + leafCount t + x ≤ W)
    (hu : u + y ≤ U) (ha : a + (leafCount t + d * b) * 2 ^ v ≤ O) :
    ∃ o, Walk τ b v W U O ((t, (rev, under), ⟨u⟩, a) :: st) o st ∧ Ins.Spelled v (Ins.turn rev under u a l) o ∧
      o.length ≤ n ∧ o.length ≤ leafCount t * (b + 1) ^ d := by
  have self {t : Tm} : Eval .id (enc t) (enc t) (τ + 1) := Eval.id.mono (Nat.le_add_left ..)
  have one (t : Tm) (d) : 1 ≤ leafCount t * (b + 1) ^ d := Nat.mul_pos (enc t).size_pos (by positivity)
  have near {a m m'} (le : m ≤ m') (d) : a + (m + d * b) * 2 ^ v ≤ a + (m' + d * b) * 2 ^ v := by gcongr
  induction h generalizing rev under u a st with
  | @gates _ _ _ C _ low =>
    refine ⟨_, .step (more ht hs hl hu ha) (fun w hw => (low w hw).imp_left (by omega)) self ht .refl, ?_, by simp,
      one ..⟩
    have n : Ins.Narrow v (.gates ((bif rev then C.adj else C).on (Wire.tapes (· + u)))) := fun w hw =>
      mem_wires (fun w hw => (low w hw).2) hw
    cases rev
    · cases under <;> exact .cons (.refl _) n .nil
    · exact .cons (Ins.lift_inv u a (.gates C) ▸ .refl _) n .nil
  | swap =>
    refine ⟨_, .step (more ht hs hl hu ha) trivial self ht .refl, ?_, by simp, one ..⟩
    cases rev <;> cases under <;> exact .cons (congrArg _ (Nat.add_comm ..)) trivial .nil
  | move | observe =>
    refine ⟨_, .step (more ht hs hl hu ha) trivial self ht .refl, ?_, by simp, one ..⟩
    cases rev <;> cases under <;> exact .cons (by simp [Ins.Like, Ins.onto, Ins.inv, Ins.plain]) trivial .nil
  | @seq d x _ s t _ _ _ _ _ _ ih ih' =>
    have e : leafCount (Tm.seq s t) = 4 + (leafCount s + leafCount t) := rfl
    have : 0 < (b + 1) ^ d := by positivity
    have left := (near (show leafCount s ≤ leafCount (s.seq t) by omega) d).trans ha
    have right := (near (show leafCount t ≤ leafCount (s.seq t) by omega) d).trans ha
    cases rev
    · obtain ⟨o', w', s', n', c'⟩ := ih' (rev := false) (under := under) (u := u) (by omega) hs (by omega) hu right
      obtain ⟨o, w, s, n, c⟩ := ih (rev := false) (under := under) (u := u) (by omega)
        (more (t := t) (rev := (false, under)) (x := x) (by omega) hs (by omega) hu ha) (by simp; omega) hu left
      refine ⟨_, .step (more ht hs hl hu ha) trivial self ht (w.trans w'), .skip ?_, by simp; omega,
        by simp only [e, List.length_cons, List.length_append, add_mul]; omega⟩
      cases under <;> simpa [Ins.turn] using s.append s'
    · obtain ⟨o, w, s₁, n, c⟩ := ih (rev := true) (under := under) (u := u) (by omega) hs (by omega) hu left
      obtain ⟨o', w', s', n', c'⟩ := ih' (rev := true) (under := under) (u := u) (by omega)
        (more (t := s) (rev := (true, under)) (x := x) (by omega) hs (by omega) hu ha) (by simp; omega) hu right
      refine ⟨_, .step (more ht hs hl hu ha) trivial self ht (w'.trans w), .skip ?_, by simp; omega,
        by simp only [e, List.length_cons, List.length_append, add_mul]; omega⟩
      simpa [Ins.turn, Ins.adj] using s'.append s₁
  | @adj d _ _ t l _ _ ih =>
    have e : leafCount (Tm.adj t) = 5 + leafCount t := rfl
    have : 0 < (b + 1) ^ d := by positivity
    obtain ⟨o, w, s, n, c⟩ := ih (rev := !rev) (under := true) (u := u) (by omega) hs (by omega) hu
      ((near (Nat.le_add_left ..) d).trans ha)
    refine ⟨_, .step (more ht hs hl hu ha) trivial self ht w, .skip ?_, by simpa,
      by simp only [e, List.length_cons, add_mul]; omega⟩
    cases rev
    · cases under <;> simpa [Ins.turn, Ins.adj, Function.comp_def, Ins.lift_inv, Ins.plain_inv] using s
    · simpa [Ins.turn, Ins.adj, Function.comp_def, Ins.lift_inv, Ins.mute] using s.mute
  | @lift d _ _ k z t l _ _ far ih =>
    have e : leafCount (Tm.lift (⟨k⟩, z) t) = 6 + (leafCount (UnaryNumber.mk k) + leafCount z + leafCount t) := rfl
    have : 0 < (b + 1) ^ d := by positivity
    obtain ⟨o, w, s, n, c⟩ := ih (rev := rev) (under := under) (u := k + u) (a := a + z) (by omega) hs (by omega)
      (by omega) (by rw [e] at ha; simp only [add_mul] at ha ⊢; omega)
    refine ⟨_, .step (more ht hs hl hu ha) trivial self ht w, .skip ?_, by simpa,
      by simp only [e, List.length_cons, add_mul]; omega⟩
    simpa [Ins.turn, Function.comp_def, Ins.lift_lift] using s
  | @call d _ _ _ c x t _ _ ev le room _ ih =>
    obtain ⟨o, w, s, n, c'⟩ := ih (rev := rev) (under := under) (u := u) le hs (by omega) hu
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega)) a).trans ha)
    refine ⟨_, .step (more ht hs hl hu ha) trivial (ev.mono τ.le_succ) le w, .skip s, by simpa, ?_⟩
    have : 0 < (b + 1) ^ d := by positivity
    have := Nat.mul_le_mul_right ((b + 1) ^ d) le
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (enc (Tm.call c x)).size_pos)
    rw [pow_succ', add_mul, List.length_cons]; omega

/-- The stack machine unfolds a term. -/
theorem Unf.walk [Extra] {τ b v d x u t l n} (h : Unf τ b v d x u t l n) (ht : leafCount t ≤ b) :
    ∃ o, Walk τ b v (b + x) u (2 ^ (((d + 1) * b).size + v)) [(t, (false, false), ⟨0⟩, 0)] o [] ∧
      Ins.Spelled v l o ∧ o.length ≤ n ∧ o.length ≤ 2 ^ ((b + 1).size * (d + 1)) := by
  have far : leafCount t + d * b ≤ 2 ^ ((d + 1) * b).size :=
    le_trans (by rw [Nat.succ_mul]; omega) (Nat.lt_size_self _).le
  obtain ⟨o, w, s, a, c⟩ := h.walk_onto (W := b + x) (U := u) (rev := false) (under := false) (u := 0) (a := 0)
    (O := 2 ^ (((d + 1) * b).size + v)) (st := []) ht ⟨Nat.zero_le _, nofun⟩ (by simpa) (by simp)
    ((Nat.zero_add _).trans_le ((Nat.mul_le_mul_right _ far).trans_eq (pow_add ..).symm))
  refine ⟨o, w, by simpa [Ins.turn] using s, a, c.trans ?_⟩
  calc _ ≤ (b + 1) * (b + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (2 ^ (b + 1).size) ^ (d + 1) := pow_succ' (b + 1) d ▸ Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = _ := (pow_mul ..).symm

end Tm

end QL
