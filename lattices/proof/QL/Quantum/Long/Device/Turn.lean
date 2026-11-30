/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Heap
public import QL.Host.Rounds.Resume
public import QL.Close.Vegas.Solves
public import QL.Host.Device.Input
public import QL.Text.Alg.Records.Shown
public import QL.Quantum.Registers.Tape
import QL.Data.Sizes.Rules
import QL.Quantum.Registers.Poly
import Crypto.Words.Memory
import QL.Poly.Given.Held

/-! # The execution of a program of the tree machine on a table, one step in each round

A configuration is safe if the run from it stays within given limits. From a table that holds a safe configuration a
round makes the step of `Machine.execution`, in polynomial time. -/

public section

namespace QL.Long

open QL.BinaryTree Alg Machine Packed Function
open scoped ENNReal

variable {S : Interface} [InterfaceCode S]

/-! ## The rounds -/

/-- The value of the configuration. -/
@[expose] def valueOn (s : Packed) : BinaryTree := s.val.hd

/-- The expression `e` evaluates to the leaf on the table. -/
abbrev IsLeaf (e : TreeEx) (s : Packed) : Prop := (run e.ops s).2 = 0

/-- The operations that replace the value by the answer `a` and drop the instruction on top of the stack. -/
@[expose] def replyOps (a : BinaryTree) : List Heap.Op := [.given, .tl, .tl] ++ (TreeEx.quote a).ops ++ [.join]

/-- One step on the table: the result is returned if the stack is empty; else an instruction or a call is made. At a
marked instruction the value is recorded. -/
@[expose] noncomputable def moveOn (s : Packed) : Alg S (Option Packed ⊕ List Bool) :=
  if IsLeaf (.tl .self) s then .pure (.inr (valueOn s).unbits)
  else if IsLeaf asksEx s then (if IsLeaf markEx s then Alg.pure () else .note (parse (valueOn s).unbits)).bind fun _ =>
    .pure (.inl (some (s.step stepEx.ops)))
  else (partialInv InterfaceCode.q (valueOn s)).elim (.pure (.inl (some s))) fun q =>
    (ask q).bind fun a => .pure (.inl (some (s.step (replyOps (enc a)))))

/-- The table of the configuration in which `c` starts on `x`. -/
@[expose] def firstTable (c x : BinaryTree) : Packed := step ([], 0) (TreeEx.quote ((circ ⫶ x) ⫶ c ⫶ nil)).ops

/-- The first round lays down the table; the others are steps. -/
@[expose] noncomputable def stage (c x : BinaryTree) : Option Packed → Alg S (Option Packed ⊕ List Bool)
  | none => .pure (.inl (some (firstTable c x)))
  | some s => moveOn s

private theorem ops_reply (a : BinaryTree) : (TreeEx.cons (.quote a) (.tl (.tl .self))).ops = replyOps a := rfl

private theorem length_replyOps (a : BinaryTree) : (replyOps a).length ≤ 2 * a.size + 20 := by
  have built := TreeEx.length_ops_quote a
  simp only [replyOps, List.length_append, List.length]
  omega

/-- A round makes at most one call. -/
theorem events_stage (ans : AllowedAnswers S) (c x : BinaryTree) (s : Option Packed) :
    (stage c x s).events (.on ans) ≤ (1 : ℕ) := by
  obtain _ | s := s
  · simp [stage, events]
  rw [stage, moveOn]
  split_ifs
  · simp [events]
  · simp [events]
  · simp [events]
  cases partialInv (InterfaceCode.q (S := S)) (valueOn s)
  · simp [events]
  · change (Laws.on ans).fn 1 _ 0 ≤ _
    simp [Laws.fn]

/-! ## Safe configurations -/

/-- The queries that may be put, the results that may be returned, and bounds for the number of different subtrees of a
configuration, the size of a query, an answer, a result or a record, and the names on the table. -/
structure Confines (ans : AllowedAnswers S) : Type where
  ok : S.Query → Prop
  good : List Bool → Prop
  cells : ℕ
  extent : ℕ
  names : ℕ
  query_le : ∀ q, ok q → (InterfaceCode.q q).size ≤ extent
  answer_le : ∀ q a, ok q → ans q a → leafCount a ≤ extent
  result_le : ∀ l, good l → leafCount l ≤ extent
  ample : cells + (stepEx.ops.length + 2 * extent + 20) ≤ names

namespace Confines

variable {ans : AllowedAnswers S} (Λ : Confines ans)

/-- For `n` rounds from the value `v` and the stack `k` the run stays within the limits. -/
def SafeFor : ℕ → BinaryTree → BinaryTree → Prop
  | 0, _, _ => True
  | _ + 1, v, nil => dag (v ⫶ nil) ≤ Λ.cells ∧ ∃ l : List Bool, Λ.good l ∧ v = enc l
  | n + 1, v, c ⫶ k => dag (v ⫶ c ⫶ k) ≤ Λ.cells ∧
      if c.Own then (c.hd.hd = nil ∨ ∃ x : BinaryTree, v = enc x.prefixCode ∧ Tape.noteCost x ≤ Λ.extent) ∧
        SafeFor n (next v c k).1 (next v c k).2
      else ∃ q, v = InterfaceCode.q q ∧ Λ.ok q ∧ ∀ a, ans q a → SafeFor n (enc a) k

/-- The table holds the configuration `v ⫶ k`, from which the run stays within the limits. -/
structure Shows (s : Packed) (v k : BinaryTree) : Prop where
  holds : s.Holds Λ.names (v ⫶ k)
  safe : ∀ n, Λ.SafeFor n v k

/-- The run has not begun, or the state is a safe configuration. -/
def Live (s : Option Packed) : Prop := ∀ x ∈ s, ∃ v k, Λ.Shows x v k

variable {Λ} {n : ℕ} {v k : BinaryTree} {s : Packed}

private theorem SafeFor.pred (h : Λ.SafeFor (n + 1) v k) : Λ.SafeFor n v k := by
  induction n generalizing v k with
  | zero => trivial
  | succ n ih =>
    cases k with
    | nil => exact h
    | cons c k =>
      obtain ⟨small, rest⟩ := h
      refine ⟨small, ?_⟩
      split_ifs at rest ⊢
      · exact ⟨rest.1, ih rest.2⟩
      · obtain ⟨q, query, ok, after⟩ := rest
        exact ⟨q, query, ok, fun a ha => ih (after a ha)⟩

variable (Λ) in
/-- The valuation that is `⊤` on the unsafe configurations and `0` on the safe ones. -/
private noncomputable def danger : Tape.World Unit where
  T n v k _ _ := ⨆ _ : ¬Λ.SafeFor n v k, ⊤
  τ := 0
  cap := Λ.cells
  most := Λ.extent
  marking := .unseen
  zero := by simp [SafeFor]
  mono n v k _ _ := iSup_le fun risky => le_iSup_of_le (mt SafeFor.pred risky) le_rfl
  step n v c k _ _ silent plain small := le_add_left <| iSup_le fun risky =>
    le_iSup_of_le (fun after => risky ⟨mod_cast small, by rw [ite_eq_left silent]; exact ⟨.inl plain, after⟩⟩) le_rfl
  note n v k _ _ small cheap := le_add_left <| iSup_le fun risky => le_iSup_of_le (fun after => risky
    ⟨Nat.cast_le.1 (le_self_add.trans small), by
      rw [ite_eq_left (by decide)]
      exact ⟨.inr ⟨v, rfl, Nat.cast_le.1 cheap⟩, after⟩⟩) le_rfl

private theorem danger_eq_zero {σ} : Λ.danger.T n v k σ () = 0 ↔ Λ.SafeFor n v k := by simp [danger]

/-- A call that is allowed is unsafe only if one of its answers is. -/
private theorem danger_call (q : S.Query) (n k σ) (room : dag (InterfaceCode.q q ⫶ circ ⫶ k) ≤ Λ.danger.cap) :
    Λ.danger.T n (InterfaceCode.q q) (circ ⫶ k) σ () ≤
      ((Laws.on ans).fn 0).restrict Λ.ok q fun a => Λ.danger.T n (enc a) k σ () := by
  refine le_iInf fun ok => iSup_le fun risky => ?_
  obtain ⟨a, ha, risky'⟩ : ∃ a, ans q a ∧ ¬Λ.SafeFor n (enc a) k := by
    by_contra! after
    cases n with
    | zero => exact risky trivial
    | succ n =>
      refine risky ⟨Nat.cast_le.1 room, ?_⟩
      rw [ite_eq_right circ_op]
      exact ⟨q, rfl, ok, fun a ha => (after a ha).pred⟩
  exact le_trans (by simp [danger, risky']) (Laws.le_fn_on (a := a) ha)

/-- A code that carries out an algorithm in little space starts from a safe configuration. -/
private theorem safeFor_start {c x : BinaryTree} {t : Alg S (List Bool)} {K Z : ℕ} (sim : SimZ ans c x t K Z)
    (asks : t.Asks ans Λ.ok) (sure : t.Sure ans fun l => Λ.good l ∧ leafCount l + 2 ≤ Λ.cells)
    (room : dag ((circ ⫶ x) ⫶ c ⫶ nil) + 16 * Z ≤ Λ.cells) (records : 16 * Z ≤ Λ.extent) (n) :
    Λ.SafeFor n (circ ⫶ x) (c ⫶ nil) := by
  have good : ((Laws.on ans).fn 0).Good ans := good_on ans 0
  have free : Λ.danger.τ = 0 := rfl
  have unpriced (E : Fn S) : E.price 0 = E := funext₂ fun _ _ => zero_add _
  have ends l (o : t.Out ans l) : Λ.SafeFor n (enc l) nil := by
    cases n with
    | zero => trivial
    | succ n => exact ⟨(dag_le_size _).trans (sure l o).2, l, (sure l o).1, rfl⟩
  rw [← danger_eq_zero (σ := .nil), ← nonpos_iff_eq_zero]
  calc Λ.danger.T n (circ ⫶ x) (c ⫶ nil) .nil ()
      ≤ t.wp (((Laws.on ans).fn 0).restrict Λ.ok) 0 fun l => Λ.danger.T n (enc l) nil .nil () := by
        simpa [free, unpriced] using (SimY.run sim (W := Λ.danger) (ρ := 0) (good.restrict Λ.ok).toT le_rfl
          (fun q n k σ _ r => danger_call q n k σ r.fits) n nil .nil ()
          ⟨Nat.cast_le.2 room, Nat.cast_le.2 records, nofun⟩).trans_eq
            (congrArg _ (wp_toT ((((Laws.on ans).fn 0).restrict Λ.ok).price (K * Λ.danger.τ)) _))
    _ ≤ t.wp ((Laws.on ans).fn 0) 0 fun l => Λ.danger.T n (enc l) nil .nil () := wp_restrict good asks
    _ ≤ t.wp ((Laws.on ans).fn 0) 0 0 := wp_mono good fun l o => (danger_eq_zero.2 (ends l o)).le
    _ = 0 := wp_zero

/-! ## One round from a safe configuration -/

/-- There is room on the table for the operations of a round. -/
private theorem Shows.room (h : Λ.Shows s v k) {m : ℕ} (hm : m ≤ stepEx.ops.length + 2 * Λ.extent + 20) :
    s.1.length + m ≤ Λ.names := by
  have small : dag (v ⫶ k) ≤ Λ.cells := by cases k <;> exact (h.safe 1).1
  exact (Nat.add_le_add (h.holds.length_le.trans small) hm).trans Λ.ample

private theorem Shows.isLeaf_iff (h : Λ.Shows s v k) (e : TreeEx) : IsLeaf e s ↔ e.eval (v ⫶ k) = nil :=
  h.holds.val ▸ h.holds.fits.run_eq_zero e

private theorem Shows.valueOn_eq (h : Λ.Shows s v k) : valueOn s = v := congrArg BinaryTree.hd h.holds.val

private theorem Shows.live (h : Λ.Shows s v k) : Λ.Live (some s) := fun _ e => Option.some.inj e ▸ ⟨v, k, h⟩

variable (Λ) in
/-- What a round does from a table that holds the configuration `v ⫶ k`. -/
private inductive Turn (s : Packed) (v : BinaryTree) : BinaryTree → Prop
  | stop {l} (ended : IsLeaf (.tl .self) s) (good : Λ.good l) (value : v = enc l)
      (eq : moveOn (S := S) s = .pure (.inr l)) : Turn s v nil
  | step {c k} (going : ¬IsLeaf (.tl .self) s) (silent : c.Own) (plain : c.hd.hd = nil) (leaf : IsLeaf markEx s)
      (eq : moveOn (S := S) s = (Alg.pure ()).bind fun _ => .pure (.inl (some (s.step stepEx.ops)))) :
      Turn s v (c ⫶ k)
  | note {c k} {x : BinaryTree} (going : ¬IsLeaf (.tl .self) s) (silent : c.Own) (marked : c.hd.hd ≠ nil)
      (value : v = enc x.prefixCode) (cheap : Tape.noteCost x ≤ Λ.extent)
      (eq : moveOn (S := S) s = (Alg.note x).bind fun _ => .pure (.inl (some (s.step stepEx.ops)))) :
      Turn s v (c ⫶ k)
  | ask {c k q} (going : ¬IsLeaf (.tl .self) s) (host : ¬c.Own) (value : v = InterfaceCode.q q) (ok : Λ.ok q)
      (eq : moveOn s = (Alg.ask q).bind fun a => .pure (.inl (some (s.step (replyOps (enc a))))))
      (after : ∀ a, ans q a → Λ.Shows (s.step (replyOps (enc a))) (enc a) k) : Turn s v (c ⫶ k)

private theorem Shows.step {c : BinaryTree} (h : Λ.Shows s v (c ⫶ k)) (silent : c.Own) :
    Λ.Shows (s.step stepEx.ops) (next v c k).1 (next v c k).2 where
  holds := eval_stepEx v (c ⫶ k) ▸ h.holds.step stepEx (h.room (by omega))
  safe n := ((ite_eq_left silent).mp (h.safe (n + 1)).2).2

private theorem Shows.silent_iff {c : BinaryTree} (h : Λ.Shows s v (c ⫶ k)) : IsLeaf asksEx s ↔ c.Own :=
  (h.isLeaf_iff _).trans eval_asksEx

private theorem Shows.asked {c : BinaryTree} (h : Λ.Shows s v (c ⫶ k)) (host : ¬c.Own) (n : ℕ) :
    ∃ q, v = InterfaceCode.q q ∧ Λ.ok q ∧ ∀ a, ans q a → Λ.SafeFor n (enc a) k := by
  simpa [host] using (h.safe (n + 1)).2

variable [InterfaceCode.Inj S]

/-- The answer to a query is put on the table. -/
private theorem Shows.reply {c : BinaryTree} {q : S.Query} {a : S.Answer q} (h : Λ.Shows s (InterfaceCode.q q) (c ⫶ k))
    (host : ¬c.Own) (ok : Λ.ok q) (ha : ans q a) : Λ.Shows (s.step (replyOps (enc a))) (enc a) k where
  holds := by
    have short : (replyOps (enc a)).length ≤ 2 * Λ.extent + 20 :=
      (length_replyOps _).trans (by gcongr; exact Λ.answer_le q a ok ha)
    have after := h.holds.step (.cons (.quote (enc a)) (.tl (.tl .self))) (h.room (by rw [ops_reply]; omega))
    rw [ops_reply] at after
    simpa [TreeEx.eval] using after
  safe n := by
    obtain ⟨q', same, -, after⟩ := h.asked host n
    obtain rfl : q = q' := InterfaceCode.Inj.inj same
    exact after a ha

private theorem Shows.turn (h : Λ.Shows s v k) : Λ.Turn s v k := by
  cases k with
  | nil =>
    have ended : IsLeaf (.tl .self) s := (h.isLeaf_iff _).2 rfl
    obtain ⟨-, l, good, rfl⟩ := h.safe 1
    exact .stop ended good rfl (by rw [moveOn, ite_eq_left ended, h.valueOn_eq, enc_bits, unbits_bits])
  | cons c k =>
    have going : ¬IsLeaf (.tl .self) s := fun ended => by cases (h.isLeaf_iff _).1 ended
    have plain_iff : IsLeaf markEx s ↔ c.hd.hd = nil := h.isLeaf_iff _
    by_cases silent : c.Own
    · have eq := show moveOn (S := S) s = _ by rw [moveOn, ite_eq_right going, ite_eq_left (h.silent_iff.2 silent)]
      by_cases plain : c.hd.hd = nil
      · exact .step going silent plain (plain_iff.2 plain) (by rw [eq, ite_eq_left (plain_iff.2 plain)])
      obtain ⟨x, rfl, cheap⟩ := ((ite_eq_left silent).mp (h.safe 1).2).1.resolve_left plain
      refine .note going silent plain rfl cheap ?_
      rw [eq, ite_eq_right (mt plain_iff.1 plain), h.valueOn_eq, enc_bits, unbits_bits,
        parse_eq_of_prefix List.prefix_rfl]
    · obtain ⟨q, rfl, ok, -⟩ := h.asked silent 0
      refine .ask going silent rfl ok ?_ fun a => h.reply silent ok
      rw [moveOn, ite_eq_right going, ite_eq_right (mt h.silent_iff.1 silent), h.valueOn_eq,
        partialInv_left InterfaceCode.Inj.inj]
      rfl

/-- The rounds on the table show what the rounds of the machine show. -/
private theorem Shows.played {E : Type} {D : Display S E} (hD : D.Answers ans) {c x : BinaryTree} {ok m l o}
    (h : Λ.Shows s v k) (run : Behavior.Whole (fun s => (stage c x s).Shown D) (some s) l o) :
    ∃ n o', played D ans ok m n v k l o' ∧ ∀ a ∈ o, o' = some (enc a) := by
  generalize start : some s = u at run
  induction run generalizing s v k with
  | start => cases k <;> exact ⟨0, _, ⟨rfl, rfl⟩, nofun⟩
  | last one =>
    subst start
    rw [stage] at one
    cases h.turn with
    | stop _ _ value eq =>
      obtain ⟨rfl, ⟨⟩⟩ := shown_pure.1 (eq ▸ one :)
      exact ⟨0, _, ⟨rfl, rfl⟩, fun _ same => Option.some.inj same ▸ congrArg some value⟩
    | step _ _ _ _ eq | note _ _ _ _ _ eq | ask _ _ _ _ eq => obtain ⟨_, -, ⟨⟩⟩ := shown_map.1 (eq ▸ one :)
  | more one _ ih =>
    subst start
    rw [stage] at one
    cases h.turn with
    | stop _ _ _ eq => cases (shown_pure.1 (eq ▸ one :)).2
    | step _ silent plain _ eq =>
      obtain ⟨_, idle, ⟨⟩⟩ := shown_map.1 (eq ▸ one :)
      obtain ⟨n, o', rest, result⟩ := ih (h.step silent) rfl
      exact ⟨n + 1, o', by rwa [Machine.played, recorded_plain silent plain, (shown_pure.1 idle).1], result⟩
    | note _ silent marked value _ eq =>
      obtain ⟨_, first, ⟨⟩⟩ := shown_map.1 (eq ▸ one :)
      obtain ⟨n, o', rest, result⟩ := ih (h.step silent) rfl
      refine ⟨n + 1, o', ?_, result⟩
      rw [Machine.played, recorded_mark silent marked]
      intro y same _
      obtain rfl := (parse_eq_of_prefix List.prefix_rfl).symm.trans
        ((congrArg parse (Enc.Injective.inj (value.symm.trans same))).trans (parse_eq_of_prefix List.prefix_rfl))
      exact ⟨_, _, first, rest, rfl⟩
    | ask _ host value _ eq after =>
      obtain ⟨b, first, ⟨⟩⟩ := shown_map.1 (eq ▸ one :)
      obtain ⟨n, o', rest, result⟩ := ih (after b (hD _ _ b first)) rfl
      refine ⟨n + 1, o', ?_, result⟩
      rw [Machine.played, recorded_host host]
      intro q same _
      obtain rfl := InterfaceCode.Inj.inj (value.symm.trans same)
      exact ⟨b, _, _, hD _ _ b first, first, rest, rfl⟩

section
variable {c x : BinaryTree} (first : Λ.Shows (firstTable c x) (circ ⫶ x) (c ⫶ nil))
include first

private theorem looping : Looping ans (stage c x) Λ.Live where
  start := nofun
  keeps s hs := by
    obtain _ | s := s
    · exact .pure fun _ e => Sum.inl.inj e ▸ first.live
    obtain ⟨v, k, h⟩ := hs s rfl
    rw [stage]
    cases h.turn with
    | stop _ _ _ eq => exact eq ▸ .pure nofun
    | step _ silent _ _ eq | note _ silent _ _ _ eq =>
      rw [eq]
      rintro _ ⟨_, -, rfl⟩ _ ⟨⟩
      exact (h.step silent).live
    | ask _ _ _ _ eq after =>
      rw [eq]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨⟩
      exact (after a ha).live

/-- The rounds on the table are worth what the execution is worth, and one round more. -/
private theorem wp_loop_stage {E : Fn S} (hE : E.Good ans) (τ : ℝ≥0∞) (f : List Bool → ℝ≥0∞) :
    (Alg.loop (stage c x) none).wp E τ f ≤ τ + (execution S (List Bool) c x).wp E τ f := by
  let rest (v k : BinaryTree) := (Alg.loop move (v, k)).wp E τ f
  let worth : Option Packed → ℝ≥0∞ := fun s => s.elim (τ + rest (circ ⫶ x) (c ⫶ nil)) fun s =>
    rest s.val.hd s.val.tl
  have shown {s v k} (h : Λ.Shows s v k) : worth (some s) = rest v k := by simp [worth, h.holds.val]
  refine wp_loop_le_of_inv hE Λ.Live worth nofun (fun s s' hs o => (looping first).keeps s hs _ o s' rfl) ?_
  rintro (_ | s) hs
  · exact add_le_add_right (shown first).le _
  obtain ⟨v, k, h⟩ := hs s rfl
  rw [shown h, stage]
  refine le_trans (add_le_add_right ?_ _) (le_wp_loop hE move f (v, k))
  cases h.turn with
  | stop _ _ value eq => rw [eq, value, move, partialInv_left Enc.Injective.inj]; rfl
  | step _ silent _ _ eq | note _ silent _ _ _ eq =>
    rw [eq, move, ite_eq_left silent]
    exact (shown (h.step silent)).le
  | ask _ host value _ eq after =>
    rw [eq, value, move, ite_eq_right host, partialInv_left InterfaceCode.Inj.inj]
    exact wp_mono (t := Alg.ask _) hE fun a ha => (shown (after a ha)).le

/-- They show an execution of the text that the code carries out, or an initial part of one. -/
private theorem shown_stages {t : Alg S (List Bool)} {K : ℕ} (sim : Sim ans c x t K) {E : Type} {D : Display S E}
    (closed : D.Closed) (hD : D.Answers ans) {l o} (run : Behavior.Whole (fun s => (stage c x s).Shown D) none l o) :
    t.Shown D l o := by
  cases run with
  | start => exact (closed.shown t).start
  | last one => cases (shown_pure.1 one).2
  | more one rest =>
    obtain ⟨rfl, ⟨⟩⟩ := shown_pure.1 one
    obtain ⟨n, o', run, result⟩ := first.played hD (c := c) (x := x) (ok := t.Asked ans) (m := K) rest
    have entered {j v k w l'} (steps : Steps j v k w l') {l o} (run : played D ans (t.Asked ans) K n w l' l o) :
        ∃ n, played D ans (t.Asked ans) K n v k l o := by
      induction steps with
      | refl => exact ⟨n, run⟩
      | step silent plain _ ih =>
        obtain ⟨i, rest⟩ := ih run
        exact ⟨i + 1, by rwa [played, recorded_plain silent plain]⟩
    obtain ⟨_, run⟩ := entered (steps_hosted c x) run
    have ending := sim.shows closed le_rfl (fun _ => id) run
    obtain _ | a := o
    · obtain _ | y := o'
      exacts [ending, have ⟨_, _, _, shown⟩ := ending; (closed.shown t).whole shown]
    · obtain rfl := result a rfl
      obtain ⟨b, same, -, shown⟩ := ending
      exact Enc.Injective.inj same ▸ shown

end

private theorem Live.asks {c x : BinaryTree} {s} (h : Λ.Live s) : (stage c x s).Asks ans Λ.ok := by
  obtain _ | s := s
  · exact .pure
  obtain ⟨v, k, h⟩ := h s rfl
  rw [stage]
  cases h.turn with
  | stop _ _ _ eq => exact eq ▸ .pure
  | step _ _ _ _ eq | note _ _ _ _ _ eq => exact eq ▸ .bind nofun fun _ _ => .pure
  | ask _ _ _ ok eq => exact eq ▸ .bind (.ask ok) fun _ _ => .pure

end Confines

/-! ## The rounds take polynomial time -/

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {Λ : ∀ i, Confines (ans i)} {x : Γ.ι → Packed}

private theorem small_live (names : PBd Γ fun i => (Λ i).names) : Small Γ _ fun i => (Λ i).Live :=
  (small_fits names).option.mono fun _ _ live x hx => have ⟨_, _, shows⟩ := live x hx; shows.holds.fits

/-- The limits are polynomial; the table `x i` is given and holds a safe configuration. -/
private structure Given (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (Λ : ∀ i, Confines (ans i))
    (x : Γ.ι → Packed) : Prop where
  extent : PBd Γ fun i => (Λ i).extent
  digits : PBd Γ fun i => (Λ i).names.size
  state : Poly Γ x
  shows : ∀ i, ∃ v k, (Λ i).Shows (x i) v k

namespace Given

local_rules [le] Given

private theorem sub (h : Given Γ Λ x) (R : Γ.ι → Prop) : Given (Γ.sub R) (fun p => Λ p.1) fun p => x p.1 := by poly

private theorem fits (h : Given Γ Λ x) (i) : (x i).Fits (Λ i).names :=
  have ⟨_, _, shows⟩ := h.shows i; shows.holds.fits

private theorem poly_step {ops : Γ.ι → List Heap.Op} (h : Given Γ Λ x) (ho : Poly Γ ops)
    (short : ∀ i, (ops i).length ≤ stepEx.ops.length + 2 * (Λ i).extent + 20) : Poly Γ fun i => (x i).step (ops i) :=
  Packed.poly_step h.digits ho h.state h.fits (fun i => have ⟨_, _, shows⟩ := h.shows i; shows.room (short i))
    fun _ => le_rfl

private theorem poly_isLeaf (h : Given Γ Λ x) (e : TreeEx) (he : e.ops.length ≤ 20 := by decide) :
    Poly Γ fun i => IsLeaf e (x i) :=
  (poly_run (.length h.state.fst) h.digits (.const _) h.state (fun i => (h.fits i).tight) fun i =>
    have ⟨_, _, shows⟩ := h.shows i; Nat.size_le_size (shows.room (le_add_left he))).snd.eq (.const 0)

/-- A small value is written out. -/
private theorem poly_valueOn (h : Given Γ Λ x) (small : ∀ i, (valueOn (x i)).size ≤ (Λ i).extent) :
    Poly Γ fun i => valueOn (x i) := by
  have head i : ((x i).step (TreeEx.hd .self).ops).Holds (Λ i).names (valueOn (x i)) :=
    have ⟨_, _, shows⟩ := h.shows i
    shows.valueOn_eq ▸ shows.holds.step (.hd .self) (shows.room (le_add_left (by decide)))
  exact (poly_val h.digits (h.poly_step (.const _) fun _ => le_add_left (by decide)) (fun i => (head i).fits)
    (fun _ => le_rfl) (h.extent.of_le fun i => (head i).val ▸ small i)).congr fun i => (head i).val

variable [∀ i, InterfaceCode.Inj (S i)]

private theorem poly_result (h : Given Γ Λ x) (ended : ∀ i, IsLeaf (.tl .self) (x i)) :
    Poly Γ fun i => (valueOn (x i)).unbits := by
  have result i : ∃ l, (Λ i).good l ∧ valueOn (x i) = enc l := by
    obtain ⟨_, _, shows⟩ := h.shows i
    cases shows.turn with
    | stop _ good value => exact ⟨_, good, shows.valueOn_eq.trans value⟩
    | step going | note going | ask going => exact (going (ended i)).elim
  refine (h.poly_valueOn fun i => ?_).of_enc fun i => ?_
  all_goals obtain ⟨l, good, value⟩ := result i
  · exact value ▸ (Λ i).result_le l good
  · rw [value, enc_bits l, unbits_bits, enc_bits]
    rfl

private theorem poly_record (h : Given Γ Λ x) (going : ∀ i, ¬IsLeaf (.tl .self) (x i))
    (silent : ∀ i, IsLeaf asksEx (x i)) (marked : ∀ i, ¬IsLeaf markEx (x i)) :
    Poly Γ fun i => parse (valueOn (x i)).unbits := by
  have record i : ∃ y : BinaryTree, valueOn (x i) = enc y.prefixCode ∧ Tape.noteCost y ≤ (Λ i).extent := by
    obtain ⟨_, _, shows⟩ := h.shows i
    cases shows.turn with
    | stop ended => exact (going i ended).elim
    | step _ _ _ leaf => exact (marked i leaf).elim
    | note _ _ _ value cheap => exact ⟨_, shows.valueOn_eq.trans value, cheap⟩
    | ask _ host => exact (host (shows.silent_iff.1 (silent i))).elim
  refine Poly.val_parse ((h.poly_valueOn fun i => ?_).of_enc fun i => ?_)
  all_goals obtain ⟨y, value, cheap⟩ := record i
  · exact value ▸ (leafCount_bits_le y.prefixCode).trans (le_trans (by unfold Tape.noteCost; omega) cheap)
  · rw [value, enc_bits y.prefixCode, unbits_bits, enc_bits]
    rfl

private theorem feas_call (h : Given Γ Λ x) (going : ∀ i, ¬IsLeaf (.tl .self) (x i))
    (asking : ∀ i, ¬IsLeaf asksEx (x i)) : Feas Γ ans fun i => moveOn (x i) := by
  have query i : ∃ q, (Λ i).ok q ∧ valueOn (x i) = InterfaceCode.q q ∧ moveOn (x i) =
      (Alg.ask q).bind fun a => .pure (.inl (some ((x i).step (replyOps (enc a))))) := by
    obtain ⟨_, _, shows⟩ := h.shows i
    cases shows.turn with
    | stop ended => exact (going i ended).elim
    | step _ silent | note _ silent => exact (asking i (shows.silent_iff.2 silent)).elim
    | ask _ _ value ok eq => exact ⟨_, ok, shows.valueOn_eq.trans value, eq⟩
  choose q ok value eq using query
  have asked : PolyT Γ fun i => InterfaceCode.q (q i) :=
    PolyT.congr (h.poly_valueOn fun i => value i ▸ (Λ i).query_le _ (ok i)) value
  have short i a (ha : ans i (q i) a) : leafCount a ≤ (Λ i).extent := (Λ i).answer_le _ a (ok i) ha
  refine .congr (.bind (.ask asked (.of_le h.extent short)) (.pure (.inl (.some ?_)))) fun i => (eq i).symm
  refine (h.le Ctx.Le.refl.ext).poly_step ?_ fun p => (length_replyOps _).trans ?_
  · exact ((Poly.const _).list_append Poly.var.enc.ops_quote).list_append (.const _)
  · exact le_trans (by gcongr; exact short _ _ p.2.2) (Nat.add_le_add_right (Nat.le_add_left ..) _)

private theorem feas_turn (h : Given Γ Λ x) : Feas Γ ans fun i => moveOn (x i) := by
  let ended i := IsLeaf (.tl .self) (x i)
  have going := h.sub fun i => ¬ended i
  have calls := (going.sub fun p => ¬IsLeaf asksEx (x p.1)).feas_call (·.1.2) (·.2)
  refine .ite (h.poly_isLeaf _) (.pure (.inr ((h.sub ended).poly_result (·.2)))) ?_
  have silent := going.sub fun p => IsLeaf asksEx (x p.1)
  have record := (silent.sub fun p => ¬IsLeaf markEx (x p.1.1)).poly_record (·.1.1.2) (·.1.2) (·.2)
  refine .ite (going.poly_isLeaf _) (.bind (.ite (silent.poly_isLeaf markEx) (.pure (.const _)) (.note record))
    (.pure (.inl (.some ?_)))) (calls.congr fun p => ?_)
  · exact (silent.poly_step (.const _) fun _ => by omega).weaken
  · rw [moveOn, ite_eq_right p.1.2, ite_eq_right p.2]

end Given

end

/-! ## Families of executions -/

/-- On the input `x` the rounds keep the states `live`, put only queries that `t` puts, follow the execution of `c`, and
show an execution of `t`, or an initial part of one. -/
structure Staged (ans : AllowedAnswers S) (c x : BinaryTree) (t : Alg S (List Bool)) (live : Option Packed →
    Prop) : Prop where
  loops : Looping ans (stage c x) live
  asks : ∀ s, live s → (stage c x s).Asks ans (t.Asked ans)
  follows : ∀ (E : Fn S) τ f, E.Good ans →
    (Alg.loop (stage c x) none).wp E τ f ≤ τ + (execution S (List Bool) c x).wp E τ f
  begun : ∀ {E : Type} {D : Display S E}, D.Closed → D.Answers ans →
    ∀ {l o}, Behavior.Whole (fun s => (stage c x s).Shown D) none l o → t.Shown D l o

namespace Staged

variable {ans : AllowedAnswers S} {c x : BinaryTree} {u : Alg S (List Bool)} {live : Option Packed → Prop}
  (h : Staged ans c x u live)

include h in
/-- A complete execution of the loop shows one of the text, however calls that have only begun are seen. -/
theorem shows {E : Type} {D : Display S E} (notes : (D.withCalls (S' := noInterface) fun q : Empty => q.elim).Closed)
    (hD : D.Answers ans) {l a} (run : (Alg.loop (stage c x) none).Shown D l (some a)) : u.Shown D l (some a) := by
  let D' := D.withCalls fun q l o => o.elim (l = [] ∨ ∃ a, D.call q l (some a)) fun a => D.call q l (some a)
  have closed : D'.Closed := ⟨fun _ => ⟨.inl rfl, fun h => .inr ⟨_, h⟩⟩, notes.note, notes.records⟩
  refine (h.begun closed hD ?_).mono_some (D := D') (fun _ _ _ => id) rfl
  generalize none = s at run
  induction run using Alg.Shown.loop_induction with
  | last one => exact .last (one.mono_some (D := D) (D' := D') (fun _ _ _ => id) rfl)
  | more one _ rest => exact .more (one.mono_some (D := D) (D' := D') (fun _ _ _ => id) rfl) rest

variable [InterfaceCode.Inj S] {𝒪 : Oracles S} {t : Alg S (List Bool)} {P : List Bool → Prop} {T : ℝ≥0∞}

/-- The rounds return what the text returns. -/
theorem sure (h : Staged 𝒪.ans c x u live) (solves : Solves 𝒪 c x t P T) :
    (Alg.loop (stage c x) none).Sure 𝒪.ans P :=
  solves.sure_execution.of_wp_le fun f => by simpa using h.follows _ 0 f (good_on _ 0)

/-- Their number is linear in the expected number of steps of the program. -/
theorem events (h : Staged 𝒪.ans c x u live) (solves : Solves 𝒪 c x t P T) :
    (Alg.loop (stage c x) none).events 𝒪.laws ≤ 3 * T + 2 :=
  (h.follows _ 1 0 ((𝒪.laws.good 1).mono 𝒪.le)).trans
    ((add_le_add_right solves.events_execution 1).trans_eq (by ring))

end Staged

/-- A code that carries out `t i` in polynomial space, with short queries, answers and outputs, is executed on tables
of polynomial size, each round in polynomial time. -/
theorem exists_staged {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode.Inj (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (List Bool)} {c : BinaryTree} {K Y : Γ.ι → ℕ}
    (input : PolyT Γ Γ.inp) (hY : PBd Γ Y) (sim : ∀ i, SimZ (ans i) c (Γ.inp i) (t i) (K i) (Y i))
    (asks : ∀ i, (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ Y i ∧ ∀ a, ans i q a → leafCount a ≤ Y i)
    (small : ∀ i, (t i).Sure (ans i) (leafCount · ≤ Y i)) :
    ∃ live, Small Γ (fun _ => Option Packed) live ∧
      Feas (Γ.ext _ live) (fun p => ans p.1) (fun p => stage c (Γ.inp p.1) p.2.1) ∧
      ∀ i, Staged (ans i) c (Γ.inp i) (t i) (live i) := by
  let config i := (circ ⫶ Γ.inp i) ⫶ c ⫶ nil
  have hconfig : PolyT Γ config := ((PolyT.const _).cons input).cons (.const _)
  let cells i := (config i).size + 17 * Y i + 3
  have more i : Y i ≤ 16 * Y i := Nat.le_mul_of_pos_left _ (by decide)
  let Λ i : Confines (ans i) :=
    { ok := (t i).Asked (ans i)
      good := (t i).Out (ans i)
      cells := cells i
      extent := 16 * Y i
      names := 2 * cells i + (stepEx.ops.length + 2 * (16 * Y i) + 20)
      query_le q ok := (asks i q ok).1.trans (more i)
      answer_le q a ok ha := ((asks i q ok).2 a ha).trans (more i)
      result_le l o := (small i l o).trans (more i)
      ample := by omega }
  have names : PBd Γ fun i => (Λ i).names := by poly [Λ, cells, hconfig.2]
  have room i : (TreeEx.quote (config i)).ops.length ≤ (Λ i).names := by
    have built := TreeEx.length_ops_quote (config i)
    simp only [Λ, cells]
    omega
  have first i : (Λ i).Shows (firstTable c (Γ.inp i)) (circ ⫶ Γ.inp i) (c ⫶ nil) := by
    refine ⟨?_, Confines.safeFor_start (sim i) (fun _ => id) (fun l o => ⟨o, ?_⟩) ?_ le_rfl⟩
    · simpa [firstTable] using (holds_nil _).step (.quote _) (by simpa using room i)
    · have short : leafCount l ≤ Y i := small i l o
      simp only [Λ, cells]
      omega
    · have shared : dag (config i) ≤ (config i).size + 1 := dag_le_size _
      simp only [Λ, cells, config] at *
      omega
  refine ⟨fun i => (Λ i).Live, small_live names, ?_, fun i =>
    ⟨Confines.looping (first i), fun _ => Confines.Live.asks, fun _ τ f hE => Confines.wp_loop_stage (first i) hE τ f,
      Confines.shown_stages (first i) (sim i).sim⟩⟩
  let Δ := Γ.ext _ fun i => (Λ i).Live
  have laid : Poly Γ fun i => firstTable c (Γ.inp i) := poly_step names.lg (Poly.ops_quote hconfig) (.const _)
    (fun _ => (holds_nil _).fits) (fun i => (Nat.zero_add _).trans_le (room i)) fun _ => le_rfl
  have given : Given (Δ.ext _ fun p x => p.2.1 = some x) (fun p => Λ p.1.1) fun p => p.2.1 :=
    ⟨((PBd.const 16).mul hY).weaken⁺, names.lg.weaken⁺, .var, fun p => p.1.2.2 _ p.2.2⟩
  refine (Feas.optionCases (t := fun p : Δ.ι => stage c (Γ.inp p.1) none) (f := fun _ x => moveOn x) .var
    (.pure (.inl (.some laid.weaken⁺))) given.feas_turn).congr fun p => ?_
  cases p.2.1 <;> rfl

/-! ## What the program for a round reads and writes -/

open Crypto (Word)

theorem inputBits_joined {b : ℕ} (l : List Word) (s : BitVec (64 * b)) :
    inputBits (b + b) (joined l s) = inputBits b l ++ bitList s := by
  rw [joined, inputBits_append (by simp), inputBits_toWords, inputBits_eq]
  simp only [Crypto.readWords, Nat.zero_add]
  rfl

variable {ι σ : Type} [Enc σ] {b k : ι → ℕ} {input : ι → List Word}

/-- The situations of a round: `b` words of the input and a state of `b` words are read. -/
@[expose, reducible] def across (b : ι → ℕ) (input : ι → List Word) (s : ∀ i, BitVec (64 * b i)) : Ctx :=
  top (fun i => b i + b i) fun i => joined (input i) (s i)

theorem un_half {s} : PolyU (across b input s) b :=
  (top_level.un_div (.const 2)).congr fun _ => congrArg UnaryNumber.mk (by dsimp only; omega)

/-- The round knows what a run on the first `k` words of the input knows. -/
theorem across_le {s} (hk : PolyU (across b input s) k) (le : ∀ i, k i ≤ b i) :
    (across b input s).Le (top k input) fun i => i := by
  have words : Poly (across b input s) fun i => inputBits (k i) (input i) :=
    (Poly.list_take_un ((Poly.un_const 64).un_mul hk) top_bits).congr fun i => by
      rw [inputBits_joined, List.take_append_of_le_length (by simpa using le i), take_inputBits (le i)]
  exact .of_sz (PolyT.congr (hk.mk words) fun _ => congrArg (_ ⫶ ·) (enc_bits _)).1 hk.bd

/-- The round knows its state. -/
theorem poly_state {s : ι → Option σ} {r} (shows : ∀ i, r i = written (b i) (.inl (s i)))
    (fits : ∀ i, 2 * leafCount (s i) + 64 ≤ 64 * b i) : Poly (across b input r) s := by
  obtain rfl := funext shows
  have rest := Poly.list_drop_un ((((Poly.un_const 64).un_mul un_half).un_add (.un_const 64)))
    (top_bits (L := fun i => b i + b i) (input := fun i => joined (input i) (written (b i) (.inl (s i)))))
  refine (Poly.cons (.const true) rest).of_prefix fun i => ?_
  obtain ⟨tail, whole⟩ : ∃ tail, (enc (s i)).prefixCode = true :: tail := by cases s i <;> exact ⟨_, rfl⟩
  have short : tail.length + 2 = 2 * leafCount (s i) := by
    have := length_prefixCode (enc (s i))
    rwa [whole] at this
  have room := fits i
  have shown : roundBits (.inl (s i)) <+: bitList (written (b i) (.inl (s i))) :=
    prefix_bitList_word
      (by simp only [roundBits, whole, List.length_append, List.length_replicate, List.tail_cons]; omega)
  obtain ⟨more, e⟩ := shown
  rw [whole, List.cons_prefix_cons, inputBits_joined, ← List.drop_drop, List.drop_left' (length_inputBits ..), ← e,
    roundBits, whole, List.append_assoc, List.drop_left' List.length_replicate]
  exact ⟨rfl, List.prefix_append ..⟩

derive_poly roundBits

end QL.Long
