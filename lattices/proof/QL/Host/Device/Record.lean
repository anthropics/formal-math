/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Basic
public import Crypto.Lang.MapNames
import Batteries.Data.BitVec.Lemmas
import QL.Tactic.Kernel.Le
public import QLStatement.Base.Tie.Run.Trace
public import Crypto.Machine.Adjoin

/-! # Devices that record: a marked value is sent to the recorder, word by word -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp ITree QL.BinaryTree

variable {Ω : Type}

/-- The words `l` are sent to the recorder. -/
@[expose] def sent {Ξ β : Type} {ar : Arity Ω Ξ} (l : List Word) (t : Comp (recording ar).qsig β) :
    Comp (recording ar).qsig β :=
  l.foldr (fun x t => .ask (.call none) x fun _ => t) t

theorem sent_bind {Ξ β γ : Type} {ar : Arity Ω Ξ} (l : List Word) (t : Comp (recording ar).qsig β)
    (k : β → Comp _ γ) : (sent l t).bind k = sent l (t.bind k) := by induction l <;> simp [sent, *] at *

variable {ar : Arity Ω Empty}

/-- The first `n` words that the list of bits `v` fills. -/
@[expose] def spoken : ℕ → BinaryTree → List Word
  | 0, _ => []
  | n + 1, v => if v = nil then [] else outBits 64 v :: spoken n (tl^[64] v)

namespace Record

/-- Send a word. -/
@[expose] def say (ar : Arity Ω Empty) : Stmt (recording ar).qsig [] [.data (.prod (.vec 1 .one) (.vec 0 .one))] [] :=
  .call none (.var .z) (show 1 = words 64 by decide) (show 0 = words 0 by decide)

/-- `q` moves on by 64 places. -/
@[expose] proc forward (M : ℕ) (size M) (in B : vec M (vec M)) (var q : vec M) :=
  round : for _ in range 64 do
    var t : vec M
    get B q t
    copy t q

/-- The next word is sent, if there is one. -/
@[expose]
proc word (ar : Arity Ω Empty) (M : ℕ) (size M) (in A B : vec M (vec M)) (var q : vec M) using (recording ar).qsig :=
  var c : word := 0
  test q c
  if c ≠ 0 then
    var z : vec 1 × vec 0
    var b : vec 64
    readBits M 64 q A B b
    packBits (le_refl 64) b z.1
    (say ar) z
    forward M B q

/-- At most `R` words of the list at `p` are sent. -/
@[expose]
proc send (ar : Arity Ω Empty) (M R : ℕ) (size M R) (in p : vec M) (in A B : vec M (vec M)) using (recording ar).qsig :=
  var q : vec M
  copy p q
  for _ in range R do word ar M A B q

/-- The query is sent. -/
@[expose] proc handler (ar : Arity Ω Empty) (w L M R T K : ℕ) (size M L R T K) (var .. Slots M) (wire u : vec w)
    using (recording ar).qsig :=
  send ar M R query A B

/-- The answer is sent. -/
@[expose] proc echo (ar : Arity Ω Empty) (w L M R T K : ℕ) (size M L R T K) (var .. Slots M) (wire u : vec w)
    using (recording ar).qsig :=
  send ar M R out A B

variable {M : ℕ} {m : Mem.Val M} {g : Heap} {q : Fin M → Word} {v : BinaryTree}

private theorem den_forward {Ω Ξ : Type} {Θ : QSig Ω Ξ} (hm : Good m g) (hq : g.Pts q v) :
    ∃ q', ⟦forward (Θ := Θ) M⟧ { B := m.B } { q } = .done { q := q' } ∧ g.Pts q' (tl^[64] v) := by
  simp only [forward, den]
  suffices ∃ w, forM _ (q, ()) = ITree.done w ∧ g.Pts w.1 (tl^[64] v) by
    obtain ⟨⟨q', ⟨⟩⟩, run, hq'⟩ := this
    exact ⟨q', run, hq'⟩
  refine forM_inv (fun i (w : (Fin M → Word) × Unit) => g.Pts w.1 (tl^[i] v)) hq fun i ⟨q, ⟨⟩⟩ hq => ?_
  obtain ⟨a, b, gets, -, hb⟩ := hm.get (Θ := Θ) hq
  exact ⟨_, by run_proc [forward.round, gets], by rwa [Function.iterate_succ_apply']⟩

private theorem den_word (hm : Good m g) (hq : g.Pts q v) : ∃ q', g.Pts q' (if v = nil then v else tl^[64] v) ∧
    ⟦word ar M⟧ { A := m.A, B := m.B } { q } =
      sent (if v = nil then [] else [outBits 64 v]) (.done { q := q' }) := by
  by_cases h : v = nil
  · exact ⟨q, by simpa [h] using hq, by run_proc [word, hm.test hq, h, sent, ite_true, not_true, ite_false]; rfl⟩
  · obtain ⟨q', e, hq'⟩ := den_forward (Θ := (recording ar).qsig) hm hq
    refine ⟨q', by simpa [h] using hq', ?_⟩
    run_proc [word, hm.test hq, h, ite_false, allOnes_ne_zero, say, hm.readBits hq, den_packBits, e, sent]
    simp [outBits]

theorem den_words (hm : Good m g) (n : ℕ) (hq : g.Pts q v) : ∃ q',
    forM (fun _ : Fin n => ⟦word ar M⟧ ((), m.A, m.B, ())) (q, ()) = sent (spoken n v) (.done (q', ())) := by
  induction n generalizing q v with
  | zero => exact ⟨q, rfl⟩
  | succ n ih =>
    obtain ⟨q₁, hq₁, first⟩ := den_word (ar := ar) hm hq
    obtain ⟨q₂, rest⟩ := ih hq₁
    refine ⟨q₂, ?_⟩
    rw [forM_succ, first, sent_bind, done_bind, rest, spoken]
    split
    · subst v; cases n <;> rfl
    · rfl

theorem den_send (hm : Good m g) (R : ℕ) (hq : g.Pts q v) :
    ⟦send ar M R⟧ { p := q, A := m.A, B := m.B } {} = sent (spoken R v) (.done {}) := by
  obtain ⟨q', run⟩ := den_words (ar := ar) hm R hq
  run_proc [send]
  refine (congrArg (ITree.map _) ((congrArg (forM · _) (funext₂ fun _ _ => map_id' _)).trans run)).trans ?_
  rw [← bind_done_comp, sent_bind]
  rfl

variable {w L R T K : ℕ} {z : Slots.Val M}

theorem den_handler (hm : Good (heap z) g) (hv : g.Pts z.query v) :
    ⟦handler ar w L M R T K⟧ ((), (), (), (), (), ()) z = sent (spoken R v) (.done z) := by
  have run := den_send (ar := ar) hm R hv
  obtain ⟨p, rest, flag, s, out, top, A, B, ⟨⟩⟩ := z
  run_proc [handler, place, (Stmt.classical_den ..).rename_eq]
  rw [← bind_done_comp, show ⟦send ar M R⟧ _ _ = _ from run, sent_bind]
  rfl

theorem den_echo (hm : Good (heap z) g) (hv : g.Pts z.out v) :
    ⟦echo ar w L M R T K⟧ ((), (), (), (), (), ()) z = sent (spoken R v) (.done z) := by
  have run := den_send (ar := ar) hm R hv
  obtain ⟨p, rest, flag, s, out, top, A, B, ⟨⟩⟩ := z
  run_proc [echo, place, (Stmt.classical_den ..).rename_eq]
  rw [← bind_done_comp, show ⟦send ar M R⟧ _ _ = _ from run, sent_bind]
  rfl

universe u in
/-- A relation that respects the words sent is respected by the handler. -/
theorem marks {k : ℕ} {β : Type} {X : Type u} {Φ : Comp (recording ar).qsig β → X → Prop} {mark : BinaryTree → X → X}
    (h : ∀ v t x, Φ t x → Φ (sent (spoken R v) t) (mark v x)) :
    Marks (handler ar w L M R T K) ((), (), (), (), ()) k Φ mark := fun v z g F x hm hv _ next => by
  rw [den_handler hm hv, sent_bind]
  exact h _ _ _ (next z.out _ g hm (.refl _))

theorem code_handler {ar' : Arity Ω Empty} (w L M R T K L' M' R' T' K' : ℕ) (E) :
    (handler ar w L M R T K).code E = (handler ar' w L' M' R' T' K').code E := by kernel_rfl

theorem code_echo {ar' : Arity Ω Empty} (w L M R T K L' M' R' T' K' : ℕ) (E) :
    (echo ar w L M R T K).code E = (echo ar' w L' M' R' T' K').code E := by kernel_rfl

theorem short_handler {ar : ℕ → Arity Ω Empty} : Handlers.Short (w := fun _ => w) fun L => handler (ar L) w L := by
  kernel_le

theorem short_echo {ar : ℕ → Arity Ω Empty} : Handlers.Short (w := fun _ => w) fun L => echo (ar L) w L := by
  kernel_le

section
variable {x : ℕ} (T K) (hL : L ≤ x) (hM : M ≤ x) (hR : R ≤ x) (hx : 1 ≤ x)
include hL hM hR hx

theorem slight_handler : Slight (handler ar w L M R T K) x :=
  (Tame.handler hL hM hR hx (by kernel_rfl)).slight (by kernel_rfl)

theorem slight_echo : Slight (echo ar w L M R T K) x :=
  (Tame.handler hL hM hR hx (by kernel_rfl)).slight (by kernel_rfl)

end

end Record

/-- A short list of bits is sent whole. -/
theorem spoken_bits {n : ℕ} {l : List Bool} (h : l.length ≤ 64 * n) :
    spoken n (BinaryTree.bits l) = toWords (BitVec.ofFnLE fun i : Fin l.length => l[i]) := by
  have tails (k : ℕ) (l : List Bool) : tl^[k] (BinaryTree.bits l) = BinaryTree.bits (l.drop k) := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih => cases l; exacts [by simpa using ih [], ih _]
  have closed :
      spoken n (BinaryTree.bits l) = (List.range (words l.length)).map fun i =>
        outBits 64 (BinaryTree.bits (l.drop (64 * i))) := by
    induction n generalizing l with
    | zero => obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); rfl
    | succ n ih =>
      obtain rfl | ne := eq_or_ne l []
      · rfl
      have more : words l.length = words (l.drop 64).length + 1 := by
        have := List.length_pos_iff.2 ne
        simp only [words, wordBits, List.length_drop]; omega
      rw [spoken, ite_eq_right (by cases l <;> simp_all), tails, ih (by simp; omega), more, List.range_succ_eq_map]
      simp [Nat.mul_add, Nat.add_comm]
  refine closed.trans (List.map_congr_left fun i _ => BitVec.eq_of_getLsbD_eq fun j hj => ?_)
  by_cases lt : 64 * i + j < l.length <;>
    simp [outBits, wordBits, hj, lt, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofFnLE]

/-! ## The device with the recorder -/

variable (ar) in
/-- The names of `ar` among those with the recorder. -/
@[expose] def beside : ar.qsig.Hom (recording ar).qsig := ar.toAdjoin _

universe u in
/-- A handler under other names, before any continuation. -/
theorem Handles.mapNames {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {φ : Θ.Hom Θ'} {M k : ℕ} {Γ Q}
    {H : Handler Θ M Γ Q} {r : Γ.Val} {β : Type} {X : Type u} {Φ : Comp Θ' β → X → Prop}
    {host : BinaryTree → (BinaryTree → X) → X}
    (h : ∀ F : Slots.Val M → Comp Θ' β, Handles H r k (fun t => Φ ((Comp.mapNames φ t).bind F)) host) :
    Handles (H.mapNames φ) r k Φ host := fun v w g F f hm hv room next => by
  simpa only [bind_done, Stmt.den_mapNames] using h F v w g .done f hm hv room next

namespace Device

variable (D : Device Ω) (echo : Bool)

/-- The handlers of `D` beside the recorder. -/
@[expose]
def besides : Handlers (fun L => (recording (D.ar L)).qsig) fun _ => 0 := fun L M R T K =>
  (D.H L M R T K).mapNames (beside _)

/-- The answer is sent to the recorder, or not. -/
@[expose] def echoes : Handlers (fun L => (recording (D.ar L)).qsig) fun _ => 0 := fun L M R T K =>
  bif echo then Record.echo (D.ar L) 0 L M R T K else .skip

/-- The device that also sends marked values to the recorder, and its answers if `echo` holds. -/
@[expose] def noting : Device (Adjoin Ω) where
  ar L := recording (D.ar L)
  H := D.besides
  prices L := funext fun
    | .inl none => rfl
    | .inl (some o) => congrFun (D.prices L) (.inl o)
  uniform _ _ _ _ _ := Stmt.mapNames.code_congr _ _ (D.uniform ..) rfl rfl
  light T K hL hM hR hx :=
    have ⟨ops, calls, peak, stack, ancillas⟩ := D.light T K hL hM hR hx
    ⟨(Stmt.ops_mapNames ..).trans_le ops, (Stmt.calls_mapNames ..).trans_le calls,
      (Stmt.peak_mapNames ..).trans_le peak, (Stmt.stack_mapNames ..).trans_le stack,
      (Stmt.ancillas_mapNames ..).trans_le ancillas⟩
  short := by rw [Handlers.Short, besides, Stmt.code_mapNames, Asm.Code.overhead_mapNames]; exact D.short
  N L := Record.handler (D.ar L) 0 L
  uniformN _ _ _ _ _ := funext (Record.code_handler _ _ _ _ _ _ _ _ _ _ _)
  slightN T K := Record.slight_handler T K
  shortN := Record.short_handler
  E := D.echoes echo
  uniformE _ _ _ _ _ := by cases echo; exacts [rfl, funext (Record.code_echo _ _ _ _ _ _ _ _ _ _ _)]
  slightE T K hL hM hR hx := by cases echo; exacts [.skip, Record.slight_echo T K hL hM hR hx]
  shortE := by cases echo; exacts [Nat.zero_le _, Record.short_echo]

universe u
variable {D echo} {c : BinaryTree} {Λ : ℕ} {β : Type} {X : Type u}
  {Φ : Comp (recording (D.ar (low.eval Λ))).qsig β → X → Prop} {halt : BinaryTree → X} {stop : X}
  {host : BinaryTree → (BinaryTree → X) → X} {mark : BinaryTree → X → X} {κ : (Fin (mid.eval Λ) → Word) →
    Comp (recording (D.ar (low.eval Λ))).qsig β} {μ : ℕ → Word} {l : List Word}

/-- The program that records, then `κ`, is related to the run of `c` with its marks; an echo marks the answer. -/
theorem rel_noting (calls : ∀ F : Slots.Val (rows (mid.eval Λ)) → Comp _ β, Handles (D.handler Λ) ((), (), (), (), ())
      (400 * mid.eval Λ + 400) (fun t => Φ ((Comp.mapNames (beside _) t).bind F)) host)
    (marks : ∀ v t x, Φ t x → Φ (sent (spoken (mid.eval Λ) v) t) (mark v x))
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (h₁ : ∀ y, Φ (κ (outWords _ y)) (halt y))
    (h₂ : Φ (κ fun _ => 0) stop) (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) :
    Φ (((D.noting echo).den c Λ μ).bind κ) (recorded halt stop
      (fun v f => host v fun u => bif echo then mark u (f u) else f u) mark (mid.eval Λ) (start (low.eval Λ) l)
      (c ⫶ nil)) := by
  refine rel_recorded (D := D.noting echo) (.seq (after := fun u x => bif echo then mark u x else x)
    (.mapNames calls) fun z g u F x hm hu h => ?_) (Record.marks marks) room h₁ h₂ hμ
  cases echo
  · exact h
  · change Φ ((⟦Record.echo ..⟧ _ z).bind F) _
    rw [Record.den_echo hm hu]
    exact (congrArg (Φ · _) (sent_bind ..)).mpr (marks _ _ _ h)

end Device

end QL.Machine
