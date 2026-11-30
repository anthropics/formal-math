/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Shown
public import QL.Machine.Events.Frames
public import QL.Run.Inside.Det
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
public import Mathlib.Data.Nat.Size
public import QL.Gauss.Form.Basic
public import QL.Host.Device.Muted
public import QL.Host.Device.Carries
import QL.Machine.Events.Occurs

/-! # What the program of a device that records shows -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp ITree
open QL.BinaryTree hiding id

variable {Ω α β : Type} {ar : Arity Ω Empty} {S : Interface}

/-- How the calls that are `ok` are seen, on branches with `fair` exchanges, where their answers lie in `ans`. -/
structure View (ar : Arity Ω Empty) (S : Interface) : Type where
  call : ∀ q, Behavior (Sight ar) (S.Answer q)
  fair : Exchange ar.inLen ar.outLen → Prop
  ans : AllowedAnswers S
  ok : S.Query → Prop

theorem closed_once {E : Type} (R : α → List E → Prop) : (Behavior.once R).Closed :=
  ⟨.inl ⟨rfl, rfl⟩, fun h => h.elim (fun h => nomatch h.2) fun ⟨a, h, _⟩ => .inr ⟨a, h, nofun⟩⟩

theorem closed_framed {B : Behavior (Sight ar) α} (h : B.Closed) : B.framed.Closed :=
  ⟨Behavior.to_framed h.start, fun ⟨first, l, e, idle, run⟩ => ⟨first, l, e, idle, h.whole run⟩⟩

theorem closed_withCalls {B : ∀ q, Behavior (Sight ar) (S.Answer q)} (h : ∀ q, (B q).Closed) :
    (Display.plain.withCalls B).Closed :=
  ⟨h, fun _ => closed_framed (closed_once _), fun v => ⟨(wordsOf v).map fun x => (.note x, ∅),
    Behavior.to_framed (.inr ⟨(), by simp, fun _ _ => rfl⟩)⟩⟩

theorem closed_onMachine {B : ∀ q, Behavior (Sight ar) (S.Answer q)} (h : ∀ q, (B q).Closed) :
    (Display.onMachine B).Closed := closed_withCalls fun q => closed_framed (h q)

theorem _root_.QL.closed_plain : (Display.plain (ar := ar)).Closed := closed_onMachine fun q => q.elim

theorem _root_.QL.closed_coin : (Display.coin (ar := ar)).Closed := closed_onMachine fun _ =>
  ⟨⟨[], rfl, Nat.zero_le _, nofun⟩, fun ⟨xs, events, few, _⟩ => ⟨xs, events, few, nofun⟩⟩

/-- Words are sent to the recorder. -/
theorem Traced.sent {fair w} {t : Comp (Rec ar) β} {Y : List (Sight ar) → β → Prop} {xs : List Word}
    (h : Traced fair w t fun l b => ∀ l₀ : List (Sight ar), l₀.map (·.1) = xs.map .note → Y (l₀ ++ l) b) :
    Traced fair w (sent xs t) Y := by
  induction xs generalizing Y with
  | nil => exact h.mono fun _ _ h => h [] rfl
  | cons x xs ih =>
    exact .call fun _ _ => ih (h.mono fun _ _ h l₀ e s hs => h (s :: l₀) (congrArg₂ List.cons hs e))

namespace View

variable (V : View ar S)

/-- The calls and the records. -/
abbrev display : Display S (Sight ar) := Display.plain.withCalls V.call

/-- What `n` rounds from `(v, k)` show. -/
abbrev run [InterfaceCode S] (n : ℕ) (v k : BinaryTree) : Behavior (Sight ar) BinaryTree :=
  played V.display V.ans V.ok n n v k

/-- The computation shows `x`, and its result is what `out` makes of the end. -/
@[expose]
def Matches (w : ℕ) (out : β → Option BinaryTree → Prop) (t : Comp (Rec ar) β) (x : Behavior (Sight ar) BinaryTree) :
    Prop :=
  Traced V.fair w t fun l b => ∃ o, x l o ∧ out b o

/-- The handler shows the calls as `V` says. -/
@[expose] def ShownBy [InterfaceCode S] {M : ℕ} {Γ Q} (H : Handler (Rec ar) M Γ Q) (r : Γ.Val) (w k : ℕ) : Prop :=
  ∀ (β : Type) (out : β → Option BinaryTree → Prop), (∀ b, ∃ o, out b o) →
    Handles H r k (V.Matches w out) (calling V.display V.ans V.ok)

/-- The program shows `n` rounds from `(v, k)` and returns the result, or zero. -/
@[expose] def Played [InterfaceCode S] [DecidableEq Ω] (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (n : ℕ)
    (v k : BinaryTree) : Prop :=
  ∀ m ≤ 64 * n, Executes ar V.fair ps input P (V.run n v k).stopped fun r o => r = o.elim 0 (outBits m)

variable {V} {w n : ℕ} {out : β → Option BinaryTree → Prop} {t : Comp (Rec ar) β}

/-- The words that are sent are the record. -/
theorem Matches.sent {v x} (h : V.Matches w out t x) :
    V.Matches w out (sent (spoken n v) t) (noting V.display n v x) := by
  refine Traced.sent (Traced.mono h ?_)
  rintro l₂ b ⟨o, run, result⟩ l₁ e
  refine ⟨o, fun y ey cheap => ⟨l₁, l₂, Behavior.to_framed (.inr ⟨(), ?_, fun _ _ => rfl⟩), run, rfl⟩, result⟩
  exact e.trans (by rw [ey, enc_bits, spoken_bits (by unfold Tape.noteCost at cheap; omega)]; rfl)

theorem Matches.done {b : β} {o} (h : out b o) : V.Matches w out (.done b) fun l o' => l = [] ∧ o' = o :=
  Traced.done ⟨o, ⟨rfl, rfl⟩, h⟩

/-- Nothing is claimed. -/
theorem Matches.top {x} (total : ∀ b, ∃ o, out b o) (h : ∀ l o, x l o) : V.Matches w out t x :=
  fun _ _ _ _ _ _ b _ _ => (total b).imp fun o result => ⟨h _ o, result⟩

private theorem exists_outWords (b : Fin n → Word) : ∃ o : Option BinaryTree, b = o.elim (fun _ => 0) (outWords n) := by
  refine ⟨some (BinaryTree.bits (List.ofFn fun i : Fin (64 * n) => (bitsOfWords (64 * n) b).getLsbD i)), ?_⟩
  rw [Option.elim, outWords, outBits_bits, ← wordsOfBits_bitsOfWords b (le_refl (64 * n))]
  congr 1
  exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [word, hi, BitVec.getElem_ofFnLE]

/-- The program of a device that records shows its rounds. -/
theorem matches_den [InterfaceCode S] {D : Device Ω} {echo c Λ μ input} {V : View (D.ar (low.eval Λ)) S}
    (h : V.ShownBy ((D.noting echo).server Λ) ((), (), (), (), ()) w (400 * mid.eval Λ + 400))
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (hμ : ∀ i < low.eval Λ, μ i = input.getD i 0) :
    V.Matches w (fun b o => b = o.elim (fun _ => 0) (outWords _)) ((D.noting echo).den c Λ μ)
      (V.run (mid.eval Λ) (start (low.eval Λ) input) (c ⫶ nil)) :=
  bind_done ((D.noting echo).den c Λ μ) ▸ Device.rel_recorded (D := D.noting echo) (h _ _ exists_outWords)
    (Record.marks fun _ _ _ => Matches.sent) room (fun _ => .done rfl) (.done rfl) hμ

variable [InterfaceCode S] [DecidableEq Ω] {ps : List ℕ} {input : List Word} {N s K E m : ℕ} {v k c x : BinaryTree}

theorem Matches.played {P : Prog (Adjoin Ω) Empty} [Withheld none P] {t : Comp (Rec ar) (Fin n → Word)}
    (h : V.Matches 0 (fun b o => b = o.elim (fun _ => 0) (outWords _)) t (V.run n v k))
    (made : Makes (ar := recording ar) P ps input N s t) :
    V.Played (silence P) ps input n v k := fun m hm => by
  refine Traced.executes (N := N) (t := t.map (bitsOfWords m)) (.map (Traced.mono h ?_)) fun T hT => by
    rw [← made.output T hT, Prog.map_outputWords (by rw [words_eq]; omega)]
  rintro l _ ⟨o, run, rfl⟩
  refine ⟨l, [], o, by simp, idle_nil, run, ?_⟩
  cases o
  exacts [by simp, bitsOfWords_outWords hm _]

/-- The program shows its rounds as `V` says, if its handler does. -/
theorem _root_.QL.Machine.Device.Noted.played {D : Device Ω} {echo P L l} {V : View (D.ar L) S}
    (h : D.Noted echo P ps input L n l c)
    (shown : ∀ M T K, V.ShownBy ((D.noting echo).served L M n T K) ((), (), (), (), ()) 0 (400 * n + 400)) :
    V.Played P ps input n (start L l) (c ⫶ nil) := by
  obtain ⟨Λ, μ, P', N, s, rfl, rfl, ⟨rfl, own⟩, room, hμ, made⟩ := h
  have := own.withheld
  exact (matches_den (shown _ _ _) room hμ).played made

variable {P : Prog Ω Empty} {u : Alg S (List Bool)} (h : V.Played P ps input n x (hosted c ⫶ nil))
  (sim : Sim V.ans c x u K) (closed : ∀ q, (V.call q).Closed) (asks : u.Asks V.ans V.ok) (hm : m ≤ 64 * n)
include h sim closed asks hm

/-- The program executes the text, if that makes at most `E` calls and rounds in every execution. -/
theorem Played.executes (events : u.events (.on V.ans) ≤ E) (hn : 6 + K + (K + 1) * E < n) :
    Executes ar V.fair ps input P (u.Shown V.display) fun (r : BitVec m) y => r = word m y ∧ u.Out V.ans y := by
  refine (h m hm).mono fun l o r run result => ?_
  obtain _ | y := o
  · exact (sim.completes (by omega) asks events hn run).elim
  · obtain ⟨y, rfl, out, shown⟩ := sim.shows (closed_withCalls closed) (by omega) asks run
    exact ⟨y, Behavior.to_loose shown, result.trans (outBits_enc ..), out⟩

end View

/-- A text without calls runs to its output. -/
theorem _root_.QL.Sim.loose {c v : BinaryTree} {t : Alg noInterface (List Bool)} {K E : ℕ} {l} (h : Sim ⊤ c v t K)
    (events : t.events (.on ⊤) ≤ E) (sure : t.Sure ⊤ (· = l)) :
    Loose (6 + K + (K + 1) * E) v (hosted c ⫶ nil) (BinaryTree.bits l) nil := by
  have cost : t.wp (.det (fun q : Empty => q.elim) 1) 1 0 ≤ E := (Alg.wp_det_le fun q : Empty => q.elim).trans events
  have out := Alg.Sure.out_det (fun b o => sure b (o.mono fun q : Empty => q.elim)) cost
  have run := h.eval (κ := circ) (r := 0) (B := K * E) (fun q : Empty => q.elim) out
    ((Alg.wp_det_le_mul le_rfl fun q : Empty => q.elim).trans (by push_cast; gcongr)) nil
  exact ((steps_hosted c v).loose.trans (enc_bits l ▸ run)).mono (by nlinarith)

/-- There are no calls. -/
@[expose] def idleView : View .empty noInterface := ⟨fun q : Empty => q.elim, ⊤, ⊤, ⊤⟩

theorem shownBy_idleView {M Γ Q} {H : Handler (Rec .empty) M Γ Q} {r w k} : idleView.ShownBy H r w k :=
  fun _ _ total _ _ _ _ _ _ _ _ _ => .top total fun _ _ (q : Empty) => q.elim

section
variable [InterfaceCode S] [DecidableEq Ω] {V : View ar S} {P : Prog Ω Empty} {ps : List ℕ} {input : List Word}
  {c : BinaryTree} {w n m L E B : ℕ} {t : Alg S (List Bool)} (h : Follows V.ans c input L E B t)
  (played : V.Played P ps input n (start L input) (hosted c ⫶ nil)) (hn : B ≤ n) (closed : ∀ q, (V.call q).Closed)
  (asks : t.Asks V.ans V.ok) (hm : m ≤ 64 * n)
include h played hn closed asks hm

theorem Follows.executes (events : t.events (.on V.ans) ≤ E) :
    Executes ar V.fair ps input P (t.Shown V.display) fun (r : BitVec m) y => r = word m y ∧ t.Out V.ans y :=
  have ⟨_, sim, _⟩ := h; played.executes sim closed asks hm events (by omega)

end

end QL.Machine
