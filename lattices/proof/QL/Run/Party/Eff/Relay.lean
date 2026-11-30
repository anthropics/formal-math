/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Stepwise

/-! # Interpreters between a party and its host: coins from a tape, answers from a list, records with each message -/

public section

namespace QL

open Cryptography Process QL.BinaryTree

/-! ## An interpreter that serves some calls and passes on the others -/

/-- At a call `v` in the state `x` the function `F` names the program that answers (`id`, or `circ` if the call is
passed on), its argument and the new state. -/
private abbrev Relays (F out : BinaryTree → BinaryTree → BinaryTree) : BinaryTree → ℕ → Prop :=
  Interprets foreign (fun x v _ => (F v x).hd) (fun x v _ l r => (F v x).tl ⫶ r ⫶ l) out

private theorem Relays.serve {F out J W v x a x'} (H : Relays F out J W) (l k) (e : F v x = (id ⫶ a) ⫶ x') :
    Steps (2 * W + 1) (x ⫶ v ⫶ circ ⫶ l) (J ⫶ k) (x' ⫶ a ⫶ l) (J ⫶ k) := by
  obtain ⟨R, enter, leave⟩ := H.call x v l k
  simp only [e] at enter leave
  exact ((enter.trans (Eval.id R)).trans (leave a)).mono (by omega)

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)}

/-! ## Coins from a tape -/

/-- A coin is the next bit of the tape `x`; a query is passed on. -/
private abbrev readTape (v x : BinaryTree) : BinaryTree := if v.hd = nil then (id ⫶ x.hd) ⫶ x.tl else (circ ⫶ v) ⫶ x

private theorem Cryptography.Plays.onTape {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {ans : AllowedAnswers S}
    {n W : ℕ} {v l J k : BinaryTree} {t : Process S α} (h : Plays ans nil n v l t)
    (H : Relays readTape (fun _ v => v) J W) (r : List Bool) :
    Plays ans k ((n + 1) * (2 * W + 1)) (enc r ⫶ v ⫶ l) (J ⫶ k) (t.tape r) := by
  induction h generalizing r with
  | ret run => exact .ret (((H.steps _ _ run).trans (H.halt ..)).loose.mono (by nlinarith))
  | coin run _ ih =>
    have bit : readTape (nil ⫶ nil) (enc r) = (id ⫶ enc (r.headD false)) ⫶ enc r.tail := by cases r <;> rfl
    rw [tape_bool]
    exact ((ih ..).pre ((H.steps _ _ run).trans (H.serve _ _ bit))).mono (by nlinarith)
  | ask run _ ih =>
    obtain ⟨R, enter, leave⟩ := H.call (enc r) ((nil ⫶ nil) ⫶ _) _ k
    exact (Plays.ask ((H.steps _ _ run).trans enter).loose fun a ha => (ih a ha r).pre (leave _)).mono (by nlinarith)

/-- One run of the party, with the bits of the tape `r` in place of its coins. -/
theorem Cryptography.Runs.onTape {t : ∀ i, Process (S i) (β i)} {r : Γ.ι → List Bool} (h : Runs Γ ans t)
    (hr : Poly Γ r) :
    Runs Γ ans fun i => (t i).tape (r i) := by
  obtain ⟨c, T, hT, plays⟩ := h.plays
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨J, W, hW, relays⟩ : ∃ᵈ J, ∃ W, _ ∧ Relays readTape (fun _ v => v) J W := exists_interprets
  obtain ⟨init, _, hinit, inits⟩ := hr.1.cons (Computes.inp.cons (.const (c ⫶ nil)))
  obtain ⟨n, hn, fair⟩ := h.exists_fair
  exact .of_plays ⟨comp init J, _, (hinit.add (.const 1)).add ((hT.add (.const 1)).mul
      (((PBd.const 2).mul (hW _)).add (.const 1))), fun i k => ((plays i nil).onTape relays _).via (inits i)⟩
    ⟨n, hn, fun i => (fair i).tape _⟩
    (h.small.mono fun i _ o => out_iff_next.2 ((out_iff_next.1 o).imp fun _ => (fair i).next_tape))
    ⟨K, hK, fun i q o => asks i q ((fair i).asked_tape o)⟩

/-! ## Answers from a list -/

/-- The state `nil ⫶ l` lists the exchanges that are to come: read an answer, or stop at the query. -/
private abbrev Replies : BinaryTree → ℕ → Prop :=
  Interprets foreign (fun _ _ _ => id ⫶ nil)
    (fun x v _ l _ => if x.tl = nil then nil ⫶ (nil ⫶ v.tl) ⫶ nil else (nil ⫶ x.tl.tl) ⫶ x.tl.hd.tl ⫶ l)
    fun x v => if x = nil then v else (nil ⫶ nil) ⫶ v

private theorem Cryptography.Plays.replies {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {ans : AllowedAnswers S}
    {n v st I s} {t : Process S α} (h : Plays ans nil n v st t) (certain : t.Certain) (H : Replies I s) (k) {l x}
    (hx : t.Next ans l x) : Steps ((n + 2) * (2 * s + 1)) ((nil ⫶ enc l) ⫶ v ⫶ st) (I ⫶ k) (enc x) k := by
  induction h generalizing l with
  | ret h =>
    obtain ⟨rfl, rfl⟩ := hx
    exact ((H.steps _ k h).trans (H.halt ..)).mono (by nlinarith)
  | coin => exact certain.elim
  | ask h _ ih =>
    obtain ⟨R, enter, leave⟩ := H.call (nil ⫶ enc l) _ _ k
    have served := ((H.steps _ k h).trans enter).trans ((Eval.id R).trans (leave nil))
    obtain ⟨rfl, rfl⟩ | ⟨a, l, ha, rfl, hx⟩ := hx
    · exact (served.trans (H.halt ..)).mono (by nlinarith)
    · exact (served.trans (ih a ha (certain a) hx)).mono (by nlinarith)

/-- The next message is computed from the tape and the exchanges so far. -/
theorem Cryptography.Runs.poly_msg {t : ∀ i, Process (S i) (β i)} (h : Runs Γ ans t) :
    Poly (Γ.ext (fun i => List Bool × History (S i)) fun i p => Consistent ((t i).msg p.1) p.2 ∧
      ∀ e ∈ p.2, ans i e.1 e.2) fun p => (t p.1).msg p.2.1.1 p.2.1.2 := by
  have now := Poly.var (Γ := Γ) (P := fun i (p : List Bool × History (S i)) =>
    Consistent ((t i).msg p.1) p.2 ∧ ∀ e ∈ p.2, ans i e.1 e.2)
  obtain ⟨c, T, hT, plays⟩ := ((h.le Ctx.Le.refl.ext).onTape now.fst).plays
  obtain ⟨m, hm, small⟩ := h.small_next
  obtain ⟨I, s, hs, H⟩ : ∃ᵈ I, ∃ s, _ ∧ Replies I s := exists_interprets
  obtain ⟨_, _, time, start⟩ := ((Computes.const nil).cons now.snd.list_reverse.1).cons
    (Computes.inp.cons (.const (c ⫶ nil)))
  exact ⟨⟨_, _, (time.add ((hT.add (.const 2)).mul (((PBd.const 2).mul (hs _)).add (.const 1)))).add (.const 1),
      fun p => (start p).comp fun k => (plays p nil).replies (certain_tape ..) H k (next_msg p.2.2)⟩,
    hm.weaken.of_le fun p => small _ _ ⟨_, _, next_msg p.2.2⟩⟩

/-- The content of the first message on the empty tape. -/
theorem Cryptography.Runs.first_message {u : ∀ i, Process (S i) (β i)} (h : Cryptography.Runs Γ ans u) :
    PolyT Γ fun i => (enc ((u i).msg [] [])).tl :=
  have start : Poly Γ fun i => (([] : List Bool), ([] : History (S i))) := .mk .nil .nil
  have message := h.poly_msg.le (Ctx.Le.refl.cut start fun _ => ⟨trivial, nofun⟩)
  message.tl

/-! ## Messages that carry the records -/

section
variable {S : Interface} {α : Type} {ans : AllowedAnswers S}

/-- The queries of `S`, each with the records so far, the latest first. -/
private abbrev told (S : Interface) : Interface := ⟨S.Query × List BinaryTree, fun q => S.Answer q.1⟩

@[instance_reducible]
private instance [InterfaceCode S] : InterfaceCode (told S) :=
  ⟨fun q => InterfaceCode.q q.1 ⫶ enc q.2, fun q => InterfaceCode.a q.1⟩

/-- The answers that are allowed do not depend on the records. -/
private abbrev AllowedAnswers.told (ans : AllowedAnswers S) : AllowedAnswers (told S) := fun q => ans q.1

/-- The party that sends the records `l` and those of the text with each message. -/
private def telling : Text S α → List BinaryTree → Process (told S) (α × List BinaryTree)
  | .ret a, l => .ret (a, l)
  | .ask (.inl q) k, l => .ask (q, l) fun a => telling (k a) l
  | .ask (.inr v) k, l => telling (k ()) (v :: l)
  | .draw μ k, l => .draw μ fun b => telling (k b) l

private theorem next_telling [InterfaceCode S] {t : Text S α} {r l x} (kept : List BinaryTree)
    (next : (party (t.tape r)).Next ans l x) : ∃ l' : History (told S),
      (l'.map fun e => enc e.2) = (l.map fun e => enc e.2) ∧ ((telling t kept).tape r).Next ans.told l'
        (x.map (·, (upTo (t.tape r) l).1.reverse ++ kept) (·, (upTo (t.tape r) l).1.reverse ++ kept)) := by
  induction t using text_induction generalizing r l kept with
  | ret a =>
    obtain ⟨rfl, rfl⟩ := next
    exact ⟨[], rfl, rfl, rfl⟩
  | put q k ih =>
    obtain ⟨rfl, rfl⟩ | ⟨a, l, ha, rfl, next⟩ := next
    · exact ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨l', same, later⟩ := ih a kept next
      exact ⟨⟨(q, kept), a⟩ :: l', congrArg _ same, .inr ⟨a, l', ha, rfl, by simpa [tape, upTo] using later⟩⟩
  | record v k ih => simpa [telling, tape, upTo] using ih () (v :: kept) next
  | draw μ k ih =>
    rw [telling, tape, tape] at *
    split at next <;> simp only [*, dite_true, dite_false]

private theorem fair_telling {t : Text S α} {n} (h : t.Fair (ans.add ⊤) n) (kept) :
    (telling t kept).Fair ans.told n := by
  induction h generalizing kept with
  | ret => exact .ret
  | coin _ ih => exact .coin fun b => ih b kept
  | @ask _ q _ _ ih =>
    obtain q | v := q
    exacts [.ask (S := told S) (q := (q, kept)) fun a ha => ih a ha kept, (ih () trivial _).mono (Nat.le_succ _)]

variable [InterfaceCode S] [Enc α]

/-- A coin is passed on, a query is passed on with the records `x`, a record is kept. -/
private abbrev keepRecords (v x : BinaryTree) : BinaryTree :=
  if v.hd = nil then (circ ⫶ v) ⫶ x
  else if v.tl.hd = nil then (circ ⫶ (nil ⫶ nil) ⫶ v.tl.tl ⫶ x) ⫶ x else (id ⫶ nil) ⫶ v.tl.tl ⫶ x

private theorem Cryptography.Plays.telling {n W : ℕ} {v l J k : BinaryTree} {t : Text S α}
    (h : Plays (ans.add ⊤) nil n v l t) (H : Relays keepRecords (fun x v => v ⫶ x) J W) (kept : List BinaryTree) :
    Plays ans.told k ((n + 1) * (2 * W + 1)) (enc kept ⫶ v ⫶ l) (J ⫶ k) (telling t kept) := by
  induction h generalizing kept with
  | ret run => exact .ret (((H.steps _ _ run).trans (H.halt ..)).loose.mono (by nlinarith))
  | coin run _ ih =>
    obtain ⟨R, enter, leave⟩ := H.call (enc kept) (nil ⫶ nil) _ k
    exact (Plays.coin ((H.steps _ _ run).trans enter).loose fun b => (ih b kept).pre (leave _)).mono (by nlinarith)
  | @ask _ _ _ _ _ q _ run _ ih =>
    obtain q | w := q
    · obtain ⟨R, enter, leave⟩ := H.call (enc kept) ((nil ⫶ nil) ⫶ nil ⫶ InterfaceCode.q q) _ k
      exact (Plays.ask (S := told S) (q := (q, kept)) ((H.steps _ _ run).trans enter).loose
        fun a ha => (ih a ha kept).pre (leave _)).mono (by nlinarith)
    · have record : keepRecords ((nil ⫶ nil) ⫶ (nil ⫶ nil) ⫶ w) (enc kept) = (id ⫶ nil) ⫶ enc (w :: kept) := rfl
      exact ((ih () trivial (w :: kept)).pre ((H.steps _ _ run).trans (H.serve _ _ record))).mono (by nlinarith)

/-- The records are queries, and there are few of them. -/
private theorem size_telling {t : Text S α} {n K : ℕ} (h : t.Fair (ans.add ⊤) n)
    (asks : ∀ q, t.Asked (ans.add ⊤) q → (InterfaceCode.q q).size ≤ K)
    (outs : ∀ a, t.CanReturn (ans.add ⊤) a → leafCount a ≤ K) {kept l x} (hx : (telling t kept).Next ans.told l x) :
    leafCount x ≤ 2 + K + leafCount kept + n * K := by
  induction h generalizing kept l with
  | @ret _ a =>
    obtain ⟨-, rfl⟩ := hx
    have := outs a rfl
    change 1 + 1 + (leafCount a + leafCount kept) ≤ _
    omega
  | coin _ ih =>
    obtain ⟨b, hb, hx⟩ := hx
    exact (ih b (fun q o => asks q ⟨b, hb, o⟩) (fun a o => outs a ⟨b, hb, o⟩) hx).trans (by rw [add_one_mul]; omega)
  | @ask n q f _ ih =>
    have rest a (ha : ans.add ⊤ q a) {kept l} :=
      ih a ha (fun q o => asks q (.inr ⟨a, ha, o⟩)) (fun b o => outs b ⟨a, ha, o⟩) (kept := kept) (l := l)
    have size := asks q (.inl rfl)
    rw [add_one_mul]
    obtain q | w := q
    · obtain ⟨-, rfl⟩ | ⟨a, l, ha, -, hx⟩ := hx
      · change 1 + (InterfaceCode.q q).size ≤ K at size
        change 1 + ((InterfaceCode.q q).size + leafCount kept) ≤ _
        omega
      · exact (rest a ha hx).trans (by omega)
    · have later := rest () trivial hx
      change 1 + 1 + w.size ≤ K at size
      change _ ≤ 2 + K + (w.size + leafCount kept) + n * K at later
      omega

end

private theorem Cryptography.Runs.telling {t : ∀ i, Text (S i) (β i)} (h : Runs Γ (fun i => (ans i).add ⊤) t) :
    Runs Γ (fun i => (ans i).told) fun i => telling (t i) [] := by
  obtain ⟨c, T, hT, plays⟩ := h.plays
  obtain ⟨n, hn, fair⟩ := h.exists_fair
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨O, hO, outs⟩ := h.small
  obtain ⟨J, W, hW, relays⟩ : ∃ᵈ J, ∃ W, _ ∧ Relays keepRecords (fun x v => v ⫶ x) J W := exists_interprets
  obtain ⟨init, _, hinit, inits⟩ := (Computes.const nil).cons ((Computes.inp (Γ := Γ)).cons (.const (c ⫶ nil)))
  have bound := (((PBd.const 2).add (hK.max hO)).add (.const 1)).add (hn.mul (hK.max hO))
  have short i l y (o : (QL.telling (t i) []).Next (ans i).told l y) :
      leafCount y ≤ 2 + max (K i) (O i) + 1 + n i * max (K i) (O i) := size_telling (fair i)
    (fun q o => le_max_of_le_left (asks i q o)) (fun a o => le_max_of_le_right (outs i a o)) o
  exact .of_plays ⟨comp init J, _, (hinit.add (.const 1)).add ((hT.add (.const 1)).mul
      (((PBd.const 2).mul (hW _)).add (.const 1))), fun i k => ((plays i nil).telling relays []).via (inits i)⟩
    ⟨n, hn, fun i => fair_telling (fair i) []⟩
    ⟨_, bound, fun i y o => have ⟨l, o⟩ := out_iff_next.1 o; (Nat.le_add_left ..).trans (short i l _ o)⟩
    ⟨_, bound, fun i q o => have ⟨l, o⟩ := asked_iff_next.1 o; (Nat.le_add_left ..).trans (short i l _ o)⟩

private theorem telling_certain {α : Type} {t : Text silent α} (h : t.Certain) (kept) :
    telling t kept = .ret (t.value, (t.upTo []).1.reverse ++ kept) := by
  induction t using text_induction generalizing kept with
  | ret => rfl
  | put q => exact q.elim
  | record v k ih => simpa [telling, upTo, Process.value] using ih () (h ()) (v :: kept)
  | draw => exact h.elim

/-- One run on the tape gives the records and the output. -/
theorem Cryptography.Runs.poly_traced {t : ∀ i, Text Cryptography.silent (β i)} {r : Γ.ι → List Bool}
    (h : Runs Γ (fun _ => AllowedAnswers.add ⊤ ⊤) t) (hr : Poly Γ r) :
    Poly Γ fun i => ((upTo ((t i).tape (r i)) []).1, Process.value ((t i).tape (r i))) := by
  have run : Poly Γ fun i => (Process.value ((t i).tape (r i)), (upTo ((t i).tape (r i)) []).1.reverse ++ []) :=
    (@first_message _ _ (_) _ _ _ _ (h.onTape hr).telling).congr fun i => by rw [telling_certain (certain_tape ..)]; rfl
  exact (run.snd.list_reverse.mk run.fst).congr fun p => by simp

/-- The run on a tape is interrupted at each query; the records so far come with each message. -/
theorem Cryptography.Runs.exists_stepwise_upTo {t : ∀ i, Text (S i) (β i)} (h : Runs Γ (fun i => (ans i).add ⊤) t)
    (input : PBd Γ fun i => (Γ.inp i).size) (unary : Γ.Unary) :
    ∃ kept : ∀ i, List Bool × History (S i) → List (ℕ × ℕ) × ℕ, Stepwise Γ
      (fun i s => Consistent (fun l => (upTo ((t i).tape s.1) l.reverse).2) s.2 ∧ ∀ e ∈ s.2, ans i e.1 e.2)
      (fun i s => upTo ((t i).tape s.1) s.2.reverse) kept := by
  let now i (s : List Bool × History (S i)) := upTo ((t i).tape s.1) s.2.reverse
  obtain ⟨kept, once⟩ := h.telling.exists_stepwise input unary
    (said := fun i s => (now i s).2.map (·, (now i s).1.reverse ++ []) (·, (now i s).1.reverse ++ []))
    (ok := fun i s => Consistent (fun l => (now i (s.1, l)).2) s.2 ∧ ∀ e ∈ s.2, ans i e.1 e.2) fun i s ok =>
      have ⟨l, same, next⟩ := next_telling [] (next_upTo ok)
      ⟨l.reverse, by rw [List.map_reverse, same, List.map_reverse, List.reverse_reverse], by
        rwa [List.reverse_reverse]⟩
  refine ⟨kept, once.map (f := fun _ y => ((y.elim Prod.snd Prod.snd).reverse, y.map Prod.fst Prod.fst)) ?_
    fun i s _ => ?_⟩
  · poly
  · change _ = now i s
    rcases now i s with ⟨_, _ | _⟩ <;> simp

end QL
