/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Rounds
public import QL.Quantum.Texts.Basic
public import QL.Text.Alg.Records.Shown
import QL.Run.Party.Texts.Coined
import QL.Text.Alg.Records.Queries
import QL.Run.Party.Texts.Unfold

/-! # The next message as a function of the answers so far (the classical control in the proofs of P03 Fact 2.2 and P02
Lemma 19.4)

The text is unfolded to a party, which is played on the answers so far; its run is interrupted at each call. -/

public section

namespace QL

open Cryptography Process Alg
open scoped ENNReal

/-! ## An efficient text on a tape: its records and its next message are computed -/

namespace Cryptography.Process

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S}

/-- As long as the answers lie in `ans`, nothing is drawn. -/
@[expose] def CertainOn (ans : AllowedAnswers S) : Process S α → Prop
  | ret _ => True
  | ask q k => ∀ a, ans q a → (k a).CertainOn ans
  | draw .. => False

theorem CertainOn.bind {t : Process S α} {k : α → Process S β} (h : t.CertainOn ans)
    (hk : ∀ a, t.CanReturn ans a → (k a).CertainOn ans) : (t.bind k).CertainOn ans := by
  induction t with
  | ret => exact hk _ rfl
  | ask _ _ ih => exact fun a ha => ih a (h a ha) fun b o => hk b ⟨a, ha, o⟩
  | draw => exact h

theorem _root_.QL.Alg.Unfolds.certainOn {t : Alg S α} {u} (h : t.Unfolds ans u) : u.CertainOn (ans.add ⊤) := by
  induction h with
  | pure => trivial
  | ask | note => exact fun _ _ => trivial
  | bind h _ ih ih' => exact ih.bind fun a o => ih' a (h.out.1 o)
  | loop _ ih => exact ih

/-- A party that does only what `t` may do is `t`, if neither draws. -/
theorem CertainOn.same {t u : Process S α} (ht : t.CertainOn ans) (hu : u.Certain)
    (next : ∀ l x, u.Next ans l x → t.Next ans l x) : Near ans 0 u t := by
  induction u generalizing t with
  | ret a =>
    rcases t with b | ⟨q, k⟩ | _
    · obtain ⟨-, ⟨⟩⟩ := next [] _ ⟨rfl, rfl⟩; exact .refl le_rfl
    · obtain ⟨-, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩, _⟩ := next [] _ ⟨rfl, rfl⟩
    · exact ht.elim
  | ask q f ih =>
    rcases t with b | ⟨q', k⟩ | _
    · obtain ⟨-, ⟨⟩⟩ := next [] _ (.inl ⟨rfl, rfl⟩)
    · obtain ⟨-, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩, _⟩ := next [] _ (.inl ⟨rfl, rfl⟩)
      refine .ask fun a fair => ih a (ht a fair) (hu a) fun l x later => ?_
      obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, ⟨⟩, later⟩ := next _ x (.inr ⟨a, l, fair, rfl, later⟩)
      exact later
    · exact ht.elim
  | draw => exact hu.elim

end Cryptography.Process

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] {ex : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Text (S i) (β i)}

/-- The exchanges are those of `u` on the tape, with answers in `ans`. -/
@[expose]
def Cryptography.Along {S : Interface} {α : Type} (ans : AllowedAnswers S) (u : List Bool → Text S α)
    (s : List Bool × History S) : Prop :=
  Consistent (fun l => (Caller.next u (s.1, l)).2) s.2 ∧ ∀ e ∈ s.2, ans e.1 e.2

section
variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {u : List Bool → Text S α} {d : S.Query}
  {K : ∀ q, PMF (S.Answer q)}

/-- The law of one exchange. -/
@[expose] noncomputable def Cryptography.exchangeLaw (u : List Bool → Text S α) (d : S.Query)
    (K : ∀ q, PMF (S.Answer q)) (s : List Bool × History S) : PMF (List Bool × History S) :=
  (K ((Caller.next u s).2.elim id fun _ => d)).map fun a =>
    (s.1, if (Caller.next u s).2.isLeft then ⟨_, a⟩ :: s.2 else s.2)

theorem Cryptography.Along.exchange {s} (h : Along ans u s) {a : S.Answer ((Caller.next u s).2.elim id fun _ => d)}
    (ha : (Caller.next u s).2.isLeft → ans _ a) :
    Along ans u (s.1, if (Caller.next u s).2.isLeft then ⟨_, a⟩ :: s.2 else s.2) := by
  split
  next query =>
    refine ⟨⟨?_, h.1⟩, List.forall_mem_cons.2 ⟨ha query, h.2⟩⟩
    obtain ⟨q, e⟩ := Sum.isLeft_iff.1 query
    exact e.trans (by simp [e])
  next => exact h

theorem Cryptography.Along.asked {s q} (h : Along ans u s) (certain : (u s.1).Certain)
    (e : (Caller.next u s).2 = .inl q) :
    (u s.1).party.Asked ans q := by
  refine asked_iff_next.2 ⟨s.2.reverse, next_iff_top.2 ⟨e ▸ ?_, by simpa using h.2⟩⟩
  simpa [Caller.next] using certain.follows.next (l := s.2.reverse) (by simpa [Caller.next] using h.1)

private theorem walk_follows {r} {v : Process S α} {l} (H : v.Follows (fun l => (Caller.next u (r, l)).2) l) {n}
    (calls : v.CallsOn ans n) (sure : ∀ q, v.Asked ans q → ∀ a ∈ (K q).support, ans q a) :
    (walkLaw (exchangeLaw u d K) (.pure (r, l)) n).map (fun s => (Caller.next u s).2) = (v.call K).map .inr := by
  induction H generalizing n with
  | @ret l y e =>
    have idle : walkLaw (exchangeLaw u d K) (.pure (r, l)) n = .pure (r, l) := by
      clear calls
      induction n <;> simp [walkLaw, exchangeLaw, PMF.map, Function.comp_def, *]
    simp [idle, PMF.pure_map, e]
  | @ask l q k e _ ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' calls.1
    have step : exchangeLaw u d K (r, l) = (K q).map fun a => (r, ⟨q, a⟩ :: l) := by
      unfold exchangeLaw
      rw [show (Caller.next u (r, l)).2 = .inl q from e]
      rfl
    rw [walkLaw_succ', step, PMF.bind_map, PMF.map_bind, call_ask, PMF.map_bind]
    exact PMF.bind_congr_support fun a ha => ih a (calls.2 a (sure q (.inl rfl) a ha))
      fun q' o => sure q' (.inr ⟨a, sure q (.inl rfl) a ha, o⟩)

/-- Enough exchanges carry the party out. -/
theorem Cryptography.map_walkLaw_exchange {r n} (certain : (u r).Certain) (calls : (u r).party.CallsOn ans n)
    (sure : ∀ q, (u r).party.Asked ans q → ∀ a ∈ (K q).support, ans q a) :
    (walkLaw (exchangeLaw u d K) (.pure (r, [])) n).map (fun s => (Caller.next u s).2) =
      ((u r).party.call K).map .inr := walk_follows certain.follows calls sure

end

/-- `m` bounds the length of the tape and the number of queries. -/
theorem EffT.exists_taped (h : EffT Γ ex ans t) (input : PBd Γ fun i => (Γ.inp i).size) (unary : Γ.Unary)
    {L : Γ.ι → ℕ} (hL : PolyU Γ L) :
    ∃ (m : Γ.ι → ℕ) (u : ∀ i, List Bool → Text (S i) (β i)) (kept : ∀ _, _ → List (ℕ × ℕ) × ℕ), PBd Γ m ∧
      Stepwise Γ (fun i => Along (ans i) (u i)) (fun i => Caller.next (u i)) kept ∧
      ∀ i, (∀ n, m i ≤ n → (t i).Taped (ans i) (err (ex i) (L i)) n (u i)) ∧ ∀ r, (u i r).party.CallsOn (ans i) (m i) ∧
        ∀ l x, (u i r).party.Next (ans i) l x → (t i).party.Next (ans i) l x := by
  obtain ⟨w, hw, near⟩ := h.prec .refl hL
  obtain ⟨m, hm, fair⟩ := hw.exists_fair
  obtain ⟨kept, once⟩ := hw.exists_stepwise_upTo input unary
  refine ⟨m, fun i => (w i).tape, kept, hm, once, fun i => ⟨fun n hn => ⟨certain_tape _, ?_⟩, fun r => ?_⟩⟩
  · exact (((fair i).near_tape hn).trans (near i)).mono (zero_add _).le
  · rw [party_tape]
    exact ⟨(fair i).party.callsOn_tape r,
      fun l x o => (near i).party.next l x ((fair i).party.next_tape o)⟩

/-- A text that draws nothing needs no tape. -/
theorem EffT.exists_untaped (h : EffT Γ ex ans t) (input : PBd Γ fun i => (Γ.inp i).size) (unary : Γ.Unary)
    (certain : ∀ i, (t i).CertainOn ((ans i).add ⊤)) :
    ∃ (u : ∀ i, List Bool → Text (S i) (β i)) (kept : ∀ _, _ → List (ℕ × ℕ) × ℕ),
      Stepwise Γ (fun i => Along (ans i) (u i)) (fun i => Caller.next (u i)) kept ∧
      ∀ i, (u i []).Certain ∧ Process.Near ((ans i).add ⊤) 0 (u i []) (t i) := by
  obtain ⟨w, hw, near⟩ := h.prec .refl (Poly.un_const 0)
  obtain ⟨m, -, fair⟩ := hw.exists_fair
  obtain ⟨kept, once⟩ := hw.exists_stepwise_upTo input unary
  exact ⟨fun i => (w i).tape, kept, once, fun i => ⟨certain_tape .., (certain i).same (certain_tape ..)
    fun l x o => (near i).next l x ((fair i).next_tape o)⟩⟩

end

/-! ## The next message -/

variable {Q A α : Type} {ans : AllowedAnswers (functionInterface Q A)}

/-- From the answers so far: the output, or the next query. `Seen` reads off the type which answers `ans` occur. -/
@[expose] def Next (_ans : AllowedAnswers (functionInterface Q A)) (α : Type) : Type := List A → α ⊕ Q

namespace Next

/-- The lists of answers that may occur. -/
inductive Seen (nx : Next ans α) : List A → Prop
  | nil : Seen nx []
  | snoc {o q b} : Seen nx o → nx o = .inr q → ans q b → Seen nx (o ++ [b])

/-- After the answers `o` the expectation of `f` at the output is at most `G o`, if `O` answers. -/
@[expose] def Above (nx : Next ans α) (O : Q → PMF A) (f : α → ℝ≥0∞) (G : List A → ℝ≥0∞) : Prop :=
  ∀ o, nx.Seen o → (nx o).elim f (fun q => ∑' b, O q b * G (o ++ [b])) ≤ G o

theorem Seen.mem {nx : Next ans α} {o} (h : nx.Seen o) : ∀ b ∈ o, ∃ v q, nx.Seen v ∧ nx v = .inr q ∧ ans q b := by
  induction h with
  | nil => exact nofun
  | snoc h e hy ih => exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 ⟨_, _, h, e, hy⟩⟩

end Next

/-- Calls are seen with their answers, and records are seen. -/
@[expose] def Display.aloud (ans : AllowedAnswers (functionInterface Q A)) :
    Display (functionInterface Q A) ((Q × A) ⊕ BinaryTree) :=
  ⟨fun q l y => l = [] ∧ y = none ∨ ∃ b, l = [.inl (q, b)] ∧ ans q b ∧ ∀ b' ∈ y, b' = b,
    fun v l y => l = [] ∧ y = none ∨ l = [.inr v]⟩

theorem Display.answers_aloud : (Display.aloud ans).Answers ans := fun _ _ _ call => by
  obtain ⟨-, ⟨⟩⟩ | ⟨b, -, fair, same⟩ := call
  exact same _ rfl ▸ fair

/-- The calls of an execution are paid for. -/
theorem Alg.Shown.sum_calls_le {t : Alg (functionInterface Q A) α} {l y} (run : t.Shown (.aloud ans) l y) (p : Q → ℕ) :
    (((l.filterMap Sum.getLeft?).map fun e => p e.1).sum : ℕ) ≤ t.total ans p := by
  refine le_self_add.trans (run.le_wp (μ := fun l => (((l.filterMap Sum.getLeft?).map fun e : Q × A => p e.1).sum : ℕ))
    (p := fun q => (p q : ℕ)) (τ := 0) (f := 0) Display.answers_aloud Nat.cast_zero (by simp) ?_ ?_)
  · rintro q _ _ (⟨rfl, -⟩ | ⟨_, rfl, -⟩) <;> simp
  · rintro _ _ _ (⟨rfl, -⟩ | rfl) <;> exact Nat.cast_zero

/-- An exchange of the party as an event. -/
private def heard : (Σ q, (functionInterface Q A ⊞ markSig).Answer q) → (Q × A) ⊕ BinaryTree
  | ⟨.inl q, b⟩ => .inl (q, b)
  | ⟨.inr v, _⟩ => .inr v

private theorem Alg.Unfolds.shown {t : Alg (functionInterface Q A) α} {u l x} (H : t.Unfolds ans u)
    (next : u.Next (ans.add ⊤) l x) : t.Shown (.aloud ans) (l.map heard) x.getRight? := by
  induction H generalizing l with
  | pure a => exact ⟨by rw [next.1]; rfl, by simp [next.2]⟩
  | ask q =>
    obtain ⟨rfl, rfl⟩ | ⟨b, _, fair, rfl, rfl, rfl⟩ := next
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨b, rfl, fair, by simp⟩]
  | note v =>
    obtain ⟨rfl, rfl⟩ | ⟨_, _, -, rfl, rfl, rfl⟩ := next
    exacts [.inl ⟨rfl, rfl⟩, .inr rfl]
  | bind first _ ih ih' =>
    obtain ⟨q, rfl, within⟩ | ⟨_, _, a, rfl, before, after⟩ := next_bind.1 next
    · exact .inl ⟨ih within, rfl⟩
    · exact List.map_append ▸ (ih before).bind (ih' a ((ih before).out Display.answers_aloud) after)
  | loop _ ih =>
    obtain ⟨one, e⟩ | ⟨_, s | a, _, one, rest, e⟩ := ih next <;> rw [e]
    · exact .within one
    · exact one.more rest
    · cases x
      exacts [by simpa [rest.1] using .ended one, by simpa [rest.1, rest.2 _ rfl] using one.last]

namespace Cryptography.Process

/-- The calls and records of the party, if the members of the list answer its queries in turn. -/
@[expose] noncomputable def log : Text (functionInterface Q A) α → List A → List ((Q × A) ⊕ BinaryTree)
  | ret _, _ | ask (.inl _) _, [] => []
  | ask (.inl q) k, b :: o => .inl (q, b) :: log (k b) o
  | ask (.inr v) k, o => .inr v :: log (k ()) o
  | draw μ k, o => log (k μ.support_nonempty.some) o

/-- The message that follows them. -/
@[expose] noncomputable def control (ans : AllowedAnswers (functionInterface Q A)) :
    Text (functionInterface Q A) α → QL.Next ans α
  | ret a, _ => .inl a
  | ask (.inl q) _, [] => .inr q
  | ask (.inl _) k, b :: o => control ans (k b) o
  | ask (.inr _) k, o => control ans (k ()) o
  | draw μ k, o => control ans (k μ.support_nonempty.some) o

variable (w : Text (functionInterface Q A) α)

/-- The calls so far. -/
noncomputable abbrev called (o : List A) : List (Q × A) := (w.log o).filterMap Sum.getLeft?

/-- The records so far. -/
noncomputable abbrev marks (o : List A) : List BinaryTree := (w.log o).filterMap Sum.getRight?

variable {w} {o : List A}

/-- Answers after the end are not read. -/
theorem control_append {y} (e : w.control ans o = .inl y) (l) :
    w.control ans (o ++ l) = .inl y ∧ w.log (o ++ l) = w.log o := by
  induction w using text_induction generalizing o with
  | ret => exact ⟨e, rfl⟩
  | put q k ih =>
    cases o
    · cases e
    · exact (ih _ e).imp_right (congrArg (_ :: ·))
  | record v k ih => exact (ih () e).imp_right (congrArg (_ :: ·))
  | draw μ k ih => exact ih _ e

private theorem log_nil : w.log [] = (w.marks []).map .inr := by
  induction w using text_induction with
  | ret | put => rfl
  | record v k ih => exact congrArg _ (ih ())
  | draw μ k ih => exact ih _

/-- One more answer adds the call and the records that follow it. -/
theorem log_concat {q} (e : w.control ans o = .inr q) (b) :
    ∃ new : List BinaryTree, w.log (o ++ [b]) = w.log o ++ .inl (q, b) :: new.map .inr := by
  induction w using text_induction generalizing o with
  | ret => cases e
  | put q k ih =>
    cases o
    · cases e
      exact ⟨_, congrArg _ log_nil⟩
    · exact (ih _ e).imp fun _ => congrArg _
  | record v k ih => exact (ih () e).imp fun _ => congrArg _
  | draw μ k ih => exact ih _ e

theorem called_nil : w.called [] = [] := by rw [called, log_nil, List.filterMap_map]; simp

theorem called_concat {q} (e : w.control ans o = .inr q) (b) : w.called (o ++ [b]) = w.called o ++ [(q, b)] := by
  obtain ⟨new, log⟩ := log_concat e b
  simp [called, log, List.filterMap_map]

/-- If a query is next, all answers have been read. -/
theorem seen_of_asks {q} (fair : ∀ q, ∀ b ∈ o, ans q b) (e : w.control ans o = .inr q) : (w.control ans).Seen o := by
  induction o using List.reverseRecOn generalizing q with
  | nil => exact .nil
  | append_singleton o b ih =>
    cases x : w.control ans o with
    | inl y => cases (control_append x _).1.symm.trans e
    | inr q => exact (ih (fun q b hb => fair q b (by simp [hb])) x).snoc x (fair q b (by simp))

theorem called_prefix : (w.called o).map Prod.snd <+: o := by
  induction w using text_induction generalizing o with
  | ret => exact List.nil_prefix
  | put q k ih =>
    cases o
    exacts [List.nil_prefix, List.cons_prefix_cons.2 ⟨rfl, ih _⟩]
  | record v k ih => exact ih ()
  | draw μ k ih => exact ih _

/-- The events up to a call, or up to the end, are those on the answers among them. -/
theorem log_of_append {l₁ l₂} (e : w.log o = l₁ ++ l₂) (call : ∀ e ∈ l₂.head?, e.isLeft) :
    w.log ((l₁.filterMap Sum.getLeft?).map Prod.snd) = l₁ := by
  induction w using text_induction generalizing o l₁ with
  | ret => exact (List.nil_eq_append_iff.1 e).1.symm
  | put q k ih =>
    rcases l₁ with _ | ⟨_, l₁⟩
    · rfl
    cases o
    · cases e
    · obtain ⟨rfl, rest⟩ := List.cons.inj e
      exact congrArg _ (ih _ rest)
  | record v k ih =>
    rcases l₁ with _ | ⟨_, l₁⟩
    · cases (show l₂ = _ from e.symm)
      cases call _ rfl
    · obtain ⟨rfl, rest⟩ := List.cons.inj e
      exact congrArg _ (ih () rest)
  | draw μ k ih => exact ih _ e

theorem _root_.QL.Next.Seen.called (h : (w.control ans).Seen o) :
    (w.called o).map Prod.snd = o ∧ ∀ e ∈ w.called o, ans e.1 e.2 := by
  induction h with
  | nil => simp [called_nil]
  | snoc _ e fair ih => simpa [called_concat e, ih.1, or_imp, forall_and, fair] using ih.2

private theorem next_log (certain : w.Certain) (fair : ∀ e ∈ w.called o, ans e.1 e.2) :
    ∃ l, w.Next (ans.add ⊤) l ((w.control ans o).swap.map .inl id) ∧ l.map heard = w.log o := by
  induction w using text_induction generalizing o with
  | ret => exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | put q k ih =>
    rcases o with _ | ⟨b, o⟩
    · exact ⟨[], .inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨first, rest⟩ := List.forall_mem_cons.1 fair
      obtain ⟨l, next, e⟩ := ih b (certain b) rest
      exact ⟨_, .inr ⟨b, l, first, rfl, next⟩, congrArg _ e⟩
  | record v k ih =>
    obtain ⟨l, next, e⟩ := ih () (certain ()) fair
    exact ⟨_, .inr ⟨(), l, trivial, rfl, next⟩, congrArg _ e⟩
  | draw => exact certain.elim

/-- The expectation of `f` at the output, after the answers in the list. -/
private noncomputable def worth (O : Q → PMF A) (f : α → ℝ≥0∞) : Text (functionInterface Q A) α → List A → ℝ≥0∞
  | ask (.inl _) k, b :: o => worth O f (k b) o
  | ask (.inr _) k, o => worth O f (k ()) o
  | w, _ => ∑' y, w.party.call O y * f y

private theorem worth_nil {O f} : w.worth O f [] = ∑' y, w.party.call O y * f y := by
  induction w using text_induction with
  | ret | put | draw => rfl
  | record v k ih => exact ih ()

private theorem above_worth (certain : w.Certain) {O f} : (w.control ans).Above O f (w.worth O f) := by
  rintro o -
  induction w using text_induction generalizing o with
  | ret a => cases o <;> exact (PMF.tsum_pure_mul a f).ge
  | put q k ih =>
    rcases o with _ | ⟨b, o⟩
    · exact ((PMF.tsum_bind_mul ..).trans (tsum_congr fun _ => congrArg _ worth_nil.symm)).ge
    · exact ih b (certain b) o
  | record v k ih => exact ih () (certain ()) o
  | draw => exact certain.elim

variable (ans w) in
/-- The party `w` draws nothing, and it is the text `t` as long as the answers lie in `ans`. -/
structure Unrolls (t : Alg (functionInterface Q A) α) : Prop where
  certain : w.Certain
  unfolds : ∃ u, t.Unfolds ans u ∧ Near (ans.add ⊤) 0 w u

namespace Unrolls

variable {t : Alg (functionInterface Q A) α} (H : w.Unrolls ans t)
include H

/-- The events so far are those of an execution, which has returned if the control holds an output. -/
theorem shown (fair : ∀ e ∈ w.called o, ans e.1 e.2) : t.Shown (.aloud ans) (w.log o) (w.control ans o).getLeft? := by
  obtain ⟨u, unfolds, near⟩ := H.unfolds
  obtain ⟨l, next, e⟩ := next_log H.certain fair
  have run := unfolds.shown (near.next _ _ next)
  cases x : w.control ans o <;> simpa [x, e] using run

theorem asked {q} (h : (w.control ans).Seen o) (e : w.control ans o = .inr q) : t.Asked ans q := by
  obtain ⟨u, unfolds, near⟩ := H.unfolds
  obtain ⟨l, next, -⟩ := next_log H.certain h.called.2
  exact unfolds.asked.1 (near.asked _ (asked_iff_next.2 ⟨l, by simpa [e] using next⟩))

theorem out {y} (h : (w.control ans).Seen o) (e : w.control ans o = .inl y) : t.Out ans y :=
  Shown.out Display.answers_aloud (by simpa [e] using H.shown h.called.2)

theorem length_le (h : (w.control ans).Seen o) : o.length ≤ t.total ans 1 := by
  simpa [← congrArg List.length h.called.1] using (H.shown h.called.2).sum_calls_le 1

/-- A law that stays below all potentials of the control is the law of the text. -/
theorem dist {O : Q → PMF A} {K} (hO : ∀ q b, O q b ≠ 0 → ans q b)
    (below : ∀ f G, (w.control ans).Above O f G → ∑' y, K y * f y ≤ G []) : t.Dist (.one O) K := by
  classical
  obtain ⟨u, unfolds, near⟩ := H.unfolds
  have played : w.party.call O = K := PMF.eq_of_le fun a => by
    simpa using (below (fun b => if b = a then 1 else 0) _ (above_worth H.certain)).trans_eq worth_nil
  rw [← played, PMF.eq_of_tv_le_zero (near.party.call fun q _ => hO q)]
  exact fun f => (unfolds.tsum_call hO f).symm

end Unrolls

variable (w) in
/-- The exchanges so far, the latest first. -/
private noncomputable def past (o : List A) : History (functionInterface Q A) :=
  ((w.called o).map fun e => ⟨e.1, e.2⟩).reverse

private theorem upTo_past : w.upTo (w.past o).reverse = (w.marks o, (w.control ans o).swap) := by
  rw [past, List.reverse_reverse]
  induction w using text_induction generalizing o with
  | ret => rfl
  | put q k ih =>
    cases o
    exacts [rfl, (dite_eq_left rfl).trans (ih _)]
  | record v k ih => exact congrArg (fun p : List BinaryTree × _ => (v :: p.1, p.2)) (ih ())
  | draw μ k ih => exact ih _

private theorem past_concat {q} (e : w.control ans o = .inr q) (b) : w.past (o ++ [b]) = ⟨q, b⟩ :: w.past o := by
  simp [past, called_concat e]

private theorem along_past {u : List Bool → Text (functionInterface Q A) α} (h : ((u []).control ans).Seen o) :
    Along ans u ([], (u []).past o) := by
  induction h with
  | nil => simp [Along, past, called_nil, Consistent]
  | snoc _ e fair ih =>
    rw [past_concat e]
    exact ⟨⟨(congrArg Prod.snd upTo_past).trans (congrArg Sum.swap e), ih.1⟩, List.forall_mem_cons.2 ⟨fair, ih.2⟩⟩

end Cryptography.Process

variable [Enc Q] [Enc A]

private theorem leafCount_called_le {w : Text (functionInterface Q A) α} {t o K} (H : w.Unrolls ans t)
    (short : t.Asks ans (leafCount · ≤ K)) (h : (w.control ans).Seen o) :
    leafCount (w.called o) ≤ o.length * K + leafCount o := by
  induction h with
  | nil => simp [called_nil, leafCount]
  | snoc seen e _ ih =>
    have := short _ (H.asked seen e)
    simp [called_concat e, leafCount_list, add_mul] at ih ⊢
    simp [leafCount] at *
    omega

private theorem leafCount_le_parts {V : Type} [Enc V] (l : List (A ⊕ V)) :
    leafCount l ≤ 3 * (leafCount (l.filterMap Sum.getLeft?) + leafCount (l.filterMap Sum.getRight?)) := by
  induction l with
  | nil => simp [leafCount]
  | cons e l ih =>
    rcases e with e | e <;> have := (enc e).size_pos <;> simp [leafCount, List.filterMap_cons] at ih ⊢ <;> omega

variable {Γ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {ans : Γ.ι → AllowedAnswers (functionInterface Q A)}

/-- What the control holds after the answers `o`: the records, the output or the next query, and what is saved. -/
@[expose] def Next.memory {K : Type} {ans : AllowedAnswers (functionInterface Q A)} (nx : Next ans α)
    (mk : List A → List BinaryTree) (save : List A → K) (o : List A) : List BinaryTree × (α ⊕ Q) × K :=
  (mk o, nx o, save o)

/-- The algorithm is run once: what is held after an answer is computed from it and from what was held before. -/
structure Next.Saves (Γ : Ctx) {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {ans : Γ.ι → AllowedAnswers (functionInterface Q A)}
    {K : Type} [Enc K]
    (nx : ∀ i, Next (ans i) (Y i)) (mk : Γ.ι → List A → List BinaryTree) (save : Γ.ι → List A → K) : Prop where
  short : PBd (Γ.ext _ fun i => (nx i).Seen) fun p => leafCount (memory (nx p.1) (mk p.1) (save p.1) p.2.1)
  first : Poly Γ fun i => memory (nx i) (mk i) (save i) []
  later : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {o : Δ.ι → List A} {b : Δ.ι → A},
    (∀ k, (nx (φ k)).Seen (o k) ∧ ∃ q, nx (φ k) (o k) = .inr q ∧ ans (φ k) q (b k)) →
    Poly Δ (fun k => memory (nx (φ k)) (mk (φ k)) (save (φ k)) (o k)) → Poly Δ b →
    Poly Δ fun k => memory (nx (φ k)) (mk (φ k)) (save (φ k)) (o k ++ [b k])

/-- One run of the text, which is interrupted at each call, yields the records and the next query or the output. -/
theorem Brisk.exists_control {t : ∀ i, Alg (functionInterface Q A) (Y i)} (h : Brisk Γ ans t)
    (total : ∀ i q, ∃ b, ans i q b) (input : PBd Γ fun i => (Γ.inp i).size) (unary : Γ.Unary) :
    ∃ (w : ∀ i, Text (functionInterface Q A) (Y i)) (save : Γ.ι → List A → List (ℕ × ℕ) × ℕ),
      (∀ i, (w i).Unrolls (ans i) (t i)) ∧
      Next.Saves Γ (fun i => (w i).control (ans i)) (fun i => (w i).marks) save := by
  choose u unfolds using fun i => exists_unfolds (total i) (h.events_ne_top i)
  obtain ⟨taped, kept, once, H⟩ := (h.unfolds (ex := fun _ => true) unfolds).exists_untaped input unary
    fun i => (unfolds i).certainOn
  let w i := taped i []
  have unrolls i : (w i).Unrolls (ans i) (t i) := ⟨(H i).1, _, unfolds i, (H i).2⟩
  let save i o := kept i ([], (w i).past o)
  let held i := ((w i).control (ans i)).memory (w i).marks (save i)
  have said i o : Caller.next (taped i) ([], (w i).past o) = ((w i).marks o, ((w i).control (ans i) o).swap) :=
    upTo_past
  have holds {Δ : Ctx} {φ : Δ.ι → Γ.ι} {o : Δ.ι → List A} (now : Poly Δ fun p =>
      (Caller.next (taped (φ p)) ([], (w (φ p)).past (o p)), save (φ p) (o p))) : Poly Δ fun p => held (φ p) (o p) := by
    simp only [said] at now
    exact now.share fun now => now.fst.fst.mk (((now.fst.snd.sum_elim Poly.var.inr Poly.var.inl).congr
      fun p => by dsimp only; cases (w (φ p.1)).control _ (o p.1) <;> rfl).mk now.snd)
  refine ⟨w, save, unrolls, ?_, holds (o := fun _ => []) ?_, fun le o b answers before read => holds ?_⟩
  · obtain ⟨K, hK, short⟩ := h.asks
    have exchanges : PBd (Γ.ext _ fun i => ((w i).control (ans i)).Seen) fun p =>
        leafCount (([] : List Bool), (w p.1).past p.2.1) :=
      ((PBd.const 1).add (((PBd.length .var).mul hK.weaken).add Poly.var.leafCount)).of_le fun p =>
        Nat.add_le_add_left (le_trans (by simp [past, leafCount_list, Function.comp_def]; rfl)
          (leafCount_called_le (unrolls _) (short _) p.2.2)) 1
    refine ((once.short_at Ctx.Le.refl.ext (fun p => along_past p.2.2) exchanges).add (.const 1)).of_le fun p => ?_
    rw [said, Next.memory]
    cases (w p.1).control _ p.2.1 <;> simp [leafCount, save, w] <;> omega
  · simpa only [save, past, called_nil] using! once.first .refl .nil fun i => ⟨trivial, nofun⟩
  · choose q asks fair using fun p => (answers p).2
    simp only [save, past_concat (asks _)]
    exact once.later le (fun p => past_concat (asks p) (b p) ▸ along_past ((answers p).1.snoc (asks p) (fair p)))
      before.snd.snd read

/-- While a list of answers is read: the events so far, the answers that were used, and what the control holds. -/
private abbrev Progress (Q A α K : Type) : Type :=
  (List ((Q × A) ⊕ BinaryTree) × List A) × List BinaryTree × (α ⊕ Q) × K

private abbrev Progress.used {Q A α K : Type} (s : Progress Q A α K) := s.1.2

private abbrev Progress.message {Q A α K : Type} (s : Progress Q A α K) := s.2.2.1

variable {K : Type} [Enc K] {t : ∀ i, Alg (functionInterface Q A) (Y i)} {w : ∀ i, Text (functionInterface Q A) (Y i)}
  {save : Γ.ι → List A → K}

/-- The progress after the answers `v`. -/
private noncomputable abbrev progress (ans : AllowedAnswers (functionInterface Q A))
    (w : Text (functionInterface Q A) α) (save : List A → K) (v : List A) : Progress Q A α K :=
  ((w.log v, v), (w.control ans).memory w.marks save v)

private theorem leafCount_progress_le [Enc α] {ans : AllowedAnswers (functionInterface Q A)}
    {w : Text (functionInterface Q A) α} {save : List A → K} {t v k m n} (H : w.Unrolls ans t)
    (asks : t.Asks ans (leafCount · ≤ k)) (seen : (w.control ans).Seen v) (answers : leafCount v ≤ n)
    (held : leafCount ((w.control ans).memory w.marks save v) ≤ m) :
    leafCount (progress ans w save v) ≤ 3 * (n * k + n + m) + n + m := by
  refine Nat.add_le_add (Nat.add_le_add ((leafCount_le_parts _).trans ?_) answers) held
  gcongr
  · refine (leafCount_called_le H asks seen).trans ?_
    gcongr
    exact (length_lt_leafCount v).le.trans answers
  · exact (Nat.le_add_right ..).trans held

variable (once : Next.Saves Γ (fun i => (w i).control (ans i)) (fun i => (w i).marks) save) {Δ : Ctx} {φ}
  (le : Δ.Le Γ φ)
include once le

/-- The run is resumed on one more answer; the call and the new records join the events. -/
private theorem Next.Saves.resume {v : Δ.ι → List A} {q : Δ.ι → Q} {b : Δ.ι → A}
    (seen : ∀ k, ((w (φ k)).control (ans (φ k))).Seen (v k))
    (asks : ∀ k, (w (φ k)).control (ans (φ k)) (v k) = .inr (q k)) (fair : ∀ k, ans (φ k) (q k) (b k))
    (before : Poly Δ fun k => progress (ans (φ k)) (w (φ k)) (save (φ k)) (v k)) (answer : Poly Δ b) :
    Poly Δ fun k => progress (ans (φ k)) (w (φ k)) (save (φ k)) (v k ++ [b k]) := by
  have held := before.snd
  have query : Poly Δ q := (PolyT.tl held.snd.fst).congr fun k => congrArg (enc · |>.tl) (asks k)
  have recorded : PolyU Δ fun k => ((w _).marks (v k)).length := held.fst.un_length
  refine (once.later le (fun k => ⟨seen k, _, asks k, fair k⟩) held answer).share fun after => ?_
  have records := (Poly.list_drop_un recorded.weaken after.fst).list_map (f := fun _ v => Sum.inr (α := Q × A) v)
    Poly.var.inr
  have longer := Poly.list_append before.fst.fst.weaken (.cons (query.mk answer).weaken.inl records)
  refine ((longer.mk (before.fst.snd.list_append (answer.cons .nil)).weaken).mk after).congr fun ⟨k, _⟩ => ?_
  obtain ⟨new, e⟩ := log_concat (asks k) (b k)
  simp [memory, marks, e, List.filterMap_cons, List.filterMap_map, Function.comp_def]

/-- The events and the next message after a list of answers are computed in one run, which is resumed on each answer in
turn until it ends. -/
theorem Next.Saves.log (h : Feas Γ ans t) (unrolls : ∀ i, (w i).Unrolls (ans i) (t i)) {o : Δ.ι → List A}
    (ho : Poly Δ o) (fair : ∀ k q, ∀ b ∈ o k, ans (φ k) q b) :
    Poly Δ fun k => ((w (φ k)).log (o k), (w (φ k)).control (ans (φ k)) (o k)) := by
  let nx i := (w i).control (ans i)
  let state i := progress (ans i) (w i) (save i)
  let step i (s : Progress Q A (Y i) K) b := if s.message.isRight then state i (s.used ++ [b]) else s
  let After k u s := ∃ v, s = state (φ k) v ∧ v <+: u ∧ (nx (φ k)).Seen v ∧ (v = u ∨ ∃ y, nx (φ k) v = .inl y)
  have start k : After k [] (state _ []) := ⟨[], rfl, List.prefix_rfl, .nil, .inl rfl⟩
  have keeps k u b l s (split : o k = u ++ b :: l) : After k u s → After k (u ++ [b]) (step _ s b) := by
    rintro ⟨v, rfl, pre, seen, whole⟩
    have message : (state (φ k) v).message = nx (φ k) v := rfl
    cases x : nx (φ k) v with
    | inl y => exact ⟨v, by simp [step, message, x], pre.trans (List.prefix_append ..), seen, .inr ⟨y, x⟩⟩
    | inr q =>
      obtain rfl := whole.resolve_right (by simp [x])
      exact ⟨_, by simp [step, message, x]; rfl, List.prefix_rfl, seen.snoc x (fair k q b (by simp [split])), .inl rfl⟩
  have first : Poly Δ fun k => state (φ k) [] := (once.first.le le).share fun first =>
    (((first.fst.list_map Poly.var.inr).congr fun _ => log_nil.symm).mk .nil).mk first
  have message {Θ : Ctx} {ψ : Θ.ι → Γ.ι} {s : ∀ p, Progress Q A (Y (ψ p)) K} (hs : Poly Θ s) :
      Poly Θ fun p => (s p).message := hs.snd.snd.fst
  refine (Poly.foldl_inv (f := fun k => step (φ k)) After ho first start keeps ?small ?time).share fun last =>
    (last.fst.fst.mk (message last)).congr fun p => ?result
  case result =>
    obtain ⟨v, e, ⟨l, split⟩, -, rfl | ⟨y, ended⟩⟩ :=
      List.foldl_prefix_induction (After p.1) (start _) (keeps _) (List.append_nil _).symm <;> dsimp only <;> rw [e]
    · rfl
    · obtain ⟨out, events⟩ := control_append ended l
      exact Prod.ext (split ▸ events.symm) (ended.trans (split ▸ out.symm))
  case small =>
    obtain ⟨K, hK, asks⟩ := h.asks
    have parts : Small Δ (fun _ => List A) fun k v => v <+: o k ∧ (nx (φ k)).Seen v :=
      .of_le ho.leafCount fun _ _ h => leafCount_le_of_sublist h.1.sublist
    obtain ⟨m, hm, short⟩ := (once.short.le (le.ext.cut .var fun p => p.2.2.2)).of_ext parts
    refine .of_le ((((PBd.const 3).mul
      (((ho.leafCount.mul (hK.le le)).add ho.leafCount).add hm)).add ho.leafCount).add hm) ?_
    rintro k _ ⟨u, part, v, rfl, pre, seen, -⟩
    exact leafCount_progress_le (unrolls _) (asks _) seen (leafCount_le_of_sublist (pre.trans part).sublist)
      (short k v ⟨pre.trans part, seen⟩)
  case time =>
    let Θ := Δ.ext (fun k => Progress Q A (Y (φ k)) K × A) fun k p => ∃ u l, o k = u ++ p.2 :: l ∧ After k u p.1
    have now (p : Θ.ι) : ∃ v, p.2.1.1 = state (φ p.1) v ∧ (nx (φ p.1)).Seen v ∧ p.2.1.2 ∈ o p.1 := by
      obtain ⟨u, _, split, v, e, -, seen, -⟩ := p.2.2
      exact ⟨v, e, seen, by simp [split]⟩
    choose v now seen listed using now
    let Ξ := Θ.sub fun p => p.2.1.1.message.isRight = true
    choose q asks using fun p : Ξ.ι => Sum.isRight_iff.1 ((congrArg (·.message.isRight) (now p.1)).symm.trans p.2)
    have resumed := once.resume (Δ := Ξ) le.ext.sub (fun p => seen p.1) asks (fun p => fair _ _ _ (listed p.1))
      ((Poly.var (Γ := Δ)).fst.weakenSub.congr fun p => now p.1) (.weakenSub (Γ := Θ) Poly.var.snd)
    exact .ite (message Poly.var.fst).sum_isRight.eq_true (resumed.congr fun p => by rw [now p.1])
      (.weakenSub (Γ := Θ) Poly.var.fst)

end QL
