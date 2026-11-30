/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Turing
public import QL.Run.Party.Runs.Until
public import QL.Poly.Given.Arguments
import QL.Given.Turing.Table
import QL.Given.Turing.Tape
import QL.Given.Turing.Events
import QL.Prob.Uniform.Coins

/-! # Parties that run in polynomial time as probabilistic oracle Turing machines -/

namespace QL

open Cryptography Function

namespace Stacks

/-- The stacks of a machine with four strings: input and output, random bits, queries, and the log. -/
abbrev Tapes : Type := Stack (Fin 4)

/-- No present tree: the end. A pair on the stack of trees: a call. Otherwise a new round. -/
def verdict (r : Tapes → Option Bool) : Option Bool :=
  if isOne (r .self) then if isOne (r .val) then some false else none else some true

/-- The first round runs `first`, the others run `c`. -/
abbrev rounds (first c : Cmd Tapes) : OracleTuring 9 (Option (Cmd.ite .cnt (·.isSome) c first).Label) :=
  Cmd.oracle (Stack.numbering 4) (.ite .cnt (·.isSome) c first) verdict

/-- The tapes. -/
abbrev Pointers.tapes (s : Pointers) (z : Fin 4 → BitSequence) (i : Fin (9 + 3)) : ℤ → Option Bool :=
  Turing.tape (s.stacks z (Stack.numbering 4 i))

variable {first c : Cmd Tapes} {s : Pointers} {z : Fin 4 → BitSequence} {f v : BinaryTree}

/-- The state after a round that ends with the present tree `v` and the tree `f` on the stack. -/
abbrev after (first c : Cmd Tapes) (v f : BinaryTree) :=
  (if v = .nil then some true else if f = .nil then none else some false).elim (Sum.inl (rounds first c).start) .inr

/-- One round; `n` steps and one more are left. -/
theorem Exec.round {S t n τ} (run : Exec (.ite .cnt (·.isSome) c first) S (s.stacks z) t) (lead : s.Lead [f] v)
    (time : t + 2 + n ≤ τ) : ∃ τ', n ≤ τ' ∧
      (rounds first c).play τ (.inl (rounds first c).start, fun i => Turing.tape (S (Stack.numbering 4 i))) =
        (rounds first c).play (τ' + 1) (after first c v f, s.tapes z) := by
  obtain ⟨m, few, steps⟩ := run.play (Stack.numbering 4) verdict
  have self : (s.stacks z .self).head? = _ := top_self (a := ⟨z, [f], v⟩) s lead
  have val : (s.stacks z .val).head? = _ := top_val s lead
  have said : (verdict fun i => (s.stacks z i).head?) =
      if v = .nil then some true else if f = .nil then none else some false := by
    by_cases hv : v = .nil <;> by_cases hf : f = .nil <;> simp [verdict, isOne, self, val, hv, hf]
  refine ⟨τ - (m + 1), by omega, ?_⟩
  rw [after, ← said, ← steps]
  congr 1
  omega

/-- A later round; there is time left for `g'` more cells. -/
theorem Does.play {a g g' τ} (h : Does c a ⟨z, [f], v⟩ g) (lead : s.Lead a.val a.self)
    (time : allowance s.heap.length (g + 3 + g') ≤ τ) :
    ∃ (s' : Pointers) (τ' : ℕ), s'.Lead [f] v ∧ allowance s'.heap.length g' ≤ τ' ∧
      (rounds first c).play τ (.inl (rounds first c).start, s.tapes a.tapes) =
        (rounds first c).play (τ' + 1) (after first c v f, s'.tapes z) := by
  obtain ⟨s', lead', cells, run⟩ := h s lead
  have begun : ((s.stacks a.tapes .cnt).head?).isSome = true := by
    cases e : s.heap.length <;> simp [Pointers.stacks, unary, e, List.replicate_succ]
  have enough : allowance s.heap.length g + 3 + allowance s'.heap.length g' ≤ allowance s.heap.length (g + 3 + g') :=
    (Nat.add_le_add_right allowance_add_le _).trans (allowance_add (by omega))
  obtain ⟨τ', left, steps⟩ := (Exec.pos (d := first) begun run).round lead' (enough.trans time)
  exact ⟨s', τ', lead', left, steps⟩

theorem update_tapes (s : Pointers) (z) (a : BitSequence) :
    update (s.tapes z) 2 (Turing.tape a) = s.tapes (update z 2 a) := by
  funext i
  fin_cases i <;> rfl

section
variable {ans : AllowedAnswers (functionInterface BitSequence BitSequence)} {ok : AllowedAnswers markSig} {K B P C : ℕ}
  {read event : Cmd Tapes} (idle : ∀ {z v}, Does read ⟨z, [.nil], v⟩ ⟨z, [.nil], v⟩ P)
  (fetch : ∀ {z k}, (z 2).length ≤ K →
    Does read ⟨z, [.nil ⫶ .nil], .nil ⫶ k⟩ ⟨update z 2 [], [.nil ⫶ .nil], enc (z 2) ⫶ k⟩ P)
  (events : Events 0 1 2 event C) (budget : ∀ n j, j ≤ K → P + C * (n + j + 1) + 3 ≤ B * (n + 1))
include idle fetch events budget

/-- A round reads the answer, if there was a call, and runs the tree machine to the next event. -/
theorem outlasts_rounds {n k} {t : Text (functionInterface BitSequence BitSequence) BitSequence}
    (plays : Plays (ans.add ok) .nil n v k t)
    (queries : ∀ q, t.Asked (ans.add ok) (.inl q) → q.length ≤ K ∧ ∀ a, ans q a → a.length ≤ K)
    (records : ∀ w, t.Asked (ans.add ok) (.inr w) → w.size ≤ K)
    (outputs : ∀ y, t.CanReturn (ans.add ok) y → y.length ≤ K) {a τ} (ready : Does read a ⟨z, [f], v ⫶ k⟩ P)
    (blank : z 0 = [] ∧ z 2 = []) (lead : s.Lead a.val a.self) (time : allowance s.heap.length (B * (n + 1)) ≤ τ) :
    ((rounds first (read.seq event)).play τ (.inl (rounds first (read.seq event)).start, s.tapes a.tapes)).Outlasts ans
      ((Process.cut ok t).tape (z 1)) := by
  have split {s : Pointers} {n j N τ} (m) (hj : j ≤ K) (sum : n + 1 + m ≤ N)
      (time : allowance s.heap.length (B * N) ≤ τ) : allowance s.heap.length (P + C * (n + j + 1) + 3 + B * m) ≤ τ :=
    (allowance_mono le_rfl
      ((Nat.add_le_add_right (budget n j hj) _).trans ((mul_add ..).ge.trans (Nat.mul_le_mul_left B sum)))).trans time
  induction plays generalizing z a f s τ with
  | @ret n _ _ y loose =>
    obtain ⟨s', τ', -, -, run⟩ :=
      (ready.seq (events.output loose)).play (first := first) lead (split 0 (outputs y rfl) le_rfl time)
    rw [blank.1, List.append_nil] at run
    exact run.trans (congrArg (fun y => Process.ret (some y)) (Turing.string_tape y)) ▸ .refl
  | @coin n m _ _ l _ loose _ ih =>
    obtain ⟨s', τ', lead', left, run⟩ :=
      (ready.seq (events.coin loose)).play (first := first) lead (split (m + 1) K.zero_le (by omega) time)
    rw [run, Process.cut, Process.tape_bool]
    exact ih _ (fun q o => queries q ⟨_, mem_support_fair _, o⟩) (fun w o => records w ⟨_, mem_support_fair _, o⟩)
      (fun y o => outputs y ⟨_, mem_support_fair _, o⟩) idle blank lead' (left.trans τ'.le_succ)
  | @ask n m _ _ l q next loose _ ih =>
    have rest y allowed s z f := @ih y allowed s z f (fun q o => queries q (.inr ⟨y, allowed, o⟩))
      (fun w o => records w (.inr ⟨y, allowed, o⟩)) fun z o => outputs z ⟨y, allowed, o⟩
    obtain q | w := q
    · obtain ⟨s', τ', lead', left, run⟩ := (ready.seq (events.query loose)).play (first := first) lead
        (split (m + 1) (queries q (.inl rfl)).1 (by omega) time)
      rw [blank.2, List.append_nil] at run
      have called := run.trans (congrArg₂ (Process.ask (S := functionInterface BitSequence BitSequence))
        (Turing.string_tape q) (funext fun a => congrArg₂
          (fun q T => (rounds first (read.seq event)).play τ' (.inl q, T)) (Cmd.resume_oracle ..)
          (update_tapes s' _ a)))
      refine called ▸ .bind (.query q) ?_
      rintro y ⟨_, allowed, rfl⟩
      exact rest y allowed _ _ _ (fetch (z := update (update z 2 q) 2 y) ((queries q (.inl rfl)).2 y allowed))
        ⟨blank.1, rfl⟩ lead' left
    · obtain ⟨s', τ', lead', left, run⟩ := (ready.seq (events.record (w := w) loose)).play (first := first) lead
        (split (m + 1) (records w (.inl rfl)) (by omega) time)
      rw [run, Process.cut]
      split
      exacts [rest () ‹_› _ _ _ idle blank lead' (left.trans τ'.le_succ), .gives_up]

end

/-- A run of the tree machine on an oracle machine; `K` bounds queries, answers, records and output. -/
theorem exists_rounds (code : BinaryTree) : ∃ (first c : Cmd Tapes) (C : ℕ),
    ∀ {ans : AllowedAnswers (functionInterface BitSequence BitSequence)} {ok n K} {x : BitSequence}
      {t : Text _ BitSequence}, Plays (ans.add ok) .nil n (enc x) (code ⫶ .nil) t →
      (∀ q, t.Asked (ans.add ok) (.inl q) → q.length ≤ K ∧ ∀ a, ans q a → a.length ≤ K) →
      (∀ w, t.Asked (ans.add ok) (.inr w) → w.size ≤ K) → (∀ y, t.CanReturn (ans.add ok) y → y.length ≤ K) →
      ∀ r τ, allowance 0 (C * (x.length + (K + 1) * (n + 1) + 1)) ≤ τ →
        ((rounds first c).onTape τ x r).Outlasts ans ((Process.cut ok t).tape r) := by
  obtain ⟨c₁, C₁, load⟩ := does_load (j := (0 : Fin 4)) code (by decide)
  obtain ⟨c₂, C₂, fetch⟩ := does_fetch (j := (2 : Fin 4)) (by decide)
  obtain ⟨c₃, C₃, events⟩ := exists_events (coins := (1 : Fin 4)) 0 2 (by decide)
  let read : Cmd Tapes := .ite .val isOne c₂ .skip
  refine ⟨c₁.begin, read.seq c₃, C₁ + C₂ + C₃ + 12, fun {ans ok n K x t} plays queries records outputs r τ time => ?_⟩
  obtain ⟨s, lead, cells, run⟩ := (load (z := ![x, r, [], []])).exec
  have enough : allowance 0 (C₁ * (x.length + 1) + 4) + 1 + 2 +
      allowance s.heap.length ((C₂ + C₃ + 5) * (K + 1) * (n + 1)) ≤ τ := by
    refine ((Nat.add_le_add_right (allowance_add_le (g' := 3)) _).trans (allowance_add (cells.trans ?_))).trans
      ((allowance_mono le_rfl ?_).trans time)
    · simp +arith
    · nlinarith [Nat.zero_le ((K + 1) * (n + 1))]
  obtain ⟨τ', left, steps⟩ := (Exec.neg (c := read.seq c₃) rfl run).round lead enough
  have idle {z v} : Does read ⟨z, [.nil], v⟩ ⟨z, [.nil], v⟩ ((C₂ + 2) * (K + 1)) :=
    (Does.neg top_val rfl .skip).mono (by nlinarith)
  have start : (fun i => Turing.tape (Turing.tapes x r i)) =
      fun i => Turing.tape (Stack.only ![x, r, [], []] (Stack.numbering 4 i)) := funext fun i => by fin_cases i <;> rfl
  rw [OracleTuring.onTape, start, steps]
  refine outlasts_rounds idle (fun short => (Does.pos top_val rfl fetch).mono (by nlinarith)) events
    (fun n j short => ?_) plays queries records outputs idle ⟨rfl, rfl⟩ lead (left.trans τ'.le_succ)
  nlinarith [Events.cells_le C₃ n short, Nat.zero_le ((C₂ + 5) * (K + 1) * n)]

end Stacks

variable {ι : Type} {x : ι → BitSequence} {n L : ι → ℕ}
  {ans : ι → AllowedAnswers (functionInterface BitSequence BitSequence)}

/-- An oracle machine acts as the parties `t i` until they give up, as long as the answers are in `ans i`, in time
polynomial in the length of the input and in `n i`, which it is not told. An answer may be longer than its query.
It does so on each random tape, from which the parties take their bits too. -/
public theorem Cryptography.Pursues.exists_oracleTuring
    {t : ι → Process (functionInterface BitSequence BitSequence) (Option BitSequence)}
    (h : Pursues ((Ctx.given x).allow n) ans t) (hL : PBd ((Ctx.given x).allow n) L) {e : ℕ}
    (short : ∀ i q a, ans i q a → a.length ≤ (q.length + 2) ^ e + L i) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ), ∀ i τ, ((x i).length + n i + 2) ^ d ≤ τ →
      (M.party τ (x i)).Outlasts (ans i) (t i) ∧ ∀ r, (M.onTape τ (x i) r).Outlasts (ans i) ((t i).tape r) := by
  obtain ⟨w, ok, h, outlasts⟩ := h
  obtain ⟨code, T, hT, plays⟩ := h.plays
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨m, hm, small⟩ := h.small
  obtain ⟨first, c, C, run⟩ := Stacks.exists_rounds code
  have input : PBd ((Ctx.given x).allow n) fun i => (x i).length := .length (PolyT.allow Poly.given n)
  have time : PBd ((Ctx.given x).allow n) fun i => Stacks.allowance 0
      (C * ((x i).length + ((K i + 2) ^ e + L i + K i + m i + 1) * (T i + 1) + 1)) + T i := by poly [Stacks.allowance]
  obtain ⟨d, hd⟩ := time.exists_le_pow_length
  refine ⟨_, _, inferInstance, Stacks.rounds first c, d, fun i τ late => ?_⟩
  have bound := (hd i).trans late
  have queries q (asked : (w i).Asked ((ans i).add (ok i)) (.inl q)) : q.length ≤ K i :=
    (length_lt_leafCount q).le.trans (le_of_add_le_right (asks i _ asked))
  have answers q asked a (allowed : ans i q a) : a.length ≤ (K i + 2) ^ e + L i :=
    (short i q a allowed).trans (by have := queries q asked; gcongr)
  have onTape r := run (K := (K i + 2) ^ e + L i + K i + m i) (plays i .nil)
    (fun q asked => ⟨(queries q asked).trans (by omega), fun a allowed => (answers q asked a allowed).trans (by omega)⟩)
    (fun v asked => (le_of_add_le_right (asks i _ asked)).trans (by omega))
    (fun y out => ((length_lt_leafCount y).le.trans (small i y out)).trans (by omega)) r τ (le_of_add_le_left bound)
  have drawn := Process.Outlasts.bind (.lift (coins τ)) fun r _ => onTape r
  have fair := (plays i .nil).toFair.cut.near_tape (le_of_add_le_right bound)
  exact ⟨(drawn.trans (.of_near fair)).trans (outlasts i).toOutlasts, fun r => (onTape r).trans ((outlasts i).onTape r)⟩

end QL
