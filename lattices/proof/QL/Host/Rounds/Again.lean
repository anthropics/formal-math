/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Prologue
public import QL.Machine.Compose.Marked
public import QL.Machine.Compose.Repeat
import QL.Machine.Runs.Halting
import Crypto.Asm.MacroSound
import Crypto.Words.Memory

/-! # A host that runs a given program in rounds -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto Crypto.Asm Asm.Code Par Crypto.Comp ITree Asm.Code.Reaches Tape
open Prog (Store awt)

/-! ## A given program is run in rounds, each on the result of the round before -/

/-- The first `a` words of the input. -/
abbrev copied (a : ℕ) (l : List Word) : List Word := (List.range a).map (l.getD · 0)

/-! ### Words are moved -/

/-- The words from the address in register `a` up to that in `e` go to the address in `t`, the first one first. Each
passes through the data register `x`, where `c` may change it. -/
@[expose] def moveWords (c : Asm.Code Empty Empty) (x a t e : ℕ) : Asm.Code Empty Empty :=
  whileNot (.eq (.reg a) (.reg e)) (atom (.ld x (.reg a)) ;; c ;; atom (.st (.reg t) (.reg x)) ;;
    atom (.aadd a (.lit 1)) ;; atom (.aadd t (.lit 1)))

section
variable {x a t e s d n : ℕ} {C : Store} (source : C.aregs a = s) (target : C.aregs t = d)
  (stop : C.aregs e = s + n) (apart : d ≤ s ∨ s + n ≤ d)
include source target stop apart

theorem reaches_moveWords {c j} {φ : Word → Word}
    (changes : ∀ D, Reaches ⟨cells {x} ∅ ∅, 0⟩ c D fun E k => E.regs x = φ (D.regs x) ∧ k ≤ j)
    (regs : t ≠ a ∧ e ≠ a ∧ e ≠ t := by decide) :
    Reaches ⟨cells {x} {a, t} (.Ico d (d + n)), 0⟩ (moveWords c x a t e) C fun D m => D.aregs t = d + n ∧
      D.mem = writeAt C.mem d ((readWords C.mem s n).map φ) ∧ m ≤ n * (6 + j) + 1 := by
  refine whileNot (fun i D m => D.aregs a = s + i ∧ D.aregs t = d + i ∧ D.aregs e = s + n ∧
    D.mem = writeAt C.mem d ((readWords C.mem s i).map φ) ∧ m ≤ i * (6 + j)) n
    ⟨source, target, stop, by simp [readWords], by simp⟩ ?_ ?_
  · rintro i hi D m ⟨source, target, stop, mem, steps⟩
    have old : D.mem (s + i) = C.mem (s + i) := mem ▸ writeAt_outside _ _ _ (by simp; omega)
    refine ⟨by simp [source, stop]; omega,
      atom_seq (by simp) (seq ((changes _).use (by write_set) ?_))⟩
    rintro E k ⟨changed, steps'⟩ same
    have kept : E.aregs = D.aregs ∧ E.mem = D.mem := ⟨funext fun r => same.aregs r id, funext fun v => same.mem v id⟩
    refine atom_seq (by simp [kept, target]; omega) (atom_seq (by simp) (.atom (by simp) ⟨?_, ?_, ?_, ?_, ?_⟩))
    · simp [kept, source, regs.1.symm, Nat.add_assoc]
    · simp [kept, target, regs, Nat.add_assoc]
    · simp [kept, stop, regs]
    · have next := writeAt_append C.mem d ((readWords C.mem s i).map φ) [φ (C.mem (s + i))]
      simpa [kept, source, target, changed, old, mem, readWords, List.range_succ] using next
    · simp [Nat.succ_mul i]
      omega
  · rintro D m ⟨source, target, stop, mem, steps⟩
    exact ⟨by simp [source, stop], target, mem, Nat.succ_le_succ steps⟩

/-- The words are not changed. -/
theorem reaches_copyWords (regs : t ≠ a ∧ e ≠ a ∧ e ≠ t := by decide) :
    Reaches ⟨cells {x} {a, t} (.Ico d (d + n)), 0⟩ (moveWords skip x a t e) C fun D m => D.aregs t = d + n ∧
      D.mem = writeAt C.mem d (readWords C.mem s n) ∧ m ≤ n * 6 + 1 := by
  simpa using reaches_moveWords source target stop apart (j := 0) (φ := id) (fun _ => .skip ⟨rfl, le_rfl⟩) regs

/-- The word `y` becomes `f y w`. -/
theorem reaches_mapWords {f : Op} {w : Word} (regs : t ≠ a ∧ e ≠ a ∧ e ≠ t := by decide) :
    Reaches ⟨cells {x} {a, t} (.Ico d (d + n)), 0⟩ (moveWords (atom (.op f x (.reg x) (.lit w))) x a t e) C fun D m =>
      D.aregs t = d + n ∧ D.mem = writeAt C.mem d ((readWords C.mem s n).map (f.eval · w)) ∧ m ≤ n * 7 + 1 :=
  reaches_moveWords source target stop apart (j := 1) (φ := (f.eval · w)) (fun _ => .atom (by simp) (by simp)) regs

end

/-! ### The result is handed on -/

/-- The words from register 6 up to register 8 are copied to register 7; register 0 points to the first of them. -/
@[expose] def handOn : Asm.Code Empty Empty :=
  atom (.acopy 0 (.reg 6)) ;; atom (.acopy 9 (.reg 7)) ;; moveWords skip 1 0 9 8 ;; atom (.acopy 0 (.reg 6))

/-- A result whose first word is zero is the next state; else the output follows that word. -/
@[expose] def nextOf {b : ℕ} (r : BitVec (64 * b)) : BitVec (64 * b) ⊕ List Bool :=
  if r.extractLsb' 0 64 = 0 then .inl r else .inr ((bitList r).drop 64)

/-- What a round reads: `b` words of the input and the state. -/
@[expose] def joined {b : ℕ} (l : List Word) (s : BitVec (64 * b)) : List Word := copied b l ++ toWords s

section
variable {b : ℕ} {l : List Word} {s : BitVec (64 * b)} {C : Store}

theorem length_joined : (joined l s).length = b + b := by simp [joined, words_eq]; omega

theorem getD_joined_left {i : ℕ} (hi : i < b) : (joined l s).getD i 0 = l.getD i 0 := by
  simp [joined, List.getElem?_append_left, hi]

theorem getD_joined_right {i : ℕ} (hi : i < b) : (joined l s).getD (b + i) 0 = s.extractLsb' (64 * i) 64 := by
  have within : i < (toWords s).length := by simp [words_eq]; omega
  simp [joined, List.getElem?_append_right, List.getElem?_eq_getElem within, getElem_toWords]

private theorem reaches_handOn (ha : C.aregs 6 = b + b) (hb : C.aregs 7 = b) (hc : C.aregs 8 = b + b + b) :
    Reaches ⟨cells .univ {0, 9} .univ, 0⟩ handOn C fun D k => D.aregs 0 = b + b ∧
      D.mem = writeAt C.mem b (readWords C.mem (b + b) b) ∧ k ≤ 6 * b + 4 + 3 * awt (b + b) := by
  refine atom_seq (by simp) (atom_seq (by simp) (seq ((reaches_copyWords (s := b + b) (d := b) (n := b) (by simp [ha])
    (by simp [hb]) (by simp [hc]) (by omega)).use (by write_set) fun D k ⟨_, mem, steps⟩ same => ?_)))
  have result : D.aregs 6 = b + b := (same.aregs 6 (by simp)).trans (by simp [ha])
  refine .atom (by simp) ⟨by simp [result], mem, ?_⟩
  have address := Prog.awt_le_awt b (b + b)
  simp [result, ha, hb]
  omega

/-- The result of the guest, which ended in `G`, lies behind its input: it becomes the state, or holds the output. -/
private theorem reaches_next {G : Store} (pos : 0 < b) (ha : C.aregs 6 = b + b) (hb : C.aregs 7 = b)
    (hc : C.aregs 8 = b + b + b) (lies : ∀ i < b + b, C.mem i = (joined l s).getD i 0)
    (result : ∀ i < b, C.mem (b + b + i) = G.mem (G.aregs 0 + i)) :
    Reaches ⟨cells .univ {0, 9} .univ, 0⟩ handOn C fun D k =>
      After (fun s E => ∀ i < b + b, E.mem i = (joined l s).getD i 0) (nextOf (G.result (64 * b))) D ∧
        k ≤ 6 * b + 4 + 3 * awt (b + b) :=
  (reaches_handOn ha hb hc).mono fun D k ⟨pointer, mem, steps⟩ => by
    have rest v (hv : v < b ∨ b + b ≤ v) : D.mem v = C.mem v := mem ▸ writeAt_outside _ _ _ (by simpa)
    have copy j (hj : j < b) : D.mem (b + j) = C.mem (b + b + j) := by simp [mem, writeAt, readWords, hj]
    have piece {i} (hi : i < b) : (G.result (64 * b)).extractLsb' (64 * i) 64 = C.mem (b + b + i) := by
      rw [result i hi, ← readBits_word G.mem, ← extractLsb'_readBits_high G.mem _ i (64 * b) _ (by
        simp only [wordBits]; omega)]
    have flag : D.mem (D.aregs 0) = (G.result (64 * b)).extractLsb' 0 64 :=
      pointer ▸ (rest _ (.inr le_rfl)).trans (piece pos).symm
    refine ⟨?_, steps⟩
    unfold nextOf
    split
    · refine ⟨fun i hi => ?_, flag.trans ‹_›⟩
      rcases lt_or_ge i b with low | high
      · rw [rest i (.inl low), lies i hi, getD_joined_left low, getD_joined_left low]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le high
        rw [copy j (by omega), getD_joined_right (by omega), piece (by omega)]
    · refine ⟨fun e => ‹¬_› (flag ▸ e), fun j hj => ?_⟩
      have lt : 64 + j < 64 * b := by simp [bitList] at hj; omega
      rw [pointer, rest _ (by omega), Nat.add_assoc _ 1, ← piece (by omega)]
      simp [bitList, lt, Nat.mod_lt, show 64 * (1 + j / 64) + j % 64 = 64 + j by omega]

end

/-! ### A round -/

/-- What is told to a repeated program: its level, the lengths of its input and its result. -/
structure Tell : Type where
  (level inWords outWords : Par)

namespace Tell

variable (X : Tell)

/-- The numbers go to the registers 5, 6, 7; register 8 points behind the result. -/
@[expose] def setup : Asm.Code Empty Empty :=
  codes [X.level, X.inWords, X.outWords] 5 ;; atom (.acopy 8 (.reg 6)) ;; (Macro.addA 8 (.reg 7) 0 9).body

/-- The guest gets no qubits. -/
abbrev site : Site (Adjoin Empty) Empty (Adjoin Empty) Empty := markedSite nofun 8 ⟨.reg 6, .reg 7, .lit 0, .reg 5⟩

/-- The size of the expressions for the numbers. -/
abbrev size : ℕ := X.level.size + X.inWords.size + X.outWords.size

/-- The steps of one round, if the guest takes `N` steps. -/
@[expose] def time (T N : ℕ) : ℕ := 3 * N + 30 + (X.size + 2) * (140 * (T + 1) ^ 3)

section
variable {X} {ps : List ℕ} {T L a b N : ℕ} {C : Store}

/-- The parameters and the first `a` words of the input are in place. -/
structure Kept (ps : List ℕ) (a : ℕ) (l : List Word) (D : Store) : Prop where
  params : ∀ i : Fin 4, D.aregs (i + 1) = params ps i
  input : ∀ i < a, D.mem i = l.getD i 0

/-- The registers after `setup`. -/
private structure Ready (L a b : ℕ) (D : Store) : Prop where
  level : D.aregs 5 = L
  inWords : D.aregs 6 = a
  outWords : D.aregs 7 = b
  query : D.aregs 8 = a + b

private theorem reaches_setup (frame : Par.Values (params ps) T [X.level, X.inWords, X.outWords] [L, a, b])
    (hT : a ≤ T ∧ b ≤ T) (hC : ∀ i : Fin 4, C.aregs (i + 1) = params ps i) :
    Reaches (.temps 0 5) X.setup C fun D k => Ready L a b D ∧ k ≤ (X.size + 2) * (40 * (T + 1) ^ 3) := by
  refine seq ((reaches_codes le_rfl hC frame).use le_rfl fun D₁ k₁ ⟨regs, t₁⟩ f₁ => atom_seq (by simp) ?_)
  have e₅ : D₁.aregs 5 = L := regs 0 (by simp)
  have e₆ : D₁.aregs 6 = a := regs 1 (by simp)
  have e₇ : D₁.aregs 7 = b := regs 2 (by simp)
  refine (Macro.reaches_addA (T := 2 * T) (N := 2 * T) (A := a) (B := b) (by decide) (by simp; omega)
    (by simp [e₆]) (by simp [e₇]) (.inl (by omega)) (by omega)).use (by write_set) fun D₂ k₂ ⟨e₈, t₂⟩ f₂ => ?_
  have low (j) (hj : j < 8 := by decide) : D₂.aregs j = D₁.aregs j :=
    (f₂.aregs j (by simp; omega)).trans (by simp [hj.ne])
  refine ⟨⟨(low 5).trans e₅, (low 6).trans e₆, (low 7).trans e₇, e₈⟩, ?_⟩
  have copy : awt a ≤ T := awt_le hT.1
  have cube : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by decide) _
  simp only [Macro.cost, Macro.addSteps, Atom.steps, Operand.eval_reg, e₆, List.map, List.sum_cons, List.sum_nil,
    size, Nat.add_mul _ _ (40 * _)] at *
  omega

/-- The text `o`, the numbers `k₀`, the guest `k₁` and the test `k₂` fit into the time of a round. -/
private theorem le_time {o k₀ k₁ k₂ len steps : ℕ} (hL : L ≤ T) (ha : a ≤ T) (hb : b ≤ T) (guest : len + steps ≤ N)
    (text : o ≤ X.size * 100 + len + 180) (numbers : k₀ ≤ (X.size + 2) * (40 * (T + 1) ^ 3))
    (call : k₁ ≤ 3 * steps + L + a + b + awt a + awt b + 10) (test : k₂ ≤ 6 * b + 4 + 3 * awt a) :
    o + (k₀ + (k₁ + k₂)) + 8 + 4 * (T + 1) ≤ X.time T N := by
  have addresses : awt a ≤ T ∧ awt b ≤ T := ⟨awt_le ha, awt_le hb⟩
  have level : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have texts : X.size ≤ X.size * (T + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [time, Nat.add_mul X.size, Nat.mul_left_comm X.size] at *
  omega

end

/-- Compute the numbers; run `A`; hand its result on. -/
@[expose] def round (A : Prog (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  X.setup.lift ;; site.run A (.lit 0) ;; handOn.lift

/-- Run `A` on the first words of the input and the result of its last run, until that begins with a word other than
zero. -/
@[expose] def resume (A : Prog (Adjoin Empty) Empty) : Prog (Adjoin Empty) Empty :=
  (Tape.again 0 (X.round A)).assemble

instance {A} : Withheld none (X.resume A) :=
  .assemble ⟨⟨⟨avoids_lift.2 ⟨avoids_codes .., trivial, avoids_of_hostFree rfl⟩, avoids_markedSite nofun nofun,
    avoids_lift.2 (avoids_of_hostFree rfl)⟩, trivial⟩, trivial⟩

variable {X} {A : Prog (Adjoin Empty) Empty} {ps : List ℕ} {l : List Word} {T L b N : ℕ} {C : Store}

open Crypto.Lang in
private theorem overhead_round : (X.round A).overhead ≤ X.size * 100 + A.length + 180 := by
  have empty : (site.run .nil (.lit 0)).overhead ≤ 30 := of_decide_eq_true (by kernel_rfl)
  have short : (handOn.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  have add : ((Macro.addA 8 (.reg 7) 0 9).body.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 90 :=
    of_decide_eq_true (by kernel_rfl)
  have copy : ((atom (.acopy 8 (.reg 6))).lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 1 :=
    of_decide_eq_true (by kernel_rfl)
  have seq {c d : Asm.Code (Adjoin Empty) Empty} {m n} (hc : c.overhead ≤ m) (hd : d.overhead ≤ n) :
      (c ;; d).overhead ≤ m + n := (overhead_seq_le ..).trans (Nat.add_le_add hc hd)
  have setup : (X.setup.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ _ :=
    seq (overhead_codes ..) (seq copy add)
  refine (seq setup (seq ((overhead_host A).trans_le (Nat.add_le_add_right empty _)) short)).trans ?_
  simp only [List.map, List.sum_cons, List.sum_nil, size]
  omega

private theorem runs_round (frame : Par.Values (params ps) T [X.level, X.inWords, X.outWords] [L, b + b, b])
    (pos : 0 < b) {s : BitVec (64 * b)}
    (halts : (A.tree (recording .empty).qsig 0 0 (.start [L] (joined l s)) N).All fun _ r => A.length + r.2.steps ≤ N)
    (hC : Kept ps (b + b) (joined l s) C) :
    (X.round A).Runs (recording .empty).qsig 0 ⊤ 0 C ((A.output _ [L] 0 N (joined l s) (64 * b)).map nextOf)
      fun r D k => After (fun s => Kept ps (b + b) (joined l s)) r D ∧
        (X.round A).overhead + k + 8 + 4 * (T + 1) ≤ X.time T N := by
  obtain ⟨hL, ha, hb⟩ : L ≤ T ∧ b + b ≤ T ∧ b ≤ T := by simpa using frame.le
  obtain ⟨D, k₀, x₀, ready, t₀⟩ := reaches_setup frame ⟨ha, hb⟩ hC.params
  have entry : Frame.Reads ⟨.reg 6, .reg 7, .lit 0, .reg 5⟩ (.lit 0) D 0 (b + b) b 0 L :=
    ⟨rfl, ready.inWords, ready.outWords, rfl, ready.level⟩
  have lies i (hi : i < b + b) : D.mem i = (joined l s).getD i 0 := (x₀.agree.mem i id).trans (hC.input i hi)
  have read : readWords D.mem 0 (b + b) = joined l s := List.ext_getElem (by simp [length_joined]) fun i hi hj => by
    simpa [readWords, hj] using lies i (length_joined ▸ hj)
  have guest : A.Runs _ 0 0 (D.guest 0 (b + b) L) (A.tree (recording .empty).qsig 0 0 (.start [L] (joined l s)) N)
      fun r G κ => (G = r.1.forget ∧ A.length ≤ N) ∧ κ.steps ≤ N - A.length := by
    rw [Store.guest, read]
    exact (Prog.runs_guest halts.total).of_path fun _ _ _ κ p ⟨store, steps, _⟩ =>
      have := halts.path p
      ⟨κ, le_rfl, ⟨store, by omega⟩, by omega⟩
  have call := (runs_markedSite (wid := nofun) (ar := .empty) (q := 8) (p := 0) (y := 0) entry nofun
    (by simpa using ready.query) guest fun _ => le_rfl).congr (fresh_zero _)
  refine .seq_pure (x₀.runs le_top (.congr (.map (f := fun r : Store × Cost => nextOf (r.1.result (64 * b)))
    (.seq_done (call.mono ?_))) (by simp [Prog.output])))
  rintro r _ _ ⟨⟨_, E, ⟨rfl, text⟩, same, rfl⟩, cost⟩
  have kept (j) : E.aregs j = D.aregs j := same.aregs j id
  obtain ⟨F, k, z, after, short⟩ := reaches_next (G := r.1)
    (C := E.write (0 + (b + b)) (readWords r.1.mem (r.1.aregs 0) b)) pos
    ((kept 6).trans ready.inWords) ((kept 7).trans ready.outWords) ((kept 8).trans ready.query)
    (fun i hi => (writeAt_outside _ _ _ (.inl (by omega))).trans ((same.mem i (by simp; omega)).trans (lies i hi)))
    fun i hi => by simp [writeAt, readWords, hi]
  have numbers (i : Fin 4) : F.aregs (i + 1) = params ps i :=
    calc F.aregs (i + 1) = E.aregs (i + 1) := z.agree.aregs _ (by simp; omega)
      _ = D.aregs (i + 1) := kept _
      _ = params ps i := keep le_rfl x₀.agree hC.params i
  refine z.runs le_top ⟨?_, le_time hL ha hb (Nat.add_sub_cancel' text).le overhead_round t₀ ?_ short⟩
  · cases e : nextOf (r.1.result (64 * b)) <;> rw [e] at after
    exacts [⟨⟨numbers, after.1⟩, after.2⟩, after]
  · have level := Prog.wt_le_succ L
    rw [Prog.wt_eq (b + b), Prog.wt_eq b, Prog.wt_eq 0, Prog.awt_zero, Finset.univ_eq_empty, Finset.sum_empty] at cost
    omega

end Tell

/-! ### The program -/

/-- The program `Q` makes the computation `g`, first on zero and then on its last result, until that
begins with a word other than zero; a round takes at most `N` steps. -/
structure Resumes {Ω : Type} (ar : Arity Ω Empty) (Q : Prog Ω Empty) (ps : List ℕ) (l : List Word) (N : ℕ) {b : ℕ}
    (g : BitVec (64 * b) → Comp ar.qsig (BitVec (64 * b))) : Prop where
  pos : 0 < b
  scope : ∀ s, (g s).Scoped 0
  total : ∀ s, (g s).Total
  priced : ∃ c : ℕ, Q.length + c + (ps.map Prog.wt).sum ≤ N ∧
    ∀ {ω : Type} {V : FnT (effSig ar.qsig) ω} {τ B : ℝ≥0∞} {F : List Bool → ω → ℝ≥0∞} {μ}, V.Good ⊤ →
      (∀ n, Sys.T ⟨fun s => (g s).map nextOf, ⊤, 1⟩ V (τ * c) F n 0 μ ≤ B) → Priced Q ps l ⊤ V τ F μ B 0

theorem Tell.resumes {X : Tell} {A : Prog (Adjoin Empty) Empty} {ps l} {T L b N : ℕ}
    (h : Par.Values (params ps) T [X.level, X.inWords, X.outWords] [L, b + b, b]) (pos : 0 < b) (told : Informed ps T)
    (len : l.length ≤ b) (halts : ∀ s : BitVec (64 * b), Ceases (recording .empty) A [L] N (joined l s)) :
    Resumes (recording .empty) (X.resume A) ps l (X.time T N)
      fun s : BitVec (64 * b) => A.output _ [L] 0 N (joined l s) (64 * b) := by
  have start (i) (hi : i < b + b) : l.getD i 0 = (joined l (0 : BitVec (64 * b))).getD i 0 := by
    rcases lt_or_ge i b with low | high
    · exact (getD_joined_left low).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le high
      rw [getD_joined_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (len.trans high)]
      simp
  let I (s : BitVec (64 * b)) := Kept ps (b + b) (joined l s)
  have first : I 0 (.start ps l) := ⟨aregs_start ps l, start⟩
  have run s D (hD : I s D) := runs_round h pos (halts s).steps_le hD
  have text := (overhead_eq _).ge.trans (overhead_again 0 (X.round A))
  have numbers : (ps.map Prog.wt).sum ≤ 4 * (T + 1) := told.words_le
  obtain ⟨_, _, _, -, room⟩ := (run _ _ first).exists_post
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le
    (show (X.resume A).length + (ps.map Prog.wt).sum ≤ X.time T N by rw [resume]; omega)
  refine ⟨pos, fun _ => Prog.scoped_output .., fun s => all_map.2 (halts s).steps_le.total, R, by omega,
    fun hV => priced_again hV (I := I) told.four first (fun _ _ _ h => { h with })
      fun s D _ hD => (run s D hD).mono fun _ _ _ h => ⟨h.1, ?_⟩⟩
  rw [resume] at hR
  simp only [Pi.one_apply]
  omega

/-- The output `r` and the bits `o` agree as far as both go. -/
@[expose] def Agrees {m : ℕ} (o : List Bool) (r : BitVec m) : Prop :=
  ∀ j < m, j < o.length → r.getLsbD j = o.getD j false

end QL.Machine
