/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import Crypto.Machine.Exec
public import Crypto.Machine.Heeds

/-! # Events, banks and answers along a path -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω α β : Type} {ar : Arity Ω Empty}

/-- The oracles and the recorder, as an interface of computations. -/
abbrev Rec (ar : Arity Ω Empty) : QSig (Adjoin Ω) Empty := (recording ar).qsig

/-- An effect on a bank of `top` qubits, as an event. -/
@[expose] def eventOf (top : ℕ) : ITree.Event (Rec ar).effects → QL.Event ar
  | ⟨.call o, q, a⟩ => .ofExchange ⟨o, q, a⟩
  | ⟨.gate g, q, _⟩ => .act (.gate g q)
  | ⟨.measure, q, b⟩ => .act (.read q b)
  | ⟨.alloc, n, _⟩ => .act (.fresh top n)
  | ⟨.free, n, _⟩ => .act (.free n)

/-- The bank after an effect. -/
@[expose] noncomputable def bankStep (K : QBank) : ITree.Event (Rec ar).effects → QBank
  | ⟨.gate g, q, _⟩ => K.applyGate g q
  | ⟨.measure, q, b⟩ => if h : (q : ℕ) < K.W then ⟨K.W, K.qs.measured ⟨q, h⟩ b⟩ else K
  | ⟨.alloc, n, _⟩ => K.extend n
  | ⟨.free, n, _⟩ => K.free n
  | _ => K

/-- The events of a path that starts on `top` qubits. -/
@[expose] def eventsOf : ℕ → Trace (Rec ar) → List (QL.Event ar)
  | _, [] => []
  | top, e :: p => eventOf top e :: eventsOf (topAfter top e.1 e.2) p

/-- The number of qubits after a path. -/
abbrev widthAfter (top : ℕ) (p : Trace (Rec ar)) : ℕ := p.foldl (fun top e => topAfter top e.1 e.2) top

/-- The bank after a path. -/
noncomputable abbrev bankAfter (K : QBank) (p : Trace (Rec ar)) : QBank := p.foldl bankStep K

variable {top w : ℕ} {p p' : Trace (Rec ar)} {K : QBank}

theorem eventsOf_append (top : ℕ) (p p' : Trace (Rec ar)) :
    eventsOf top (p ++ p') = eventsOf top p ++ eventsOf (widthAfter top p) p' := by
  induction p generalizing top <;> simp [eventsOf, -topAfter, *]

theorem width_bankStep (K : QBank) (e : ITree.Event (Rec ar).effects) :
    (bankStep K e).W = topAfter K.W e.1 e.2 := by
  obtain ⟨e, q, a⟩ := e
  cases e
  case gate => exact K.applyGate_W ..
  case measure => simp only [bankStep]; split <;> rfl
  all_goals rfl

theorem width_bankAfter (K : QBank) (p : Trace (Rec ar)) : (bankAfter K p).W = widthAfter K.W p := by
  induction p generalizing K with
  | nil => rfl
  | cons e p ih => exact (ih _).trans (width_bankStep K e ▸ rfl)

theorem bankStep_eq_zero (h : K.qs = 0) (e : ITree.Event (Rec ar).effects) : (bankStep K e).qs = 0 := by
  obtain ⟨W, σ⟩ := K
  obtain rfl : σ = 0 := h
  obtain ⟨e, q, a⟩ := e
  cases e
  case gate => rw [bankStep, QBank.applyGate]; cases qubits .. <;> simp [QState.conj]
  case measure =>
    by_cases lt : (q : ℕ) < W
    · rw [bankStep, dite_eq_left lt]
      ext
      simp [QState.measured]
    · rw [bankStep, dite_eq_right lt]
  case alloc =>
    ext
    simp [bankStep, QBank.extend, QState.extend]
    rfl
  case free =>
    ext
    simp [bankStep, QBank.free, QState.traceTo]
    rfl
  all_goals rfl

/-- A computation on `w` qubits ends on as many. -/
theorem widthAfter_of_scoped {t : Comp (Rec ar) α} {a} (h : ScopedFrom w top t) (path : t.Path p a) :
    widthAfter top p = w := by
  induction path generalizing top with
  | done => exact h
  | ask x _ ih => exact ih (h.next x)

/-- The event of an exchange shows the answer. -/
theorem answer_eq_of_eventOf {o q x x'} (h : eventOf (ar := ar) top ⟨o, q, x⟩ = eventOf top ⟨o, q, x'⟩) :
    x = x' := by
  cases o
  case call o => cases o; exacts [Subsingleton.elim (α := BitVec 0) .., by simpa [eventOf, Event.ofExchange] using h]
  case measure => simpa [eventOf] using h
  case abort => exact x.elim
  all_goals exact Subsingleton.elim (α := Unit) ..

/-- Two paths of a computation whose events begin one list are equal. -/
theorem eq_of_events_prefix {t : Comp (Rec ar) α} {a a' r} (h : t.Path p a) (h' : t.Path p' a')
    (e : eventsOf top p <+: r) (e' : eventsOf top p' <+: r) : p = p' ∧ a = a' := by
  induction h generalizing top p' r with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | @ask o q k x p a _ ih =>
    cases h' with | ask x' h' =>
    obtain _ | ⟨y, r⟩ := r
    · simp [eventsOf] at e
    rw [eventsOf, List.cons_prefix_cons] at e e'
    have answer := answer_eq_of_eventOf (e.1.trans e'.1.symm)
    exact (ih (answer ▸ h' :) e.2 (answer ▸ e'.2 :)).imp_left fun same => by rw [same, answer]

/-- A classical computation leaves the qubits alone. -/
theorem bankAfter_classical {t : Comp (Rec ar) α} (classical : t.Classical) {p a} (path : t.Path p a)
    (K : QBank) : bankAfter K p = K := by
  induction t, classical, p, path using Classical.path_induction with
  | done => rfl
  | call _ _ _ _ _ _ _ ih => exact ih

/-- A classical computation does not act on qubits. -/
theorem not_act_mem {t : Comp (Rec ar) α} (classical : t.Classical) {b} (path : t.Path p b) {a} :
    .act a ∉ eventsOf w p := by
  induction t, classical, p, path using Classical.path_induction generalizing w with
  | done => simp [eventsOf]
  | call o _ _ _ _ _ _ ih => cases o <;> simpa [eventsOf, eventOf, Event.ofExchange] using ih

/-! ## Paths that follow an oracle -/

/-- The recorder alone has one way to answer. -/
theorem heeds_empty {O : Oracle (recording .empty)} {x p} : Heeds O x p := by
  fun_induction Heeds O x p
  case case1 => trivial
  case case2 o _ _ _ ih => obtain _ | ⟨⟨⟩⟩ := o; exact ⟨Subsingleton.elim (α := BitVec 0) .., ih⟩
  case case3 => assumption

/-- Some oracle gives the answers along a path. -/
theorem exists_heeds [DecidableEq Ω] {t : Comp (Rec ar) α} (classical : t.Classical) {p a} (path : t.Path p a)
    (x : Transcript (recording ar)) (O₀ : Oracle ar) : ∃ O : Oracle ar,
      (∀ o y, y.length < x.base.length → O o y = O₀ o y) ∧ Heeds (ar := recording ar) (O.adjoin fun _ _ => 0) x p := by
  induction t, classical, p, path using Classical.path_induction generalizing x O₀ with
  | done => exact ⟨O₀, fun _ _ _ => rfl, trivial⟩
  | call o q _ _ r _ _ ih =>
    obtain _ | o := o
    · obtain ⟨O, before, heeds⟩ := ih (⟨none, q, r⟩ :: x) O₀
      exact ⟨O, before, Subsingleton.elim (α := BitVec 0) .., heeds⟩
    · obtain ⟨O, before, heeds⟩ := ih (⟨some o, q, r⟩ :: x) fun o' y =>
        if y.length = x.base.length then Function.update (O₀ · y) o (fun _ => r) o' else O₀ o' y
      refine ⟨O, fun o' y lt => (before o' y (lt.trans (Nat.lt_succ_self _))).trans (ite_eq_right lt.ne), ?_, heeds⟩
      exact .symm ((congrFun (before o x.base (Nat.lt_succ_self _)) q).trans (by simp))

/-- A branch is a path that follows the oracle. -/
theorem heeds_of_mem_branches {O : Oracle (recording ar)} {t : Comp (Rec ar) α} {R x b} (hb : b ∈ branches O R t K x) :
    ∃ p, t.Path p b.1 ∧ Heeds O x p ∧ b.2 = (bankAfter K p, (Trace.exchanges p).reverse ++ x) := by
  induction t generalizing K x with
  | done => cases List.mem_singleton.1 hb; exact ⟨_, .done _, trivial, rfl⟩
  | ask e q k ih =>
    cases e <;> simp only [branches, List.mem_flatMap, List.not_mem_nil] at hb
    case qcall o | idle o => exact o.elim
    case call => exact have ⟨_, path, heeds, e⟩ := ih _ hb; ⟨_, .ask _ path, ⟨rfl, heeds⟩, by simp [e, Trace.exchanges,
      bankStep]⟩
    case measure =>
      obtain ⟨r, read, hb⟩ := hb
      obtain ⟨_, path, heeds, e⟩ := ih _ hb
      have bank : r.2 = bankStep K ⟨.measure, q, r.1⟩ := by
        unfold QBank.measure at read
        split at read <;> simp only [List.mem_map, List.mem_singleton] at read
        · obtain ⟨_, -, rfl⟩ := read; simp [bankStep, *]
        · simp [bankStep, *]
      exact ⟨_, .ask _ path, heeds, by rw [e, bank]; rfl⟩
    all_goals exact have ⟨_, path, heeds, e⟩ := ih _ hb; ⟨_, .ask _ path, heeds, e⟩

end QL.Machine
