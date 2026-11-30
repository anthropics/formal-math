/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Law.Ledger
public import QL.Quantum.Player.Branches.Channel
public import QL.Machine.Events.Traces
import Crypto.Machine.Paths
import QL.Machine.Recorded.Louder
import Crypto.World.Weights
import QL.Machine.Events.Occurs
public import QL.Text.Alg.Semantics.Event
public import QL.Prob.Pmf.Monad

/-! # The weights of the branches of a quantum program

The weight of a list of events is the trace of the state after its acts. If the program halts with probability one
and some branch begins with these events, it is the total weight of the branches that do. -/

public section

open scoped ENNReal ComplexOrder

namespace QL.Consistency

open Crypto Crypto.Comp Matrix ITree QAct Banks Machine

/-! ## Acts -/

/-- An act that measures no qubit keeps the weight. -/
theorem trace_apply (K : QBank) {a : QAct} (unread : ∀ q b, a = .read q b → K.W ≤ q) :
    (apply K a).qs.trace = K.qs.trace := by
  cases a with
  | gate g qs =>
    rw [apply_eq K.W K.qs, lin, sandwich_apply, trace_mul_cycle, Quantum.onWires_unitary (gate_mat_unitary g), one_mul]
  | read q b => rw [apply, dite_eq_right (unread q b rfl).not_gt]
  | fresh _ k => exact (trace_traceTo (Nat.le_add_right ..) _).symm.trans (congrArg _ (traceTo_extend ..))
  | free k => exact trace_traceTo (Nat.sub_le ..) _

/-- A measurement divides it among the two outcomes. -/
theorem trace_read (K : QBank) {q : ℕ} (h : q < K.W) :
    (apply K (.read q false)).qs.trace + (apply K (.read q true)).qs.trace = K.qs.trace := by
  rw [apply, apply, dite_eq_left h, dite_eq_left h]
  simp only [trace, diag, QState.measured, of_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by cases x[(⟨q, h⟩ : Fin K.W)] <;> simp

/-- The bank `A` is `K` above the qubits `ψ`, or all of `K` and some of `ψ` have been given back. -/
private def Above {base : ℕ} (ψ : QState base) (K A : QBank) : Prop :=
  A = K.embed base ψ ∨ A.W < base ∧ K.W = 0 ∧ A.qs.trace = ψ.trace * K.qs.trace

private theorem Above.apply {base : ℕ} {ψ : QState base} {K A : QBank} (h : Above ψ K A) {a : QAct}
    (onTop : ∀ top k, a = .fresh top k → base + top = A.W) : Above ψ (apply K a) (apply A (a.shift base)) := by
  obtain ⟨W, σ⟩ := K
  obtain rfl | ⟨low, rfl, weight⟩ := h
  · cases a with
    | gate g qs =>
      refine .inl ?_
      have window : qubits id (base + W) (base + W) _ (base + qs ·) = qubits (base + id ·) W (base + W) _ qs := by
        simp [qubits]
      simp only [QAct.shift, QAct.apply, QBank.embed, window, qubits_shift]
      cases qubits id W W _ qs <;> simp [QState.conj, onQubits_shift, kron_conj]
    | read q b =>
      refine .inl ?_
      by_cases lt : q < W
      · rw [QAct.shift, QAct.apply, QAct.apply, dite_eq_left lt]
        exact (dite_eq_left (Nat.add_lt_add_left lt base)).trans (congrArg _ (measured_kron ψ σ ⟨q, lt⟩ b _))
      · rw [QAct.shift, QAct.apply, QAct.apply, dite_eq_right lt]
        exact dite_eq_right (lt <| Nat.lt_of_add_lt_add_left ·)
    | fresh _ k => exact .inl (extend_kron ..)
    | free k =>
      by_cases fits : base + W - k = base + (W - k)
      · exact .inl (by rw [QAct.shift, QAct.apply, QBank.embed, fits, traceTo_kron]; rfl)
      · refine .inr ⟨(by omega : base + W - k < base), (by omega : W - k = 0), ?_⟩
        rw [trace_apply _ (by simp [QAct.shift]), trace_apply _ (by simp)]
        exact trace_kron ..
  · have width (K : QBank) (a) : (QAct.apply K a).W = a.width K.W := congrArg QBank.W (apply_eq K.W K.qs a)
    refine .inr ⟨?_, ?_, ?_⟩
    · cases a <;> simp only [width, QAct.shift, QAct.width] <;> grind
    · cases a <;> simp only [width, QAct.width] <;> grind
    · rw [trace_apply, trace_apply, weight] <;> cases a <;> rintro _ _ ⟨⟩ <;> grind

/-- Acts above the qubits that are there, new qubits being put on top, multiply the weight by their own weight. -/
private theorem trace_after_shift {base : ℕ} {ψ : QState base} {K A : QBank} (h : Above ψ K A) {l : List QAct}
    (onTop : ∀ l₁ top k, l₁ ++ [.fresh top k] <+: l → base + top = (after A (l₁.map (QAct.shift base))).W) :
    (after A (l.map (QAct.shift base))).qs.trace = ψ.trace * (after K l).qs.trace := by
  induction l generalizing K A with
  | nil => exact h.elim (· ▸ trace_kron ..) (·.2.2)
  | cons a l ih =>
    exact ih (h.apply fun top k e => onTop [] top k (by simp [e])) fun l₁ top k begins =>
      onTop (a :: l₁) top k (by simpa using begins)

/-! ## Sets of branches -/

/-- The events of programs without oracles. -/
abbrev Events : Type := List (Event Arity.empty)

/-- The bank after an event. -/
@[expose] noncomputable def afterEvent (K : QBank) : Event Arity.empty → QBank
  | .act a => apply K a
  | _ => K

/-- The bank after the events at the beginning of a run. -/
noncomputable abbrev bankAt (v : Events) : QBank := v.foldl afterEvent ⟨0, .basis 0⟩

/-- The probability of the events at the beginning of a run. -/
@[expose] noncomputable def weightAt (v : Events) : ℝ≥0∞ := .ofReal (bankAt v).qs.trace.re

/-- Some branch begins with `v`. -/
@[expose] def Begins (T : Set Events) (v : Events) : Prop := ∃ r ∈ T, v <+: r

/-- The total weight of the branches that begin with `v`. -/
@[expose] noncomputable def through (T : Set Events) (v : Events) : ℝ≥0∞ :=
  total weightAt (fun r (_ : Unit) => r ∈ T ∧ v <+: r) 1

/-- The branches of one program: they part at measurements only. -/
structure Branching (T : Set Events) : Prop where
  occurs : ∀ r ∈ T, weightAt r ≠ 0
  ends : ∀ r ∈ T, ∀ r' ∈ T, r <+: r' → r = r'
  parts : ∀ v e e', Begins T (v ++ [e]) → Begins T (v ++ [e']) →
    e = e' ∨ ∃ q b b', q < (bankAt v).W ∧ e = .act (.read q b) ∧ e' = .act (.read q b')
  onTop : ∀ v top k, Begins T (v ++ [.act (.fresh top k)]) → top = (bankAt v).W

theorem foldl_acts (K : QBank) (l : List QAct) : (l.map .act).foldl afterEvent K = after K l := List.foldl_map

private theorem basis_eq_one : (QState.basis 0 : QState 0) = 1 := by
  ext x y
  simp [QState.basis, Subsingleton.elim x 0#0, Subsingleton.elim y 0#0, one_apply]

theorem weightAt_nil : weightAt [] = 1 :=
  (congrArg (fun c : ℂ => ENNReal.ofReal c.re) (QState.trace_basis_zero 0)).trans (by simp)

theorem trace_after_nonneg (l : List QAct) : 0 ≤ (after ⟨0, 1⟩ l).qs.trace :=
  traceTo_self (after _ l).qs ▸ (posSemidef_after (K := ⟨0, 1⟩) PosSemidef.one l).trace_nonneg

theorem trace_nonneg (v : Events) : 0 ≤ (bankAt v).qs.trace := by
  have acts (K : QBank) : ∃ l, v.foldl afterEvent K = after K l := by
    induction v generalizing K with
    | nil => exact ⟨[], rfl⟩
    | cons e v ih =>
      cases e
      case act a => exact (ih _).elim fun l e => ⟨a :: l, e⟩
      all_goals exact ih _
  obtain ⟨l, e⟩ := acts ⟨0, .basis 0⟩
  rw [bankAt, e, basis_eq_one]
  exact trace_after_nonneg l

variable {T : Set Events} {u v : Events}

theorem Begins.left {l : Events} (h : Begins T (v ++ l)) : Begins T v :=
  have ⟨r, mem, begins⟩ := h; ⟨r, mem, (List.prefix_append ..).trans begins⟩

theorem through_anti (h : u <+: v) : through T v ≤ through T u := total_mono fun _ _ => .imp_right h.trans

theorem Branching.through_ne_zero (h : Branching T) (begins : Begins T v) : through T v ≠ 0 := fun zero =>
  have ⟨r, mem, begins⟩ := begins
  h.occurs r mem (by simpa [mem, begins] using ENNReal.tsum_eq_zero.1 zero (r, ()))

/-- Points none of which lies before another one share no branch. -/
theorem total_through_le {α : Type} {R : Events → α → Prop} {g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (later : ∀ v a, R v a → u <+: v ∧ g a ≤ c) (apart : ∀ v a v' a', R v a → R v' a' → v <+: v' → (v, a) = (v', a')) :
    total (through T) R g ≤ through T u * c := by
  calc _ ≤ ∑' (p : Events × α) (r : Events × Unit), ⨆ _ : R p.1 p.2 ∧ r.1 ∈ T ∧ p.1 <+: r.1, weightAt r.1 * c := by
        refine ENNReal.tsum_le_tsum fun p => iSup_le fun reached => ?_
        grw [(later _ _ reached).2]
        simp [through, total, ← ENNReal.tsum_mul_right, ENNReal.iSup_mul, reached]
    _ ≤ _ := by
        rw [ENNReal.tsum_comm, through, total, ← ENNReal.tsum_mul_right]
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases passes : ∃ p : Events × α, R p.1 p.2 ∧ r.1 ∈ T ∧ p.1 <+: r.1
        · obtain ⟨p, reached, mem, begins⟩ := passes
          rw [tsum_eq_single p fun p' ne => ENNReal.iSup_eq_zero.2 fun h => (ne ?_).elim]
          · simp [reached, mem, begins, (later _ _ reached).1.trans begins]
          · exact (List.prefix_or_prefix_of_prefix h.2.2 begins).elim (apart _ _ _ _ h.1 reached)
              fun le => (apart _ _ _ _ reached h.1 le).symm
        · simp [not_exists.1 passes]

/-- Each branch is counted at a point through which it passes. -/
theorem total_le_total_through {α β : Type} [Nonempty α] {Q : Events → α → Prop} {R : Events → β → Prop} {f g}
    (unique : ∀ r a a', Q r a → Q r a' → a = a') (passes : ∀ r a, Q r a → r ∈ T ∧ ∃ v b, R v b ∧ v <+: r ∧ f a ≤ g b) :
    total weightAt Q f ≤ total (through T) R g := by
  refine (tsum_le_of_cover (G := fun k : (Events × β) × Events × Unit =>
    ⨆ _ : R k.1.1 k.1.2, (⨆ _ : k.2.1 ∈ T ∧ k.1.1 <+: k.2.1, weightAt k.2.1) * g k.1.2)
    (fun k => (k.2.1, Classical.epsilon (Q k.2.1))) fun ⟨r, a⟩ => ?_).trans_eq ?_
  · by_cases ends : Q r a
    · obtain ⟨mem, v, b, reached, begins, le⟩ := passes r a ends
      refine .inr ⟨((v, b), r, ()), Prod.ext rfl (unique _ _ _ (Classical.epsilon_spec ⟨a, ends⟩) ends), ?_⟩
      simpa [ends, reached, mem, begins] using mul_le_mul_right le _
    · simp [ends]
  · rw [ENNReal.tsum_prod']
    refine tsum_congr fun p => ?_
    by_cases reached : R p.1 p.2 <;> simp [reached, through, total, ENNReal.tsum_mul_right]

namespace Branching

variable (h : Branching T)

include h in
private theorem total_next_le :
    total weightAt (fun v' (_ : Unit) => ∃ e, v' = v ++ [e] ∧ Begins T v') 1 ≤ weightAt v := by
  have next (e) : bankAt (v ++ [e]) = afterEvent (bankAt v) e := List.foldl_concat ..
  by_cases measured : ∃ q b, q < (bankAt v).W ∧ Begins T (v ++ [.act (.read q b)])
  · obtain ⟨q, b, lt, seen⟩ := measured
    refine (tsum_le_of_cover (G := fun b => weightAt (v ++ [.act (.read q b)]))
      (fun b => (v ++ [.act (.read q b)], ())) fun p => ?_).trans_eq ?_
    · refine or_iff_not_imp_left.2 fun ne => ?_
      obtain ⟨e, eq, other⟩ := not_not.1 (mt (fun no => ENNReal.iSup_eq_zero.2 (no · |>.elim)) ne)
      obtain rfl | ⟨_, _, b', -, ⟨⟩, rfl⟩ := h.parts v _ e seen (eq ▸ other)
      all_goals exact ⟨_, Prod.ext eq.symm rfl, by simp [eq]⟩
    · have nonneg (b) := (Complex.nonneg_iff.1 (trace_nonneg (v ++ [.act (.read q b)]))).1
      rw [tsum_bool, weightAt, weightAt, weightAt, ← ENNReal.ofReal_add (nonneg _) (nonneg _), next, next,
        ← Complex.add_re, ← trace_read _ lt]
      rfl
  by_cases later : ∃ e, Begins T (v ++ [e])
  · obtain ⟨e, seen⟩ := later
    refine (total_le_of_eq (u := v ++ [e]) (a := ()) ?_).trans_eq ?_
    · rintro _ _ ⟨e', rfl, other⟩
      obtain rfl | ⟨q, b, _, lt, rfl, -⟩ := h.parts v _ _ seen other
      exacts [⟨rfl, rfl⟩, (measured ⟨q, b, lt, seen⟩).elim]
    · rw [Pi.one_apply, mul_one, weightAt, next]
      cases e
      case act a => rw [afterEvent, trace_apply _ fun q b e => not_lt.1 fun lt => measured ⟨q, b, lt, e ▸ seen⟩]; rfl
      all_goals rfl
  · exact (total_le_of_eq (a := ()) fun _ _ ⟨e, eq, seen⟩ => (later ⟨e, eq ▸ seen⟩).elim).trans_eq (mul_one _)

include h in
/-- Points after `v`, none of which lies before another one, weigh no more than `v`. -/
private theorem total_le_weightAt {A : Events → Prop} (seen : ∀ a, A a → Begins T a)
    (apart : ∀ a a', A a → A a' → a <+: a' → a = a') :
    total weightAt (fun a (_ : Unit) => A a ∧ v <+: a) 1 ≤ weightAt v := by
  refine total_le_of_stages (Rn := fun n a _ => (A a ∧ v <+: a) ∧ a.length ≤ v.length + n)
    (fun _ _ _ => .imp_right Nat.le_succ_of_le) (fun a _ h => ⟨a.length, h, Nat.le_add_left ..⟩) fun n => ?_
  induction n generalizing v with
  | zero =>
    exact (total_le_of_eq (a := ()) fun _ _ h => ⟨(h.1.2.eq_of_length_le h.2).symm, rfl⟩).trans_eq (mul_one _)
  | succ n ih =>
    by_cases here : A v
    · exact (total_le_of_eq (a := ()) fun _ _ h => ⟨(apart _ _ here h.1.1 h.1.2).symm, rfl⟩).trans_eq (mul_one _)
    refine (total_seq ?_ fun v' _ _ => (ih (v := v')).trans_eq (mul_one _).symm).trans h.total_next_le
    rintro _ _ ⟨⟨mem, _ | ⟨e, l⟩, rfl⟩, short⟩
    · simp [here] at mem
    · have begins : v ++ [e] <+: v ++ e :: l := ⟨l, by simp⟩
      exact ⟨_, (), ⟨e, rfl, (seen _ mem).imp fun _ => .imp_right begins.trans⟩, ⟨mem, begins⟩, by grind⟩

/-- The branches through a point weigh no more than the point. -/
theorem through_le (h : Branching T) : through T v ≤ weightAt v :=
  h.total_le_weightAt (fun r mem => ⟨r, mem, List.prefix_rfl⟩) fun _ _ m m' => h.ends _ m _ m'

/-- If the branches have the total weight one, nothing is lost after a point `v` with which some branch begins. -/
theorem weightAt_le (h : Branching T) (halts : 1 ≤ through T []) (begins : Begins T v) : weightAt v ≤ through T v := by
  let rest := total weightAt (fun r (_ : Unit) => r ∈ T ∧ ¬v <+: r) 1
  have upper : weightAt v + rest ≤ 1 := by
    have all := h.total_le_weightAt (v := []) (A := fun a => a = v ∨ a ∈ T ∧ ¬v <+: a)
      (by rintro a (rfl | ⟨mem, -⟩); exacts [begins, ⟨a, mem, List.prefix_rfl⟩]) ?_
    · refine le_trans ?_ (all.trans_eq weightAt_nil)
      rw [total, ENNReal.tsum_eq_add_tsum_ite (v, ())]
      refine add_le_add (by simp) (ENNReal.tsum_le_tsum fun p => iSup_le fun ⟨mem, other⟩ => ?_)
      have ne : p ≠ (v, ()) := fun e => other (by simp [e])
      simp [ne, mem, other]
    · obtain ⟨r, mem, begins⟩ := begins
      rintro a a' (rfl | ⟨m, other⟩) (rfl | ⟨m', other'⟩) le
      exacts [rfl, (other' le).elim, (other (h.ends _ m _ mem (le.trans begins) ▸ begins)).elim, h.ends _ m _ m' le]
  have lower : through T [] ≤ through T v + rest := by
    rw [through, through, total, total, show rest = ∑' _, _ from rfl, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun p => by by_cases v <+: p.1 <;> simp [*]
  exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans upper))
    (upper.trans (halts.trans lower))

/-- Acts on new qubits multiply the weight by their own weight. -/
theorem weightAt_shift (h : Branching T) {base n : ℕ} {l : List QAct}
    (begins : Begins T (v ++ (QAct.fresh 0 n :: l).map fun a => .act (a.shift base))) :
    weightAt (v ++ (QAct.fresh 0 n :: l).map fun a => .act (a.shift base)) =
      weightAt v * .ofReal (after ⟨0, 1⟩ (.fresh 0 n :: l)).qs.trace.re := by
  have bank (l : List QAct) :
      bankAt (v ++ l.map fun a => .act (a.shift base)) = after (bankAt v) (l.map (QAct.shift base)) := by
    rw [bankAt, List.foldl_append, ← foldl_acts, List.map_map]
    rfl
  have onTop (l₁ : List QAct) top k (first : l₁ ++ [.fresh top k] <+: .fresh 0 n :: l) :
      base + top = (after (bankAt v) (l₁.map (QAct.shift base))).W := by
    obtain ⟨l₂, e⟩ := first
    rw [← e, List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc] at begins
    exact bank l₁ ▸ h.onTop _ _ k begins.left
  obtain rfl : base = (bankAt v).W := onTop [] 0 n (by simp)
  have product := trace_after_shift (ψ := (bankAt v).qs) (K := ⟨0, 1⟩)
    (.inl (by simp [QBank.embed, kron_scalar])) onTop
  have ⟨nonneg, real⟩ := Complex.nonneg_iff.1 (trace_nonneg v)
  rw [weightAt, bank, product, Complex.mul_re, ← real, zero_mul, sub_zero, ENNReal.ofReal_mul nonneg, weightAt]

end Branching

/-! ## The branches of a program -/

section
variable {α : Type} {t : Comp (Rec .empty) α} {K : QBank} {w : ℕ}

private theorem afterEvent_eventOf (K : QBank) (e : ITree.Event (Rec .empty).effects) :
    afterEvent K (eventOf K.W e) = bankStep K e := by
  obtain ⟨(_ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _, q, a⟩ := e
  case gate => exact apply_gate ..
  case abort => exact a.elim
  all_goals rfl

private theorem foldl_eventsOf (K : QBank) (p : Trace (Rec .empty)) :
    (eventsOf K.W p).foldl afterEvent K = bankAfter K p := by
  induction p generalizing K with
  | nil => rfl
  | cons e p ih => rw [eventsOf, List.foldl_cons, afterEvent_eventOf, ← width_bankStep, ih]; rfl

/-- Two paths with the same events so far go on with the same effect. -/
private theorem exists_fork (scope : ScopedFrom w K.W t) {p p' a a' e e'} (path : t.Path p a) (path' : t.Path p' a')
    (next : v ++ [e] <+: eventsOf K.W p) (next' : v ++ [e'] <+: eventsOf K.W p') :
    let top := (v.foldl afterEvent K).W
    ∃ o q x x', ∃ k : _ → Comp (Rec .empty) α, ScopedFrom w top (.ask o q k) ∧
      e = eventOf top ⟨o, q, x⟩ ∧ e' = eventOf top ⟨o, q, x'⟩ := by
  induction path generalizing K v p' with
  | done => simp [eventsOf] at next
  | @ask o q k x p a _ ih =>
    cases path' with | ask x' path' =>
    obtain _ | ⟨e₀, v⟩ := v <;>
      simp only [eventsOf, List.nil_append, List.cons_append, List.cons_prefix_cons] at next next'
    · exact ⟨o, q, x, x', k, scope, next.1, next'.1⟩
    obtain rfl := answer_eq_of_eventOf (next.1.symm.trans next'.1)
    rw [List.foldl_cons, next.1, afterEvent_eventOf]
    have width := width_bankStep K ⟨o, q, x⟩
    exact ih (width ▸ scope.next x) path' (width ▸ next.2) (width ▸ next'.2)

private theorem sum_branches_le {O R x} {f : α → ℝ≥0∞} :
    ((branches (ar := .empty) O R (mute t) K x).map fun b => .ofReal b.2.1.qs.trace.re * f b.1).sum ≤
      total (fun es : Events => .ofReal (es.foldl afterEvent K).qs.trace.re)
        (fun es a => ∃ p, t.Path p a ∧ es = eventsOf K.W p) f := by
  induction t generalizing K x with
  | done a =>
    refine le_trans ?_ (ENNReal.le_tsum (([], a) : Events × α))
    exact le_iSup_of_le ⟨[], .done a, rfl⟩ (by simp [branches, mute]; rfl)
  | ask e q k ih =>
    let next r := total (fun es : Events => .ofReal (es.foldl afterEvent (bankStep K ⟨e, q, r⟩)).qs.trace.re)
      (fun es a => ∃ p, (k r).Path p a ∧ es = eventsOf (bankStep K ⟨e, q, r⟩).W p) f
    refine le_trans (?_ : _ ≤ ∑' r, next r) ?_
    · rcases e with (_ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _
      case measure =>
        refine le_trans ?_ ((add_le_add (ih false (x := x)) (ih true (x := x))).trans_eq (tsum_bool next).symm)
        rw [mute, branches, QBank.measure, bankStep, bankStep]
        split <;> simp
      case abort => exact zero_le
      all_goals exact (ih _).trans (ENNReal.le_tsum (f := next) _)
    · simp only [next, total]
      refine ENNReal.tsum_prod.symm.trans_le (le_trans (ENNReal.tsum_le_tsum fun z => iSup_le ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun z : _ × Events × α => (eventOf K.W ⟨e, q, z.1⟩ :: z.2.1, z.2.2)) ?_ _))
      · rintro ⟨p, path, seen⟩
        refine le_iSup_of_le ⟨_, .ask z.1 path, by rw [eventsOf, seen, width_bankStep]⟩ ?_
        rw [List.foldl_cons, afterEvent_eventOf]
      · rintro ⟨r, es, a⟩ ⟨r', es', a'⟩ same
        simp only [Prod.mk.injEq, List.cons.injEq] at same
        rw [answer_eq_of_eventOf same.1.1, same.1.2, same.2]

end

variable {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {input : List Word} {O : Oracle .empty} {m : ℕ}

private theorem exists_paths {r r' : BitVec m} {es es'} (h : Occurs .empty ⊤ ps input P O r es)
    (h' : Occurs .empty ⊤ ps input P O r' es') : ∃ N p p', (P.output (Rec .empty) ps 0 N input m).Path p r ∧
      (P.output (Rec .empty) ps 0 N input m).Path p' r' ∧ es = eventsOf 0 p ∧ es' = eventsOf 0 p' := by
  have more {N N' p} {r : BitVec m} (path : (P.output (Rec .empty) ps 0 N input m).Path p r) (le : N ≤ N') :
      (P.output (Rec .empty) ps 0 N' input m).Path p r :=
    have ⟨l, inner, e⟩ := path_map.1 path; path_map.2 ⟨l, Prog.path_tree_mono inner le, e⟩
  obtain ⟨N, p, path, -, rfl⟩ := h.path
  obtain ⟨N', p', path', -, rfl⟩ := h'.path
  exact ⟨max N N', p, p', more path (le_max_left ..), more path' (le_max_right ..), rfl, rfl⟩

/-- The events of a branch determine its output. -/
theorem output_eq_of_occurs {r r' : BitVec m} {es} (h : Occurs .empty ⊤ ps input P O r es)
    (h' : Occurs .empty ⊤ ps input P O r' es) : r = r' := by
  obtain ⟨_, _, _, path, path', rfl, e⟩ := exists_paths h h'
  exact (eq_of_events_prefix (top := 0) path path' List.prefix_rfl (by rw [e])).2

/-- The branches of a program that occur part at measurements only. -/
theorem branching_occurs : Branching {es | ∃ r : BitVec m, Occurs .empty ⊤ ps input P O r es} := by
  have fork {v e e'} : Begins {es | ∃ r : BitVec m, Occurs .empty ⊤ ps input P O r es} (v ++ [e]) →
      Begins {es | ∃ r : BitVec m, Occurs .empty ⊤ ps input P O r es} (v ++ [e']) →
      ∃ o q x x', ∃ k : _ → Comp (Rec .empty) (BitVec m), ScopedFrom 0 (bankAt v).W (.ask o q k) ∧
        e = eventOf (bankAt v).W ⟨o, q, x⟩ ∧ e' = eventOf (bankAt v).W ⟨o, q, x'⟩ := by
    rintro ⟨_, ⟨_, h⟩, next⟩ ⟨_, ⟨_, h'⟩, next'⟩
    obtain ⟨N, _, _, path, path', rfl, rfl⟩ := exists_paths h h'
    exact exists_fork (K := ⟨0, .basis 0⟩) (scopedFrom_map.2 (Prog.scoped_tree N)) path path' next next'
  refine ⟨?_, ?_, fun v e e' h h' => ?_, fun v top k h => ?_⟩
  · rintro _ ⟨_, h⟩ zero
    obtain ⟨_, p, -, rfl, weight⟩ := occurs_empty_iff.1 h
    have ⟨nonneg, real⟩ := Complex.nonneg_iff.1 (trace_nonneg (eventsOf 0 p))
    refine weight (foldl_eventsOf ⟨0, .basis 0⟩ p ▸ Complex.ext ?_ real.symm)
    exact (ENNReal.ofReal_eq_zero.1 zero).antisymm nonneg
  · rintro _ ⟨_, h⟩ _ ⟨_, h'⟩ le
    obtain ⟨_, _, _, path, path', rfl, rfl⟩ := exists_paths h h'
    rw [(eq_of_events_prefix path path' le List.prefix_rfl).1]
  · obtain ⟨o, q, x, x', _, scope, rfl, rfl⟩ := fork h h'
    rcases o with (_ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _
    case measure => exact .inr ⟨q, x, x', scope.1, rfl, rfl⟩
    case abort => exact x.elim
    all_goals exact .inl rfl
  · obtain ⟨o, q, x, -, -, -, e, -⟩ := fork h h
    rcases o with (_ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _
    case abort => exact x.elim
    all_goals cases e
    rfl

private theorem ofReal_sum_le {ι : Type*} {F : ι → ℝ} {G : ι → ℝ≥0∞} {p : ι → Bool}
    (h : ∀ i, .ofReal (F i) ≤ if p i then G i else 0) (l : List ι) :
    .ofReal (l.map F).sum ≤ ((l.filter p).map G).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    refine ENNReal.ofReal_add_le.trans ((add_le_add (h i) ih).trans_eq ?_)
    cases e : p i <;> simp [e]

open Classical in
/-- The probability of an output is at most the weight of the branches that occur and have it. -/
theorem ofReal_outputProb_le (N : ℕ) (good : BitVec m → Prop) : .ofReal (outputWeight (silence P) ps N input good) ≤
    total weightAt (fun es r => Occurs .empty ⊤ ps input P O r es) fun r => if good r then 1 else 0 := by
  have halted O R := congrArg (List.sum ∘ List.map fun b => ENNReal.ofReal b.2.1.qs.trace.re *
      if good (b.1.result m) then 1 else 0)
    (Prog.exec_eq (ar := .empty) (O := O) (R := R) (x := []) (K := ⟨0, .basis 0⟩)
      (c := .root (silence P) 0 id 0 (.start ps input)) Prog.Control.wellFormed_start N)
  have tree O R := sum_branches_le (t := P.output (Rec .empty) ps 0 N input m) (K := ⟨0, .basis 0⟩) (O := O)
    (R := R) (x := []) (f := fun r => if good r then 1 else 0)
  simp only [← output_silence] at tree
  simp only [Prog.output, branches_map, List.map_map, Function.comp_def] at halted tree
  simp only [outputWeight, Prog.haltedPayoff, runs, Prog.run, List.map_map, Function.comp_def]
  refine (ofReal_sum_le (fun r => ?_) _).trans
    (((halted ..).le.trans (tree ..)).trans (ENNReal.tsum_le_tsum fun z => iSup_le ?_))
  · by_cases final : r.1.Final <;> by_cases time : (silence P).length + (ps.map Prog.wt).sum + r.2.own ≤ N <;>
      simp [final, time, Prog.Store.result, apply_ite ENNReal.ofReal]
  · rintro ⟨p, path, seen⟩
    by_cases zero : (bankAfter ⟨0, .basis 0⟩ p).qs.trace = 0
    · have bank : bankAt z.1 = _ := seen ▸ foldl_eventsOf ⟨0, .basis 0⟩ p
      exact (congrArg (fun K : QBank => ENNReal.ofReal K.qs.trace.re * _) bank).trans_le (by rw [zero]; simp)
    · exact le_iSup_of_le (occurs_empty_iff.2 ⟨N, p, path, seen, zero⟩) le_rfl

end QL.Consistency
