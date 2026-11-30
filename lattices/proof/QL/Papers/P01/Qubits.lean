/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QLStatement.Base.Tie.Run.Stretches
import QL.Machine.Recorded.Louder
import QL.Host.Rounds.Stretches
import Crypto.Machine.Paths
import QL.Machine.Events.Occurs

/-! # Paper 1: the number of qubits of Definition A.8, read off the transitions of the program itself -/

namespace QL.P01

open Crypto Crypto.Comp ITree Prog Machine

variable {Ω α : Type} {Θ : QSig Ω Empty} {ar : Arity Ω Empty}

/-- The bank after a path. -/
noncomputable def bankAlong : QBank → Trace Θ → QBank
  | K, [] => K
  | K, ⟨.gate g, q, _⟩ :: p => bankAlong (K.applyGate g q) p
  | K, ⟨.measure, q, b⟩ :: p => bankAlong (if h : (q : ℕ) < K.W then ⟨K.W, K.qs.measured ⟨q, h⟩ b⟩ else K) p
  | K, ⟨.alloc, n, _⟩ :: p => bankAlong (K.extend n) p
  | K, ⟨.free, n, _⟩ :: p => bankAlong (K.free n) p
  | K, _ :: p => bankAlong K p

theorem bankAlong_eq {t : Comp (Rec ar) α} {p a} (path : t.Path p a) (K) : bankAlong K p = bankAfter K p := by
  induction path generalizing K with
  | done => rfl
  | @ask e _ _ x _ _ _ ih =>
    cases e
    case abort => exact x.elim
    case qcall | idle => exact Empty.elim ‹_›
    all_goals exact ih _

theorem bankAlong_unrecorded (K) (p : Trace (Rec ar)) : bankAlong K (unrecorded p) = bankAlong K p := by
  fun_induction unrecorded p generalizing K <;> simp only [bankAlong, *]

variable {base : ℕ} {c : Control Empty Empty Unit} {x : Transcript Arity.empty} {K : QBank}

/-- The conclusion of `counted_next`, word for word: the branch `b` of `l` leads from `K` to its bank, and adds its
qubits and its measurement to the count. -/
def Counted (K : QBank) (l : List (Transition.Branch .empty)) (b : Transition.Branch .empty) (p : Trace noOracle)
    (n : ℕ) : Prop :=
  bankAlong K (b.events ++ p) = bankAlong b.bank p ∧ largestAlong K.W n (b.events ++ p) =
    if K.W = 0 ∧ 0 < b.bank.W - K.W then max n (largestAlong b.bank.W (b.bank.W - K.W) p)
    else largestAlong b.bank.W (n + (b.bank.W - K.W) + (l.length - 1)) p

/-- What a transition adds to the count. -/
theorem counted_next (h : c.WellFormed True base K.W) {O R l} (hl : l = (c.next noOracle base).branches O R K x)
    {b} (hb : b ∈ l) (p n) :
    bankAlong K (b.events ++ p) = bankAlong b.bank p ∧ largestAlong K.W n (b.events ++ p) =
      if K.W = 0 ∧ 0 < b.bank.W - K.W then max n (largestAlong b.bank.W (b.bank.W - K.W) p)
      else largestAlong b.bank.W (n + (b.bank.W - K.W) + (l.length - 1)) p := by
  change Counted K l b p n
  have move := Control.moves_next noOracle base c
  obtain ⟨W, σ⟩ := K
  have quiet {r} (hl : l = Transition.branches O R ⟨W, σ⟩ x (.done r)) : Counted ⟨W, σ⟩ l b p n := by
    obtain rfl : l = [⟨[], r.1, r.2, ⟨W, σ⟩, x⟩] := hl
    simp [Counted, List.mem_singleton.1 hb]
  generalize c.next noOracle base = t at hl move
  cases move
  case back =>
    unfold Comp.free at hl
    split at hl
    · exact quiet hl
    · obtain rfl : l = [⟨[⟨.free, _, ()⟩], _, _, QBank.free _ ⟨W, σ⟩, x⟩] := hl
      obtain rfl := List.mem_singleton.1 hb
      cases W <;> simp [Counted, largestAlong, bankAlong, QBank.free]
  case enter =>
    unfold Comp.alloc at hl
    split at hl
    · exact quiet hl
    · next fresh =>
      obtain rfl : l = [⟨[⟨.alloc, _, ()⟩], _, _, QBank.extend ⟨W, σ⟩ _, x⟩] := hl
      obtain rfl := List.mem_singleton.1 hb
      cases W <;> simp [Counted, largestAlong, bankAlong, QBank.extend, Nat.pos_of_ne_zero fresh]
  case gate =>
    obtain rfl : l = [⟨[⟨.gate _, _, ()⟩], _, _, QBank.applyGate _ _ ⟨W, σ⟩, x⟩] := hl
    obtain rfl := List.mem_singleton.1 hb
    cases W <;> simp [Counted, largestAlong, bankAlong, QBank.applyGate_W]
  case measure hq =>
    have lt := (h.within trivial).lt _ hq
    change l = List.flatMap _ (List.flatMap _ (QBank.measure _ _)) at hl
    rw [QBank.measure, dite_eq_left lt] at hl
    obtain rfl : l = [⟨[⟨.measure, _, false⟩], _, _, ⟨W, _⟩, x⟩, ⟨[⟨.measure, _, true⟩], _, _, ⟨W, _⟩, x⟩] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain rfl | rfl := hb <;> cases W <;> simp [Counted, largestAlong, bankAlong, lt]
  case ask | qask | idle => exact ‹Empty›.elim
  all_goals exact quiet hl

theorem largestCircuit_final (h : c.Final) (fuel n) : largestCircuit fuel (c.cfg K x) n = [(c.cfg K x, n)] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have stay (O R) : step Arity.empty O R (c.cfg K x) = [(c.cfg K x, {})] := by
      simp [step, at?_eq_none_iff.2 h.2, ret, h.1]
    simp [largestCircuit, stay, ih]

/-- A halted branch is a path of the computation, with the same count and bank. -/
theorem path_of_mem (h : c.WellFormed True base K.W) {fuel n : ℕ} {r} (hr : r ∈ largestCircuit fuel (c.cfg K x) n)
    (halted : r.1.Final) :
    ∃ p l, (c.tree noOracle base fuel).Path p l ∧ r.2 = largestAlong K.W n p ∧ r.1.bank = bankAlong K p := by
  induction fuel generalizing c K x r n with
  | zero =>
    cases List.mem_singleton.1 hr
    exact ⟨[], _, by rw [Control.tree_final (Control.final_cfg.1 halted)]; exact .done _, by rw [largestAlong], rfl⟩
  | succ fuel ih =>
    by_cases hc : c.Final
    · cases List.mem_singleton.1 (largestCircuit_final hc _ _ ▸ hr)
      exact ⟨[], _, by rw [Control.tree_final hc]; exact .done _, by rw [largestAlong], rfl⟩
    obtain ⟨r₁, h₁, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨b, hb, e, -⟩ := forall₂_mem_left (matches_step (x := x) h) h₁
    obtain ⟨first, layout⟩ := h.next.of_mem_branches hb
    have extend {p l} (second : (b.control.tree noOracle base fuel).Path p l) :
        (c.tree noOracle base (fuel + 1)).Path (b.events ++ p) (l.1, ⟨b.steps, c.fp⟩ + l.2) :=
      Control.tree_succ hc _ ▸ path_bind.2 ⟨_, _, _, first, path_map.2 ⟨l, second, rfl⟩, rfl⟩
    rw [(matches_step (x := x) h).length_eq, e] at hr
    change r ∈ if K.W = 0 ∧ 0 < b.bank.W - K.W then _ else _ at hr
    split at hr
    · next begins =>
      obtain ⟨r₂, h₂, rfl⟩ := List.mem_map.1 hr
      obtain ⟨p, l, second, count, last⟩ := ih layout h₂ halted
      obtain ⟨bank, step⟩ := counted_next h rfl hb p n
      exact ⟨_, _, extend second, by rw [step, ite_eq_left begins, count], last.trans bank.symm⟩
    · next goesOn =>
      obtain ⟨p, l, second, count, last⟩ := ih layout hr halted
      obtain ⟨bank, step⟩ := counted_next h rfl hb p n
      exact ⟨_, _, extend second, by rw [step, ite_eq_right goesOn, count], last.trans bank.symm⟩

public theorem CircuitQubitsAtMost.of {β : Type} [Enc β] {P : Prog Empty Empty} {κ : ℕ} {y : β} {s : ℝ}
    (h : ∀ input, Gives κ input y → CircuitQubits P [κ] input s) : CircuitQubitsAtMost P κ y s := by
  intro input given fuel b mem halted weight
  obtain ⟨p', l, silent, count, bank⟩ := path_of_mem (c := .root P 0 id 0 (.start [κ] input)) (K := ⟨0, .basis 0⟩)
    Control.wellFormed_whole mem halted
  obtain ⟨l', heard, -⟩ := (rel_tree_louder (ar := .empty) P).path silent
  obtain ⟨p, loud, rfl⟩ := exists_path_of_mute heard
  have occurs : Occurs .empty ⊤ [κ] input (louder P) nofun (l'.1.result 0) (eventsOf 0 p) :=
    occurs_empty_iff.2 ⟨fuel, p, path_map.2 ⟨l', loud, rfl⟩, rfl,
      by rwa [← bankAlong_eq loud, ← bankAlong_unrecorded, ← bank]⟩
  rw [count, largestAlong_unrecorded, largestAlong_eq loud]
  exact h input given _ (silence_louder P) _ _ _ occurs

/-- Where the steps are bounded in every execution, they bound this number. -/
public theorem Returns.counted {β γ : Type} [Enc β] [Enc γ] {P : Prog Empty Empty} {κ : ℕ} {y : β} {N q : ℝ}
    {Φ : (Set γ → ℝ) → Prop} (h : Returns P κ y N q Φ) : CircuitQubitsAtMost P κ y N ∧ Returns P κ y N q Φ :=
  ⟨.of fun input given => have ⟨_, _, _, le, halts, _⟩ := h input given; halts.circuitQubits.mono le, h⟩

public theorem statement_countedQubits : Statement_countedQubits := fun _ _ _ _ _ _ _ _ _ _ h => h.counted.1

/-! ## The count does not forget -/

theorem le_of_mem {fuel n} {c : Cfg Empty Empty (Transcript Arity.empty)} {b} (h : b ∈ largestCircuit fuel c n) :
    n ≤ b.2 := by
  induction fuel generalizing c n b with
  | zero => exact List.mem_singleton.1 h ▸ le_rfl
  | succ fuel ih =>
    obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
      exact le_max_left ..
    · exact (le_of_add_le_left (le_of_add_le_left (ih h)) :)

/-- A measurement on a machine that holds qubits raises the count, also if no qubit is taken: a program cannot hide a
large circuit by using measured qubits again. -/
example {fuel n} {c : Cfg Empty Empty (Transcript Arity.empty)} (holds : c.bank.W ≠ 0)
    (measures : ∀ O R, (step Arity.empty O R c).length = 2) {b} (h : b ∈ largestCircuit (fuel + 1) c n) :
    n + 1 ≤ b.2 := by
  obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
  rw [ite_eq_right (holds ·.1), measures] at h
  have := le_of_mem h
  omega

end QL.P01
