/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Tree
import Crypto.Machine.Paths
import Crypto.Words.Memory

/-! # Measures of stores that grow no faster than the steps

A transition pays for what it adds to the measure; an answer or a result is paid when its call is made. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ : Type} (μ : Store → ℕ∞) (z : ℕ)

/-- The measure `μ` grows by at most `z` for a step and for a word that is written. -/
public structure Gauge : Prop where
  atom : ∀ (u : Atom) C, μ (u.act C) ≤ μ C + z * u.cost C
  write : ∀ C v ws, μ (C.write v ws) ≤ μ C + z * ws.length
  bit : ∀ C d b, μ (C.setBit d b) ≤ μ C + z
  guest : ∀ (C : Store) v ℓ lv, μ (C.guest v ℓ lv) ≤ z * (ℓ + wt lv)

/-- The measure of all stores, and `z` for each word of the stack frames and of the results to come. -/
@[expose] public noncomputable def Control.pot (c : Control Ω Ξ Unit) : ℕ∞ :=
  (c.stores.map μ).sum + z * (c.stack.map fun f => f.qubits + f.record + words f.bits).sum

variable {μ z} {Θ : QSig Ω Ξ} {base : ℕ}

@[simp] public theorem Control.pot_root (P : Prog Ω Ξ) (pc win w) (C : Store) :
    (Control.root P pc win w C).pot μ z = μ C := by
  simp [pot]

/-- The running store is one of those measured. -/
public theorem Control.le_pot (empty : μ {} = 0) (c : Control Ω Ξ Unit) : μ c.C ≤ c.pot μ z := by
  refine le_add_right ?_
  rw [Control.C, List.getD_eq_getElem?_getD]
  cases e : c.stores[c.a.store]? with
  | none => exact empty.trans_le zero_le
  | some C => exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? e))

theorem sum_modify_le {f : Store → Store} {d : ℕ∞} (l : List Store) (i : ℕ)
    (grows : μ (f (l.getD i {})) ≤ μ (l.getD i {}) + d) : ((l.modify i f).map μ).sum ≤ (l.map μ).sum + d := by
  induction l generalizing i with
  | nil => simp
  | cons C l ih =>
    cases i with
    | zero => simpa [add_right_comm _ _ d] using add_le_add_left grows _
    | succ i => simpa [add_assoc] using add_le_add_right (ih i grows) _

theorem Control.pot_advance {c : Control Ω Ξ Unit} {C t} {d : ℕ∞} (grows : μ C ≤ μ c.C + d) :
    (c.advance C t).pot μ z ≤ c.pot μ z + d := by
  simp only [pot, advance_stores, advance_stack, List.set_eq_modify]
  grw [sum_modify_le _ _ grows]
  exact le_of_eq (add_right_comm ..)

theorem Gauge.pop (gauge : Gauge μ z) {c : Control Ω Ξ Unit} {f st} (e : c.stack = f :: st) :
    (c.pop f).pot μ z ≤ c.pot μ z := by
  have fewer (k) : ((c.stores.take k).map μ).sum ≤ (c.stores.map μ).sum :=
    ((List.take_sublist k _).map μ).sum_le_sum fun _ _ => zero_le
  refine (Control.pot_advance (gauge.write ..)).trans ?_
  simp only [Control.pot, e, List.tail_cons, List.map_cons, List.sum_cons, length_toWords]
  grw [fewer]
  exact le_iff_exists_add.2 ⟨z * (f.qubits + f.record), by push_cast; ring⟩

/-- A transition adds at most `z` times its cost to the potential. -/
public theorem Gauge.next (gauge : Gauge μ z) (c : Control Ω Ξ Unit) :
    (c.next Θ base).All fun _ r => r.1.pot μ z ≤ c.pot μ z + z * r.2 := by
  have stay {t} {d : ℕ∞} : (c.advance c.C t).pot μ z ≤ c.pot μ z + d := Control.pot_advance le_self_add
  have bit (d b) : (c.advance (c.C.setBit d b)).pot μ z ≤ c.pot μ z + z * (1 : ℕ) :=
    Control.pot_advance (by simpa using gauge.bit ..)
  refine Control.next_cases fun t move => ?_
  cases move
  case rest => exact .done le_self_add
  case back e => exact all_map.2 ((total_free _).mono fun _ _ _ => (gauge.pop e).trans le_self_add)
  case atom => exact .done (Control.pot_advance (gauge.atom ..))
  case measure => exact .ask ⟨true⟩ fun _ => .done (bit ..)
  case noMeasure => exact .done (bit ..)
  case gate | qask | idle => exact .ask ⟨()⟩ fun _ => .done stay
  case ask =>
    refine .ask ⟨0⟩ fun _ => .done (Control.pot_advance ((gauge.write ..).trans ?_))
    simp only [length_toWords, QSig.callSteps]
    gcongr
    omega
  case serve =>
    refine .done ?_
    simp only [Control.pot, Control.write_stores, Control.write_stack, Control.push_stores, Control.push_stack,
      List.append_nil, List.map_cons, List.sum_cons]
    grw [sum_modify_le _ _ (gauge.write ..), length_toWords]
    exact le_of_eq (by push_cast; ring)
  case enter =>
    refine all_map.2 ((total_alloc _).mono fun _ _ _ => ?_)
    simp only [Control.pot, Control.push_stores, Control.push_stack, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, entryCost, words_mul]
    grw [gauge.guest]
    exact le_of_eq (by push_cast; ring)
  case qserve m n _ _ _ =>
    refine .done ?_
    simp only [Control.pot, Control.push_stores, Control.push_stack, List.append_nil, List.map_cons, List.sum_cons]
    exact le_iff_exists_add.2 ⟨z * (words m + words n), by simp [words]; ring⟩
  all_goals exact .done stay

/-- The last store of a path measures at most the first potential and `z` for each step. -/
public theorem Gauge.path_tree (gauge : Gauge μ z) (empty : μ {} = 0) {c : Control Ω Ξ Unit}
    {base f es l} (p : (c.tree Θ base f).Path es l) : μ l.1 ≤ c.pot μ z + z * l.2.steps :=
  Control.path_tree_induction (motive := fun _ c _ l => μ l.1 ≤ c.pot μ z + z * l.2.steps)
    (fun _ c _ => (c.le_pot empty).trans le_self_add)
    (fun _ c _ r _ l _ p _ ih => ih.trans (by grw [(gauge.next c).path p]; simp [add_assoc, mul_add])) p

end Crypto.Prog
