/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Controlled.Blocks
public import CryptoConsistency.MachineToCircuit.Gates.Permute

/-! # Gates on qubits that classical wires select

A row of controlled exchanges (`exchange`) has a classical wire, its selector, for each pair of qubits. It moves a
selected qubit to a fixed wire, where a gate acts; then the moves are undone (`around`). A selected qubit is measured
where it is (`record`). -/

namespace Crypto.Complexity.Controlled

open Equiv Matrix Quantum Gates Formulas

variable {Nc Nq D k : ℕ} {V : ℕ → Bool} {φ : Ket Nq}

/-! ## Controlled exchanges -/

/-- Exchange the wires `a` and `b` if `k` is set. -/
public abbrev fredkin {W : Type} (k a b : W) : List (Flip W) := [.cnot b a, .ccx k a b, .cnot b a]

theorem run_fredkin (hk : k < Nc) {a b : Fin Nq} (ne : a ≠ b) :
    run ((fredkin k (Nc + a) (Nc + b)).map Flip.raw) (held Nc V φ) =
      held Nc V (if V k then permute (swap a b) φ else φ) := by
  have cnot (ψ) : apply (Flip.cnot (Nc + b) (Nc + a)).raw (held Nc V ψ) = _ := apply_quantum (.cnot b a ne.symm)
  simp only [List.map, run_cons, run_nil, cnot, apply_controlled hk ne]
  split
  · rw [cnot_cnot_cnot]
  · simp only [Placed.apply_of_permutes (.cnot _ _ _) _ (.inr (.inl rfl)), Placed.perm_perm]

variable (Nc) in
/-- A row of exchanges: qubit `a e` with `b e` for each entry `e` whose selector `sel e` is set. -/
@[expose] public def exchange (sel : ℕ → ℕ) (a b : Fin D → Fin Nq) : List RawGate :=
  (List.finRange D).flatMap fun e : Fin D => (fredkin (sel e) (Nc + a e) (Nc + b e)).map Flip.raw

variable {sel : ℕ → ℕ} {a b : Fin D → Fin Nq} (low : ∀ e < D, sel e < Nc) (ne : ∀ e, a e ≠ b e)
include low ne

/-- The gates of a row fit, and their targets are qubits. -/
public theorem fits_exchange {lo : ℕ} (le : lo ≤ Nc) : ∀ G ∈ exchange Nc sel a b, Fits lo (Nc + Nq) G :=
  List.forall_mem_flatMap.2 fun e _ => by
    have := low e e.2; have := Fin.val_ne_of_ne (ne e)
    simp [Fits, Flip.raw, Gate.numQubits]; omega

/-- The row exchanges the selected pairs. -/
public theorem run_exchange : run (exchange Nc sel a b) (held Nc V φ) = held Nc V
    (permute (swaps (((List.finRange D).filter fun e : Fin D => V (sel e)).reverse.map fun e => (a e, b e))) φ) := by
  rw [exchange]
  induction List.finRange D generalizing φ with
  | nil => exact congrArg (held Nc V) (permute_one φ).symm
  | cons e l ih =>
    rw [List.flatMap_cons, run_append, run_fredkin (low e e.2) (ne e), ih, List.filter_cons]
    split <;> simp [permute_permute, swaps]

/-- With nothing selected the row does nothing. -/
public theorem run_exchange_none (none : ∀ e < D, V (sel e) = false) :
    run (exchange Nc sel a b) (held Nc V φ) = held Nc V φ := by
  simp [run_exchange low ne, none _ (Fin.is_lt _), swaps, permute_one]

/-- With one entry selected it is one exchange. -/
public theorem run_exchange_one (e₀ : Fin D) (one : ∀ e < D, V (sel e) = decide (e₀ = e)) :
    run (exchange Nc sel a b) (held Nc V φ) = held Nc V (permute (swap (a e₀) (b e₀)) φ) := by
  have : ((List.finRange D).filter fun e : Fin D => V (sel e)) = [e₀] := by
    simp [one _ (Fin.is_lt _), Fin.val_inj, eq_comm (a := e₀), List.filter_eq]
  simp [run_exchange low ne, this, swaps]

omit low ne

/-! ## The measurement of the selected qubit -/

variable (Nc) in
/-- The values of the selected qubits among `a e`, for the entries `l`, are added to the classical wire `r`. -/
public abbrev record (sel : ℕ → ℕ) (a : Fin D → Fin Nq) (r : ℕ) (l : List (Fin D)) : List RawGate :=
  l.map fun e : Fin D => (Flip.ccx (sel e) (Nc + a e) r).raw

section
variable {r : ℕ} {l : List (Fin D)} (below : ∀ e < D, sel e < r) (hr : r < Nc)
include below hr

/-- With nothing selected nothing is recorded. -/
public theorem run_record_none (none : ∀ e ∈ l, V (sel e) = false) :
    run (record Nc sel a r l) (held Nc V φ) = held Nc V φ := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [record, List.map_cons, run_cons, apply_record ((below e e.2).trans hr) hr (below e e.2).ne,
      ite_eq_right (by simp [none])]
    exact ih fun e he => none e (.tail _ he)

/-- With one entry selected the state splits by the value of its qubit. -/
public theorem run_record_one (e₀ : Fin D) (one : ∀ e < D, V (sel e) = decide (e₀ = e)) :
    run (record Nc sel a r (List.finRange D)) (held Nc V φ) =
      held Nc V (measP (a e₀) false *ᵥ φ) + held Nc (Flip.xorAt r true V) (measP (a e₀) true *ᵥ φ) := by
  obtain ⟨pre, post, e, before, after⟩ := exists_split (List.nodup_finRange D) (List.mem_finRange e₀)
  have off e (ne : e ≠ e₀) : V (sel e) = false := (one e e.2).trans (decide_eq_false fun h => ne (Fin.ext h.symm))
  have idle {V ψ l} := run_record_none (V := V) (φ := ψ) (a := a) (l := l) below hr
  rw [e, record, List.map_append, run_append, idle fun e he => off e (before e he), List.map_cons, run_cons,
    apply_record ((below _ e₀.2).trans hr) hr (below _ e₀.2).ne, ite_eq_left (by simp [one]), run_add,
    idle fun e he => off e (after e he),
    idle fun e he => (Flip.xorAt_of_ne (below e e.2).ne ..).trans (off e (after e he))]

end

/-! ## A gate on the selected qubits -/

/-- The moves `mv j` of `k` operands, the instructions `mid`, and the moves again in reverse order. -/
@[expose] public def around {α : Type} (mv : Fin k → List α) (mid : List α) : List α :=
  (List.finRange k).flatMap mv ++ mid ++ (List.finRange k).reverse.flatMap mv

/-- The shape is kept when each instruction is expanded. -/
public theorem flatMap_around {α β : Type} (mv : Fin k → List α) (mid : List α) (f : α → List β) :
    (around mv mid).flatMap f = around (fun j => (mv j).flatMap f) (mid.flatMap f) := by
  simp only [around, List.flatMap_append, List.flatMap_assoc]

/-- Its members are those of the moves and of the middle. -/
public theorem forall_mem_around {α : Type} {mv : Fin k → List α} {mid : List α} {p : α → Prop}
    (moves : ∀ j, ∀ x ∈ mv j, p x) (h : ∀ x ∈ mid, p x) : ∀ x ∈ around mv mid, p x := by
  simp only [around, List.forall_mem_append, List.forall_mem_flatMap]
  exact ⟨⟨fun j _ => moves j, h⟩, fun j _ => moves j⟩

variable (p : Placed Nq) {mv : Fin p.gate.numQubits → List RawGate}

/-- If the moves do nothing, the gate acts where it is. -/
public theorem run_around_idle (idle : ∀ j (ψ : Ket Nq), run (mv j) (held Nc V ψ) = held Nc V ψ) :
    run (around mv [(p.gate, .ofFn fun j => Nc + p.wires j)]) (held Nc V φ) = held Nc V (p.apply φ) := by
  have moves (l : List _) (ψ : Ket Nq) : run (l.flatMap mv) (held Nc V ψ) = held Nc V ψ := by
    induction l <;> simp [*]
  simp only [around, run_append, moves, run_cons, run_nil, apply_quantum]

/-- If move `j` exchanges qubit `q j` with wire `j` of the gate, the gate acts on the qubits `q`. -/
public theorem run_around {q : Fin p.gate.numQubits → Fin Nq} (inj : q.Injective) (apart : ∀ i j, q i ≠ p.wires j)
    (move : ∀ j (ψ : Ket Nq), run (mv j) (held Nc V ψ) = held Nc V (permute (swap (q j) (p.wires j)) ψ)) :
    run (around mv [(p.gate, .ofFn fun j => Nc + p.wires j)]) (held Nc V φ) =
      held Nc V ((⟨p.gate, q, inj⟩ : Placed Nq).apply φ) := by
  have moves (l : List _) (ψ : Ket Nq) : run (l.flatMap mv) (held Nc V ψ) =
      held Nc V (permute (swaps (l.map fun j => (q j, p.wires j)))⁻¹ ψ) := by
    induction l generalizing ψ with
    | nil => exact congrArg (held Nc V) (permute_one ψ).symm
    | cons j l ih =>
      rw [List.flatMap_cons, run_append, move, ih, permute_permute, List.map_cons, swaps_cons, mul_inv_rev, swap_inv]
  simp only [around, run_append, moves, run_cons, run_nil, apply_quantum]
  rw [List.map_reverse, swaps_reverse, inv_inv, permute_apply, Placed.move]
  congr 3
  exact funext fun j => swaps_apply inj p.inj apart (List.nodup_finRange _) (List.mem_finRange j)

end Crypto.Complexity.Controlled
