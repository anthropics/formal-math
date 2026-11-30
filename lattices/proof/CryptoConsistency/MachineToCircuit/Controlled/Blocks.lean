/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Formulas.Flips
import Batteries.Data.BitVec.Lemmas

/-! # Two blocks of wires: classical low, quantum high

`held V φ` has the values `V` on the first `Nc` wires and the state `φ` on the others. Flips compute on the values,
gates act on the state, a value may control a gate, and a Toffoli gate onto a classical wire records a measurement. -/

namespace Crypto.Complexity.Controlled

open Matrix Quantum Gates Formulas

variable {N Nc Nq lo k r : ℕ} {V Y : ℕ → Bool} {φ : Ket Nq}

/-- The first `N` values as a word. -/
public abbrev word (N : ℕ) (V : ℕ → Bool) : BitVec N := .ofFnLE fun i : Fin N => V i

theorem word_getLsbD (y : BitVec N) : word N y.getLsbD = y :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getLsbD_ofFnLE, hi, -BitVec.getLsbD_eq_getElem]

theorem word_eq_word : word N Y = word N V ↔ ∀ i < N, Y i = V i := by simp [BitVec.eq_of_getElem_eq_iff]

/-- A flip reads the amplitude at the flipped values. -/
theorem apply_flip {f : Flip ℕ} (h : Fits lo N f.raw) (ψ : Ket N) :
    apply f.raw ψ (word N Y) = ψ (word N (f.run Y)) := by
  obtain ⟨⟨g, q, inj⟩, e⟩ := h.exists_placed
  rw [← e, apply_raw]
  cases f <;> obtain ⟨rfl, e⟩ := Prod.mk.inj e <;> rw [Placed.apply_of_permutes _ _ (by simp)] <;>
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at e <;>
    refine congrArg ψ (BitVec.eq_of_getLsbD_eq fun i hi => ?_) <;>
    simp [Placed.perm, gateMap, getLsbD_flipIf, BitVec.getLsbD_ofFnLE, Flip.run, Flip.xorAt, hi, ← e,
      -BitVec.getLsbD_eq_getElem]

variable (Nc V φ) in
/-- `|V⟩ ⊗ φ`. -/
@[expose] public def held : Ket (Nc + Nq) :=
  fun y => if y.extractLsb' 0 Nc = word Nc V then φ (y.extractLsb' Nc Nq) else 0

theorem held_word : held Nc V φ (word _ Y) = if ∀ i < Nc, Y i = V i then φ (word Nq fun j => Y (Nc + j)) else 0 := by
  refine if_congr (.trans (Eq.congr_left ?_) word_eq_word) (congrArg φ ?_) rfl <;> ext i hi <;>
    simp [hi, Nat.lt_add_right]

/-- A bit that is added on the classical wire `r` and is determined by the other values may be added to `V` instead. -/
theorem held_xorAt (hr : r < Nc) {u v : Bool} (h : (∀ i < Nc, i ≠ r → Y i = V i) → u = v) :
    held Nc V φ (word _ (Flip.xorAt r u Y)) = held Nc (Flip.xorAt r v V) φ (word _ Y) := by
  rw [held_word, held_word]
  refine if_congr ⟨fun a => ?_, fun a => ?_⟩ (congrArg φ (word_eq_word.2 fun _ _ => Flip.xorAt_of_ne (by omega) ..)) rfl
  · exact h (fun i hi ne => (Flip.xorAt_of_ne ne ..).symm.trans (a i hi)) ▸ fun i hi => Flip.xorAt_eq_iff.1 (a i hi)
  · exact h (fun i hi ne => (a i hi).trans (Flip.xorAt_of_ne ne ..)) ▸ fun i hi => Flip.xorAt_eq_iff.2 (a i hi)

theorem ext_word {ψ ψ' : Ket N} (h : ∀ Y, ψ (word N Y) = ψ' (word N Y)) : ψ = ψ' :=
  funext fun y => word_getLsbD y ▸ h _

/-- No amplitude on the qubits, none on the whole. -/
@[simp] public theorem held_zero : held Nc V (0 : Ket Nq) = 0 := by funext y; simp [held]

/-- The input word holds its values and no qubit. -/
public theorem held_single (zero : ZeroFrom Nc V) : Pi.single (word (Nc + Nq) V) 1 = held Nc V (Ket.zero Nq) := by
  refine ext_word fun Y => ?_
  have : (0 : BitVec Nq) = word Nq fun _ => false := by ext; simp
  simp only [held_word, Pi.single_apply, this, word_eq_word, ← ite_and]
  refine if_congr ⟨fun h => ⟨fun i hi => h i (by omega), fun j hj => (h _ (by omega)).trans (zero _ (by omega))⟩,
    fun h i hi => (Nat.lt_or_ge i Nc).elim (h.1 i) fun le => ?_⟩ rfl rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact (h.2 j (by omega)).trans (zero _ le).symm

/-- A classical wire has its value. -/
public theorem definite_held {b : Bool} (h : r < Nc) (e : V r = b) : Definite (held Nc V φ) r b := fun z hz => by
  rw [← word_getLsbD z, held_word, ite_eq_right fun same => hz ((same r h).trans e)]

/-- An event on the classical wires is certain or impossible. -/
public theorem weight_held {m : ℕ} (h : m ≤ Nc) (y : BitVec m) :
    weight (·.setWidth m = y) (held Nc V φ) = if word m V = y then nsq φ else 0 := by
  have low (z : BitVec Nq) : (glue (word Nc V) z).setWidth m = word m V := by
    ext i hi; simp [getLsbD_glue, hi.trans_le h]
  rw [weight, Finset.sum_filter, sum_split, Finset.sum_eq_single (word Nc V) (fun c _ ne => ?_) (by simp)]
  · by_cases e : word m V = y <;> simp [held, extractLsb'_glue_low, extractLsb'_glue_high, low, e, nsq]
  · simp [held, extractLsb'_glue_low, ne]

/-! ## The four kinds of gates -/

/-- Flips on the classical wires compute on their values. -/
public theorem run_flips {fs : List (Flip ℕ)} (h : ∀ f ∈ fs, Fits lo Nc f.raw) :
    run (fs.map Flip.raw) (held Nc V φ) = held Nc (fs.foldl Flip.run V) φ := by
  induction fs generalizing V with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨fits, h⟩ := List.forall_mem_cons.1 h
    rw [List.map_cons, run_cons, List.foldl_cons, ← ih h]
    refine congrArg _ (ext_word fun Y => ?_)
    rw [apply_flip (fits.mono le_rfl (Nat.le_add_right ..))]
    cases f <;> simp [Fits, Flip.raw] at fits <;> exact held_xorAt (by omega) (by grind)

/-- A gate on the quantum wires acts on their state. -/
public theorem apply_quantum (p : Placed Nq) :
    apply (p.gate, .ofFn fun j => Nc + p.wires j) (held Nc V φ) = held Nc V (p.apply φ) := by
  have e : (p.move (Fin.natAdd Nc) (Fin.natAdd_injective ..)).unitary = QState.kron 1 p.unitary := onQubits_shift ..
  refine (apply_raw (p.move (Fin.natAdd Nc) (Fin.natAdd_injective ..)) _).trans (funext fun y => ?_)
  rw [← glue_extractLsb' y]
  simp only [Placed.apply, e, mulVec, dotProduct, sum_split, kron_apply, held, extractLsb'_glue_low,
    extractLsb'_glue_high, one_apply]
  split <;> simp [*]

/-- A Toffoli gate with a classical control is a CNOT gate or nothing. -/
public theorem apply_controlled (hk : k < Nc) {a b : Fin Nq} (ne : a ≠ b) :
    apply (Flip.ccx k (Nc + a) (Nc + b)).raw (held Nc V φ) =
      held Nc V (if V k then (Placed.cnot a b ne).apply φ else φ) := by
  have := Fin.val_ne_of_ne ne
  have cnot : (Placed.cnot a b ne).apply φ = apply (Flip.cnot a.1 b.1).raw φ := (apply_raw ..).symm
  refine ext_word fun Y => ?_
  rw [apply_flip (lo := 0) (by simp [Fits, Flip.raw, Gate.numQubits]; omega), held_word, held_word, cnot, ite_apply,
    apply_flip (lo := 0) (by simp [Fits, Flip.raw, Gate.numQubits]; omega)]
  simp only [Flip.run, Flip.xorAt]
  refine if_ctx_congr (by grind) (fun h => ?_) fun _ => rfl
  split <;> exact congrArg φ (word_eq_word.2 fun _ _ => by simp [Flip.xorAt, *])

/-- A Toffoli gate onto the classical wire `r` records the value of qubit `s`, if its classical control is set. -/
public theorem apply_record (hk : k < Nc) (hr : r < Nc) (ne : k ≠ r) (s : Fin Nq) :
    apply (Flip.ccx k (Nc + s) r).raw (held Nc V φ) = if V k then
      held Nc V (measP s false *ᵥ φ) + held Nc (Flip.xorAt r true V) (measP s true *ᵥ φ) else held Nc V φ := by
  refine ext_word fun Y => ?_
  rw [apply_flip (lo := 0) (by simp [Fits, Flip.raw, Gate.numQubits]; omega), Flip.run,
    held_xorAt hr (v := V k && Y (Nc + s)) fun h => by rw [h k hk ne]]
  cases V k <;> cases e : Y (Nc + s) <;> simp [held_word, measP, mulVec_diagonal, Flip.xorAt_false, e]

end Crypto.Complexity.Controlled
