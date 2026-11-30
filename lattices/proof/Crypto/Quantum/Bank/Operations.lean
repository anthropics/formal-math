/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # Operations on a bank at positions that are numbers -/

namespace Crypto

public theorem qubits_eq (win : ℕ → ℕ) (w W k : ℕ) (ix : Fin k → ℕ) : qubits win w W k ix =
    if (∀ j, ix j < w) ∧ Function.Injective ix then qubits id W W k fun j => win (ix j) else none := by
  unfold qubits
  by_cases h : ∀ j, ix j < w ∧ win (ix j) < W
  · rw [dite_eq_left h, dite_eq_left fun j => ⟨(h j).2, (h j).2⟩]
    split
    · rfl
    · next h' => exact dite_eq_right fun hq => h' ⟨fun j => (h j).1, fun i j e => hq (Fin.ext (congrArg win e))⟩
  · rw [dite_eq_right h]
    split
    · next h' => symm; exact dite_eq_right fun h'' => h fun j => ⟨h'.1 j, (h'' j).1⟩
    · rfl

public theorem qubits_id {W k : ℕ} {q : Fin k → ℕ} (lt : ∀ j, q j < W) (inj : Function.Injective q) :
    qubits id W W k q = some ⟨fun j => ⟨q j, lt j⟩, fun _ _ e => inj (congrArg Fin.val e)⟩ := by
  unfold qubits
  rw [dite_eq_left fun j => ⟨lt j, lt j⟩]
  exact dite_eq_left _

/-- `g` on the positions `q` of the bank; nothing unless they are distinct positions of the bank. -/
@[expose] public noncomputable def QBank.applyGate (g : Gate) (q : Fin g.numQubits → ℕ) (K : QBank) : QBank :=
  match qubits id K.W K.W g.numQubits q with
  | some q => ⟨K.W, (onQubits g.mat q.1).conj K.qs⟩
  | none => K

/-- The outcomes of measuring position `q`, each with its state; zero if `q` is not in the bank. -/
@[expose] public def QBank.measure (q : ℕ) (K : QBank) : List (Bool × QBank) :=
  if h : q < K.W then [false, true].map fun m => (m, ⟨K.W, K.qs.measured ⟨q, h⟩ m⟩) else [(false, K)]

/-- The bank with the top `n` qubits traced out. -/
@[expose] public noncomputable def QBank.free (n : ℕ) (K : QBank) : QBank := ⟨K.W - n, K.qs.traceTo (K.W - n)⟩

public theorem QBank.applyGate_W (g : Gate) (q : Fin g.numQubits → ℕ) (K : QBank) : (K.applyGate g q).W = K.W := by
  unfold applyGate; split <;> rfl

public theorem QBank.measure_W {q : ℕ} {K : QBank} {b : Bool × QBank} (h : b ∈ K.measure q) : b.2.W = K.W := by
  unfold measure at h; split at h <;> simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> rfl
  · rw [h]

/-- Positions `q 0, …, q (b - 1)` as a function on all numbers. -/
@[expose] public def blockPos {b : ℕ} (q : Fin b → ℕ) : ℕ → ℕ := fun i => if h : i < b then q ⟨i, h⟩ else 0

@[simp] public theorem QBank.oracle_W {a b : ℕ} (f : BitVec a → BitVec b) (blk : ℕ → ℕ) (K : QBank) :
    (QBank.oracle f blk K).W = K.W := by
  unfold QBank.oracle; split <;> rfl

/-- The oracle reads the block map only on the block. -/
public theorem QBank.oracle_congr_blk {a b : ℕ} (f : BitVec a → BitVec b) {blk blk' : ℕ → ℕ} (K : QBank)
    (h : ∀ i < a + b, blk i = blk' i) : QBank.oracle f blk K = QBank.oracle f blk' K := by
  simp only [QBank.oracle, qubits, fun j : Fin (a + b) => h j j.2]

end Crypto
