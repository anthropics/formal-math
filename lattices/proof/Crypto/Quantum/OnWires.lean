/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Placement
public import Crypto.Quantum.Bank.Kron
public import Crypto.Quantum.Gate
public import Crypto.Quantum.Query
import Batteries.Data.BitVec.Lemmas

/-! # An operator placed on positions that are numbers -/

namespace Crypto.Quantum

open Matrix

variable {k m n : ℕ}

/-- The operator `U` on positions `q` if they are distinct and below `W`; otherwise the identity. -/
@[expose] public noncomputable def onWires (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → ℕ) (W : ℕ) :
    Matrix (BitVec W) (BitVec W) ℂ :=
  if h : (∀ j, q j < W) ∧ Function.Injective q then onQubits U fun j => ⟨q j, h.1 j⟩ else 1

public theorem onWires_eq (U : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin k → ℕ} (hn : ∀ j, q j < n)
    (hq : Function.Injective q) : onWires U q n = onQubits U fun j => ⟨q j, hn j⟩ :=
  dite_eq_left ⟨hn, hq⟩

/-- `onWires` resolves positions as the machine does. -/
public theorem onWires_eq_qubits (U : Matrix (BitVec k) (BitVec k) ℂ) (win : ℕ → ℕ) {w : ℕ} {ix : Fin k → ℕ}
    (h : ∀ j, ix j < w) :
    onWires U (fun j => win (ix j)) n = match qubits win w n k ix with | some q => onQubits U q.1 | none => 1 := by
  have e (hn : ∀ j, win (ix j) < n) : (Function.Injective fun j => (⟨win (ix j), hn j⟩ : Fin n)) ↔
      Function.Injective fun j => win (ix j) := by simp [Function.Injective]
  by_cases hn : ∀ j, win (ix j) < n <;> by_cases hq : Function.Injective fun j => win (ix j) <;>
    simp [onWires, qubits, e, hn, hq, h]

public theorem onWires_unitary {U : Matrix (BitVec k) (BitVec k) ℂ} (hU : Uᴴ * U = 1) (q : Fin k → ℕ) :
    (onWires U q n)ᴴ * onWires U q n = 1 := by
  unfold onWires
  split
  · next h => exact onQubits_unitary (fun _ _ e => h.2 (congrArg Fin.val e)) hU
  · simp

public theorem nsq_onWires_gate (g : Gate) (q : Fin g.numQubits → ℕ) (v : Ket n) :
    nsq (onWires g.mat q n *ᵥ v) = nsq v :=
  nsq_mulVec_of_isometry _ (onWires_unitary (gate_mat_unitary g) q) v

/-- Distinct positions as a part of the bit strings. -/
public abbrev wireLens {q : Fin k → ℕ} (lt : ∀ j, q j < n) (inj : q.Injective) : Lens (BitVec n) (BitVec k) :=
  qubitLens (q := fun j => ⟨q j, lt j⟩) fun _ _ e => inj (Fin.mk.inj e)

public theorem onWires_eq_lift {q : Fin k → ℕ} (lt : ∀ j, q j < n) (inj : q.Injective)
    (U : Matrix (BitVec k) (BitVec k) ℂ) : onWires U q n = (wireLens lt inj).lift U :=
  (onWires_eq U lt inj).trans (onQubits_eq_lift ..)

public theorem onWires_placement {ρ : ℕ → ℕ} (hρ : Comp.IsPlacement m n ρ) (U : Matrix (BitVec m) (BitVec m) ℂ) :
    onWires U (fun j => ρ j) n = (wireLens (fun j => hρ.lt j j.2) (hρ.injective.comp Fin.val_injective)).lift U :=
  onWires_eq_lift ..

@[simp] public theorem onWires_one (q : Fin k → ℕ) : onWires (1 : Matrix (BitVec k) _ ℂ) q n = 1 := by
  unfold onWires; split; exacts [onQubits_one _, rfl]

@[simp] public theorem onWires_val (U : Matrix (BitVec n) (BitVec n) ℂ) : onWires U Fin.val n = U :=
  (onWires_eq U Fin.isLt Fin.val_injective).trans (onQubits_id U)

@[simp] public theorem onWires_mul (U V : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → ℕ) :
    onWires (U * V) q n = onWires U q n * onWires V q n := by
  unfold onWires; split
  · next h => exact onQubits_mul (fun _ _ e => h.2 (congrArg Fin.val e)) U V
  · simp

public theorem onWires_onWires {q : Fin k → ℕ} {ρ : ℕ → ℕ} (hq : ∀ j, q j < m) (inj : q.Injective)
    (hρ : Comp.IsPlacement m n ρ) (U : Matrix (BitVec k) (BitVec k) ℂ) :
    onWires (onWires U q m) (fun j => ρ j) n = onWires U (fun j => ρ (q j)) n := by
  rw [onWires_eq U hq inj, onWires_eq _ (fun j => hρ.lt j j.2) (hρ.injective.comp Fin.val_injective),
    onWires_eq U (fun j => hρ.lt _ (hq j)) (hρ.injective.comp inj)]
  exact onQubits_onQubits (fun _ _ e => Fin.ext (hρ.injective (congrArg Fin.val e))) U

/-- An operator above `m` qubits is the identity on them tensored with the operator. -/
public theorem onWires_shift (U : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin k → ℕ} (lt : ∀ j, q j < n)
    (inj : q.Injective) : onWires U (fun j => m + q j) (m + n) = QState.kron (1 : QState m) (onWires U q n) := by
  rw [onWires_eq U lt inj, onWires_eq U (fun j => Nat.add_lt_add_left (lt j) m) ((add_right_injective m).comp inj)]
  exact onQubits_shift U fun j => ⟨q j, lt j⟩

/-- A coherent call on the first qubits. -/
public theorem onWires_oracleU {a b : ℕ} (h : a + b ≤ n) (f : BitVec a → BitVec b) :
    onWires (oracleU f) Fin.val n = funMatrix fun x => x ^^^ (f (x.setWidth a)).setWidth n <<< a := by
  have lt (j : Fin (a + b)) : j.1 < n := j.2.trans_le h
  have inj : Function.Injective fun j => (⟨_, lt j⟩ : Fin n) := fun _ _ e => Fin.ext (Fin.mk.inj e)
  rw [onWires_eq _ lt Fin.val_injective, ← queryU_eq_onQubits inj]
  refine congrArg funMatrix (funext fun x => congrArg (x ^^^ ·) ?_)
  rw [show pick _ x = x.setWidth a by ext i hi; simp [pick, show i < n by omega]]
  ext i hi
  by_cases e : a ≤ i ∧ i < a + b
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e.1
    exact (getElem_spread_of (inj.comp (Fin.natAdd_injective ..)) _ ⟨j, by omega⟩).trans (by simp [show j < b by omega])
  · rw [getElem_spread_off _ _ ⟨i, hi⟩ fun j e' => e (by have := Fin.mk.inj e'; simp at this; omega)]
    by_cases ha : i < a
    · simp [ha]
    · simp [BitVec.getLsbD_of_ge _ (i - a) (show b ≤ _ by omega)]

/-- An operator that takes new qubits from zero to `z`, placed with the new qubits on top. -/
public theorem onWires_mul_glue {w : ℕ} {ρ : ℕ → ℕ} (hρ : Comp.IsPlacement w n ρ)
    {U : Matrix (BitVec (w + m)) (BitVec (w + m)) ℂ} {V : Matrix (BitVec w) (BitVec w) ℂ} {z : BitVec m}
    (h : U * funMatrix (glue · 0#m) = funMatrix (glue · z) * V) :
    onWires U (fun j => ρ j) (n + m) * funMatrix (glue · 0#m) = funMatrix (glue · z) * onWires V (fun j => ρ j) n := by
  have inj {a b} (lt : ∀ j : Fin a, ρ j < b) : Function.Injective fun j : Fin a => (⟨ρ j, lt j⟩ : Fin b) :=
    fun _ _ e => Fin.ext (hρ.injective (congrArg Fin.val e))
  have lt (j : Fin w) := hρ.lt j j.2
  have lt' (j : Fin (w + m)) := hρ.lt_add j.2
  have get (x z) : pick (fun j => ⟨ρ j, lt' j⟩) (glue x z) = glue (pick (fun j => ⟨ρ j, lt j⟩) x) z := by
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    simp only [pick, BitVec.getLsbD_ofFnLE, hj, dite_true, Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, getLsbD_glue]
    by_cases h : j < w
    · simp [h, hρ.lt j h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h); simp [hρ.above]
  rw [onWires_placement hρ, onWires_placement (hρ.add m)]
  refine Lens.lift_mul_funMatrix _ (get · _) (fun x y => ((eq_setBits_iff (inj lt') ..).2 ⟨fun i hi => ?_, ?_⟩).symm) h
  · have : i.1 < n := Nat.lt_of_not_le fun h => hi ⟨w + (i - n), by omega⟩ (Fin.ext (by simp [hρ.above, h]))
    exact (getElem_glue_lo _ _ ⟨i, this⟩).trans <| (agreeOff_setBits _ y x ⟨i, this⟩ fun j e =>
      hi (j.castAdd m) (Fin.ext (Fin.mk.inj e))).trans (getElem_glue_lo _ _ ⟨i, this⟩).symm
  · exact (congrArg (glue · z) (pick_setBits (inj lt) ..)).symm.trans (get ..).symm

end Crypto.Quantum
