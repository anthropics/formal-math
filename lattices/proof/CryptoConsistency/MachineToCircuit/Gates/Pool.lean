/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Gates.Permute
public import CryptoConsistency.MachineToCircuit.Gates.Run
public import Crypto.World.Close
public import Crypto.World.Payoff
import Crypto.Quantum.Bank.Trace

/-! # A qubit bank held in a pool of circuit wires

Bank position `e` is wire `e` of one pure state; the bank is what is left when the wires above it are traced out. The
value of a computation from this bank (`value`) follows the state, effect by effect. The pool's unused wires and the
wires from `fresh` on hold `|0⟩` (`Idle`); those between are junk. -/

namespace Crypto.Complexity.Gates

open ITree Crypto.Comp Matrix Quantum Equiv

variable {N W D fresh : ℕ} {φ : Ket N}

/-! ## The value from the bank -/

/-- The value of `t` from the bank on the first `W` wires of `φ`. -/
@[expose] public noncomputable def value (t : Comp noOracle ℝ) (W : ℕ) (φ : Ket N) : ℝ :=
  valOn (close (Empty.rec _) t) ⟨W, (proj φ).traceTo W⟩

variable {t : Comp noOracle ℝ}

/-- The start: no qubit. -/
public theorem value_start : value t 0 (Ket.zero N) = val (close (Empty.rec _) t) (Ket.zero 0) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le N.zero_le
  rw [value, ← extendK_mulVec_zero, ← conj_proj, ← extend_eq_conj, traceTo_extend, valOn_proj]

/-- The state without amplitudes is worth nothing. -/
public theorem value_zero : value t W (0 : Ket N) = 0 := by
  simp [value, valOn, proj, traceTo_eq_sum_conj]

/-- Nor is a computation that breaks off. -/
public theorem value_abort : value abort W φ = 0 := by simp [value, valOn, close, obs]

variable (le : W ≤ N)
include le

/-- A result counts with the weight of the state. -/
public theorem value_done (r : ℝ) : value (.done r) W φ = nsq φ * r := by
  rw [value, close_done, valOn_done, trace_traceTo le, proj, trace_vecMulVec, nsq_eq_re_dot, dotProduct_comm]

/-- A gate at bank positions. -/
public theorem value_gate (p : Placed N) (low : ∀ j, p.wires j < W) :
    value (.ask (.gate p.gate) (fun j => p.wires j) fun _ => t) W φ = value t W (p.apply φ) := by
  rw [value, close, valOn_gate _ _ low, QBank.applyGate_eq_conj low, onWires_eq _ low (Fin.val_injective.comp p.inj),
    ← traceTo_conj_kept le, value, Placed.proj_apply]
  rfl

/-- A gate above the bank is not seen. -/
public theorem value_apply_off (p : Placed N) (high : ∀ j, W ≤ p.wires j) : value t W (p.apply φ) = value t W φ := by
  rw [value, Placed.proj_apply, QState.conj, traceTo_conj_dropped le (gate_mat_unitary _) p.inj high, value]

/-- Nor are exchanges above the bank. -/
public theorem value_swaps {τs : List (Fin N × Fin N)} (h : ∀ τ ∈ τs, τ.1 ≠ τ.2 ∧ W ≤ τ.1 ∧ W ≤ τ.2) :
    value t W (permute (swaps τs) φ) = value t W φ := by
  have cnot {a b : Fin N} (hab : a ≠ b) (ha : W ≤ a) (hb : W ≤ b) (ψ : Ket N) :
      value t W ((Placed.cnot a b hab).apply ψ) = value t W ψ :=
    value_apply_off le _ fun j => by fin_cases j <;> assumption
  induction τs with
  | nil => exact congrArg _ (permute_one φ)
  | cons τ τs ih =>
    obtain ⟨⟨ne, h₁, h₂⟩, h⟩ := List.forall_mem_cons.1 h
    rw [swaps_cons, ← permute_permute, ← cnot_cnot_cnot ne, cnot _ h₂ h₁, cnot _ h₁ h₂, cnot _ h₂ h₁, ih h]

/-- A measurement at a bank position. -/
public theorem value_measure {q : ℕ} (lt : q < W) (k : Bool → Comp noOracle ℝ) : value (.ask .measure q k) W φ =
    value (k false) W (measP q false *ᵥ φ) + value (k true) W (measP q true *ᵥ φ) := by
  have branch m : ((proj φ).traceTo W).measured ⟨q, lt⟩ m = (proj (measP q m *ᵥ φ)).traceTo W := by
    rw [← traceTo_measured le, measured_eq_conj, conj_proj]; rfl
  simp [value, close, valOn_measure, QBank.measure, lt, branch]

/-- The top of the bank discarded. -/
public theorem value_free (k : ℕ) : value ((free k).bind fun _ => t) W φ = value t (W - k) φ := by
  unfold Comp.free; split
  · subst k; rfl
  · exact (valOn_free ..).trans (congrArg (fun σ => valOn _ ⟨_, σ⟩) (traceTo_traceTo (Nat.sub_le ..) le _))

omit le

/-! ## Wires that hold zero -/

variable (W D fresh φ) in
/-- `|0⟩` on the wires from `W` up to `D`, and from `fresh` on. -/
@[expose] public def Idle : Prop := ∀ i, W ≤ i → i < D ∨ fresh ≤ i → Definite φ i false

/-- A wire takes its value along. -/
theorem definite_permute {i : Fin N} {b : Bool} (h : Definite φ i b) (σ : Perm (Fin N)) :
    Definite (permute σ φ) (σ i) b :=
  fun z hz => h _ (by rwa [getLsbD_pick_fin])

/-- At the start all wires hold zero. -/
public theorem Idle.start : Idle W D fresh (Ket.zero N) :=
  fun _ _ _ _ hz => Pi.single_eq_of_ne (by rintro rfl; simp at hz) _

/-- So they do in the state without amplitudes. -/
public theorem Idle.zero : Idle W D fresh (0 : Ket N) := fun _ _ _ _ _ => rfl

namespace Idle

variable (h : Idle W D fresh φ)
include h

/-- Fewer wires are promised fresh. -/
public theorem mono {fresh' : ℕ} (le : fresh ≤ fresh') : Idle W D fresh' φ :=
  fun i hi hi' => h i hi (hi'.imp_right le.trans)

/-- A gate in the bank or on junk. -/
public theorem apply (p : Placed N) (off : ∀ j, p.wires j < W ∨ D ≤ p.wires j ∧ p.wires j < fresh) :
    Idle W D fresh (p.apply φ) :=
  fun i hi hi' => definite_apply_off (h i hi hi') p fun j => by have := off j; omega

/-- A measurement. -/
public theorem measure (q : ℕ) (m : Bool) : Idle W D fresh (measP q m *ᵥ φ) :=
  fun i hi hi' z hz => by simp [measP, mulVec_diagonal, h i hi hi' z hz]

/-- Fresh qubits on top of the bank are the next wires of the pool. -/
public theorem value_alloc {k : ℕ} (fits : W + k ≤ D) (room : D ≤ N) :
    value ((alloc k).bind fun _ => t) W φ = value t (W + k) φ := by
  unfold Comp.alloc; split
  · subst k; rfl
  have hN := fits.trans room
  refine (valOn_alloc ..).trans (congrArg (fun σ => valOn _ ⟨_, σ⟩) ?_)
  rw [← traceTo_traceTo (Nat.le_add_right W k) hN, extend_traceTo]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  have zero (x : BitVec (W + k)) (hx : x.extractLsb' W k ≠ 0) (z) : φ (glue x z) = 0 := by
    obtain ⟨j, hj, set⟩ : ∃ j < k, x.getLsbD (W + j) = true := by
      by_contra! h0
      exact hx (BitVec.eq_of_getLsbD_eq fun j hj => by simpa [hj] using h0 j hj)
    refine h (W + j) (Nat.le_add_right ..) (.inl (by omega)) _ ?_
    simp [getLsbD_glue, set, hj]
  rintro x y (h0 | h0) <;> simp [traceTo_apply, proj, vecMulVec_apply, zero _ h0]

/-- The wires `l` of the pool from `w` on are exchanged for fresh ones. -/
public theorem cut {w : ℕ} {pool trash : Fin D → Fin N} (hp : ∀ e, (pool e : ℕ) = e)
    (ht : ∀ e, (trash e : ℕ) = fresh + e) (le : W ≤ D) (room : D ≤ fresh) {l : List (Fin D)} (nodup : l.Nodup)
    (mem : ∀ e, e ∈ l ↔ w ≤ e) : Idle w D (fresh + D) (permute (swaps (l.map fun e => (pool e, trash e))) φ) := by
  set σ := swaps (l.map fun e => (pool e, trash e))
  have exchanged (e) (he : e ∈ l) : σ (trash e) = pool e :=
    swaps_apply (fun e e' same => Fin.ext (by rw [← hp e, same, hp]))
      (fun e e' same => Fin.ext (by have := ht e; rw [same, ht] at this; omega))
      (fun e e' => Fin.ne_of_val_ne (by rw [hp, ht]; omega)) nodup he
  have fixed (i : Fin N) (hi : fresh + D ≤ i) : σ i = i :=
    swaps_of_ne (List.forall_mem_map.2 fun e _ => by simp only [Fin.ne_iff_vne, hp, ht]; omega)
  rintro i low (high | high)
  · have zero : Definite φ (trash ⟨i, high⟩) false := h _ (by rw [ht]; omega) (.inr (by rw [ht]; omega))
    simpa only [exchanged _ ((mem ⟨i, high⟩).2 low), hp] using definite_permute zero σ
  by_cases lt : i < N
  · have zero : Definite φ (⟨i, lt⟩ : Fin N) false := h i (by omega) (.inr (by omega))
    simpa only [fixed ⟨i, lt⟩ high] using definite_permute zero σ
  · exact fun z hz => (hz (BitVec.getLsbD_of_ge _ _ (Nat.not_lt.1 lt))).elim

end Idle

end Crypto.Complexity.Gates
