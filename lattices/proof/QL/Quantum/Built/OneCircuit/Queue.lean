/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Written
import QL.Data.Sizes.Rules

/-! # A classical control with a queue of quantum operations

The queue serves Step 1 of the proof of P01 Lemma 13.1. -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1 ProgramTable Gates

variable {G C : Type}

/-- An operation; the flag says that its outcome is kept. -/
abbrev Task (G : Type) : Type := Action G × Bool

/-- Random bits, when no qubit is in use: fresh qubits are measured after the gate `h`. -/
@[expose] def bitTasks (h : G) (n : ℕ) : List (Task G) :=
  (List.replicate n [(.alloc 1, false), (.gate h [0], false), (.measure 0, true), (.free 1, false)]).flatten

/-- The same gate acts in the same way. -/
theorem onWires_congr {k k' n : ℕ} {U : Matrix (BitVec k) (BitVec k) ℂ}
    {U' : Matrix (BitVec k') (BitVec k') ℂ} (same : gateOf U = gateOf U') (l : List ℕ) :
    onWires U (l.getD · 0) n = onWires U' (l.getD · 0) n := by
  obtain rfl : k = k' := congrArg QGate.k same
  rw [gateOf_injective same]

namespace Driver

/-- The states consist of a classical part, the operations that are due and the outcomes that are kept. If no operation
is due, `proceed` takes the outcomes and gives the next operations. -/
@[expose] def queued (proceed : C → List Bool → C × List (Task G)) : Driver G (C × List (Task G) × List Bool) where
  action s := s.2.1.head?.map (·.1)
  next s b := s.2.1.head?.elim (let p := proceed s.1 s.2.2; (p.1, p.2, [])) fun t =>
    (s.1, s.2.1.tail, if t.2 then s.2.2 ++ [b] else s.2.2)

/-- The steps take polynomial time if `proceed` does; `J i j` holds of the classical parts after `j` steps. -/
theorem fast_queued {Γ : Ctx} {G C : Γ.ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (C i)] {k : Γ.ι → ℕ}
    {proceed : ∀ i, C i → List Bool → C i × List (Task (G i))} {J : ∀ i, ℕ → C i → Prop} (hk : PolyU Γ k)
    (wait : ∀ i j c, J i j c → J i (j + 1) c)
    (step : ∀ i, ∀ j < k i, ∀ c read, read.length ≤ j → J i j c → J i (j + 1) (proceed i c read).1)
    (small : Small Γ C fun i c => ∃ j ≤ k i, J i j c)
    (fast : Poly (Γ.ext (fun i => C i × List Bool) fun i x => (∃ j ≤ k i, J i j x.1) ∧ x.2.length ≤ k i) fun p =>
      proceed p.1 p.2.1.1 p.2.1.2) {queue : ∀ i, List (Task (G i))} (hq : Poly Γ queue) :
    ∃ I, Fast Γ k (fun i => queued (proceed i)) I ∧ ∀ i c, J i 0 c → I i 0 (c, queue i, []) := by
  obtain ⟨Q, hQ, short⟩ := fast.snd.leafCount.of_ext (by size)
  have first := hq.leafCount
  let I i j (s : C i × List (Task (G i)) × List Bool) : Prop :=
    J i j s.1 ∧ leafCount s.2.1 ≤ Q i + leafCount (queue i) ∧ s.2.2.length ≤ j
  refine ⟨I, ⟨?_, ?_, by poly [queued], ?_⟩, fun i c begins => ⟨begins, le_add_self, le_rfl⟩⟩
  · rintro i j hj ⟨c, _ | ⟨t, rest⟩, read⟩ b ⟨inv, size, few⟩
    · exact ⟨step i j hj c read few inv, le_add_right (short i (c, read) ⟨⟨j, hj.le, inv⟩, few.trans hj.le⟩), zero_le⟩
    · refine ⟨wait i j c inv, le_trans (Nat.le_add_left ..) size, ?_⟩
      simp only [queued, List.head?_cons, Option.elim]
      split
      exacts [by simpa using few, few.trans j.le_succ]
  · refine (by size : Small Γ _ fun i (s : C i × List (Task (G i)) × List Bool) => (∃ j ≤ k i, J i j s.1) ∧
      leafCount s.2.1 ≤ Q i + leafCount (queue i) ∧ s.2.2.length ≤ k i).mono ?_
    exact fun i s ⟨j, hj, inv, size, few⟩ => ⟨⟨j, hj, inv⟩, size, few.trans hj⟩
  · have next := fast.feed (f := fun i (x : C i × List Bool) => proceed i x.1 x.2) Ctx.Le.refl.ext
      (Poly.var.fst.fst.mk Poly.var.fst.snd.snd) fun (p : (Γ.ext _ fun i (x : _ × Bool) => ∃ j ≤ k i, I i j x.1).ι) =>
        have ⟨j, hj, inv, _, few⟩ := p.2.2; ⟨⟨j, hj, inv⟩, few.trans hj⟩
    poly [queued]

variable [Gates G] [Matrices G] {k n : ℕ}

section
variable {proceed : C → List Bool → C × List (Task G)} {good : C × List (Task G) × List Bool → Prop} {c : C}
  {rest : List (Task G)} {read : List Bool}

local notation "𝐰" => weight (queued proceed) good

theorem weight_alloc (m : ℕ) :
    𝐰 (k + 1) (c, (.alloc m, false) :: rest, read) (Ket.zero 0) = 𝐰 k (c, rest, read) (Ket.zero m) := by
  rw [weight]
  simp only [queued, List.head?_cons, Option.map_some, extendK_mulVec_zero]
  rw [Nat.zero_add]
  rfl

theorem weight_free (ψ : Ket n) :
    𝐰 (k + 1) (c, (.free n, false) :: rest, read) ψ = nsq ψ * 𝐰 k (c, rest, read) (Ket.zero 0) := by
  have all (m) (none : m = 0) :
      ∑ z, 𝐰 k (c, rest, read) (traceK m n z *ᵥ ψ) = nsq ψ * 𝐰 k (c, rest, read) (Ket.zero 0) := by
    subst none
    rw [← nsq_traceK_sum n.zero_le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    generalize traceK 0 n z *ᵥ ψ = φ
    have scalar : φ = φ 0 • Ket.zero 0 := funext fun u => by simp [BitVec.of_length_zero (x := u), Ket.zero]
    rw [scalar, weight_smul, nsq_smul, nsq_pi_single, mul_one]
  exact all _ n.sub_self

/-- Proof of 13.1, Step 1: a random bit is the outcome of a measurement of a fresh qubit after a Hadamard gate. -/
theorem weight_bits {h : G} (hh : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat) (n : ℕ) :
    𝐰 (k + 4 * n) (c, bitTasks h n ++ rest, read) (Ket.zero 0) =
      ∑ y : Fin n → Bool, 2⁻¹ ^ n * 𝐰 k (c, rest, read ++ .ofFn y) (Ket.zero 0) := by
  have half (b) : nsq (measP 0 b *ᵥ onWires Crypto.Gate.h.mat ([0].getD · 0) 1 *ᵥ Ket.zero 1) = 2⁻¹ := by
    rw [onWires_eq _ (by decide) (by decide), show (fun _ => _) = id from funext (by decide), onQubits_id]
    cases b <;> simp [nsq, sum_bv1, measP_mulVec, Crypto.Gate.mat]
  induction n generalizing read with
  | zero => simp [bitTasks]
  | succ n ih =>
    refine (weight_alloc 1).trans ?_
    change ∑ b, 𝐰 (k + 4 * n + 1) (c, (.free 1, false) :: (bitTasks h n ++ rest), read ++ [b])
      (measP 0 b *ᵥ onWires (Matrices.mat h) ([0].getD · 0) 1 *ᵥ Ket.zero 1) = _
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [weight_free, onWires_congr hh, half]
    simp [ih, Finset.mul_sum, pow_succ', mul_assoc]

end

end Driver

end QL.Deferred
