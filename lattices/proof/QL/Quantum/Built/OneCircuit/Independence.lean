/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Gates
public import QL.Quantum.Uniform.Op
public import QL.Quantum.Listing.Reversible.Typed
import QL.Quantum.Listing.Reversible.Toffoli
import QL.Comb.List.Basic

/-! # P01 Convention A.9 (Independence); Fact A.10 (a) for lists of NOT, controlled-NOT and Toffoli gates -/

public section

namespace QL.Part1

open Crypto Crypto.Quantum Matrix Ket Real

/-! ## Convention A.9 -/

/-- PAPER. P01 Convention A.9, Independence: after computations with law `μ` and result `x`, a further execution has the
law `κ x`; a bound for an event in it holds conditionally on every earlier event `B`. -/
theorem independence {H Y : Type} (μ : PMF H) (κ : H → PMF Y) {A : H → Set Y} {p : ℝ} (h : ∀ x, (κ x).prob (A x) ≤ p)
    (B : Set H) : (μ.bind fun x => (κ x).map (x, ·)).prob {z | z.1 ∈ B ∧ z.2 ∈ A z.1} ≤ p * μ.prob B := by
  have each (x) : ((κ x).map (x, ·)).prob {z | z.1 ∈ B ∧ z.2 ∈ A z.1} ≤ B.indicator (fun _ => p) x := by
    by_cases hx : x ∈ B
    · simpa [hx] using h x
    · simp [hx]
  rw [PMF.pr_bind, mul_comm, ← μ.ex_indicator_const]
  exact PMF.ex_le_ex fun x _ => each x

/-! ## Fact A.10 (a) -/

/-- P01 Fact A.10 (a), first assertion: the circuits of NOT, controlled-NOT and Toffoli gates for the programs `c` with
the times `f`, from `a` bits to `b` bits, are constructed from these data in polynomial time. -/
theorem circ_reversible {Γ : Ctx} {a b f B : Γ.ι → ℕ} {c : Γ.ι → BinaryTree} (hf : PolyU Γ f) (ha : PolyU Γ a)
    (hb : PolyU Γ b) (hc : Poly Γ c) (hB : Poly Γ B) (le : ∀ i, (c i).size ≤ B i ∧ f i ≤ B i ∧ a i ≤ B i ∧ b i ≤ B i) :
    ∃ D : ∀ i, Toff ((Fin (a i) ⊕ Fin (b i)) ⊕ Fin (ancBound (B i))), Poly Γ D ∧
      ∀ i, (D i).WF ∧ (D i).length ≤ gateBound (B i) ∧ (∀ g ∈ D i, ∀ k, g.2 ≠ .inl (.inl k)) ∧
        ∀ t y, answer (c i) (f i) (List.ofFn t) = List.ofFn y →
          (D i).run (clean _ (Sum.elim t fun _ => false)) = clean _ (Sum.elim t y) := by
  let spare i (j : ℕ) : (Fin (a i) ⊕ Fin (b i)) ⊕ Fin (ancBound (B i)) := .inr (.ofNat _ j)
  let ins i : List ((Fin (a i) ⊕ Fin (b i)) ⊕ Fin (ancBound (B i))) := .ofFn fun k => .inl (.inl k)
  let outs i : List ((Fin (a i) ⊕ Fin (b i)) ⊕ Fin (ancBound (B i))) := .ofFn (.inl ∘ .inr)
  have room : Poly Γ fun i => ancBound (B i) := by poly [ancBound]
  refine ⟨fun i => xorGates (spare i) (c i) (f i) (ins i) (outs i), .xorGates (.inr (.fin_ofNat room.weaken .var)) hc hf
    (.list_ofFn ha Poly.var.inl.inl) (.list_ofFn hb Poly.var.inr.inl), fun i => ?_⟩
  have apart :=
    (Sum.inl_injective (β := Fin (ancBound (B i)))).comp (Sum.inr_injective (α := Fin (a i)) (β := Fin (b i)))
  have within : (Gate.xor (c i) (f i) (ins i) (outs i)).Within (B i) := by
    simpa [Gate.Within, Gate.Fits, ins, outs] using le i
  obtain ⟨valid, run⟩ := xorGates_spec (a := spare i) ⟨List.nodup_ofFn.2 apart, by simp [List.disjoint_left, ins]⟩
    within ⟨fun j hj j' hj' same => by
      simpa [Nat.mod_eq_of_lt, hj, hj'] using congrArg Fin.val (Sum.inr.inj same),
      by simp [spare, ins]⟩
  refine ⟨valid, length_xorGates_le within, fun g hg k same => ?_, fun t y computes => ?_⟩
  · simpa [same, spare, outs] using target_xorGates within hg
  · rw [run _ fun _ _ => rfl]
    funext w
    rw [Gate.flip, List.map_ofFn, show clean _ _ ∘ _ = t from rfl, computes]
    obtain (k | k) | k := w
    · simp
    · have place := List.idxOf_ofFn apart k
      rw [Function.comp_apply] at place
      rw [place]
      simp
    · simp

end QL.Part1
