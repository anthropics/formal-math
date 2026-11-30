/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Time.Enc
public import QL.Circuit.Wiring.Formed
public import QL.Circuit.Wiring.Outputs
import QL.Comb.List.Basic
import QL.Circuit.Time.Size

/-! # Circuits are evaluated in polynomial time -/

public section

namespace QL

open Circuit

variable {Γ : Ctx} {G α : Γ.ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (α i)] {C : ∀ i, Circuit (G i)}
  {w : Γ.ι → Wire}

@[poly] theorem Poly.wire_value {cst : ∀ i, Bool → α i} {x v : ∀ i, List (α i)} (h₀ : Poly Γ fun i => cst i false)
    (h₁ : Poly Γ fun i => cst i true) (hx : Poly Γ x) (hv : Poly Γ v) (hw : Poly Γ w) :
    Poly Γ fun i => (w i).value (cst i) (x i) (v i) :=
  Wire.polySplit (F := fun i w => w.value (cst i) (x i) (v i)) hw (by poly [Wire.value]) (by poly [Wire.value])
    (boolSplit (F := fun (p : (Γ.ext _ _).ι) b => cst p.1 b) var h₁.weaken⁺ h₀.weaken⁺)

section
variable {op : ∀ i, G i → List (α i) → α i} {cst : ∀ i, Bool → α i} {x : ∀ i, List (α i)}
  (P : ∀ i, α i → Prop) (hC : Poly Γ C) (hx : Poly Γ x) (h₀ : Poly Γ fun i => cst i false)
  (h₁ : Poly Γ fun i => cst i true)
  (hop : Poly (Γ.ext (fun i => G i × List (α i)) fun i p => (∃ w, (p.1, w) ∈ (C i).gates ∧ w.length = p.2.length) ∧
    ∀ a ∈ p.2, P i a)
    fun p => op p.1 p.2.1.1 p.2.1.2)
  (small : Small Γ α P) (px : ∀ i, ∀ a ∈ x i, P i a) (pc : ∀ i b, P i (cst i b))
  (pv : ∀ i, ∀ a ∈ (C i).values (op i) (cst i) (x i), P i a)
include hC hx h₀ h₁ hop small px pc pv

/-- The values of the gates, over any carrier; `P` holds of all values. -/
theorem Poly.circuit_values : Poly Γ fun i => (C i).values (op i) (cst i) (x i) := by
  have key {i u v} (e : (C i).gates = u ++ v) : Circuit.values ⟨(C i).inputs, u, []⟩ (op i) (cst i) (x i) <+:
      (C i).values (op i) (cst i) (x i) := by
    have := values_prefix (n := (C i).inputs) (gs := u) (gs' := v) (o := []) (o' := (C i).outputs) (op := op i)
      (cst := cst i) (x := x i)
    rwa [← e] at this
  refine Poly.foldl (poly_gates hC) .nil (Poly.list_append Poly.var.fst (.cons ?_ .nil))
    ((small.list (un_circuit_card hC).bd).mono ?_)
  · refine hop.feed₂ (f := op) Ctx.Le.refl.ext Poly.var.snd.fst (by poly) ?_
    rintro ⟨i, ⟨V, g⟩, u, v, e, e'⟩
    dsimp only at e e' ⊢
    subst e'
    refine ⟨⟨g.2, by simp [e], by simp⟩, fun a ha => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
    cases w with
    | input j => exact List.getD_of_forall (px i) (pc ..) j
    | gate j => exact List.getD_of_forall (fun a ha => pv i a ((key e).subset ha)) (pc ..) j
    | const b => exact pc i b
  · rintro i _ ⟨u, v, e, rfl⟩
    exact ⟨(key e).length_le.trans_eq length_values, fun a ha => pv i a ((key e).subset ha)⟩

/-- Evaluation over any carrier; `P` holds of all values. -/
theorem Poly.circuit_evalWith : Poly Γ fun i => (C i).evalWith (op i) (cst i) (x i) := by
  exact (circuit_values P hC hx h₀ h₁ hop small px pc pv).let_
    (f := fun i v => (C i).outputs.map (Circuit.Wire.value (cst i) (x i) v))
    ((poly_outputs hC).weaken.list_map (wire_value h₀.weaken⁺ h₁.weaken⁺ hx.weaken⁺ var.weaken var))

end

derive_poly BinaryGate.value

@[poly] theorem Poly.boolCircuit_eval {C : Γ.ι → BoolCircuit} {x : Γ.ι → List Bool} (hC : Poly Γ C) (hx : Poly Γ x) :
    Poly Γ fun i => (C i).eval (x i) :=
  circuit_evalWith (fun _ _ => True) hC hx (const _) (const _) (by poly [Circuit.binary]) .bool (by simp) (by simp)
    (by simp)

end QL
