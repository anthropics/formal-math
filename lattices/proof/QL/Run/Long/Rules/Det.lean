/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Basic
import QL.Text.Alg.Value.Output

/-! # Long data: deterministic algorithms -/

public section

open scoped ENNReal

namespace QL

open Alg

/-- A deterministic algorithm all of whose outputs have the encoding of `b i`. -/
theorem Lng.of_sure {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α β : Γ.ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enc (β i)] {a : ∀ i, α i} {b : ∀ i, β i} {t : ∀ i, Alg noInterface (α i)}
    (h : Big Γ V M (fun _ => ⊤) t) (sure : ∀ i, (t i).Sure ⊤ (· = a i))
    (e : ∀ i, enc (a i) = enc (b i)) (n : Γ.ι → ℕ) (events : ∀ i, (t i).events (.on ⊤) ≤ n i)
    (hT : Fit Γ (fun i => T i) n) (silent : ∀ i, (t i).Silent ⊤ := by exact fun _ => Unmarked.silent (by simp)) :
    Lng Γ V T M b := by
  obtain ⟨K, hK, le⟩ := hT.exists_nat
  obtain ⟨L, hL, pays⟩ := h.pays
  obtain ⟨Z, hZ, size⟩ := (hT.succ.mul hL).exists_nat
  have out i : (t i).Out ⊤ (a i) := (Halts.of_events (events i)).out.elim fun b o => sure i b o ▸ o
  have short i : leafCount (b i) ≤ Z i * (T i + 1) :=
    calc leafCount (b i) = leafCount (a i) := (congrArg BinaryTree.size (e i)).symm
      _ ≤ L i * (n i + 1) := (pays i).size_le (events i) (out i)
      _ ≤ _ := size i
  exact h.refine (fun i _ => a i) hK
    (fun i => (sure i).refines_charge ((events i).trans (Nat.cast_le.2 (le i))) (silent i))
    (fun i _ o => ⟨out i, out_charge.1 o ▸ e i⟩) (fun _ => nofun) ⟨Z, hZ, fun i => .charge (short i)⟩

end QL
