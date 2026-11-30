/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.FP
public import QL.Data.Real.Basic
public import QL.LinAlg.Smith.Rectangular
public import QLStatement.Base.Tasks.Quick
import QL.Data.ZModule.Smith

/-! # The time of the methods for cited tasks, from `Poly` -/

public section

namespace QL

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {n : ι → ℕ} {x : ∀ i, α i} {f : ∀ i, β i}

/-- A rule of `Poly` gives the clause. -/
theorem FPIn.of_rule (rule : ∀ (Γ : Ctx) (φ : Γ.ι → ι), PolyU Γ (fun j => n (φ j)) → Poly Γ (fun j => x (φ j)) →
    Poly Γ fun j => f (φ j)) : FPIn n x f :=
  have input := Poly.given (x := fun i => (unary (n i), x i))
  (rule (.given fun i => (unary (n i), x i)) (fun i => i) (.of_unary input.fst) input.snd).fp

/-- A rule of `PolyA` gives the clause. -/
theorem QuickApp.of_rule {y : ι → ℝ} [∀ i, HasApp (y i)]
    (rule : ∀ (Γ : Ctx) (φ : Γ.ι → ι), PolyU Γ (fun j => n (φ j)) → Poly Γ (fun j => x (φ j)) →
      PolyA Γ fun j => app (y (φ j))) : QuickApp y x n :=
  FPIn.of_rule fun Γ φ hn hx => (rule Γ (fun j => (φ j).1) hn hx.snd).at (.of_unary hx.fst)

theorem quickSmith : QuickSmith := FPIn.of_rule fun _ _ hn hx => Poly.smith (.fin hn) hx

end QL
