/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Basic
public import QL.Text.Alg.Compare.Refines
import QL.Data.Basic.Compare

/-! # Programs without stacks, records from a stack, cheaper programs -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

theorem Tape.SimA.refine {S : Interface} [InterfaceCode S] {_ : SigBig S} {α β : Type} [Enc α] [Enc β]
    {ans : AllowedAnswers S} {c x : BinaryTree} {σ : St} {w K L R Z : ℕ} {H : ℕ∞} {st : α → St} {t : Alg S α}
    {u : Alg S β} {su : β → St} {φ : α → β} (h : SimA ans c x σ w H su u K L Z) (r : Refines ans R u t φ)
    (e : ∀ a, t.Out ans a → enc (φ a) = enc a ∧ su (φ a) = st a) :
    SimA ans c x σ w H st t (K + R * L) (R * L) Z := by
  intro _ W κ E ρ hE hw hH hκ n k μ room
  refine (h _ W κ E ρ hE hw hH hκ n k μ room).trans ((add_le_add_right (r _ _ E _ _ μ hE) _).trans ?_)
  rw [← add_assoc, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
  refine add_le_add_right (wp_mono (hE.price _) (fun a o μ => ?_) μ) _
  rw [(e a o).1, (e a o).2]

theorem Tape.SimB.stamp {S : Interface} [InterfaceCode S] {_ : SigBig S} {ans : AllowedAnswers S} {x v : BinaryTree}
    {σ : St} {w K m : ℕ} {H : ℕ∞} (wide : 0 < w) (short : v.prefixCode.length ≤ K * (m + 1)) :
    SimB ans (comp (quote nil) stampC) x
      (σ.put 0 (v.prefixCode.map some ++ [none])) w H (fun _ : Unit => σ) (after m (.note v)) (K + 3) 2 := by
  intro _ W κ _ _ _ hw _ _ n k μ r
  have p := Eval.quote.andThen (x := κ ⫶ x) (y := nil) stampC k
  obtain _ | n := n
  · simp [W.zero]
  have later := W.marking.le v _ _ 0 fun μ => (W.mono n nil k σ μ).trans (zero_add _).ge
  have paid : 1 + 1 + (1 + v.prefixCode.length) ≤ K + 3 + (m + 1) * (K + 3) := by nlinarith
  grw [W.steps p r (by omega), W.stamp n v k σ μ (wide.trans_le hw) (r.steps p (n := 0) (by omega)).fits, later μ,
    wp_after_apply, Payoff.add_apply, zero_add, ← add_assoc, ← add_mul, ← Nat.cast_add, paid]
  exact le_of_eq (by push_cast; rw [add_mul, mul_assoc, add_assoc]; rfl)

namespace Stk

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {σ : Γ.ι → St} {w : Γ.ι → ℕ} {H : Γ.ι → ℕ∞}
  {st : ∀ i, β i → St} {t : ∀ i, Alg (S i) (β i)}

/-- An algorithm that does not touch the stacks. -/
theorem feas {_ : Space} (h : Feas Γ ans t) (small : ∀ i, (t i).Asks (ans i) SigBig.Small) (le : ∀ i, (σ i).Le (H i)) :
    Stk Γ σ w H ans (fun i _ => σ i) t :=
  have ⟨_, _, _, _, hK, hL, hZ, sim⟩ := h.simY
  intro hK hL hZ (fun i => .feas (sim i) (small i) (le i)) h.small

/-- The value that lies on the stack `0` is recorded. -/
theorem stamp {v : Γ.ι → BinaryTree} {K N : Γ.ι → ℕ} (hK : PBd Γ K)
    (short : ∀ i, (v i).prefixCode.length ≤ K i * (N i + 1)) (wide : ∀ i, 0 < w i) :
    Stk Γ (fun i => (σ i).put 0 ((v i).prefixCode.map some ++ [none])) w H ans
      (fun i (_ : Unit) => σ i) fun i => after (N i) (.note (v i)) :=
  intro (hK.add (.const 3)) (hK.add (.const 3)) (.const 2) (fun i => SimB.stamp (wide i) (short i)) .unit

/-- Another algorithm with the same outputs that pays for this one. -/
theorem refine {u : ∀ i, Alg (S i) (α i)} {su : ∀ i, α i → St} (h : Stk Γ σ w H ans su u) (φ : ∀ i, β i → α i) {K}
    (hK : PBd Γ K) (r : ∀ i, Refines (ans i) (K i) (u i) (t i) (φ i))
    (e : ∀ i b, (t i).Out (ans i) b → enc (φ i b) = enc b ∧ su i (φ i b) = st i b)
    (small : Small Γ β fun i => (t i).Out (ans i)) : Stk Γ σ w H ans st t :=
  have ⟨_, _, _, _, hK₀, hL, hZ, sim⟩ := h.run
  intro (hK₀.add (hK.mul hL)) (hK.mul hL) hZ (fun i => (sim i).refine (r i) (e i)) small

end Stk

end QL
