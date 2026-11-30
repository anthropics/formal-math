/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Texts.Basic
public import QL.Run.Party.Eff.Serving

/-! # Efficient texts: lines, handlers that record -/

public section

namespace QL

open Cryptography Process

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {α β σ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ex : Γ.ι → Bool} {ans : ∀ i, AllowedAnswers (S i)}
  {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Text (S i) (β i)}

/-! ## Records and lines -/

/-- The records are passed on. -/
theorem Cryptography.Serving.marks {I : ∀ i, σ i → Prop} :
    Serving Γ (S := fun _ => markSig) ex (fun i => (ans' i).add ⊤) I
    fun i v s => .ask (S := S' i ⊞ markSig) (.inr v) fun u => .ret (u, s) :=
  ⟨.ask (Poly.sigEnc_inr (S' := fun _ => markSig) Poly.query.weaken) (.ret (Poly.unit.mk Poly.var.weaken))
    .unit, _, .const 1, fun _ _ hs _ ⟨_, _, e⟩ => e ▸ ⟨hs, le_rfl, Nat.le_add_right ..⟩⟩

/-- A line, and what follows, which is given the recorded value. -/
theorem EffI.step_let {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {l : List ℕ} {b : ∀ i, β i}
    {k : ∀ i, β i → Text (S i) (α i)} (hb : Poly Γ b)
    (hk : EffI (Γ.ext β fun i y => y = b i) (fun p => ex p.1) (fun p => A p.1) fun p => k p.1 p.2.1) :
    EffI Γ ex A fun i => (Process.step l (b i)).bind (k i) :=
  .bind' (.step hb) (fun _ _ => eq_of_out_step) hk

/-- The same, where what follows names the value; the fact that it is given reads the recorded value. -/
theorem EffI.step_share {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {l : List ℕ} {b : ∀ i, β i}
    {k : ∀ i, β i → Text (S i) (α i)} (hb : Poly Γ b) (hk : ∀ {P}, Poly (Γ.ext β P) (fun p => b p.1) →
      EffI (Γ.ext β P) (fun p => ex p.1) (fun p => A p.1) fun p => k p.1 (b p.1)) :
    EffI Γ ex A fun i => (Process.step l (b i)).bind (k i) := .step_let hb (.at_value (f := k) hk)

/-! ## Texts that are served -/

variable [Γ.Metered] {h : ∀ i q, σ i → Text (S' i) ((S i).Answer q × σ i)} {s : ∀ i, σ i}

theorem Cryptography.HandlingOn.served {ok : ∀ i, (S i).Query → Prop} {I : ∀ i, σ i → Prop}
    (H : HandlingOn Γ ok ex (fun i => (ans' i).add ⊤) I h) (ht : EffT Γ ex ans t)
    (hok : ∀ i q, (t i).Asked ((ans i).add ⊤) (.inl q) → ok i q)
    (sure : ∀ i q, ok i q → ∀ a, outs ((ans' i).add ⊤) (I i) (h i) q a → ans i q a) (hs : Poly Γ s)
    (h₀ : ∀ i, I i (s i)) : EffT Γ ex ans' fun i => (t i).served (h i) (s i) :=
  sim (ok := fun i => Sum.elim (ok i) ⊤) (Move.reply_cases H (Serving.marks (I := I)).move) ht
    (fun i => Sum.rec (hok i) fun _ _ => trivial) (fun i => Sum.rec (sure i) fun _ _ _ _ => trivial) hs h₀

end QL
