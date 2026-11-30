/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Texts.Calls.Typed
public import QL.Quantum.Texts.Basic
import QL.Quantum.Texts.Close.QPT
import QL.Quantum.Ops.Calls.FillPoly
public import QL.Close.Party.Bridge
import QL.Close.Short.ToPoly
public import QLStatement.Base.Model.Access
public import QL.Quantum.Texts.Jobs.Close

/-! # The forms in which a quantum algorithm is given a circuit: programs and situations -/

public section

namespace QL

open Common

namespace Common

/-- The program and the exponent. -/
@[expose] def caller (s : Made × ℕ) : Templater := ⟨s.1.oalg, s.2⟩

/-- The data of the three programs. -/
abbrev MadeBox : Type := (Made × ℕ) × MadeQ × Made

/-- The three programs. -/
@[expose] def MadeBox.prog (s : MadeBox) : QProg := ⟨caller s.1, s.2.1.qalg, s.2.2.oalg⟩

variable {ι : Type} {u : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}

/-- The numbers of input and output bits of the circuit are given too. -/
abbrev toldBox (u : ι → ℕ) (x : ∀ i, α i) : Ctx :=
  told (ι := ι × ℕ × ℕ) (fun j => u j.1) fun j => (x j.1, unary j.2.1, unary j.2.2)

theorem toldBox_le : (toldBox u x).Le (told u x) (fun j => j.1) ∧ PolyU (toldBox u x) (fun j => j.2.1) ∧
    PolyU (toldBox u x) fun j => j.2.2 :=
  have hx : Poly (toldBox u x) fun j => (UnaryNumber.mk (u j.1), x j.1, unary j.2.1, unary j.2.2) := .given
  ⟨Poly.le_given (hx.fst.mk hx.snd.fst), .of_unary hx.snd.snd.fst, .of_unary hx.snd.snd.snd⟩

/-- The last object is a part of the input. -/
theorem told_le_ext {X : ι → Type} [∀ i, Enc (X i)] {P : ∀ i, X i → Prop} :
    (told (ι := ((told u x).ext X P).ι) (fun p => u p.1) fun p => (x p.1, p.2.1)).Le ((told u x).ext X P) fun p => p :=
  have g := Poly.given (ι := ((told u x).ext X P).ι) (x := fun p => (UnaryNumber.mk (u p.1), x p.1, p.2.1))
  (g.fst.mk g.snd.fst).le_given.cut g.snd.snd fun p => p.2.2

/-- The program has every property of the laws within `2^-L` of `K`. -/
@[expose] def Access.Near {M : Type 1} (R : Access M) {α γ : Type} [Enc α] [Enc γ] (P : M) (u : ℕ) (x : α) (L : ℕ)
    (K : PMF γ) : Prop :=
  ∀ Φ : PMF (Option γ) → Prop, (∀ ν : PMF γ, ν.totalVariation K ≤ 1 / 2 ^ L → Φ (ν.map some)) → R P u x Φ

end Common

end QL
