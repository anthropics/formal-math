/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Ask.Basic
public import QL.Run.Short.Basic
public import QL.Data.Read.Decode
public import QL.Poly.Given.Arguments
import QL.Data.Sizes.Rules

/-! # Texts with coins and one oracle, in polynomial time -/

public section

open scoped ENNReal

namespace QL.Common

/-- Answers are small. -/
theorem small_askAns {Γ : Ctx} {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i x, Enc (O i x)] {bd : ∀ i, I i → ℕ}
    {x : ∀ i, I i} (h : PBd Γ fun i => bd i (x i)) :
    Small Γ (fun i => Option (O i (x i))) fun i => askAns (bd i) (.inr (x i)) := by
  size

/-- The program is told `u` and given `x`; time is polynomial in `u` and the size of `x`. -/
@[expose, reducible] def told {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (u : ι → ℕ) (x : ∀ i, α i) : Ctx :=
  .given fun i => (UnaryNumber.mk (u i), x i)

theorem poly_told {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {u : ι → ℕ} {x : ∀ i, α i} :
    PolyU (told u x) u ∧ Poly (told u x) x :=
  have h : Poly (told u x) fun i => (UnaryNumber.mk (u i), x i) := .given
  ⟨h.fst, h.snd⟩

/-- For queries in `P`, the bound `bd` is computed and answers are read in polynomial time. -/
structure Readable (Γ : Ctx) {I : Γ.ι → Type} (O : ∀ i, I i → Type) [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] (bd : ∀ i, I i → ℕ) (P : ∀ i, I i → Prop) : Prop where
  bound : PolyU (Γ.ext I P) fun p => bd p.1 p.2.1
  dec : PolyDec (Γ.ext I P) fun p => O p.1 p.2.1

/-- `t` runs in polynomial time for every oracle, reading answers up to `bd`. -/
structure Fast (Γ : Ctx) {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] (bd : ∀ i, I i → ℕ) (t : ∀ i, Alg (Ask (I i) (O i)) (γ i)) : Prop where
  brisk : Brisk Γ (fun i => askAns (bd i)) t
  readable : Readable Γ O bd fun i x => (t i).Asked (askAns (bd i)) (.inr x)

/-- `t` runs in polynomial time as long as the answers, read up to `bd`, lie in `ans`. -/
structure FastOn (Γ : Ctx) {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] (bd : ∀ i, I i → ℕ) (ans : ∀ i, AllowedAnswers (Ask (I i) (O i)))
    (t : ∀ i, Alg (Ask (I i) (O i)) (γ i)) : Prop where
  brisk : Brisk Γ ans t
  readable : Readable Γ O bd fun i x => (t i).Asked (ans i) (.inr x)
  coins : ∀ i n, (t i).Asked (ans i) (.inl n) → ∀ a, ans i (.inl n) a := by exact fun _ _ _ _ => trivial

variable {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
  [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ} {P P' : ∀ i, I i → Prop}
  {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)}

local_rules [le] Readable

theorem Readable.mono (h : Readable Γ O bd P) (e : ∀ i x, P' i x → P i x) : Readable Γ O bd P' :=
  have queries : (Γ.ext I P').Le (Γ.ext I P) fun p => ⟨p.1, p.2.1, e _ _ p.2.2⟩ := Ctx.Le.refl.ext.cut .var _
  ⟨h.bound.le queries, h.dec.feed queries.ext .var⟩

namespace Fast

theorem of_brisk (h : Brisk Γ (fun i => askAns (bd i)) t) (hr : Readable Γ O bd P)
    (asks : ∀ i x, (t i).Asked (askAns (bd i)) (.inr x) → P i x := by intros; exact trivial) : Fast Γ bd t :=
  ⟨h, hr.mono asks⟩

variable (h : Fast Γ bd t)
include h

theorem on : FastOn Γ bd (fun i => askAns (bd i)) t := ⟨h.brisk, h.readable, fun _ _ _ _ => trivial⟩

local_rules [le] Fast

theorem feas : Feas Γ (fun i => askAns (bd i)) t := h.brisk.feas

theorem events : Γ.Bdd fun i E => (t i).events (.on (askAns (bd i))) ≤ E := h.brisk.events

theorem bound : PolyU (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) fun p => bd p.1 p.2.1 := by poly

end Fast

end QL.Common
