/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Enc

/-! # Polynomial time: tests, options, sums, pairs -/

public section

namespace QL

open QL.BinaryTree

variable {Γ : Ctx} {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)]
  {R R' : Γ.ι → Prop} {a a' : ∀ i, α i}

namespace Poly

/-! ## Tests and truth values -/

section
variable {c d : Γ.ι → Bool}

@[poly] theorem iff (h : Poly Γ R) (h' : Poly Γ R') : Poly Γ fun i => R i ↔ R' i := by poly [iff_def]

@[poly] theorem eq_false (h : Poly Γ c) : Poly Γ fun i => c i = false := h.eq_true.not.congr fun _ => by simp

@[poly] theorem bool_not (h : Poly Γ c) : Poly Γ fun i => !c i := h.eq_false.decide.congr fun _ => by simp

@[poly] theorem bool_and (h : Poly Γ c) (h' : Poly Γ d) : Poly Γ fun i => c i && d i :=
  h.boolSplit (F := fun i c => c && d i) h'.weakenSub (const false)

@[poly] theorem bool_or (h : Poly Γ c) (h' : Poly Γ d) : Poly Γ fun i => c i || d i :=
  h.boolSplit (F := fun i c => c || d i) (const true) h'.weakenSub

@[poly] theorem bool_xor (h : Poly Γ c) (h' : Poly Γ d) : Poly Γ fun i => xor (c i) (d i) :=
  have by_cases : Poly Γ fun i => bif c i then !d i else d i := by poly
  by_cases.congr fun i => by cases c i <;> simp

theorem bool_small {c : Γ.ι → Bool} (h : Poly Γ c) : Poly Γ c := h.resize_small .all_bool fun _ => trivial

theorem prop_small (h : Poly Γ R) : Poly Γ R :=
  h.resize ((PBd.two_pow 2).of_le fun _ => (leafCount_prop_le _).trans (by norm_num))

theorem _root_.QL.Computes.eq_nil {t : Γ.ι → BinaryTree} (h : Computes Γ t) : Poly Γ fun i => t i = .nil := by
  refine PolyT.cond (R := fun i => t i ≠ .nil) (R' := fun i => t i = .nil) h (fun i => by simp [em']) ?_ ?_
  · exact (PolyT.const (QL.enc false)).congr fun p => by simp [enc_prop, p.2]
  · exact (PolyT.const (QL.enc true)).congr fun p => by simp [enc_prop, p.2]

@[poly] theorem val_eq_nil {t : Γ.ι → BinaryTree} (h : Poly Γ t) : Poly Γ fun i => t i = .nil := h.1.eq_nil

end

section
variable [∀ i, LinearOrder (α i)] (h : Poly Γ fun i => a i ≤ a' i) (ha : Poly Γ a) (ha' : Poly Γ a')
include h

omit [∀ i, Enc (α i)] in
theorem lt_of_le_test : Poly Γ fun i => a' i < a i := h.not.congr_iff fun _ => not_le

include ha ha'

theorem min_of_le_test : Poly Γ fun i => min (a i) (a' i) := (ite' h ha ha').congr fun _ => (min_def ..).symm

theorem max_of_le_test : Poly Γ fun i => max (a i) (a' i) := (ite' h ha' ha).congr fun _ => (max_def ..).symm

end

/-! ## Options, sums, pairs -/

section
variable {o : ∀ i, Option (α i)} {x : ∀ i, α i ⊕ β i}

@[poly] theorem option_bind {f : ∀ i, α i → Option (β i)} (ho : Poly Γ o)
    (hf : Poly (Γ.ext α fun i y => o i = .some y) fun p => f p.1 p.2.1) : Poly Γ fun i => (o i).bind (f i) := by
  poly [Option.bind]

theorem option_filter {Q : ∀ i, α i → Prop} {_ : ∀ i x, Decidable (Q i x)} (ho : Poly Γ o)
    (hQ : Poly (Γ.ext α fun i x => o i = .some x) fun p => Q p.1 p.2.1) :
    Poly Γ fun i => (o i).filter fun x => Q i x := by
  poly [Option.filter]

@[poly] theorem option_map {f : ∀ i, α i → β i} (ho : Poly Γ o)
    (hf : Poly (Γ.ext α fun i y => o i = .some y) fun p => f p.1 p.2.1) : Poly Γ fun i => (o i).map (f i) := by
  poly [Option.map]

@[poly] theorem option_getD (ho : Poly Γ o) (ha : Poly Γ a) : Poly Γ fun i => (o i).getD (a i) := by poly [Option.getD]

@[poly] theorem option_get {h : ∀ i, (o i).isSome} (ho : Poly Γ o) : Poly Γ fun i => (o i).get (h i) := by
  refine (PolyT.tl ho).congr fun i => ?_
  conv_lhs => rw [← Option.some_get (h i)]
  rfl

@[poly] theorem option_isSome (ho : Poly Γ o) : Poly Γ fun i => (o i).isSome := by
  refine (PolyT.hd ho).congr fun i => ?_
  dsimp only
  cases o i <;> rfl

@[poly] theorem option_isNone (ho : Poly Γ o) : Poly Γ fun i => (o i).isNone :=
  ho.option_isSome.bool_not.congr fun _ => by simp

@[poly] theorem option_eq_none (ho : Poly Γ o) : Poly Γ fun i => o i = .none :=
  ho.option_isNone.eq_true.congr fun _ => by simp

@[poly] theorem option_toList (ho : Poly Γ o) : Poly Γ fun i => (o i).toList := by poly [Option.toList]

@[poly] theorem sum_map {f : ∀ i, α i → γ i} {g : ∀ i, β i → σ i} (h : Poly Γ x)
    (hf : Poly (Γ.ext α fun i y => x i = .inl y) fun p => f p.1 p.2.1)
    (hg : Poly (Γ.ext β fun i y => x i = .inr y) fun p => g p.1 p.2.1) : Poly Γ fun i => Sum.map (f i) (g i) (x i) :=
  h.sumSplit hf.inl hg.inr

@[poly] theorem sum_isRight (h : Poly Γ x) : Poly Γ fun i => (x i).isRight := by
  refine (PolyT.hd h).congr fun i => ?_
  dsimp only
  cases x i <;> rfl

@[poly]
theorem sum_isLeft (h : Poly Γ x) : Poly Γ fun i => (x i).isLeft := h.sum_isRight.bool_not.congr fun _ => by simp

@[poly] theorem sum_getLeft? (h : Poly Γ x) : Poly Γ fun i => (x i).getLeft? := by poly [Sum.getLeft?]

@[poly] theorem sum_getRight? (h : Poly Γ x) : Poly Γ fun i => (x i).getRight? := by poly [Sum.getRight?]

@[poly] theorem swap {y : ∀ i, α i × β i} (h : Poly Γ y) : Poly Γ fun i => (y i).swap := h.snd.mk h.fst

end

section
variable {τ : ∀ i, α i → Type} [∀ i x, Enc (τ i x)] {y : ∀ i, Σ x, τ i x}

@[poly] theorem sigma_mk {t : ∀ i, τ i (a i)} (ha : Poly Γ a) (ht : Poly Γ t) :
    Poly Γ fun i => (⟨a i, t i⟩ : Σ x, τ i x) := PolyT.cons ha ht

@[poly] theorem sigma_fst (h : Poly Γ y) : Poly Γ fun i => (y i).1 := PolyT.hd h

@[poly] theorem sigma_snd (h : Poly Γ y) : Poly Γ fun i => (y i).2 := PolyT.tl h

end

end Poly

variable (Γ α) in
/-- The order of the types `α i` is decided in polynomial time. -/
abbrev PolyLE [∀ i, LE (α i)] : Prop := Poly (Γ.all fun i => α i × α i) fun p => p.2.1.1 ≤ p.2.1.2

/-- A comparison of objects that are computed one level further in. -/
theorem PolyLE.atExt [∀ i, LE (α i)] (h : PolyLE Γ α) {I : ∀ i, σ i → Prop} {x y : ∀ p : (Γ.ext σ I).ι, α p.1}
    (hx : Poly (Γ.ext σ I) x) (hy : Poly (Γ.ext σ I) y) : Poly (Γ.ext σ I) fun p => x p ≤ y p :=
  .atExt₂ (fun _ => (· ≤ ·)) h hx hy

end QL
