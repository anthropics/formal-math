/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic
public import PaperDetails.Common.Interface

/-! # A query is given; the queries to two interfaces are treated separately -/

public section

namespace QL

/-- A query is given, of which `P` is known. -/
@[expose, reducible] def Ctx.query (Γ : Ctx) (S : Γ.ι → Interface) [∀ i, InterfaceCode (S i)]
    (P : ∀ i, (S i).Query → Prop) : Ctx := Γ.ext (fun i => (S i).Query) P

/-! The rules for `ext`, with the code that the interface gives to its queries: the type of the queries may have a code
of its own, which the rules for `ext` would take. -/

section
variable {Γ Δ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ok ok' : ∀ i, (S i).Query → Prop}

@[poly low] theorem Poly.query : Poly (Γ.query S ok) fun p => InterfaceCode.q (no_index p.2.1) :=
  Poly.var (α := fun i => (S i).Query)

theorem Ctx.Le.ofQuery {φ : Γ.ι → Δ.ι} (h : Γ.Le Δ φ) : (Γ.query S ok).Le Δ fun p => φ p.1 := h.ext

theorem Ctx.Le.query_mono (e : ∀ i q, ok i q → ok' i q) :
    (Γ.query S ok).Le (Γ.query S ok') fun p => ⟨p.1, p.2.1, e _ _ p.2.2⟩ := extMono e

variable {φ : Δ.ι → Γ.ι} (h : Δ.Le Γ φ)
include h

theorem Ctx.Le.cutQuery {q : ∀ j, (S (φ j)).Query} (hq : PolyT Δ fun j => InterfaceCode.q (q j))
    (e : ∀ j, ok (φ j) (q j)) : Δ.Le (Γ.query S ok) fun j => ⟨φ j, q j, e j⟩ :=
  h.cut (α := fun i => (S i).Query) (x := q) hq e

theorem Ctx.Le.query : (Δ.query (fun j => S (φ j)) fun j => ok (φ j)).Le (Γ.query S ok) fun p => ⟨φ p.1, p.2⟩ :=
  h.under (α := fun i => (S i).Query)

end

namespace Local

/-- A query of the part `S'` of `S` is read without its mark `u`. -/
private theorem answer_part {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
    {P : ∀ i, (S i).Query → Prop} {σ : (Γ.query S P).ι → Type} [∀ p, Enc (σ p)] {I : ∀ p, σ p → Prop}
    {T : ((Γ.query S P).ext σ I).ι → Sort*} {J : Judgment T} (hle : Le J) {t : ∀ p, T p}
    (part : ∀ {i}, (S' i).Query → (S i).Query) (u : BinaryTree)
    (code : ∀ i (q : (S' i).Query), InterfaceCode.q (part q) = u ⫶ InterfaceCode.q q)
    (h : J ((Γ.query S' fun i q => P i (part q)).ext (fun p => σ ⟨p.1, part p.2.1, p.2.2⟩)
      fun p => I ⟨p.1, part p.2.1, p.2.2⟩) (fun p => ⟨⟨p.1.1, part p.1.2.1, p.1.2.2⟩, p.2⟩)
      fun p => t ⟨⟨p.1.1, part p.1.2.1, p.1.2.2⟩, p.2⟩) :
    J (((Γ.query S P).ext σ I).sub fun p => ∃ q, p.1.2.1 = part q) (fun p => p.1) fun p => t p.1 := by
  refine of_cover (Γ := .sub (.ext _ σ I) _) (hle.along Subtype.val)
    (Δ := .ext (Γ.query S' fun i q => P i (part q)) _ fun p => I ⟨p.1, part p.2.1, p.2.2⟩)
    (ψ := fun p => ⟨⟨⟨p.1.1, part p.1.2.1, p.1.2.2⟩, p.2⟩, _, rfl⟩) ?_
    ((Computes.inp.hd.hd.cons Computes.inp.hd.tl.tl).cons Computes.inp.tl)
    (fun p => congrArg (fun v => (_ ⫶ BinaryTree.tl v) ⫶ _) (code ..)) (fun p => ?_) h
  · rintro ⟨⟨⟨i, q', h⟩, s⟩, r⟩
    obtain ⟨q, rfl⟩ : ∃ q : (S' i).Query, q' = part q := id r
    exact ⟨⟨⟨i, q, h⟩, s⟩, rfl⟩
  · exact .cons le_rfl (.cons ((Nat.le_add_left ..).trans_eq (congrArg BinaryTree.size (code ..)).symm)
      (List.forall₂_refl _))

variable {Γ : Ctx} {S₁ S₂ : Γ.ι → Interface} [∀ i, InterfaceCode (S₁ i)] [∀ i, InterfaceCode (S₂ i)]
  {P : ∀ i, (S₁ i ⊞ S₂ i).Query → Prop} {σ : (Γ.query (fun i => S₁ i ⊞ S₂ i) P).ι → Type} [∀ p, Enc (σ p)]
  {I : ∀ p, σ p → Prop} {T : ((Γ.query (fun i => S₁ i ⊞ S₂ i) P).ext σ I).ι → Sort*} {J : Judgment T} (hle : Le J)
  (hcond : Cond J) {t : ∀ p, T p}

include hle hcond in
/-- A query and a further object, such as the state of a handler, are given. -/
@[local_rule]
theorem answer_cases (hl : J ((Γ.query S₁ fun i q => P i (.inl q)).ext (fun p => σ ⟨p.1, .inl p.2.1, p.2.2⟩)
      fun p => I ⟨p.1, .inl p.2.1, p.2.2⟩) (fun p => ⟨⟨p.1.1, .inl p.1.2.1, p.1.2.2⟩, p.2⟩)
      fun p => t ⟨⟨p.1.1, .inl p.1.2.1, p.1.2.2⟩, p.2⟩)
    (hr : J ((Γ.query S₂ fun i q => P i (.inr q)).ext (fun p => σ ⟨p.1, .inr p.2.1, p.2.2⟩)
      fun p => I ⟨p.1, .inr p.2.1, p.2.2⟩) (fun p => ⟨⟨p.1.1, .inr p.1.2.1, p.1.2.2⟩, p.2⟩)
      fun p => t ⟨⟨p.1.1, .inr p.1.2.1, p.1.2.2⟩, p.2⟩) :
    J ((Γ.query (fun i => S₁ i ⊞ S₂ i) P).ext σ I) (fun p => p) t := by
  refine hcond Computes.inp.hd.tl.hd ?_ (answer_part hle .inr _ (fun _ _ => rfl) hr)
    (answer_part hle .inl _ (fun _ _ => rfl) hl)
  rintro ⟨⟨_, q | q, _⟩, _⟩
  exacts [.inr ⟨⟨_, rfl⟩, rfl⟩, .inl ⟨⟨_, rfl⟩, nofun⟩]

/-- Only the query is given. -/
@[local_rule]
theorem reply_cases {T : (Γ.query (fun i => S₁ i ⊞ S₂ i) P).ι → Sort*} {J : Judgment T} (hle : Le J) (hcond : Cond J)
    {t : ∀ p, T p}
    (hl : J (Γ.query S₁ fun i q => P i (.inl q)) (fun p => ⟨p.1, .inl p.2.1, p.2.2⟩) fun p =>
      t ⟨p.1, .inl p.2.1, p.2.2⟩)
    (hr : J (Γ.query S₂ fun i q => P i (.inr q)) (fun p => ⟨p.1, .inr p.2.1, p.2.2⟩) fun p =>
      t ⟨p.1, .inr p.2.1, p.2.2⟩) :
    J (Γ.query (fun i => S₁ i ⊞ S₂ i) P) (fun p => p) t := by
  have withUnit : J ((Γ.query (fun i => S₁ i ⊞ S₂ i) P).ext (fun _ => Unit) fun _ _ => True) (fun p => p.1)
      fun p => t p.1 :=
    answer_cases (T := fun p => T p.1) (J := fun Δ φ => J Δ fun j => (φ j).1) (t := fun p => t p.1)
      (hle.along Sigma.fst) (hcond.along Sigma.fst) (hle hl Ctx.Le.refl.ext) (hle hr Ctx.Le.refl.ext)
  exact hle withUnit (Ctx.Le.refl.cut (x := fun _ => ()) .unit fun _ => trivial)

end Local

local_rules [reply_cases] Small

end QL
