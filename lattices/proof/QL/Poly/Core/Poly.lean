/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Core.Computes

/-! # Polynomial time

`Poly Γ b`: one program computes the encoding of `b i` from `Γ.inp i`, for all `i : Γ.ι`, in time polynomial in
`Γ.sz i`, and the result has polynomial size. The type of `b i` may depend on `i`; neither `b` nor the encodings need
be computable in Lean's sense. -/

public section

namespace QL

open QL.BinaryTree

/-- `b i` is computed in polynomial time. For `β i = Prop`: the test `b i` is decided in polynomial time. -/
@[expose] def Poly (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (b : ∀ i, β i) : Prop := PolyT Γ fun i => enc (b i)

/-- `n i` is computed in unary. -/
abbrev PolyU (Γ : Ctx) (n : Γ.ι → ℕ) : Prop := Poly Γ fun i => UnaryNumber.mk (n i)

/-- `x` is computed in every context. This is true of every `x` (`Poly.const`); a proof names the program that `extract`
reads. -/
@[extract_unfold]
abbrev Poly.Constant {δ : Type} [Enc δ] (x : δ) : Prop := ∀ {Γ : Ctx}, Poly Γ fun _ => x

@[inherit_doc Poly.Constant, extract_unfold]
abbrev PolyU.Constant (x : ℕ) : Prop := ∀ {Γ : Ctx}, PolyU Γ fun _ => x

variable {Γ Δ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {P : ∀ i, α i → Prop} {R : Γ.ι → Prop}

namespace Poly

variable {a : ∀ i, α i} {b : ∀ i, β i}

protected theorem leafCount (h : Poly Γ a) : PBd Γ fun i => QL.leafCount (a i) := h.2
theorem small (h : Poly Γ a) : Small Γ α fun i x => x = a i := ⟨_, h.leafCount, fun _ _ e => e ▸ le_rfl⟩
/-- A better bound for the size of the result. -/
theorem resize (h : Poly Γ a) (hs : PBd Γ fun i => QL.leafCount (a i)) : Poly Γ a := ⟨h.1, hs⟩
theorem resize_small (h : Poly Γ a) (hs : Small Γ α P) (e : ∀ i, P i (a i)) : Poly Γ a := h.resize (hs.leafCount_le e)
/-- The better of two bounds for the size of the result. -/
@[extract_inline]
theorem resize_min (hs : Small Γ α P) (e : ∀ i, P i (a i)) (h : Poly Γ a) : Poly Γ a :=
  h.resize (h.leafCount.better (hs.leafCount_le e))
/-- The size of the result is also bounded through its type. -/
@[extract_inline]
theorem byType (hs : Small Γ α fun _ _ => True) (h : Poly Γ a) : Poly Γ a := h.resize_min hs fun _ => trivial
theorem congr {a' : ∀ i, α i} (h : Poly Γ a) (e : ∀ i, a i = a' i) : Poly Γ a' := funext e ▸ h
/-- Two objects with the same encoding. -/
theorem of_enc (h : Poly Γ a) (e : ∀ i, enc (a i) = enc (b i)) : Poly Γ b := PolyT.congr h e
theorem const {δ : Type} [Enc δ] (x : δ) : Poly Γ fun _ => x := PolyT.const _

section
variable {ι δ : Type} [Enc δ] {ε : ι → Type} [∀ i, Enc (ε i)] {x : ∀ i, ε i}

theorem given : Poly (.given x) x := ⟨.inp, .sz⟩
theorem self : Poly (.of δ) fun x => x := given

/-- The given object is computed. -/
theorem le_given {φ : Γ.ι → ι} (h : Poly Γ fun j => x (φ j)) : Γ.Le (.given x) φ := .of_sz h.1 h.2

/-- The argument of a call is computed. -/
theorem _root_.QL.Ctx.Le.call {x : Γ.ι → δ} (h : Poly Γ x) : Γ.Le (.of δ) x := le_given (x := fun x => x) h

/-- A function that is computed in polynomial time, at an argument that is. -/
theorem call {ε : δ → Type} [∀ x, Enc (ε x)] {f : ∀ x, ε x} (hf : Poly (.of δ) f) {x : Γ.ι → δ} (hx : Poly Γ x) :
    Poly Γ fun i => f (x i) := PolyT.le hf (.call hx)

end

theorem le {φ : Δ.ι → Γ.ι} (h : Poly Γ b) (hφ : Δ.Le Γ φ) : Poly Δ fun j => b (φ j) := PolyT.le h hφ
theorem weaken (h : Poly Γ b) : Poly (Γ.ext α P) fun p => b p.1 := ⟨h.1.weaken, h.2.weaken⟩
theorem weakenSub (h : Poly Γ b) : Poly (Γ.sub R) fun p => b p.1 := ⟨h.1.weakenSub, h.2.weakenSub⟩
theorem var : Poly (Γ.ext α P) fun p => p.2.1 := ⟨Computes.inp.tl, .var⟩

theorem mk (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => (a i, b i) := ha.cons hb
theorem fst {p : ∀ i, α i × β i} (h : Poly Γ p) : Poly Γ fun i => (p i).1 := h.hd
theorem snd {p : ∀ i, α i × β i} (h : Poly Γ p) : Poly Γ fun i => (p i).2 := h.tl
theorem inl (ha : Poly Γ a) : Poly Γ fun i => (.inl (a i) : α i ⊕ β i) := (PolyT.const _).cons ha
theorem inr (hb : Poly Γ b) : Poly Γ fun i => (.inr (b i) : α i ⊕ β i) := (PolyT.const _).cons hb
theorem none : Poly Γ fun i => (none : Option (α i)) := PolyT.const _
theorem some (ha : Poly Γ a) : Poly Γ fun i => some (a i) := (PolyT.const _).cons ha
theorem nil : Poly Γ fun i => ([] : List (α i)) := PolyT.const _
theorem cons {l : ∀ i, List (α i)} (ha : Poly Γ a) (hl : Poly Γ l) : Poly Γ fun i => a i :: l i := PolyT.cons ha hl
theorem unit {u : Γ.ι → Unit} : Poly Γ u := PolyT.const _
theorem val {p : ∀ i, {a : α i // P i a}} (h : Poly Γ p) : Poly Γ fun i => (p i).1 := h
theorem subtypeMk {h : ∀ i, P i (a i)} (ha : Poly Γ a) : Poly Γ fun i => (⟨a i, h i⟩ : {a // P i a}) := ha
theorem decide [∀ i, Decidable (R i)] (h : Poly Γ R) : Poly Γ fun i => decide (R i) := h.of_enc fun _ => enc_prop _
theorem eq_true {c : Γ.ι → Bool} (h : Poly Γ c) : Poly Γ fun i => c i = true :=
  h.of_enc fun i => by rw [enc_prop]; simp

/-- A test that does not depend on the situation. -/
theorem const_prop (p : Prop) [Decidable p] : Poly Γ fun _ => p :=
  (const (Decidable.decide p)).of_enc fun _ => (enc_prop p).symm

protected theorem true : Poly Γ fun _ => True := const_prop True
protected theorem false : Poly Γ fun _ => False := const_prop False

theorem un_of_replicate {δ : Type} [Enc δ] {x : δ} {n : Γ.ι → ℕ} (e : enc x = .nil)
    (h : Poly Γ fun i => List.replicate (n i) x) : PolyU Γ n := h.of_enc fun _ => enc_replicate e _

section
variable {u v : Γ.ι → BinaryTree}

theorem val_cons (h : Poly Γ u) (h' : Poly Γ v) : Poly Γ fun i => u i ⫶ v i := PolyT.cons h h'
theorem val_hd (h : Poly Γ u) : Poly Γ fun i => (u i).hd := PolyT.hd h
theorem val_tl (h : Poly Γ u) : Poly Γ fun i => (u i).tl := PolyT.tl h
protected theorem enc (h : Poly Γ a) : Poly Γ fun i => enc (a i) := h

end

end Poly

theorem PolyU.bd {n : Γ.ι → ℕ} (h : PolyU Γ n) : PBd Γ n := h.leafCount.of_le fun _ => by simp [leafCount]

namespace Ctx.Le

variable {φ : Δ.ι → Γ.ι}

/-- The input is computed, and the size is bounded. -/
theorem toBase (h : Poly Δ fun j => Γ.inp (φ j)) (hs : PBd Δ fun j => Γ.sz (φ j)) : Δ.Le Γ φ := .of_sz h.1 hs

/-- The further object is computed. -/
theorem cut (hφ : Δ.Le Γ φ) {x : ∀ j, α (φ j)} (hx : Poly Δ x) (h : ∀ j, P (φ j) (x j)) :
    Δ.Le (Γ.ext α P) fun j => ⟨φ j, x j, h j⟩ := toOver hφ (hφ.inp.cons hx.1) hx.2

/-- One more object is given in both contexts. -/
theorem under (h : Δ.Le Γ φ) :
    (Δ.ext (fun j => α (φ j)) fun j => P (φ j)).Le (Γ.ext α P) fun p => ⟨φ p.1, p.2⟩ := h.ext.cut .var fun p => p.2.2

/-- More is known of the newest object. -/
theorem extMono {P' : ∀ i, α i → Prop} (e : ∀ i a, P' i a → P i a) :
    (Γ.ext α P').Le (Γ.ext α P) fun p => ⟨p.1, p.2.1, e _ _ p.2.2⟩ := refl.ext.cut .var fun p => e _ _ p.2.2

/-- The hypothesis is read after the further object. -/
theorem swap : ((Γ.ext α P).sub fun p => R p.1).Le ((Γ.sub R).ext (fun p => α p.1) fun p => P p.1)
    fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩ :=
  (refl.ext.sub.toSub _).cut Poly.var.weakenSub _

end Ctx.Le

end QL
