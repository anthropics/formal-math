/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic

/-! # Functions of a further object; objects of a family of types -/

public section

namespace QL

variable {Γ Δ : Ctx} {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)]
  {P : ∀ i, α i → Prop}

/-- One more object is given, of which nothing is known. -/
abbrev Ctx.all (Γ : Ctx) (α : Γ.ι → Type) [∀ i, Enc (α i)] : Ctx := Γ.ext α fun _ _ => True

/-- One more object is given in both contexts; what is known of it is forgotten. -/
theorem Ctx.Le.all {φ : Δ.ι → Γ.ι} (h : Δ.Le Γ φ) {P : ∀ j, α (φ j) → Prop} :
    (Δ.ext (fun j => α (φ j)) P).Le (Γ.all α) fun p => ⟨φ p.1, p.2.1, trivial⟩ := h.ext.cut .var fun _ => trivial

theorem Poly.ofAll {δ : (Γ.all α).ι → Type} [∀ p, Enc (δ p)] {f : ∀ p, δ p}
    (hf : Poly (Γ.all α) f) : Poly (Γ.ext α P) fun p => f ⟨p.1, p.2.1, trivial⟩ :=
  hf.le Ctx.Le.refl.all

theorem PolyU.le {n : Γ.ι → ℕ} {φ : Δ.ι → Γ.ι} (h : PolyU Γ n) (hφ : Δ.Le Γ φ) : PolyU Δ fun j => n (φ j) :=
  Poly.le h hφ

namespace Poly

theorem var₁ : Poly (Γ.all fun i => α i × β i) fun p => p.2.1.1 := var.fst

theorem var₂ : Poly (Γ.all fun i => α i × β i) fun p => p.2.1.2 := var.snd

/-- A function argument, at an object that is computed one level further in. -/
theorem atExt {I : ∀ i, σ i → Prop} {f : ∀ i, α i → β i} (hf : Poly (Γ.ext α P) fun p => f p.1 p.2.1)
    {x : ∀ p : (Γ.ext σ I).ι, α p.1} (hx : Poly (Γ.ext σ I) x) (h : ∀ p, P p.1 (x p)) :
    Poly (Γ.ext σ I) fun p => f p.1 (x p) := hf.feed Ctx.Le.refl.ext hx h

/-- A function of two arguments, at objects that are computed one level further in. -/
theorem atExt₂ {I : ∀ i, σ i → Prop} (φ : ∀ i, α i → β i → γ i)
    (h : Poly (Γ.all fun i => α i × β i) fun p => φ p.1 p.2.1.1 p.2.1.2)
    {x : ∀ p : (Γ.ext σ I).ι, α p.1} {y : ∀ p : (Γ.ext σ I).ι, β p.1} (hx : Poly (Γ.ext σ I) x)
    (hy : Poly (Γ.ext σ I) y) : Poly (Γ.ext σ I) fun p => φ p.1 (x p) (y p) :=
  atExt (f := fun i (z : α i × β i) => φ i z.1 z.2) h (hx.mk hy) fun _ => trivial

/-- More is known of the further pair. -/
theorem extMono₂ {P P' : ∀ i, α i × β i → Prop} {f : ∀ i, α i → β i → γ i}
    (hf : Poly (Γ.ext (fun i => α i × β i) P) fun p => f p.1 p.2.1.1 p.2.1.2) (h : ∀ i x, P' i x → P i x) :
    Poly (Γ.ext (fun i => α i × β i) P') fun p => f p.1 p.2.1.1 p.2.1.2 :=
  hf.extMono h

/-- The two arguments change places. -/
theorem extSwap {P : ∀ i, α i × β i → Prop} {P' : ∀ i, β i × α i → Prop} {f : ∀ i, α i → β i → γ i}
    (hf : Poly (Γ.ext (fun i => α i × β i) P) fun p => f p.1 p.2.1.1 p.2.1.2) (h : ∀ i x, P' i x → P i x.swap) :
    Poly (Γ.ext (fun i => β i × α i) P') fun p => f p.1 p.2.1.2 p.2.1.1 :=
  hf.feed₂ Ctx.Le.refl.ext var.snd var.fst fun p => h _ _ p.2.2

end Poly

/-! ## Small arguments -/

namespace Small

/-- The variable, with the size that is known of all objects of its kind. -/
theorem var {Q : ∀ i, α i → Prop} (small : Small Γ α Q) (h : ∀ i x, P i x → Q i x) :
    Poly (Γ.ext α P) fun p => p.2.1 :=
  Poly.var.resize_small small.weaken fun p => h _ _ p.2.2

/-- Bounds in the size of the variable become bounds without it. -/
theorem narrow (small : Small Γ α P) : (Γ.ext α P).Le (Γ.ext α P) fun p => p :=
  Ctx.Le.refl.ext.cut (small.var fun _ _ h => h) fun p => p.2.2

/-- The values of a function that is computed in polynomial time, at small arguments. -/
theorem image {f : ∀ i, α i → β i} (h : Small Γ α P) (hf : Poly (Γ.ext α P) fun p => f p.1 p.2.1) :
    Small Γ β fun i y => ∃ x, P i x ∧ y = f i x := by
  obtain ⟨m, hm, value_le⟩ := hf.leafCount.of_ext h
  exact .of_le hm fun i _ ⟨x, hx, e⟩ => e ▸ value_le i x hx

end Small

/-! ## Families of types -/

section
variable {ι κ : Type} {β : ι → Type} [∀ i, Enc (β i)]

variable (β) in
/-- An object of one of the types `β i` is given. -/
@[expose, reducible] def Ctx.fam : Ctx := .given (ι := Σ i, β i) fun p => p.2

theorem Poly.famVar : Poly (.fam β) fun p => p.2 := .given

theorem Poly.callFam {γ : ι → Type} [∀ i, Enc (γ i)] {f : ∀ i, β i → γ i} (hf : Poly (.fam β) fun p => f p.1 p.2)
    {π : Γ.ι → ι} {x : ∀ i, β (π i)} (hx : Poly Γ x) : Poly Γ fun i => f (π i) (x i) :=
  PolyT.via hf (fun i => ⟨π i, x i⟩) hx.1 hx.2

variable {δ : (Ctx.fam β).ι → Type} [∀ p, Enc (δ p)]

/-- The program serves every family of types that are taken from `β`. -/
theorem Poly.comapFam {f : ∀ p, δ p} (hf : Poly (.fam β) f) (π : κ → ι) :
    Poly (.fam fun k => β (π k)) fun p => f ⟨π p.1, p.2⟩ :=
  PolyT.same (Γ := .fam fun k => β (π k)) hf (fun p => ⟨π p.1, p.2⟩) (fun _ => rfl) fun _ => rfl

variable {ε : ((Ctx.fam β).all δ).ι → Type} [∀ p, Enc (ε p)] {f : ∀ p, ε p} (hf : Poly ((Ctx.fam β).all δ) f)
include hf

/-- A call with an object `x` that shows the member of the family, and a further argument. -/
theorem Poly.callFam₂ {π : Γ.ι → ι} {x : ∀ i, β (π i)} {y : ∀ i, δ ⟨π i, x i⟩} (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => f ⟨⟨π i, x i⟩, y i, trivial⟩ :=
  have shown : Γ.Le (.fam β) fun i => ⟨π i, x i⟩ := .of_sz hx.1 hx.2
  hf.le (shown.cut hy fun _ => trivial)

theorem Poly.comapFam₂ (π : κ → ι) :
    Poly ((Ctx.fam fun k => β (π k)).all fun p => δ ⟨π p.1, p.2⟩) fun p => f ⟨⟨π p.1.1, p.1.2⟩, p.2⟩ :=
  PolyT.same (Γ := (Ctx.fam fun k => β (π k)).all fun p => δ ⟨π p.1, p.2⟩) hf (fun p => ⟨⟨π p.1.1, p.1.2⟩, p.2⟩)
    (fun _ => rfl) fun _ => rfl

end

end QL
