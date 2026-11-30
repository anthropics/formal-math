/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Spells
public import QL.Data.Sets.Build

/-! # Types whose encodings are recognized in polynomial time -/

public section

namespace QL

/-- The strings that encode an element of `X i` are recognized in polynomial time. -/
structure Reads (Γ : Ctx) (X : Γ.ι → Type) [∀ i, Enc (X i)] : Prop where
  inj : ∀ i, Enc.Injective (X i)
  mem : Poly (Γ.all fun _ => BinaryTree) fun p => Spells p.2.1 fun _ : X p.1 => True

variable {Γ Δ : Ctx} {X Y : Γ.ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (Y i)]

namespace Reads

/-! ## Tests, and change of the situation -/

/-- The test at a string that is computed. -/
theorem spells (h : Reads Γ X) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {w : Δ.ι → BinaryTree} (hw : Poly Δ w) :
    Poly Δ fun j => Spells (w j) fun _ : X (φ j) => True := by poly

/-- The string encodes an element with a property. -/
theorem test (h : Reads Γ X) {P : ∀ i, X i → Prop} (hP : Poly (Γ.all X) fun p => P p.1 p.2.1) :
    Poly (Γ.all fun _ => BinaryTree) fun p => Spells p.2.1 (P p.1) :=
  have := h.inj
  have both : Poly (Γ.all fun _ => BinaryTree) fun p => Spells p.2.1 fun u => True ∧ P p.1 u :=
    Poly.var.spells_and h.mem (by poly)
  both.congr fun _ => by simp

theorem pull (h : Reads Γ X) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : Reads Δ fun j => X (φ j) := by poly [spells]

theorem weaken (h : Reads Γ X) {P : ∀ i, Y i → Prop} : Reads (Γ.ext Y P) fun p => X p.1 := h.pull Ctx.Le.refl.ext

/-- The encodings are the strings that pass the test `T`. -/
private theorem of_test [∀ i, Enc.Injective (X i)] (T : Γ.ι → BinaryTree → Prop)
    (hT : Poly (Γ.all fun _ => BinaryTree) fun p => T p.1 p.2.1) (h : ∀ i w, (Spells w fun _ : X i => True) ↔ T i w) :
    Reads Γ X :=
  ⟨‹_›, hT.congr_iff fun _ => (h ..).symm⟩

/-! ## Numbers -/

theorem of_dec [∀ i, Dec (X i)] (h : PolyDec Γ X) : Reads Γ X where
  inj _ := inferInstance
  mem := h.weaken.spells .var .true

theorem unit : Reads Γ fun _ => Unit := of_dec .unit

theorem bool : Reads Γ fun _ => Bool := of_dec .bool

theorem nat : Reads Γ fun _ => ℕ := of_dec .nat

theorem int : Reads Γ fun _ => ℤ := of_dec .int

theorem rat : Reads Γ fun _ => ℚ := of_dec .rat

theorem fin {n : Γ.ι → ℕ} (h : Poly Γ n) : Reads Γ fun i => Fin (n i) :=
  of_test (fun i w => Spells w (· < n i)) (PolyDec.nat.spells .var (by poly)) fun _ _ => by simp [spells_fin]

/-! ## Constructions -/

/-- A type that is written like another one. -/
theorem of_enc (h : Reads Γ Y) (e : ∀ i, X i ≃ Y i) (he : ∀ i u, enc (e i u) = enc u) : Reads Γ X where
  inj i := ⟨fun a b same => (e i).injective ((h.inj i).inj (by rw [he, he, same]))⟩
  mem := h.mem.congr_iff fun p => by simp [Spells, (e p.1).surjective.exists, he]

theorem subtype {P : ∀ i, X i → Prop} (h : Reads Γ X) (hP : Poly (Γ.all X) fun p => P p.1 p.2.1) :
    Reads Γ fun i => {u // P i u} :=
  have := h.inj
  of_test (fun i w => Spells w (P i)) (h.test hP) fun _ _ =>
    ⟨fun ⟨a, e, _⟩ => ⟨a.1, e, a.2⟩, fun ⟨a, e, ha⟩ => ⟨⟨a, ha⟩, e, trivial⟩⟩

theorem sigma {S : ∀ i, X i → Type} [∀ i u, Enc (S i u)] (hX : Reads Γ X) (h : Reads (Γ.all X) fun p => S p.1 p.2.1) :
    Reads Γ fun i => Σ u, S i u := by
  have := hX.inj
  have : ∀ i u, Enc.Injective (S i u) := fun i u => h.inj ⟨i, u, trivial⟩
  have parts : Poly (Γ.all fun _ => BinaryTree) fun p =>
      Spells p.2.1.hd fun u : X p.1 => True ∧ Spells p.2.1.tl fun _ : S p.1 u => True :=
    Poly.var.val_hd.spells_and (by poly) (h.spells Ctx.Le.refl.ext.all (by poly))
  exact of_test (fun i w => w ≠ .nil ∧ Spells w.hd fun u : X i => True ∧ Spells w.tl fun _ : S i u => True)
    (Poly.var.val_eq_nil.not.and' parts) fun _ _ => by simp [spells_sigma]

theorem prod (h : Reads Γ X) (h' : Reads Γ Y) : Reads Γ fun i => X i × Y i := by
  have := h.inj
  have := h'.inj
  refine of_test (fun i w => ¬w = .nil ∧ (Spells w.hd fun _ : X i => True) ∧ Spells w.tl fun _ : Y i => True)
    (by poly) fun _ _ => ?_
  rw [spells_prod]
  simp [Spells]

/-- The elements of `Y i` are written as the elements of `X i` that have the property `P i`. -/
theorem of_codes [∀ i, Enc.Injective (Y i)] (h : Reads Γ X) {P : ∀ i, X i → Prop}
    (hP : Poly (Γ.all X) fun p => P p.1 p.2.1) (e : ∀ i x, P i x → ∃ y : Y i, enc y = enc x)
    (e' : ∀ i (y : Y i), ∃ x, P i x ∧ enc x = enc y) : Reads Γ Y :=
  ⟨inferInstance, (h.test hP).congr_iff fun _ => ⟨fun ⟨x, h, hx⟩ => have ⟨y, hy⟩ := e _ x hx; ⟨y, hy.trans h, trivial⟩,
    fun ⟨y, h, _⟩ => have ⟨x, hx, hy⟩ := e' _ y; ⟨x, hy.trans h, hx⟩⟩⟩

/-- The string encodes the number `k` and an element. -/
theorem tagged (h : Reads Γ X) (k : ℕ) :
    Poly (Γ.all fun _ => BinaryTree) fun p => Spells p.2.1 fun x : ℕ × X p.1 => x.1 = k :=
  (nat.prod h).test (P := fun _ x => x.1 = k) (Poly.var.fst.eq (.const k))

theorem sum (h : Reads Γ X) (h' : Reads Γ Y) : Reads Γ fun i => X i ⊕ Y i :=
  have := h.inj
  have := h'.inj
  ⟨inferInstance, by poly [spells_sum]⟩

theorem list (h : Reads Γ X) : Reads Γ fun i => List (X i) :=
  have := h.inj
  of_test (fun i w => ∀ v ∈ w.items, Spells v fun _ : X i => True) (by poly) fun _ _ => by simp [← spells_list]

theorem bits : Reads Γ fun _ => List Bool := list bool

theorem un : Reads Γ fun _ => UnaryNumber :=
  (list unit).of_enc (fun _ => ⟨fun n => .replicate n.n (), fun l => ⟨l.length⟩, fun _ => by simp,
    fun l => (List.eq_replicate_of_mem (a := ()) fun _ _ => rfl).symm⟩) fun _ _ => enc_replicate_unit _

/-! ## Index types and functions -/

variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]

theorem enum [∀ i, Enc.Injective (J i)] (hJ : PolyEnum Γ J) : Reads Γ J :=
  of_test (fun i w => ∃ j ∈ (Enumeration.list : List (J i)), enc j = w) (by poly) fun _ _ => by simp [Spells]

/-- A function is written as its graph. -/
private theorem of_graph {S : ∀ i, J i → Type} [∀ i j, Enc (S i j)] (hJ : Reads Γ J)
    (h : Reads (Γ.all J) fun p => S p.1 p.2.1)
    (full : Poly (Γ.all fun i => List (Σ j, S i j)) fun p => p.2.1.map (·.1) = Enumeration.list) :
    Reads Γ fun i => ∀ j, S i j := by
  have : ∀ i j, Enc.Injective (S i j) := fun i j => h.inj ⟨i, j, trivial⟩
  refine of_test (fun i w => Spells w fun l : List (Σ j, S i j) => l.map (·.1) = Enumeration.list)
    ((hJ.sigma h).list.test (P := fun _ l => l.map (·.1) = Enumeration.list) full) fun _ _ => ⟨?_, ?_⟩
  · rintro ⟨f, rfl, -⟩
    exact ⟨Enumeration.list.map fun j => ⟨j, f j⟩, rfl, by simp [Function.comp_def]⟩
  · rintro ⟨l, rfl, indices⟩
    obtain ⟨f, rfl⟩ := Enumeration.exists_graph indices
    exact ⟨f, rfl, trivial⟩

/-- Vectors whose length is given in binary: the number of entries is compared with it first. -/
theorem vec {n : Γ.ι → ℕ} (hn : Poly Γ n) (h : Reads Γ X) : Reads Γ fun i => Fin (n i) → X i := by
  let Δ := Γ.all fun i => List (Σ _ : Fin (n i), X i)
  have length : PolyU (Δ.sub fun p => p.2.1.length = n p.1) fun p => n p.1.1 :=
    Poly.var.un_length.weakenSub.congr fun p => congrArg UnaryNumber.mk p.2
  have full : Poly Δ fun p => p.2.1.length = n p.1 ∧ p.2.1.map (·.1) = List.finRange (n p.1) :=
    .and (by poly) (.eq (by poly) length.list_finRange)
  exact of_graph (fin hn) h.weaken
    (full.congr_iff fun _ => and_iff_right_of_imp fun e => by simpa using congrArg List.length e)

theorem matrix {n m : Γ.ι → ℕ} (hn : Poly Γ n) (hm : Poly Γ m) (h : Reads Γ X) :
    Reads Γ fun i => Matrix (Fin (n i)) (Fin (m i)) (X i) := vec hn (vec hm h)

end Reads

/-! ## Decoding -/

theorem polyDec_decOr [∀ i, Enc.Injective (X i)] {d : ∀ i, X i} (h : Reads Γ X) (hd : Poly Γ d) :
    @PolyDec Γ X _ fun i => decOr (d i) := by
  classical
  exact .dite h.mem (Poly.var.weakenSub.of_enc fun p => p.2.choose_spec.1.symm) hd.weaken.weakenSub

end QL
