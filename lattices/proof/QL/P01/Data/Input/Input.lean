/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Bits
public import QL.Close.Format.Printed
import QL.Data.Matrix.Basic

/-! # Inputs that are given as in Definition C.2, and bounds in closed form

`Γ.Has x` reads an object off the input. -/

public section

namespace QL

section Contexts
variable {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, HasBits (α i)]

/-- The object `x i` is the input, and its bit length counts. -/
@[expose, reducible] def Ctx.ofBits (x : ∀ i, α i) : Ctx := ⟨I, fun i => enc (x i), fun i => bits (x i)⟩

/-- The input is `(x i, y i)`, and time is measured in `X i` times the bit length of `x i`. -/
@[expose, reducible] def Ctx.scaled (X : I → ℕ) (x : ∀ i, α i) (y : ∀ i, β i) : Ctx :=
  ⟨I, fun i => enc (x i, y i), fun i => X i * bits (x i)⟩

theorem PBd.scale {X : I → ℕ} {x : ∀ i, α i} {y : ∀ i, β i} (h : ∀ i, 0 < bits (x i)) : PBd (.scaled X x y) X :=
  PBd.sz.of_le fun i => Nat.le_mul_of_pos_right _ (h i)

end Contexts

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, HasBits (β i)] {k r : Γ.ι → ℕ}

/-- The object `x i` is read off the input, and it has polynomially many bits. -/
structure Ctx.Has (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, HasBits (α i)] (x : ∀ i, α i) : Prop where
  computes : Computes Γ fun i => enc (x i)
  bits : PBd Γ fun i => bits (x i)

/-- The rank and the degree are at most the bit length. -/
theorem le_bits_of_pos {k r : ℕ} (h : 0 < r) (A : Matrix (Fin r) (Fin r) (EN k)) :
    r ≤ bits A ∧ 2 ^ k ≤ bits A ∧ 2 ≤ bits A := by
  have entries : r * (r * (2 ^ k * 2)) ≤ bits A := by simpa using card_mul_card_le_bits A
  have degree := k.two_pow_pos
  have entry : 2 ^ k * 2 ≤ r * (2 ^ k * 2) := Nat.le_mul_of_pos_left _ h
  have row := (Nat.le_mul_of_pos_left _ h).trans entries
  have order := (Nat.le_mul_of_pos_right _ (by omega)).trans entries
  omega

theorem le_bits_rat {r : ℕ} (h : 0 < r) (Q : Matrix (Fin r) (Fin r) ℚ) : r ≤ bits Q ∧ 2 ≤ bits Q := by
  have : Fintype.card (Fin r) * 2 ≤ bits Q :=
    (card_mul_le_bits (f := Q ⟨0, h⟩) fun _ => two_le_bits_rat _).trans (bits_apply_le (β := fun _ => Fin r → ℚ) Q _)
  rw [Fintype.card_fin] at this
  omega

theorem LatData.le_bits {k r : ℕ} (h : 0 < r) (U : LatData (EN k) (Fin r)) :
    r ≤ bits U ∧ 2 ^ k ≤ bits U ∧ 2 ≤ bits U := by
  have := le_bits_of_pos h U.T
  rw [bits_latData]
  omega

/-- A matrix of positive order shows the degree of its field. -/
theorem Poly.matrix_degree {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (EN (k i))} (hA : Poly Γ A) (pos : ∀ i, 0 < r i) :
    PolyU Γ fun i => 2 ^ k i :=
  (hA.mapp (j := fun i => ⟨0, pos i⟩) (k := fun i => ⟨0, pos i⟩) (.const (0 : ℕ)) (.const (0 : ℕ))).en_degree

namespace Ctx.Has

variable [∀ i, HasBits (α i)] {x : ∀ i, α i}

theorem self {I : Type} {α : I → Type} [∀ i, Enc (α i)] [∀ i, HasBits (α i)] {x : ∀ i, α i} : (Ctx.ofBits x).Has x :=
  ⟨.inp, .sz⟩

theorem scaled {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, HasBits (α i)] {X : I → ℕ}
    {x : ∀ i, α i} {y : ∀ i, β i} (h : ∀ i, 0 < X i) : (Ctx.scaled X x y).Has x :=
  ⟨Computes.inp.hd, PBd.sz.of_le fun i => Nat.le_mul_of_pos_left _ (h i)⟩

theorem fst {p : ∀ i, α i × β i} (h : Γ.Has p) : Γ.Has fun i => (p i).1 :=
  ⟨h.1.hd, h.2.of_le fun _ => Nat.le_add_right ..⟩

theorem snd {p : ∀ i, α i × β i} (h : Γ.Has p) : Γ.Has fun i => (p i).2 :=
  ⟨h.1.tl, h.2.of_le fun _ => Nat.le_add_left ..⟩

theorem poly [BitsGe α] (h : Γ.Has x) : Poly Γ x := ⟨h.1, .leafCount_of_bits h.2⟩

/-- A function on indices whose list is known to be small. -/
theorem pi {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [BitsGe α]
    {f : ∀ i, ι i → α i} (h : Γ.Has f) (hι : PBd Γ fun i => leafCount (Enumeration.list : List (ι i))) : Poly Γ f := by
  obtain ⟨_, hm, le⟩ := Small.of_bits (α := α) h.2
  refine ⟨h.1, (hι.add (hι.mul hm)).of_le fun i =>
    (leafCount_fun_le _ fun j => le i _ (bits_apply_le (f i) j)).trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (length_lt_leafCount _).le) _

end Ctx.Has

theorem Poly.lat_degree {U : ∀ i, LatData (EN (k i)) (Fin (r i))} (hU : Poly Γ U) (pos : ∀ i, 0 < r i) :
    PolyU Γ fun i => 2 ^ k i := by poly [matrix_degree]

theorem Poly.lat_rank {U : ∀ i, LatData (EN (k i)) (Fin (r i))} (hU : Poly Γ U) : PolyU Γ r := by poly

/-! ## Closed forms -/

variable (two : ∀ i, 2 ≤ Γ.sz i)
include two

/-- A bound that is polynomial in the size and in a further number `⌈G⌉`. -/
theorem PBd.exists_le_add_pow {m : (Γ.all fun _ => UnaryNumber).ι → ℕ} (h : PBd (Γ.all fun _ => UnaryNumber) m) :
    ∃ᵈ C : ℕ, ∀ i (G : ℝ), 0 ≤ G → (m ⟨i, ⟨⌈G⌉₊⟩, trivial⟩ : ℝ) ≤ (Γ.sz i + G) ^ C := by
  obtain ⟨d, h⟩ := h.exists_le
  refine ⟨3 * d, fun i G hG => (Nat.cast_le.2 (h _)).trans ?_⟩
  have ceil := Nat.ceil_lt_add_one hG
  have size : (2 : ℝ) ≤ Γ.sz i := mod_cast two i
  simp only [QL.leafCount, enc_un, BinaryTree.size_ofUnary]
  push_cast
  rw [pow_mul]
  gcongr
  nlinarith [mul_nonneg (show 0 ≤ Γ.sz i + G - 2 by linarith) (sq_nonneg (Γ.sz i + G + 1))]

end QL
