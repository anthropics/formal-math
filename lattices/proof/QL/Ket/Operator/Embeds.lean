/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Control

/-! # An operator that does on some basis states what another operator does -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix Function
open scoped Kronecker

variable {A A' A'' B B' B'' C C' K D : Type}

/-- `U` takes the basis states `f a` to the states `g a'` as `V` takes the `a` to the `a'`. -/
@[expose] def Intertwines [Fintype A'] [Fintype B] [DecidableEq B] [DecidableEq B'] (f : A → B) (g : A' → B')
    (U : Matrix B' B ℂ) (V : Matrix A' A ℂ) : Prop := U * funMatrix f = funMatrix g * V

/-- `U` acts on the basis states `f a` as `V` acts on the `a`. -/
abbrev Embeds [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (U : Matrix B B ℂ) (V : Matrix A A ℂ) : Prop :=
  Intertwines f f U V

namespace Intertwines

section
variable [Fintype A'] [Fintype B] [DecidableEq B] [DecidableEq B'] {f : A → B} {g : A' → B'} {U : Matrix B' B ℂ}
  {V : Matrix A' A ℂ}

theorem eq (h : Intertwines f g U V) : U * funMatrix f = funMatrix g * V := h

theorem apply (h : Intertwines f g U V) (b a) : U b (f a) = (funMatrix g *ᵥ (V · a)) b :=
  (mul_funMatrix_apply ..).symm.trans (congrFun₂ h b a)

theorem entry (h : Intertwines f g U V) (hg : g.Injective) (a' a) : U (g a') (f a) = V a' a :=
  (h.apply ..).trans (funMatrix_mulVec_apply hg ..)

theorem of_range (hg : g.Injective) (entries : ∀ a' a, U (g a') (f a) = V a' a)
    (off : ∀ b a, U b (f a) ≠ 0 → b ∈ Set.range g) : Intertwines f g U V := by
  ext b a
  have column := eq_funMatrix_of_support hg (v := (U · (f a))) fun b hb => of_not_not (mt (off b a) hb)
  simp only [comp_def, entries] at column
  exact (mul_funMatrix_apply ..).trans (congrFun column b)

theorem mul [Fintype A''] [Fintype B'] [DecidableEq B''] {k : A'' → B''} {U' : Matrix B'' B' ℂ} {V' : Matrix A'' A' ℂ}
    (h' : Intertwines g k U' V') (h : Intertwines f g U V) : Intertwines f k (U' * U) (V' * V) := by
  rw [Intertwines, Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc, h'.eq, Matrix.mul_assoc]

/-- Under a control: the registers lie as the content `k` of the control says. -/
theorem ctl_along [Fintype K] [Fintype D] [DecidableEq K] [DecidableEq D] {s : K → D} {f : K → A → B} {g : K → A' → B'}
    {U : D → Matrix B' B ℂ} {V : K → Matrix A' A ℂ} (h : ∀ k, Intertwines (f k) (g k) (U (s k)) (V k)) :
    Intertwines (fun p : K × A => (s p.1, f p.1 p.2)) (fun p : K × A' => (s p.1, g p.1 p.2)) (ctl U) (ctl V) := by
  ext ⟨d, b⟩ ⟨k, a⟩
  rw [mul_funMatrix_apply]
  by_cases e : d = s k <;>
    simp [Ket.ctl, mul_apply, Fintype.sum_prod_type, funMatrix_apply, e, (h k).apply, mulVec, dotProduct]

theorem ctl [Fintype K] [DecidableEq K] {U : K → Matrix B' B ℂ} {V : K → Matrix A' A ℂ}
    (h : ∀ k, Intertwines f g (U k) (V k)) : Intertwines (Prod.map id f) (Prod.map id g) (ctl U) (ctl V) :=
  ctl_along (s := id) h

theorem kronecker [Fintype C'] [Fintype D] [DecidableEq D] {D' : Type} [DecidableEq D'] {f' : C → D} {g' : C' → D'}
    {U' : Matrix D' D ℂ} {V' : Matrix C' C ℂ} (h : Intertwines f g U V) (h' : Intertwines f' g' U' V') :
    Intertwines (Prod.map f f') (Prod.map g g') (U ⊗ₖ U') (V ⊗ₖ V') := by
  ext ⟨b, d⟩ ⟨a, c⟩
  rw [mul_funMatrix_apply]
  simp only [Prod.map, kroneckerMap_apply, h.apply, h'.apply, mulVec, dotProduct, Finset.sum_mul_sum, mul_apply,
    Fintype.sum_prod_type, funMatrix_apply, Prod.mk.injEq, ite_and]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem piKron {J : Type} [Fintype J] [DecidableEq J] {A A' B B' : J → Type} [∀ j, Fintype (A' j)] [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] [∀ j, DecidableEq (B' j)] {f : ∀ j, A j → B j} {g : ∀ j, A' j → B' j}
    {U : ∀ j, Matrix (B' j) (B j) ℂ} {V : ∀ j, Matrix (A' j) (A j) ℂ}
    (h : ∀ j, Intertwines (f j) (g j) (U j) (V j)) : Intertwines (Pi.map f) (Pi.map g) (piKron U) (piKron V) := by
  ext b a
  rw [mul_funMatrix_apply]
  simp [Crypto.piKron, (h _).apply, mulVec, dotProduct, mul_apply, funMatrix_apply, Finset.prod_univ_sum,
    Finset.prod_ite_zero, funext_iff]

variable [Fintype A]

theorem mulVec (h : Intertwines f g U V) (ψ : A → ℂ) : U *ᵥ funMatrix f *ᵥ ψ = funMatrix g *ᵥ V *ᵥ ψ := by
  rw [mulVec_mulVec, mulVec_mulVec, h.eq]

theorem of_mulVec (h : ∀ ψ, U *ᵥ funMatrix f *ᵥ ψ = funMatrix g *ᵥ V *ᵥ ψ) : Intertwines f g U V := by
  classical exact ext_iff_mulVec.2 fun ψ => by rw [← mulVec_mulVec, ← mulVec_mulVec, h]

theorem mulVec_ket [DecidableEq A] (h : Intertwines f g U V) (a : A) : U *ᵥ ket (f a) = funMatrix g *ᵥ V *ᵥ ket a := by
  rw [← h.mulVec, funMatrix_mulVec_single]

/-- On density operators. -/
theorem conj (h : Intertwines f g U V) (ρ : Matrix A A ℂ) :
    U * (funMatrix f * ρ * (funMatrix f)ᴴ) * Uᴴ = funMatrix g * (V * ρ * Vᴴ) * (funMatrix g)ᴴ :=
  calc _ = U * funMatrix f * ρ * (U * funMatrix f)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by simp only [h.eq, conjTranspose_mul, Matrix.mul_assoc]

/-- A part of a part. -/
theorem comp [Fintype C'] [DecidableEq A] [DecidableEq A'] {f' : C → A} {g' : C' → A'} {W : Matrix C' C ℂ}
    (h : Intertwines f g U V) (h' : Intertwines f' g' V W) : Intertwines (f ∘ f') (g ∘ g') U W := by
  rw [Intertwines, funMatrix_comp, funMatrix_comp, ← Matrix.mul_assoc, h.eq, Matrix.mul_assoc, h'.eq, Matrix.mul_assoc]

variable [Fintype B']

theorem adj [DecidableEq A'] (h : Intertwines f g U V) (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) : Intertwines g f Uᴴ Vᴴ :=
  calc Uᴴ * funMatrix g = Uᴴ * (funMatrix g * V) * Vᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = funMatrix f * Vᴴ := by rw [← h.eq, ← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [Fintype A'] in
/-- What the inverses do to basis states the operators do to the amplitudes there. -/
theorem pull (h : Intertwines g f Uᴴ Vᴴ) (χ : B → ℂ) : (U *ᵥ χ) ∘ g = V *ᵥ (χ ∘ f) := by
  have adjoint : (funMatrix g)ᴴ * U = V * (funMatrix f)ᴴ := by simpa using congrArg conjTranspose h.eq
  simp only [comp_def, ← conjTranspose_funMatrix_mulVec, mulVec_mulVec, adjoint]

variable [DecidableEq A]

omit [Fintype A] in
theorem isometry (h : Intertwines f g U V) (hf : f.Injective) (hg : g.Injective) (hU : Uᴴ * U = 1) : Vᴴ * V = 1 := by
  classical
  have square := mul_isometry hU (funMatrix_isometry hf)
  rwa [h.eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (funMatrix g), funMatrix_isometry hg,
    Matrix.one_mul] at square

/-- An isometry whose entries on a part form an isometry keeps this part. -/
theorem of_isometry (hf : f.Injective) (hg : g.Injective) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (entries : ∀ a' a, U (g a') (f a) = V a' a) : Intertwines f g U V := by
  refine of_mulVec fun φ => ?_
  have inner : (U *ᵥ funMatrix f *ᵥ φ) ∘ g = V *ᵥ φ := by
    ext
    simp [mulVec_mulVec, Matrix.mulVec, dotProduct, mul_funMatrix_apply, entries]
  rw [← inner]
  refine eq_funMatrix_of_nsq hg ?_
  rw [inner, nsq_mulVec_of_isometry _ hV, nsq_mulVec_of_isometry _ hU, nsq_mulVec_of_isometry _ (funMatrix_isometry hf)]

theorem of_pull (hf : f.Injective) (hg : g.Injective) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h : ∀ χ, (U *ᵥ χ) ∘ g = V *ᵥ (χ ∘ f)) : Intertwines f g U V :=
  of_isometry hf hg hU hV fun a' a => by
    have same : ket (f a) ∘ f = ket a := funext fun _ => by simp [Pi.single_apply, hf.eq_iff]
    simpa [same] using congrFun (h (ket (f a))) a'

end

/-- Maps of basis states that commute. -/
theorem funMatrix [Fintype A'] [Fintype B] [DecidableEq A'] [DecidableEq B] [DecidableEq B'] {f : A → B} {g : A' → B'}
    {u : B → B'} {v : A → A'} (e : ∀ a, u (f a) = g (v a)) : Intertwines f g (funMatrix u) (funMatrix v) := by
  simp only [Intertwines, funMatrix_mul, e]

/-- Operators on the first register, chosen by what the second holds. -/
theorem ctl_swap [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (f : A → B)
    (U : B → Matrix C C ℂ) : Embeds (Prod.map id f) ((Ket.ctl U).submatrix Prod.swap Prod.swap)
      ((Ket.ctl fun a => U (f a)).submatrix Prod.swap Prod.swap) := by
  ext ⟨c, b⟩ ⟨c', a⟩
  rw [mul_funMatrix_apply]
  by_cases e : b = f a <;> simp [Ket.ctl, mul_apply, Fintype.sum_prod_type, funMatrix_apply, ite_and, e]

theorem refl [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A'] (V : Matrix A' A ℂ) : Intertwines id id V V :=
  (Matrix.mul_one V).trans (Matrix.one_mul V).symm

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {f : A → B} {U : Matrix B B ℂ} {V : Matrix A A ℂ}

/-- A further register is idle. -/
theorem beside [Fintype C] [DecidableEq C] (V : Matrix A A ℂ) (c : C) : Embeds (·, c) (V ⊗ₖ (1 : Matrix C C ℂ)) V := by
  ext ⟨a', c'⟩ a
  by_cases e : c' = c <;> simp [mul_apply, funMatrix_apply, one_apply, e]

/-- An operator that acts as `V` beside every content of a further register does not act on this register. -/
theorem submatrix_eq [DecidableEq C] {E : A × C ≃ B} (h : ∀ c, Embeds (fun a => E (a, c)) U V) :
    U.submatrix E E = V ⊗ₖ (1 : Matrix C C ℂ) := by
  ext ⟨a', c'⟩ ⟨a, c⟩
  by_cases e : c' = c <;> simp [(h c).apply, Matrix.mulVec, dotProduct, funMatrix_apply, one_apply, e]

theorem one (f : A → B) : Embeds f 1 1 := (Matrix.one_mul _).trans (Matrix.mul_one _).symm

theorem inv (h : Embeds f U V) (hU : IsUnitary U) (hV : IsUnitary V) : Embeds f Uᴴ Vᴴ :=
  h.adj hU (mul_eq_one_comm.1 hV)

end Intertwines

/-- What a unitary operator does on the image of `E` it does to the states that are supported there. -/
theorem mulVec_funMatrix_of_comp [Fintype A] [Fintype B] [DecidableEq B] {E : A → B} (hE : E.Injective)
    {V : Matrix B B ℂ} (hV : IsUnitary V) {L : (A → ℂ) → A → ℂ}
    (key : ∀ χ, (V *ᵥ χ) ∘ E = L (χ ∘ E)) {φ} (h : nsq (L φ) = nsq φ) : V *ᵥ funMatrix E *ᵥ φ = funMatrix E *ᵥ L φ := by
  classical
  have k := (key (funMatrix E *ᵥ φ)).trans (congrArg L (funext (funMatrix_mulVec_apply hE φ)))
  rw [← k]
  refine eq_funMatrix_of_nsq hE ?_
  rw [k, h, nsq_mulVec_of_isometry _ hV, nsq_mulVec_of_isometry _ (funMatrix_isometry hE)]

end QL.Ket
