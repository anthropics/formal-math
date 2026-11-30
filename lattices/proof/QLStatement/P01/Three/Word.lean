/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Tensor
public import QLStatement.Base.Tasks.Basic
public import QLStatement.P01.Three.Shape

/-! TRUSTED. Tensor products of exterior powers, flag vectors and tableaux (Definitions 15.10, 20.1, 20.7 of paper
1). -/

public section

namespace QL

/-! ## Polynomial representations -/

section Rep

open Matrix MvPolynomial
open scoped Kronecker

variable {δ : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F] {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The value of an integer polynomial in the entries of a matrix. -/
@[expose] noncomputable def evalAt (γ : Matrix (Fin δ) (Fin δ) R) : MvPolynomial (Fin δ × Fin δ) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) fun p => γ p.1 p.2

/-- The matrix of indeterminates. -/
noncomputable abbrev genMat (δ : ℕ) (R : Type*) [CommRing R] := mvPolynomialX (Fin δ) (Fin δ) R

theorem genMat_map_evalAt (γ : Matrix (Fin δ) (Fin δ) R) : (genMat δ ℤ).map (evalAt γ) = γ := by
  ext a b
  simp [evalAt]

theorem evalAt_map (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R) (p : MvPolynomial (Fin δ × Fin δ) ℤ) :
    evalAt (γ.map f) p = f (evalAt γ p) := by
  rw [← RingHom.comp_apply]
  congr 1
  ext <;> simp [evalAt]

/-- A polynomial representation of `GL_δ` over `ℤ` in an orthonormal basis of weight vectors. -/
structure Rep (δ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- the entries of the action, polynomials in the entries of the matrix that acts -/
  coef : Matrix ι ι (MvPolynomial (Fin δ × Fin δ) ℤ)
  /-- the weight of a basis vector -/
  wt : ι → Fin δ → ℕ
  map_mul {A : Type} [CommRing A] (γ γ' : Matrix (Fin δ) (Fin δ) A) :
    coef.map (evalAt (γ * γ')) = coef.map (evalAt γ) * coef.map (evalAt γ')
  map_diagonal {A : Type} [CommRing A] (z : Fin δ → A) :
    coef.map (evalAt (diagonal z)) = diagonal fun i => ∏ a, z a ^ wt i a
  map_transpose {A : Type} [CommRing A] (γ : Matrix (Fin δ) (Fin δ) A) :
    coef.map (evalAt γᵀ) = (coef.map (evalAt γ))ᵀ

namespace Rep

variable (ρ : Rep δ ι) (ρ' : Rep δ κ)

/-- The matrix by which `γ` acts. -/
@[expose] noncomputable def mat (γ : Matrix (Fin δ) (Fin δ) R) : Matrix ι ι R := ρ.coef.map (evalAt γ)

theorem mat_map (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R) : ρ.mat (γ.map f) = (ρ.mat γ).map f := by
  ext i j
  exact evalAt_map f γ _

theorem mat_mul (γ γ' : Matrix (Fin δ) (Fin δ) R) : ρ.mat (γ * γ') = ρ.mat γ * ρ.mat γ' := by
  let f : MvPolynomial (Bool × Fin δ × Fin δ) ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) fun p => cond p.1 γ γ' p.2.1 p.2.2
  let x (b : Bool) : Matrix (Fin δ) (Fin δ) (MvPolynomial (Bool × Fin δ × Fin δ) ℤ) := of fun i j => X (b, i, j)
  have e (b : Bool) : cond b γ γ' = (x b).map f := by ext; simp [f, x]
  rw [show γ = _ from e true, show γ' = _ from e false, ← Matrix.map_mul, mat_map, mat_map, mat_map, ← Matrix.map_mul]
  exact congrArg (·.map f) (ρ.map_mul _ _)

theorem mat_diagonal (z : Fin δ → R) : ρ.mat (diagonal z) = diagonal fun i => ∏ a, z a ^ ρ.wt i a := by
  let f : MvPolynomial (Fin δ) ℤ →+* R := eval₂Hom (Int.castRingHom R) z
  have e : diagonal z = (diagonal X).map f := by simp [diagonal_map, f]
  rw [e, mat_map, mat, ρ.map_diagonal, diagonal_map (map_zero f)]
  simp [f]

theorem mat_transpose (γ : Matrix (Fin δ) (Fin δ) R) : ρ.mat γᵀ = (ρ.mat γ)ᵀ := by
  rw [← genMat_map_evalAt γ, ← transpose_map, mat_map, mat_map, ← transpose_map]
  exact congrArg (·.map (evalAt γ)) (ρ.map_transpose _)

theorem kron_map (γ : Matrix (Fin δ) (Fin δ) R) : (ρ.coef ⊗ₖ ρ'.coef).map (evalAt γ) = ρ.mat γ ⊗ₖ ρ'.mat γ := by
  ext i j
  exact _root_.map_mul (evalAt γ) _ _

/-- The tensor product of two representations. -/
@[expose] noncomputable def kron : Rep δ (ι × κ) where
  coef := ρ.coef ⊗ₖ ρ'.coef
  wt p := ρ.wt p.1 + ρ'.wt p.2
  map_mul γ γ' := by simp only [kron_map, mat_mul, mul_kronecker_mul]
  map_diagonal z := by simp only [kron_map, mat_diagonal, diagonal_kronecker_diagonal, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib]
  map_transpose γ := by simp only [kron_map, mat_transpose, kroneckerMap_transpose]

end Rep

/-- The matrix `A` commutes with the action of `GL_δ(F)`. -/
@[expose] def IsEquivariant (ρ : Rep δ ι) (ρ' : Rep δ κ) (A : Matrix κ ι F) : Prop :=
  ∀ γ : Matrix (Fin δ) (Fin δ) F, IsUnit γ → A * ρ.mat γ = ρ'.mat γ * A

variable {ρ : Rep δ ι} {ρ' : Rep δ κ}

namespace IsEquivariant

variable {A B : Matrix κ ι F}

theorem zero : IsEquivariant ρ ρ' (0 : Matrix κ ι F) := fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]

theorem add (h : IsEquivariant ρ ρ' A) (h' : IsEquivariant ρ ρ' B) : IsEquivariant ρ ρ' (A + B) := fun γ hγ => by
  rw [Matrix.add_mul, Matrix.mul_add, h γ hγ, h' γ hγ]

theorem smul (h : IsEquivariant ρ ρ' A) (z : F) : IsEquivariant ρ ρ' (z • A) := fun γ hγ => by
  rw [Matrix.smul_mul, Matrix.mul_smul, h γ hγ]

end IsEquivariant

end Rep

section Proj

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The equivariant maps from `X` to `Y`, as matrices that vanish on the orthogonal complement of `X`. -/
@[expose] def Hom (ρ : Rep δ ι) (ρ' : Rep δ κ) (X : Submodule ℚ (ι → ℚ)) (Y : Submodule ℚ (κ → ℚ)) :
    Submodule ℚ (Matrix κ ι ℚ) where
  carrier := {A | IsEquivariant ρ ρ' A ∧ A * projOf X = A ∧ projOf Y * A = A}
  add_mem' hA hB := ⟨hA.1.add hB.1, by rw [Matrix.add_mul, hA.2.1, hB.2.1], by rw [Matrix.mul_add, hA.2.2, hB.2.2]⟩
  zero_mem' := ⟨.zero, Matrix.zero_mul _, Matrix.mul_zero _⟩
  smul_mem' z _ hA := ⟨hA.1.smul z, by rw [Matrix.smul_mul, hA.2.1], by rw [Matrix.mul_smul, hA.2.2]⟩

end Proj

/-! ## Words of columns, flag vectors -/

section Word

open Matrix
open scoped Kronecker

variable {δ m n l : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The families of sets `A i ⊆ [δ]` with `#A i = d i`; they index the basis `e_A` of `⨂_i ∧^(d i)`. -/
abbrev Word (δ : ℕ) {ι : Type} (d : ι → ℕ) : Type := (i : ι) → IndexSubset δ (d i)

variable {d : ι → ℕ} {d' : κ → ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem Word.ext {A B : Word δ d} (h : ∀ i, (A i).1 = (B i).1) : A = B := funext fun i => Subtype.ext (h i)

/-- Definition 20.1: the weight `σ(A) = ∑ ε_(A i)`. -/
@[expose] def Word.wt (A : Word δ d) : Fin δ → ℕ := ∑ i, indicatorVector (A i).1

/-- The word all of whose sets are initial segments `[d i]`. -/
@[expose] def headWord (h : ∀ i, d i ≤ δ) : Word δ d := fun i => head (h i)

variable (d) in
/-- The matrix of `⨂_i ∧^(d i) γ`. -/
@[expose] def wordMat (γ : Matrix (Fin m) (Fin n) R) : Matrix (Word m d) (Word n d) R :=
  of fun A B => ∏ i, compound (d i) γ (A i) (B i)

variable (d) in
/-- The tensor `⨂_i (x_1 ∧ … ∧ x_(d i))` for the columns `x_a` of a matrix `x`. -/
@[expose] def wordVal (x : Matrix (Fin δ) (Fin δ) R) : Word δ d → R :=
  fun A => ∏ i, wedge (fun r => x.col (Fin.castLE (A i).le r)) (A i)

omit [DecidableEq ι] in
theorem wordMat_map (f : R →+* R') (γ : Matrix (Fin m) (Fin n) R) : wordMat d (γ.map f) = (wordMat d γ).map f := by
  ext A B
  simp [wordMat, compound_map]

omit [DecidableEq ι] in
theorem wordMat_transpose (γ : Matrix (Fin m) (Fin n) R) : wordMat d γᵀ = (wordMat d γ)ᵀ := by
  ext A B
  simp [wordMat, compound_transpose]

omit [DecidableEq ι] in
theorem wordMat_diagonal (z : Fin δ → R) : wordMat d (diagonal z) = diagonal fun A => ∏ a, z a ^ A.wt a := by
  ext A B
  simp only [wordMat, of_apply, compound_diagonal, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    ← funext_iff]
  refine if_congr Iff.rfl ?_ rfl
  simp only [Word.wt, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [indicatorVector]

theorem wordMat_mul (γ : Matrix (Fin l) (Fin m) R) (γ' : Matrix (Fin m) (Fin n) R) :
    wordMat d (γ * γ') = wordMat d γ * wordMat d γ' :=
  (congrArg tensorMatrixOfFamily (funext fun _ => compound_mul γ γ')).trans (tensorMatrixOfFamily_mul ..).symm

variable (δ d) in
/-- The representation `⨂_i ∧^(d i)`. -/
@[expose] noncomputable def wordRep : Rep δ (Word δ d) where
  coef := wordMat d (genMat δ ℤ)
  wt := Word.wt
  map_mul γ γ' := by simp only [← wordMat_map, genMat_map_evalAt, wordMat_mul]
  map_diagonal z := by rw [← wordMat_map, genMat_map_evalAt, wordMat_diagonal]
  map_transpose γ := by simp only [← wordMat_map, genMat_map_evalAt, wordMat_transpose]

variable (d) in
/-- Definition 15.10: a flag vector is a multiple of `⨂_i (x_1 ∧ … ∧ x_(d i))` for a basis `(x_a)`. -/
@[expose] def IsFlagTensor (y : Word δ d → F) : Prop :=
  ∃ (z : F) (x : Matrix (Fin δ) (Fin δ) F), IsUnit x ∧ y = z • wordVal d x

/-- Definition 15.10: the span of the flag vectors. -/
@[expose]
def VW (δ : ℕ) (d : ι → ℕ) (F : Type*) [Field F] : Submodule F (Word δ d → F) := Submodule.span F {y | IsFlagTensor d y}

/-- `⨂_(i ∈ ι ⊕ κ) = ⨂_(i ∈ ι) ⊗ ⨂_(j ∈ κ)`. -/
@[expose] def Word.sumEquiv (d : ι → ℕ) (d' : κ → ℕ) : Word δ (Sum.elim d d') ≃ Word δ d × Word δ d' :=
  Equiv.sumPiEquivProdPi fun i => IndexSubset δ (Sum.elim d d' i)

/-- A matching of the factors of positive degree of two tensor products of exterior powers. -/
structure Matching (d : ι → ℕ) (d' : κ → ℕ) where
  /-- the bijection between the factors of positive degree -/
  equiv : {i // d i ≠ 0} ≃ {j // d' j ≠ 0}
  len_eq : ∀ i, d' (equiv i) = d i

omit [DecidableEq ι] [DecidableEq κ] in
theorem nonempty_matching (h : ∀ g ≠ 0, Finset.card {i | d i = g} = Finset.card {j | d' j = g}) :
    Nonempty (Matching d d') := by
  have e (g : ℕ) : Fintype.card {i : {i // d i ≠ 0} // d i = g} = Fintype.card {j : {j // d' j ≠ 0} // d' j = g} := by
    by_cases hg : g = 0
    · rw [Fintype.card_eq_zero_iff.2 ⟨fun i => i.1.2 (i.2.trans hg)⟩,
        Fintype.card_eq_zero_iff.2 ⟨fun i => i.1.2 (i.2.trans hg)⟩]
    · rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (q := (d · = g)) fun e => e ▸ hg),
        Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (q := (d' · = g)) fun e => e ▸ hg),
        Fintype.card_subtype, Fintype.card_subtype, h g hg]
  exact ⟨_, Equiv.ofFiberEquiv_map fun g => Fintype.equivOfCardEq (e g)⟩

/-- Definition 15.10: products of the same factors in another order are identified by the permutation of the factors
(and the factors `∧^0` are omitted). -/
@[expose] def Matching.word (σ : Matching d d') (δ : ℕ) : Word δ d ≃ Word δ d' where
  toFun A j := if h : d' j = 0 then ⟨∅, h.symm⟩ else
    (A (σ.equiv.symm ⟨j, h⟩)).cast ((σ.len_eq _).symm.trans (by rw [Equiv.apply_symm_apply]))
  invFun B i := if h : d i = 0 then ⟨∅, h.symm⟩ else (B (σ.equiv ⟨i, h⟩)).cast (σ.len_eq _)
  left_inv A := Word.ext fun i => by
    by_cases h : d i = 0
    · simp only [h, dite_true, Finset.card_eq_zero.1 ((A i).card.trans h)]
    · simp only [h, dite_false, IndexSubset.cast, (σ.equiv ⟨i, h⟩).2]
      exact congrArg (fun i : {i // d i ≠ 0} => (A i).1) (σ.equiv.symm_apply_apply _)
  right_inv B := Word.ext fun j => by
    by_cases h : d' j = 0
    · simp only [h, dite_true, Finset.card_eq_zero.1 ((B j).card.trans h)]
    · simp only [h, dite_false, IndexSubset.cast, (σ.equiv.symm ⟨j, h⟩).2]
      exact congrArg (fun j : {j // d' j ≠ 0} => (B j).1) (σ.equiv.apply_symm_apply _)

theorem eps_injective : Function.Injective (indicatorVector : Finset (Fin δ) → Fin δ → ℕ) :=
  fun S T h => Finset.ext fun a => by
  have := congrFun h a
  grind [indicatorVector]

end Word

/-! ## Tableaux -/

section Tab

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definition 15.10: the lengths `c_1 ≤ … ≤ c_l` of the columns, from right to left. -/
@[expose] def Shape.len (ν : Shape δ) (i : Fin ν.cols) : ℕ := ν.colLen i.rev

theorem Shape.len_le (ν : Shape δ) (i : Fin ν.cols) : ν.len i ≤ δ := ν.colLen_le _

theorem Shape.len_pos (ν : Shape δ) (i : Fin ν.cols) : 0 < ν.len i := Shape.colLen_pos.2 i.rev.2

theorem Shape.monotone_len (ν : Shape δ) : Monotone ν.len := fun _ _ h => ν.colLen_antitone (Fin.rev_le_rev.2 h)

theorem card_rev (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    Finset.card {i : Fin n | p i.rev} = Finset.card {k ∈ Finset.range n | p k} := by
  rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range fun k => if p k then 1 else 0]
  exact Equiv.sum_comp Fin.revPerm fun i : Fin n => if p i then 1 else 0

theorem Shape.card_len_eq (ν : Shape δ) {g : ℕ} (hg : g ≠ 0) : Finset.card {i | ν.len i = g} = ν.mult g :=
  (card_rev _ (ν.colLen · = g)).trans (ν.card_colLen_eq le_rfl (Nat.pos_of_ne_zero hg))

theorem Shape.len_smul_ω {g m : ℕ} (hg : g ≤ δ) (i : Fin (m • Shape.ω δ g).cols) : (m • Shape.ω δ g).len i = g := by
  rw [Shape.len, Shape.colLen_smul_ω hg, ite_eq_left]
  exact i.rev.2.trans_le ((Shape.cols_smul _ _).trans_le (mul_le_of_le_one_right' (Shape.cols_ω_le g)))

/-- Definition 20.1: the column-increasing tableaux of shape `ν`, as the sequences of the sets of entries of their
columns, from right to left. They index the basis `e_A` of `𝒯_ν`. -/
abbrev Tab (ν : Shape δ) : Type := Word δ ν.len

/-- The representation `𝒯_ν`. -/
noncomputable abbrev tabRep (ν : Shape δ) : Rep δ (Tab ν) := wordRep δ ν.len

/-- The tableau with the columns `[c_i]`. -/
@[expose] def top (ν : Shape δ) : Tab ν := headWord ν.len_le

/-- `𝗉_ν = ⨂_i e_[c_i]`. -/
@[expose] def hw (ν : Shape δ) (R : Type*) [CommRing R] : Tab ν → R := Pi.single (top ν) 1

/-- Definition 15.10: `V_ν(F)`, the span of the flag vectors of shape `ν`. -/
abbrev V (ν : Shape δ) (F : Type*) [Field F] : Submodule F (Tab ν → F) := VW δ ν.len F

/-- `pr_ν`, the orthogonal projection of `𝒯_ν` onto `V_ν`. -/
@[expose] noncomputable def pr (ν : Shape δ) : Matrix (Tab ν) (Tab ν) ℚ := projOf (V ν ℚ)

/-- `dim V_ν`. -/
@[expose] noncomputable def dimV (ν : Shape δ) : ℕ := Module.finrank ℚ (V ν ℚ)

variable {ν ν' : Shape δ}

/-- The same tableau, for an equal shape. -/
@[expose] def Tab.cast (h : ν = ν') : Tab ν ≃ Tab ν' := Equiv.cast (congrArg Tab h)

/-- The `k`-th column from the left (from 0), empty for `k ≥ ν_1`. -/
@[expose] def Tab.col (A : Tab ν) (k : ℕ) : Finset (Fin δ) := if h : k < ν.cols then (A (Fin.rev ⟨k, h⟩)).1 else ∅

/-- A matching with the columns of `ν`, for a family `d` of the same lengths in any order, zeros aside. -/
@[expose]
noncomputable def Shape.matching (ν : Shape δ) (d : ι → ℕ) (h : ∀ g ≠ 0, Finset.card {i | d i = g} = ν.mult g) :
    Matching d ν.len := (nonempty_matching fun g hg => (h g hg).trans (ν.card_len_eq hg).symm).some

theorem Shape.card_sum_len (ν ν' : Shape δ) (g : ℕ) (hg : g ≠ 0) :
    Finset.card {i | Sum.elim ν.len ν'.len i = g} = (ν + ν').mult g := by
  rw [Shape.mult_add, ← ν.card_len_eq hg, ← ν'.card_len_eq hg]
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- `𝒯_(ν+ν') = 𝒯_ν ⊗ 𝒯_ν'`, by a permutation of the factors. -/
@[expose] noncomputable def Tab.addEquiv (ν ν' : Shape δ) : Tab (ν + ν') ≃ Tab ν × Tab ν' :=
  (((ν + ν').matching _ (ν.card_sum_len ν')).word δ).symm.trans (Word.sumEquiv _ _)

/-- `V_ν ⊗ V_ν' ⊆ 𝒯_ν ⊗ 𝒯_ν'`. -/
@[expose]
def VV (ν ν' : Shape δ) (F : Type*) [Field F] : Submodule F (Tab ν × Tab ν' → F) := tensorSpan (V ν F) (V ν' F)

/-- The representation `𝒯_ν ⊗ 𝒯_ν'`. -/
noncomputable abbrev pairRep (ν ν' : Shape δ) : Rep δ (Tab ν × Tab ν') := (tabRep ν).kron (tabRep ν')

/-- The equivariant maps from `X` to `V_λ`. -/
noncomputable abbrev HomTo (ρ : Rep δ ι) (X : Submodule ℚ (ι → ℚ)) (lam : Shape δ) :
    Submodule ℚ (Matrix (Tab lam) ι ℚ) :=
  Hom ρ (tabRep lam) X (V lam ℚ)

end Tab

section Tableau

open Finset

variable {δ l : ℕ} {c : Fin l → ℕ}

/-- Definition 20.7 (a): `A' ≤ A` for `A = {a_1 < … < a_c}`, `A' = {a'_1 < … < a'_c'}` with `c ≤ c'` means `a'_k ≤ a_k`
for all `k ≤ c`. -/
@[expose] def ColLE (A' A : Finset (Fin δ)) : Prop :=
  ∃ h : #A ≤ #A', ∀ k : Fin #A, A'.orderEmbOfFin rfl (k.castLE h) ≤ A.orderEmbOfFin rfl k

theorem colLE_iff_emb {a a' : ℕ} {A' : IndexSubset δ a'} {A : IndexSubset δ a} :
    ColLE A'.1 A.1 ↔ ∃ h : a ≤ a', ∀ k : Fin a, A'.increasingList (k.castLE h) ≤ A.increasingList k := by
  obtain ⟨A, rfl⟩ := A
  obtain ⟨A', rfl⟩ := A'
  rfl

instance : DecidableRel (ColLE (δ := δ)) := fun A' A => inferInstanceAs
  (Decidable (∃ h : #A ≤ #A', ∀ k : Fin #A, A'.orderEmbOfFin rfl (k.castLE h) ≤ A.orderEmbOfFin rfl k))

instance : DecidablePred (Antitone : (Fin δ → ℕ) → Prop) := fun x =>
  inferInstanceAs (Decidable (∀ ⦃a b⦄, a ≤ b → x b ≤ x a))

namespace Word

/-- Definition 20.7 (a): the rows increase weakly from left to right. -/
@[expose] def Semistandard (A : Word δ c) : Prop :=
  ∀ i j : Fin l, i.1 + 1 = j.1 → ∀ k k', k.1 = k'.1 → (A j).increasingList k' ≤ (A i).increasingList k

instance : DecidablePred (Semistandard (δ := δ) (c := c)) := fun A => inferInstanceAs (Decidable
  (∀ i j : Fin l, i.1 + 1 = j.1 → ∀ k k', k.1 = k'.1 → (A j).increasingList k' ≤ (A i).increasingList k))

/-- Definition 20.7 (a): `A_(i+1) ≤ A_i` for all `i`. -/
theorem semistandard_iff_colLE (hc : Monotone c) {A : Word δ c} :
    A.Semistandard ↔ ∀ i j : Fin l, i.1 + 1 = j.1 → ColLE (A j).1 (A i).1 := by
  refine forall₃_congr fun i j hij => ⟨fun h => colLE_iff_emb.2 ⟨hc (by rw [Fin.le_def]; omega), fun k => h _ _ rfl⟩,
    fun h k k' same => ?_⟩
  obtain ⟨le, h⟩ := colLE_iff_emb.1 h
  exact (Fin.ext same : k.castLE le = k') ▸ h k

/-- The weight of the first `i` columns from the right. -/
@[expose] def pwt (A : Word δ c) (i : ℕ) : Fin δ → ℕ := ∑ i' : Fin l with i'.1 < i, indicatorVector (A i').1

theorem pwt_of_le (A : Word δ c) {i : ℕ} (h : l ≤ i) : A.pwt i = A.wt := by
  rw [pwt, filter_true_of_mem fun j _ => j.2.trans_le h, wt]

/-- Definition 20.7 (b): the sequence of the vectors `ε_(A_i)`, ordered lexicographically; `A ⊏ B` is `A.key < B.key`
(`Word.key_lt_iff`). -/
@[expose] def key (A : Word δ c) : Lex (Fin l → Lex (Fin δ → ℕ)) := toLex fun i => toLex (indicatorVector (A i).1)

theorem key_injective : Function.Injective (key : Word δ c → _) := fun _ _ h =>
  Word.ext fun i => eps_injective (toLex.injective (congrFun (toLex.injective h) i))

/-- Definition 20.7 (c): a semistandard tableau is `ν`-dominant if all `ν + ∑_(i' ≤ i) ε_(P_i')` are shapes. -/
@[expose] def Dominant (ν : Shape δ) (P : Word δ c) : Prop := P.Semistandard ∧ ∀ i ≤ l, Antitone (⇑ν + P.pwt i)

instance (ν : Shape δ) : DecidablePred (Dominant (c := c) ν) := fun P =>
  inferInstanceAs (Decidable (P.Semistandard ∧ ∀ i ≤ l, Antitone (⇑ν + P.pwt i)))

theorem Dominant.antitone_wt {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) : Antitone (⇑ν + P.wt) :=
  P.pwt_of_le le_rfl ▸ h.2 l le_rfl

end Word

/-- `μ + x` if this is a shape (and `μ` otherwise). -/
@[expose] def Shape.addVec (μ : Shape δ) (x : Fin δ → ℕ) : Shape δ := if h : Antitone (⇑μ + x) then ⟨⇑μ + x, h⟩ else μ

/-- The semistandard tableaux of shape `ν`. -/
abbrev SST (ν : Shape δ) : Type := {Q : Tab ν // Word.Semistandard Q}

theorem semistandard_top (ν : Shape δ) : Word.Semistandard (top ν) := fun i j _ k k' same => by
  rw [top, headWord, headWord, increasingList_head, increasingList_head]
  exact same.ge

end Tableau

end QL
