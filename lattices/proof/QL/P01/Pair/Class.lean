/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Classes
public import QL.P01.Pair.Hermite
public import QL.Quantum.Built.Simon.Hides
import Mathlib.Algebra.Group.Action.Option
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import QL.Lattice.Euclid.Sub.Primitive

/-! # Level structures and class states (Section 33.2)

Homomorphisms of abelian groups are written as `ℤ`-linear maps, and `Aut V` is `V ≃ₗ[ℤ] V`. -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket Real
open Sieve (Hides permRep)
open scoped Pointwise

variable {ι ι' V : Type} [AddCommGroup V] {r ν : ℕ} {L M : Submodule ℤ (ι → ℚ)} {L' : Submodule ℤ (ι' → ℚ)}

/-! ## Level structures -/

variable {ψ : L →ₗ[ℤ] V} {ψ' : L' →ₗ[ℤ] V} {γ γ' : V ≃ₗ[ℤ] V}

theorem mem_kernel {y : ι → ℚ} : y ∈ kernel ψ ↔ ∃ h : y ∈ L, ψ ⟨y, h⟩ = 0 := by
  simp [kernel]

theorem kernel_quot (h : M ≤ L) : kernel (quot L M) = M := by
  rw [kernel, Submodule.ker_mkQ, Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.2 h]

private theorem kernel_twist (γ : V ≃ₗ[ℤ] V) : kernel (twist γ ψ) = kernel ψ := by
  ext
  simp [mem_kernel]

/-- PAPER. Definition 33.4, last sentence: `Aut V` acts on level structures; and `ker γψ = ker ψ` (proof of 33.7
(b)). -/
theorem IsLevel.twist (h : IsLevel ψ) (γ : V ≃ₗ[ℤ] V) : IsLevel (twist γ ψ) ∧ kernel (twist γ ψ) = kernel ψ ∧
    twist 1 ψ = ψ ∧ ∀ γ', twist (γ' * γ) ψ = twist γ' (twist γ ψ) :=
  ⟨⟨h.finite, γ.surjective.comp h.surj⟩, kernel_twist γ, rfl, fun _ => rfl⟩

variable [Fintype ι] [Fintype ι']

theorem isLevel_quot [L.IsLattice ℚ] [M.IsLattice ℚ] : IsLevel (quot L M) := by
  refine ⟨Submodule.finiteQuotientOfFreeOfRankEq _ ?_, Submodule.mkQ_surjective _⟩
  rw [(Submodule.equivMapOfInjective _ L.injective_subtype _).finrank_eq, Submodule.submoduleOf,
    Submodule.map_comap_subtype, Submodule.IsLattice.finrank_of_pi ℚ, Submodule.IsLattice.finrank_of_pi ℚ]

/-- PAPER. After Definition 33.4: `ker ψ` may be any sublattice of finite index. -/
theorem exists_isLevel [L.IsLattice ℚ] [M.IsLattice ℚ] (le : M ≤ L) : IsLevel (quot L M) ∧ kernel (quot L M) = M :=
  ⟨isLevel_quot, kernel_quot le⟩

/-- For `V = (ℤ/c)^r` the kernel of `ψ` is `cL`. -/
theorem IsLevel.kernel_eq [L.IsLattice ℚ] {c : ℕ} {ψ : L →ₗ[ℤ] (ι → ZMod c)} (h : IsLevel ψ) :
    kernel ψ = (c : ℤ) • L := by
  have := h.finite
  have multiples_le : (nsmulAddMonoidHom (α := L) c).range ≤ ψ.toAddMonoidHom.ker := by
    rintro _ ⟨x, rfl⟩
    ext i
    simp
  have index_ker : ψ.toAddMonoidHom.ker.index = Nat.card (ι → ZMod c) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 h.surj, AddSubgroup.card_top]
  have index_multiples : (nsmulAddMonoidHom (α := L) c).range.index = Nat.card (ι → ZMod c) := by
    rw [AddSubgroup.index_range_nsmul, Submodule.IsLattice.finrank_of_pi ℚ]
    simp [Nat.card_fun]
  have le_multiples : ψ.toAddMonoidHom.ker ≤ (nsmulAddMonoidHom (α := L) c).range := by
    rw [← AddSubgroup.relIndex_eq_one, ← mul_eq_right₀ (Nat.card_pos (α := ι → ZMod c)).ne']
    simpa only [index_ker, index_multiples] using AddSubgroup.relIndex_mul_index multiples_le
  ext y
  rw [mem_kernel, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨hy, zero⟩
    obtain ⟨x, hx⟩ := le_multiples (x := ⟨y, hy⟩) zero
    exact ⟨x, x.2, by simpa using congrArg Subtype.val hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L.smul_mem _ hx, multiples_le ⟨⟨x, hx⟩, Subtype.ext (by simp)⟩⟩

/-- PAPER. After Definition 33.4: for `V = (ℤ/c)^r` the map `ψ` induces an isomorphism `L/cL → V`. -/
theorem IsLevel.exists_equiv [L.IsLattice ℚ] {c : ℕ} {ψ : L →ₗ[ℤ] (ι → ZMod c)} (h : IsLevel ψ) :
    ∃ e : Cls L ((c : ℤ) • L) ≃ₗ[ℤ] (ι → ZMod c), ∀ x, e (quot L _ x) = ψ x := by
  have ker : ((c : ℤ) • L).submoduleOf L = LinearMap.ker ψ := by
    rw [← h.kernel_eq, kernel, Submodule.submoduleOf, Submodule.comap_map_eq_of_injective L.injective_subtype]
  exact ⟨Submodule.quotEquivOfEq _ _ ker ≪≫ₗ ψ.quotKerEquivOfSurjective h.surj, fun _ => rfl⟩

/-! ## Automorphisms of `V` that are induced by isometries -/

variable {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ} {Ω : EndStr ι} {Ω' : EndStr ι'}

section
variable {g g' : Matrix ι ι ℚ}

private theorem Induces.mul (i : Induces ψ g γ) (i' : Induces ψ g' γ') (mem : g' ∈ nn L L) :
    Induces ψ (g * g') (γ * γ') := by
  intro x x' image
  rw [i ⟨_, mem x x.2⟩ x' (by rw [image, mulVec_mulVec]), i' x _ rfl]
  rfl

private theorem Induces.act_kernel_le (i : Induces ψ g γ) (mem : g ∈ nn L L) : act g (kernel ψ) ≤ kernel ψ := by
  refine act_le_iff.2 fun x hx => ?_
  obtain ⟨hx, zero⟩ := mem_kernel.1 hx
  exact mem_kernel.2 ⟨mem x hx, by rw [i ⟨x, hx⟩ _ rfl, zero, map_zero]⟩

/-- `γ` is determined by the map that induces it. -/
theorem Induces.unique (hψ : IsLevel ψ) (i : Induces ψ g γ) (i' : Induces ψ g γ') (mem : g ∈ nn L L) : γ = γ' :=
  LinearEquiv.ext (hψ.surj.forall.2 fun x => (i x ⟨_, mem x x.2⟩ rfl).symm.trans (i' x _ rfl))

variable [DecidableEq ι]

private theorem Induces.one : Induces ψ 1 1 :=
  fun _ _ image => congrArg ψ (Subtype.ext (image.trans (one_mulVec _)))

private theorem Induces.inv (i : Induces ψ g γ) (inverse : g * g' = 1) : Induces ψ g' γ⁻¹ := by
  intro x x' image
  rw [i x' x (by rw [image, mulVec_mulVec, inverse, one_mulVec])]
  exact (γ.symm_apply_apply _).symm

/-- If `ψ g = ψ`, then `(g - 1) L ⊆ ker ψ ⊆ 4 L`, and `g = 1` by Proposition 2.1. -/
private theorem Induces.eq_one (hS : S.PosDef) [L.IsLattice ℚ] (h4 : kernel ψ ≤ (4 : ℤ) • L)
    (iso : IsIsometry S L S L g) (i : Induces ψ g 1) : g = 1 := by
  refine minkowski (L := L) hS iso.form fun y hy => h4 ?_
  have same_class : ψ ⟨g *ᵥ y, iso.mulVec_mem hy⟩ = ψ ⟨y, hy⟩ := i ⟨y, hy⟩ _ rfl
  rw [sub_mulVec, one_mulVec]
  exact mem_kernel.2 ⟨sub_mem (iso.mulVec_mem hy) hy, (map_sub ψ ..).trans (sub_eq_zero.2 same_class)⟩

end

/-- `ψ h = γ ψ` already gives `h ker ψ = ker ψ`. -/
theorem Induces.act_kernel [DecidableEq ι] {h : GL ι ℚ} (hh : h ∈ Orth S L) {γ : V ≃ₗ[ℤ] V} (i : Induces ψ h γ) :
    act (h : Matrix ι ι ℚ) (kernel ψ) = kernel ψ := by
  refine (i.act_kernel_le (mem_nn_of_mem_Orth hh)).antisymm ?_
  have inverse_le : act h⁻¹.1 (kernel ψ) ≤ kernel ψ :=
    (i.inv h.mul_inv).act_kernel_le (mem_nn_of_mem_Orth (inv_mem hh))
  calc kernel ψ = act h.1 (act h⁻¹.1 (kernel ψ)) := by rw [← act_mul, h.mul_inv, act_one]
    _ ≤ act h.1 (kernel ψ) := Submodule.map_mono inverse_le

/-- The group `{h̄ : h ∈ O(L, Ω), h ker ψ = ker ψ}` of Theorem 33.7 (c). -/
@[expose] def induced [DecidableEq ι] (S : Matrix ι ι ℚ) (Ω : EndStr ι) (ψ : L →ₗ[ℤ] V) : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {γ | ∃ h ∈ OrthE S L Ω, act (h : Matrix ι ι ℚ) (kernel ψ) = kernel ψ ∧ Induces ψ h γ}
  one_mem' := by exact ⟨1, one_mem _, act_one _, .one⟩
  mul_mem' := by
    rintro γ γ' ⟨h, hh, stable, i⟩ ⟨h', hh', stable', i'⟩
    refine ⟨h * h', mul_mem hh hh', ?_, i.mul i' (mem_nn_of_mem_Orth hh'.1)⟩
    rw [Units.val_mul, act_mul, stable', stable]
  inv_mem' := by
    rintro γ ⟨h, hh, -, i⟩
    exact ⟨h⁻¹, inv_mem hh, (i.inv h.mul_inv).act_kernel (inv_mem hh.1), i.inv h.mul_inv⟩

/-- An injective map of `L` onto `L'` as an isomorphism of groups. -/
private theorem exists_equiv {ι' : Type} {L' : Submodule ℤ (ι' → ℚ)} {g : Matrix ι' ι ℚ} (onto : act g L = L')
    (inj : Function.Injective (g *ᵥ ·)) : ∃ φ : L ≃ₗ[ℤ] L', ∀ x, (φ x : ι' → ℚ) = g *ᵥ x := by
  subst onto
  exact ⟨Submodule.equivMapOfInjective (g.mulVecLin.restrictScalars ℤ) inj L, fun _ => rfl⟩

section
variable [DecidableEq ι]

private theorem IsIsometry.exists_equiv [DecidableEq ι'] (hS : S.PosDef) [L'.IsLattice ℚ] {g : Matrix ι' ι ℚ}
    (iso : IsIsometry S L S' L' g) : ∃ φ : L ≃ₗ[ℤ] L', ∀ x, (φ x : ι' → ℚ) = g *ᵥ x := by
  obtain ⟨g₁, left_inv, -⟩ := iso.exists_inv hS
  have cancel (x) : g₁ *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, left_inv, one_mulVec]
  exact Pair.exists_equiv iso.onto (Function.LeftInverse.injective (g := (g₁ *ᵥ ·)) cancel)

/-- PAPER. Theorem 33.7 (c), first sentence: `h̄` exists and is determined by `h`. -/
theorem existsUnique_induces (hψ : IsLevel ψ) {h : GL ι ℚ} (hh : IsIsometry S L S L h)
    (hk : act (h : Matrix ι ι ℚ) (kernel ψ) = kernel ψ) : ∃! γ, Induces ψ h γ := by
  obtain ⟨φ, hφ⟩ := exists_equiv hh.onto (mulVec_injective_of_isUnit h.isUnit)
  have stable : (LinearMap.ker ψ).map φ.toLinearMap = LinearMap.ker ψ := by
    refine Submodule.map_injective_of_injective L.injective_subtype (Eq.trans ?_ hk)
    rw [act, kernel, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext hφ)
  let onQuotient := ψ.quotKerEquivOfSurjective hψ.surj
  refine existsUnique_of_exists_of_unique
    ⟨onQuotient.symm ≪≫ₗ Submodule.Quotient.equiv _ _ φ stable ≪≫ₗ onQuotient, fun x x' image => ?_⟩
    fun _ _ i i' => i.unique hψ i' (mem_nn_of_mem_Orth hh)
  obtain rfl : x' = φ x := Subtype.ext (image.trans (hφ x).symm)
  simp [onQuotient]

/-- PAPER. The same sentence of Theorem 33.7: `h ↦ h̄` is injective. -/
theorem Induces.inj (hS : S.PosDef) [L.IsLattice ℚ] (h4 : kernel ψ ≤ (4 : ℤ) • L) {h h' : GL ι ℚ}
    (hh : IsIsometry S L S L h) (hh' : IsIsometry S L S L h') {γ : V ≃ₗ[ℤ] V} (i : Induces ψ h γ)
    (i' : Induces ψ h' γ) : h = h' := by
  have trivial : Induces ψ (h'⁻¹ * h).1 1 := inv_mul_cancel γ ▸ (i'.inv h'.mul_inv).mul i (mem_nn_of_mem_Orth hh)
  have quotient : h'⁻¹ * h = 1 :=
    Units.ext (trivial.eq_one hS h4 (mul_mem (inv_mem (mem_Orth.2 hh')) (mem_Orth.2 hh)))
  exact (inv_mul_eq_one.1 quotient).symm

end

/-! ## Gram matrices and isomorphisms -/

private theorem gramOp_eq (ω : Matrix ι ι ℚ) (v : Fin r → ι → ℚ) : gramOp S ω v = (of v)ᵀᵀ * (S * ω) * (of v)ᵀ := by
  ext i j
  rw [gramOp, of_apply, bilin_apply, mulVec_mulVec, Matrix.mul_assoc]
  rfl

private theorem mul_of_eq_iff {ι' : Type} {B : Fin r → ι → ℚ} {B' : Fin r → ι' → ℚ} {g : Matrix ι' ι ℚ} :
    g * (of B)ᵀ = (of B')ᵀ ↔ ∀ i, g *ᵥ B i = B' i :=
  ⟨fun h i => funext fun j => congrFun₂ h j i, fun h => Matrix.ext fun j i => congrFun (h i) j⟩

/-- `ψ' g = ψ` if and only if `ψ(B) = ψ'(B')`. -/
private theorem classes_eq_iff [DecidableEq ι] [DecidableEq ι'] [L'.IsLattice ℚ] {B : Fin r → L} {B' : Fin r → L'}
    {g : Matrix ι' ι ℚ} (hB : IsBasis (vecs B) L ℚ) (hg : ∀ i, g *ᵥ B i = B' i) (hS : S.PosDef)
    (iso : IsIsometry S L S' L' g) : (fun i => ψ (B i)) = (fun i => ψ' (B' i)) ↔
    ∀ (x : L) (x' : L'), (x' : ι' → ℚ) = g *ᵥ x → ψ' x' = ψ x := by
  refine ⟨fun same x x' image => ?_, fun level => funext fun i => (level _ _ (hg i).symm).symm⟩
  obtain ⟨φ, hφ⟩ := iso.exists_equiv hS
  obtain ⟨b, rfl⟩ := hB.exists_basis
  obtain rfl : x' = φ x := Subtype.ext (image.trans (hφ x).symm)
  have on_basis (i) : ψ' (φ (b i)) = ψ (b i) := by
    rw [show φ (b i) = B' i from Subtype.ext ((hφ _).trans (hg i)), congrFun same i]
  exact LinearMap.congr_fun (b.ext (f₁ := ψ' ∘ₗ φ.toLinearMap) on_basis) x

section
variable [DecidableEq ι] [L.IsLattice ℚ] {B : Fin r → L} (hB : IsBasis (vecs B) L ℚ)
include hB

/-- The homomorphism `g` with `g B = B'`. -/
theorem existsUnique_map {ι' : Type} (B' : Fin r → ι' → ℚ) : ∃! g : Matrix ι' ι ℚ, ∀ i, g *ᵥ B i = B' i := by
  obtain ⟨E₁, left_inv, right_inv⟩ := hB.exists_inv
  refine ⟨(of B')ᵀ * E₁, mul_of_eq_iff.1 ?_, fun g hg => ?_⟩
  · rw [Matrix.mul_assoc, left_inv, Matrix.mul_one]
  · rw [← mul_of_eq_iff.2 hg, Matrix.mul_assoc, right_inv, Matrix.mul_one]

/-- A bilinear form is determined by its values on a basis. -/
private theorem conj_injective : Function.Injective fun X : Matrix ι ι ℚ => (of (vecs B))ᵀᵀ * X * (of (vecs B))ᵀ := by
  obtain ⟨E₁, -, right_inv⟩ := hB.exists_inv
  refine Function.LeftInverse.injective (g := (E₁ᵀ * · * E₁)) fun X => ?_
  calc E₁ᵀ * ((of (vecs B))ᵀᵀ * X * (of (vecs B))ᵀ) * E₁
      = ((of (vecs B))ᵀ * E₁)ᵀ * X * ((of (vecs B))ᵀ * E₁) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = X := by rw [right_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Proof of 33.6: an endomorphism `ω` is determined by the matrix `Gram_ω(B)`. -/
private theorem gramOp_injective (hS : S.PosDef) : Function.Injective (gramOp S · (vecs B)) := by
  intro X Y same
  simp only [gramOp_eq] at same
  exact hS.isUnit.mul_left_cancel (conj_injective hB same)

variable {B' : Fin r → L'} {g : Matrix ι' ι ℚ} (hg : ∀ i, g *ᵥ B i = B' i)
include hg

/-- Proofs of 3.5 and 33.6: the map `g` with `g B = B'` is an isometry if and only if `Gram(B) = Gram(B')`. -/
private theorem gram_eq_iff (hB' : IsBasis (vecs B') L' ℚ) :
    gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B') ↔ IsIsometry S L S' L' g := by
  have columns := mul_of_eq_iff.2 hg
  have onto : act g L = L' := by rw [← hB.act_std, ← act_mul, columns, hB'.act_std]
  have pull : gramOn S'.bilin (vecs B') = (of (vecs B))ᵀᵀ * (gᵀ * S' * g) * (of (vecs B))ᵀ := by
    refine (gramQ_eq S' (of (vecs B'))).trans ?_
    rw [← transpose_transpose (of (vecs B')), ← columns, transpose_transpose, transpose_mul g]
    simp only [Matrix.mul_assoc]
  rw [pull, show gramOn S.bilin (vecs B) = _ from gramQ_eq S (of (vecs B))]
  exact ⟨fun same => ⟨(conj_injective hB same).symm, onto⟩, fun iso => by rw [iso.form, transpose_transpose]⟩

/-- Proof of 33.6: the second entries of `Gram_Ω(B)` and `Gram_Ω'(B')` agree if and only if `g` respects `Ω`, `Ω'`. -/
private theorem gramSets_eq_iff [DecidableEq ι'] [L'.IsLattice ℚ] (hS : S.PosDef) (iso : IsIsometry S L S' L' g) :
    gramSets S Ω (vecs B) = gramSets S' Ω' (vecs B') ↔ Respects g Ω Ω' := by
  obtain ⟨g₁, left_inv, right_inv⟩ := iso.exists_inv hS
  have conj (ω' : Matrix ι' ι' ℚ) : gramOp S' ω' (vecs B') = gramOp S (g₁ * ω' * g) (vecs B) := by
    ext i j
    simp only [gramOp, of_apply, vecs, ← hg, ← iso.pair_eq, mulVec_mulVec, ← Matrix.mul_assoc, right_inv,
      Matrix.one_mul]
  have cancel (X : Matrix ι ι ℚ) : g₁ * (g * X) = X := by rw [← Matrix.mul_assoc, left_inv, Matrix.one_mul]
  have mul_injective : Function.Injective fun X : Matrix ι ι ℚ => g * X :=
    Function.LeftInverse.injective (g := (g₁ * ·)) cancel
  rw [gramSets, gramSets, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff, Respects]
  congr! with A A'
  calc A.image (gramOp S · (vecs B)) = A'.image (gramOp S' · (vecs B'))
      ↔ (gramOp S · (vecs B)) '' A = (gramOp S · (vecs B)) '' ((g₁ * · * g) '' A') := by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, funext conj, Set.image_image]
    _ ↔ (A : Set _) = (g₁ * · * g) '' A' := (gramOp_injective hB hS).image_injective.eq_iff
    _ ↔ (g * ·) '' A = (g * ·) '' ((g₁ * · * g) '' A') := mul_injective.image_injective.eq_iff.symm
    _ ↔ (g * ·) '' A = (· * g) '' A' := by
        simp only [Set.image_image, ← Matrix.mul_assoc, right_inv, Matrix.one_mul]

end

/-- PAPER. Section 1.2: two bases with the same Gram matrix are mapped to each other by an isometry. -/
theorem exists_isIsometry {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] {r : ℕ} {S : Matrix ι ι ℚ}
    {S' : Matrix ι' ι' ℚ} {L : Submodule ℤ (ι → ℚ)} {L' : Submodule ℤ (ι' → ℚ)} [L.IsLattice ℚ] {B : Fin r → L}
    {B' : Fin r → L'} (hB : IsBasis (vecs B) L ℚ) (hB' : IsBasis (vecs B') L' ℚ)
    (same : gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B')) : ∃ g, IsIsometry S L S' L' g ∧ ∀ i, g *ᵥ B i = B' i :=
  have ⟨g, hg, _⟩ := existsUnique_map hB (vecs B')
  ⟨g, (gram_eq_iff hB hg hB').1 same, hg⟩

/-- The entries of two bases agree if and only if the linear map between them is an isomorphism. This always holds
(`decides`); as a hypothesis it keeps Theorem 3.5 independent of Lemma 33.6. -/
@[expose] def Decides (S : Matrix ι ι ℚ) (Ω : EndStr ι) (ψ : L →ₗ[ℤ] V) (S' : Matrix ι' ι' ℚ) (Ω' : EndStr ι')
    (ψ' : L' →ₗ[ℤ] V) (r : ℕ) : Prop := ∀ ⦃B : Fin r → L⦄ ⦃B' : Fin r → L'⦄ ⦃g : Matrix ι' ι ℚ⦄,
  IsBasis (vecs B) L ℚ → IsBasis (vecs B') L' ℚ → (∀ i, g *ᵥ B i = B' i) →
    (((fun i => ψ (B i)) = (fun i => ψ' (B' i)) ∧ gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B') ∧
      gramSets S Ω (vecs B) = gramSets S' Ω' (vecs B')) ↔ IsIso S Ω ψ S' Ω' ψ' g)

/-- This holds for `Ω = ∅`. Proof of 3.5: the linear map that takes `B` to `B'` is an isometry if the Gram matrices
agree. -/
theorem decides_nil [DecidableEq ι] [DecidableEq ι'] (hS : S.PosDef) [L.IsLattice ℚ] [L'.IsLattice ℚ] :
    Decides S [] ψ S' [] ψ' r := fun _ _ _ hB hB' hg =>
  ⟨fun ⟨classes, grams, _⟩ =>
    have iso := (gram_eq_iff hB hg hB').1 grams
    ⟨iso, .nil, (classes_eq_iff hB hg hS iso).1 classes⟩,
  fun h => ⟨(classes_eq_iff hB hg hS h.isometry).2 h.level, (gram_eq_iff hB hg hB').2 h.isometry, rfl⟩⟩

/-- PAPER. Lemma 33.6. It is not used that `ψ`, `ψ'` are surjective and that `Ω`, `Ω'` have the same type: each side
implies the latter. -/
theorem complete [DecidableEq ι] [DecidableEq ι'] (hS : S.PosDef) [L.IsLattice ℚ] [L'.IsLattice ℚ] {B : Fin r → L}
    {B' : Fin r → L'} (hB : IsBasis (vecs B) L ℚ) (hB' : IsBasis (vecs B') L' ℚ) {g : Matrix ι' ι ℚ}
    (hg : ∀ i, g *ᵥ B i = B' i) :
    ((fun i => ψ (B i)) = (fun i => ψ' (B' i)) ∧ gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B') ∧
      gramSets S Ω (vecs B) = gramSets S' Ω' (vecs B')) ↔ IsIso S Ω ψ S' Ω' ψ' g := by
  constructor
  · rintro ⟨classes, grams, sets⟩
    have iso := (gram_eq_iff hB hg hB').1 grams
    exact ⟨iso, (gramSets_eq_iff hB hg hS iso).1 sets, (classes_eq_iff hB hg hS iso).1 classes⟩
  · rintro ⟨iso, respects, level⟩
    exact ⟨(classes_eq_iff hB hg hS iso).2 level, (gram_eq_iff hB hg hB').2 iso,
      (gramSets_eq_iff hB hg hS iso).2 respects⟩

section
variable [DecidableEq ι] [DecidableEq ι'] (hS : S.PosDef) [L.IsLattice ℚ] [L'.IsLattice ℚ]
include hS

/-- By Lemma 33.6. -/
theorem decides : Decides S Ω ψ S' Ω' ψ' r := fun _ _ _ hB hB' => complete hS hB hB'

omit hS [DecidableEq ι'] [L'.IsLattice ℚ] in
/-- Equal entries give an isomorphism that maps one basis to the other. -/
theorem Decides.exists_isIso (dec : Decides S Ω ψ S' Ω' ψ' r) {B : Fin r → L} {B' : Fin r → L'}
    (hB : IsBasis (vecs B) L ℚ) (hB' : IsBasis (vecs B') L' ℚ) (classes : (fun i => ψ (B i)) = fun i => ψ' (B' i))
    (grams : gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B'))
    (sets : gramSets S Ω (vecs B) = gramSets S' Ω' (vecs B')) :
    ∃ g, IsIso S Ω ψ S' Ω' ψ' g ∧ ∀ i, g *ᵥ B i = B' i :=
  have ⟨g, _, hg⟩ := exists_isIsometry hB hB' grams
  ⟨g, (dec hB hB' hg).1 ⟨classes, grams, sets⟩, hg⟩

/-- If `ker ψ ⊆ 4 L`, a basis is determined by its entries: the automorphism is `1` by Proposition 2.1. -/
theorem eq_of_entries (dec : Decides S Ω ψ S Ω ψ r) (h4 : kernel ψ ≤ (4 : ℤ) • L) {B B' : Fin r → L}
    (hB : IsBasis (vecs B) L ℚ) (hB' : IsBasis (vecs B') L ℚ) (classes : (fun i => ψ (B i)) = fun i => ψ (B' i))
    (grams : gramOn S.bilin (vecs B) = gramOn S.bilin (vecs B'))
    (sets : gramSets S Ω (vecs B) = gramSets S Ω (vecs B')) : B = B' := by
  obtain ⟨g, iso, bases⟩ := dec.exists_isIso hB hB' classes grams sets
  obtain rfl : g = 1 := Induces.eq_one hS h4 iso.isometry iso.level
  exact funext fun i => Subtype.ext (by simpa using bases i)

omit [L.IsLattice ℚ] in
/-- An isomorphism `g` induces a bijection `B ↦ g B` of the bases that preserves the entries. -/
theorem IsIso.exists_bases {g : Matrix ι' ι ℚ} (h : IsIso S Ω ψ S' Ω' ψ' g) (dec : Decides S Ω ψ S' Ω' ψ' r) :
    ∃ e : (Fin r → L) ≃ (Fin r → L'),
    (∀ B, IsBasis (vecs B) L ℚ ↔ IsBasis (vecs (e B)) L' ℚ) ∧ ∀ B, IsBasis (vecs B) L ℚ → (fun i => ψ (B i)) =
      (fun i => ψ' (e B i)) ∧ gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs (e B)) ∧
        gramSets S Ω (vecs B) = gramSets S' Ω' (vecs (e B)) := by
  obtain ⟨φ, hφ⟩ := h.isometry.exists_equiv hS
  have bases (B : Fin r → L) : IsBasis (vecs B) L ℚ ↔ IsBasis (vecs (φ.toLinearMap ∘ B)) L' ℚ := by
    rw [isBasis_iff, isBasis_iff, φ.toLinearMap.linearIndependent_iff φ.ker, Set.range_comp, ← Submodule.map_span,
      Submodule.map_eq_top_iff]
  exact ⟨.piCongrRight fun _ => φ.toEquiv, bases,
    fun B hB => (dec hB ((bases B).1 hB) fun i => (hφ _).symm).2 h⟩

/-- `(L, ψ) ≅ (L, γ ψ)` if and only if `γ = h̄` for some `h ∈ O(L, Ω)` with `h ker ψ = ker ψ`. -/
theorem exists_isIso_twist_iff : (∃ g, IsIso S Ω ψ S Ω (twist γ ψ) g) ↔ γ ∈ induced S Ω ψ := by
  rw [← inv_mem_iff]
  constructor
  · rintro ⟨g, iso⟩
    obtain ⟨g₁, left_inv, right_inv⟩ := iso.isometry.exists_inv hS
    let unit : GL ι ℚ := ⟨g, g₁, right_inv, left_inv⟩
    have induces : Induces ψ unit γ⁻¹ := fun x x' image => γ.eq_symm_apply.2 (iso.level x x' image)
    exact ⟨unit, ⟨iso.isometry, iso.respects⟩, induces.act_kernel iso.isometry, induces⟩
  · rintro ⟨g, ⟨isometry, respects⟩, -, induces⟩
    exact ⟨g, isometry, respects, fun x x' image => by simp [induces x x' image]⟩

end

/-! ## Class states -/

theorem stores_id {O : Set (Label V r ν)} : Stores (.id _) O id := ⟨Set.injOn_id O, fun _ _ _ => rfl⟩

/-- A finite set of basis states that is stable under `Aut V` is stored in a finite register. -/
theorem exists_stores {O : Set (Label V r ν)} (hO : O.Finite)
    (stable : ∀ (γ : V ≃ₗ[ℤ] V), ∀ l ∈ O, γ • l ∈ O) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : MulAction (V ≃ₗ[ℤ] V) Λ) (enc : Label V r ν → Λ),
      Stores (.id _) O enc := by
  classical
  let P : SubMulAction (V ≃ₗ[ℤ] V) (Label V r ν) := ⟨O, fun γ l => stable γ l⟩
  have : Fintype P := hO.fintype
  refine ⟨Option P, inferInstance, inferInstance, inferInstance, fun l => if hl : l ∈ O then some ⟨l, hl⟩ else none,
    fun l hl l' hl' same => ?_, fun γ l hl => ?_⟩
  · simpa [hl, hl'] using same
  · simp only [MonoidHom.id_apply, hl, stable γ l hl, dite_true]
    rfl

variable {s sStar : ℝ} {Λ : Type} {p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ}

theorem smul_mem_occurring {γ : V ≃ₗ[ℤ] V} {l : Label V r ν} :
    γ • l ∈ occurring V L S Ω sStar r ν ↔ l ∈ occurring V L S Ω sStar r ν := Iff.rfl

theorem label_mem_occurring {Y : Fin ν → L} (hY : Y ∈ tuples L S sStar ν) :
    label S Ω ψ (split r Y) ∈ occurring V L S Ω sStar r ν := ⟨Y, hY, rfl, rfl, rfl⟩

theorem finite_occurring {V : Type} (hS : S.PosDef) [L.IsLattice ℚ] [Finite V] :
    (occurring V L S Ω sStar r ν).Finite := by
  let state (a : Fin r → V) (Y : Fin ν → L) : Label V r ν :=
    ⟨a, gramOn S.bilin (vecs (split r Y).1), gramSets S Ω (vecs (split r Y).1), (split r Y).2⟩
  refine (Set.finite_univ.image2 state (finite_tuples (sStar := sStar) hS)).subset ?_
  rintro l ⟨Y, hY, gram, grams, hnf⟩
  exact ⟨l.cls, trivial, Y, hY, Label.ext rfl gram.symm grams.symm hnf.symm⟩

/-- The amplitude depends on `B` only through `Gram(B)`. -/
theorem amp_congr {ι' : Type} [Fintype ι'] {S' : Matrix ι' ι' ℚ} {L' : Submodule ℤ (ι' → ℚ)} {B : Fin r → L}
    {B' : Fin r → L'} (e : gramOn S.bilin (vecs B) = gramOn S'.bilin (vecs B')) (T : Matrix (Fin r) (Fin ν) ℤ) :
    amp S s sStar (B, T) = amp S' s sStar (B', T) := by
  have grams : gramOn S.bilin (vecs (comb B T)) = gramOn S'.bilin (vecs (comb B' T)) := by rw [gram_comb, gram_comb, e]
  have norm (j) : quad S (vecs (comb B T) j) = quad S' (vecs (comb B' T) j) := by
    simpa only [gramOn_apply, bilin_self] using congrFun₂ grams j j
  simp only [amp, len, norm, e]

private theorem amp_of_short (short : ∀ j, len S (vecs (comb p.1 p.2) j) ≤ sStar) :
    amp S s sStar p = ∏ j, √(exp (-π * (quad S (vecs (comb p.1 p.2) j) : ℚ) / s ^ 2)) := by
  rw [amp, ite_eq_left short, ← gram_comb]
  simp only [trace, diag_apply, gramOn, of_apply, bilin_self, ← exp_half, ← exp_sum, Rat.cast_sum, Finset.mul_sum]
  exact congrArg exp (Finset.sum_congr rfl fun _ _ => by ring)

private theorem short_of_amp_ne_zero (ne : amp S s sStar p ≠ 0) : ∀ j, len S (vecs (comb p.1 p.2) j) ≤ sStar :=
  by_contra fun long => ne (ite_eq_right long)

/-- A sum over the pairs `(B, T)` is a sum over the tuples `Y = B T` in `𝒴`, by Lemma 3.3. -/
private theorem finsum_pairs [L.IsLattice ℚ] (hr : Fintype.card ι = r) {A : Type} [AddCommMonoid A]
    (F : ℝ → (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ → A) (hF : ∀ p, F 0 p = 0) :
    ∑ᶠ p ∈ pairs L r ν, F (amp S s sStar p) p = ∑ᶠ Y ∈ tuples L S sStar ν,
      F (∏ j, √(exp (-π * (quad S (vecs Y j) : ℚ) / s ^ 2))) (split r Y) :=
  calc ∑ᶠ p ∈ pairs L r ν, F (amp S s sStar p) p
      = ∑ᶠ Y ∈ {Y | Spans Y}, F (amp S s sStar (split r Y)) (split r Y) :=
        finsum_mem_eq_of_bijOn _ (bijOn_comb hr) fun p hp => by rw [split_comb_of_mem hp]
    _ = ∑ᶠ Y ∈ tuples L S sStar ν, F (amp S s sStar (split r Y)) (split r Y) := by
        refine finsum_mem_inter_support_eq' _ _ _ fun Y ne => ⟨fun spans => ⟨spans, ?_⟩, And.left⟩
        have amp_ne : amp S s sStar (split r Y) ≠ 0 := fun zero => ne (by simp only [zero, hF])
        simpa only [(split_spec hr spans).2] using short_of_amp_ne_zero amp_ne
    _ = _ := by
        refine finsum_mem_congr rfl fun Y ⟨spans, short⟩ => ?_
        have comb_split := (split_spec hr spans).2
        rw [amp_of_short (by rwa [comb_split]), comb_split]

/-- The bijection `B ↦ g B` preserves the basis states and `f(B, T)`. -/
private theorem IsIso.classState_eq [DecidableEq ι] [DecidableEq ι'] (hS : S.PosDef) [L.IsLattice ℚ] [L'.IsLattice ℚ]
    [DecidableEq Λ] {g : Matrix ι' ι ℚ} (h : IsIso S Ω ψ S' Ω' ψ' g) (dec : Decides S Ω ψ S' Ω' ψ' r)
    (enc : Label V r ν → Λ) :
    classState S Ω s sStar ψ enc = classState S' Ω' s sStar ψ' enc := by
  obtain ⟨e, bases, entries⟩ := h.exists_bases hS dec
  have bij : Set.BijOn (fun p => (e p.1, p.2)) (pairs L r ν) (pairs L' r ν) :=
    (e.prodCongr (.refl _)).bijOn fun p => and_congr_left' (bases p.1).symm
  have same_label p (hp : p ∈ pairs L r ν) : label S Ω ψ p = label S' Ω' ψ' (e p.1, p.2) :=
    have ⟨classes, grams, sets⟩ := entries p.1 hp.1
    Label.ext classes grams sets rfl
  have same_amp p (hp : p ∈ pairs L r ν) : amp S s sStar p = amp S' s sStar (e p.1, p.2) :=
    amp_congr (entries p.1 hp.1).2.1 p.2
  have same_norm : classNorm L S s sStar r ν = classNorm L' S' s sStar r ν :=
    finsum_mem_eq_of_bijOn _ bij fun p hp => by rw [same_amp p hp]
  rw [classState, classState, same_norm]
  exact congrArg _ (finsum_mem_eq_of_bijOn _ bij fun p hp => by rw [same_amp p hp, same_label p hp])

private theorem inner_sum_ket [DecidableEq Λ] {A : Type} (P : Finset A) (a : A → ℝ) (e : A → Λ) (Ψ : Λ → ℂ) :
    inner (∑ p ∈ P, (a p : ℂ) • ket (e p)) Ψ = ∑ p ∈ P, a p * Ψ (e p) := by
  have single (p) (x) (ne : x ≠ e p) : star (((a p : ℂ) • ket (e p)) x) * Ψ x = 0 := by simp [ne]
  simp only [inner, Finset.sum_apply, star_sum, Finset.sum_mul]
  rw [finsum_sum_comm _ _ fun p _ => (Set.finite_singleton (e p)).subset fun x => not_imp_comm.1 (single p x)]
  exact Finset.sum_congr rfl fun p _ => (finsum_eq_single _ _ (single p)).trans (by simp)

namespace ClassData

variable (h : ClassData L S s sStar r ν)
include h

theorem tuples_nonempty : (tuples L S sStar ν).Nonempty := by
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {y | y ∈ L ∧ len S y ≤ sStar}
  have rank_le : Module.finrank ℚ (Submodule.span ℚ {y | y ∈ L ∧ len S y ≤ sStar}) ≤ ν :=
    calc _ ≤ Module.finrank ℚ (ι → ℚ) := Submodule.finrank_le _
      _ = r := by rw [Module.finrank_fintype_fun_eq_card, h.card]
      _ ≤ ν := h.le_ν
  let Y : Fin ν → L := Function.extend (Fin.castLE rank_le) (fun i => ⟨f i, (mem i).1⟩) 0
  have extends_f (i) : vecs Y (Fin.castLE rank_le i) = f i :=
    congrArg Subtype.val ((Fin.castLE_injective rank_le).extend_apply _ 0 i)
  refine ⟨Y, top_unique ?_, fun j => ?_⟩
  · refine (span.trans h.span).ge.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, extends_f i⟩
  · simp only [vecs, Y, Function.extend_def]
    split
    · exact (mem _).2
    · simpa [len, quad] using h.sStar_pos.le

/-- A finite register as in Theorem 33.7 exists: it stores the basis states that occur for `L` or for `L'`. -/
theorem exists_stores [Finite V] (h' : ClassData L' S' s sStar r ν) (Ω : EndStr ι) (Ω' : EndStr ι') :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : MulAction (V ≃ₗ[ℤ] V) Λ) (enc : Label V r ν → Λ),
      Stores (.id _) (occurring V L S Ω sStar r ν ∪ occurring V L' S' Ω' sStar r ν) enc :=
  have := h.lat
  have := h'.lat
  Pair.exists_stores ((finite_occurring h.posDef).union (finite_occurring h'.posDef)) fun _ _ => id

theorem finite : (tuples L S sStar ν).Finite :=
  have := h.lat
  finite_tuples h.posDef

/-- `𝒴` as a finite set. -/
private noncomputable def support : Finset (Fin ν → L) := h.finite.toFinset

private theorem mem_support {Y : Fin ν → L} : Y ∈ h.support ↔ Y ∈ tuples L S sStar ν := Set.Finite.mem_toFinset _

private theorem finsum_tuples {A : Type} [AddCommMonoid A] (F : (Fin ν → L) → A) :
    ∑ᶠ Y ∈ tuples L S sStar ν, F Y = ∑ Y ∈ h.support, F Y :=
  finsum_mem_eq_finite_toFinset_sum ..

theorem classNorm_eq_sum : classNorm L S s sStar r ν =
    ∑ᶠ Y ∈ tuples L S sStar ν, ∏ j, exp (-π * (quad S (vecs Y j) : ℚ) / s ^ 2) := by
  have := h.lat
  refine (finsum_pairs h.card (fun a _ => a ^ 2) (by simp)).trans ?_
  simp only [← Finset.prod_pow, sq_sqrt (exp_nonneg _)]

omit h in
/-- PAPER. After Definition 33.5: the sum has finitely many nonzero terms, and `Z > 0`. -/
theorem finite_support (h : ClassData L S s sStar r ν) :
    {p ∈ pairs L r ν | amp S s sStar p ≠ 0}.Finite ∧ 0 < classNorm L S s sStar r ν := by
  have := h.lat
  constructor
  · refine .of_finite_image (h.finite.subset ?_) ((bijOn_comb h.card).injOn.mono fun _ => And.left)
    rintro _ ⟨p, ⟨hp, ne⟩, rfl⟩
    exact ⟨(bijOn_comb h.card).mapsTo hp, short_of_amp_ne_zero ne⟩
  · rw [h.classNorm_eq_sum, h.finsum_tuples]
    exact Finset.sum_pos (fun _ _ => by positivity) (h.tuples_nonempty.imp fun _ => h.mem_support.2)

omit h in
/-- PAPER. After Definition 33.5: (3.1) holds with `L` in place of `J^♯`. -/
theorem classState_eq_sum (h : ClassData L S s sStar r ν) [DecidableEq Λ] (enc : Label V r ν → Λ) :
    classState S Ω s sStar ψ enc =
    ((√(classNorm L S s sStar r ν) : ℝ) : ℂ)⁻¹ • ∑ᶠ Y ∈ tuples L S sStar ν,
      ((∏ j, √(exp (-π * (quad S (vecs Y j) : ℚ) / s ^ 2)) : ℝ) : ℂ) • ket (enc (label S Ω ψ (split r Y))) :=
  have := h.lat
  congrArg _ (finsum_pairs h.card (fun a p => (a : ℂ) • ket (enc (label S Ω ψ p))) (by simp))

/-- The coefficient of the basis state of `Y ∈ 𝒴` in (3.1). -/
private noncomputable def coef (_h : ClassData L S s sStar r ν) (Y : Fin ν → L) : ℝ :=
  (√(classNorm L S s sStar r ν))⁻¹ * ∏ j, √(exp (-π * (quad S (vecs Y j) : ℚ) / s ^ 2))

private theorem sum_coef_sq : ∑ Y ∈ h.support, h.coef Y ^ 2 = 1 := by
  have norm_pos := h.finite_support.2
  simp only [coef, mul_pow, ← Finset.mul_sum, ← Finset.prod_pow, sq_sqrt (exp_nonneg _), inv_pow, sq_sqrt norm_pos.le]
  rw [← h.finsum_tuples, ← h.classNorm_eq_sum, inv_mul_cancel₀ norm_pos.ne']

private theorem classState_eq_sum_coef [DecidableEq Λ] (enc : Label V r ν → Λ) :
    classState S Ω s sStar ψ enc = ∑ Y ∈ h.support, (h.coef Y : ℂ) • ket (enc (label S Ω ψ (split r Y))) := by
  simp only [h.classState_eq_sum, h.finsum_tuples, Finset.smul_sum, smul_smul, coef, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]

variable [DecidableEq Λ] {enc : Label V r ν → Λ}

/-- The amplitudes of the other contents of the register vanish. -/
theorem classState_eq_zero {x : Λ} (hx : ∀ Y ∈ tuples L S sStar ν, enc (label S Ω ψ (split r Y)) ≠ x) :
    classState S Ω s sStar ψ enc x = 0 := by
  rw [h.classState_eq_sum_coef, Finset.sum_apply]
  exact Finset.sum_eq_zero fun Y hY => by simp [hx Y (h.mem_support.1 hY)]

/-- A larger register, in which `e x` stands for `x`, holds the same class state. -/
theorem classState_along {Λ' : Type} [DecidableEq Λ'] {enc' : Label V r ν → Λ'} {e : Λ → Λ'} (inj : e.Injective)
    (same : ∀ l ∈ occurring V L S Ω sStar r ν, enc' l = e (enc l)) :
    classState S Ω s sStar ψ enc' = Function.extend e (classState S Ω s sStar ψ enc) 0 := by
  funext x
  by_cases mem : ∃ y, e y = x
  · obtain ⟨y, rfl⟩ := mem
    simp only [inj.extend_apply, h.classState_eq_sum_coef, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Y hY => ?_
    simp [Pi.single_apply, same _ (label_mem_occurring (h.mem_support.1 hY)), inj.eq_iff]
  · rw [Function.extend_apply' _ _ _ mem]
    exact h.classState_eq_zero fun Y hY eq => mem ⟨_, (same _ (label_mem_occurring hY)).symm.trans eq⟩

/-! ## The argument that Theorems 3.5 and 33.7 have in common -/

variable {Γ : Type} [Group Γ] [MulAction Γ Λ] {ρ : Γ →* (V ≃ₗ[ℤ] V)}

/-- The group acts on the first entries of the basis states. -/
private theorem shift_classState (henc : Stores ρ (occurring V L S Ω sStar r ν) enc) (γ : Γ) :
    shift γ (classState S Ω s sStar ψ enc) = classState S Ω s sStar (twist (ρ γ) ψ) enc := by
  funext x
  simp only [shift, h.classState_eq_sum_coef, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, inv_smul_eq_iff]
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [← henc.smul γ _ (label_mem_occurring (h.mem_support.1 hY))]
  rfl

variable [DecidableEq ι]

/-- Distinct pairs `(B, T)` give distinct basis states. -/
private theorem injOn_label_of (dec : Decides S Ω ψ S Ω ψ r) (h4 : kernel ψ ≤ (4 : ℤ) • L) :
    (pairs L r ν).InjOn (label S Ω ψ) := fun _ hp _ hq same =>
  have := h.lat
  Prod.ext (eq_of_entries h.posDef dec h4 hp.1 hq.1 (congrArg Label.cls same) (congrArg Label.gram same)
    (congrArg Label.grams same)) (congrArg Label.hnf same)

omit [DecidableEq ι] in
/-- So distinct tuples in `𝒴` give distinct basis states, by Lemma 3.3. -/
theorem injOn_label_split (distinct : (pairs L r ν).InjOn (label S Ω ψ)) :
    (tuples L S sStar ν).InjOn fun Y => label S Ω ψ (split r Y) :=
  have := h.lat
  distinct.comp ((injOn_split h.card).mono fun _ => And.left) fun _ hY => (split_spec h.card hY.1).1

omit [DecidableEq ι] in
/-- The class state is a unit vector. -/
theorem inner_self (distinct : (pairs L r ν).InjOn (label S Ω ψ)) (henc : (occurring V L S Ω sStar r ν).InjOn enc) :
    inner (classState S Ω s sStar ψ enc) (classState S Ω s sStar ψ enc) = 1 := by
  have inj : (tuples L S sStar ν).InjOn fun Y => enc (label S Ω ψ (split r Y)) :=
    henc.comp (h.injOn_label_split distinct) fun _ => label_mem_occurring
  rw [h.classState_eq_sum_coef, inner_sum_ket, ← Complex.ofReal_one, ← h.sum_coef_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem Y hY fun Y' hY' ne => by
    simp [inj.ne (h.mem_support.1 hY) (h.mem_support.1 hY') ne.symm]]
  simp [sq]

/-- Without an isomorphism the class states have disjoint supports. -/
private theorem inner_eq_zero [DecidableEq ι'] (h' : ClassData L' S' s sStar r ν) (dec : Decides S Ω ψ S' Ω' ψ' r)
    (henc : (occurring V L S Ω sStar r ν ∪ occurring V L' S' Ω' sStar r ν).InjOn enc)
    (not_iso : ¬ ∃ g, IsIso S Ω ψ S' Ω' ψ' g) :
    inner (classState S Ω s sStar ψ enc) (classState S' Ω' s sStar ψ' enc) = 0 := by
  have := h.lat
  have := h'.lat
  rw [h.classState_eq_sum_coef, inner_sum_ket]
  refine Finset.sum_eq_zero fun Y hY => mul_eq_zero_of_right _ (h'.classState_eq_zero fun Y' hY' equal => ?_)
  replace hY := h.mem_support.1 hY
  have same := henc (.inl (label_mem_occurring hY)) (.inr (label_mem_occurring hY')) equal.symm
  exact not_iso ((dec.exists_isIso (split_spec h.card hY.1).1.1 (split_spec h'.card hY'.1).1.1
    (congrArg Label.cls same) (congrArg Label.gram same) (congrArg Label.grams same)).imp fun _ => And.left)

omit h [DecidableEq Λ] [DecidableEq ι] in
private theorem hides_of_inner [DecidableEq Λ] [Fintype Λ] {H : Subgroup Γ} {Θ : Λ → ℂ}
    (value : ∀ γ, (γ ∈ H → inner Θ (shift γ Θ) = 1) ∧ (γ ∉ H → inner Θ (shift γ Θ) = 0)) : Hides (permRep Γ Λ) H Θ := by
  have same (γ : Γ) : braket Θ ((permRep Γ Λ).act γ *ᵥ Θ) = inner Θ (shift γ Θ) := by
    rw [permRep, funMatrix_mulVec (inv_smul_smul γ) (smul_inv_smul γ)]
    exact (finsum_eq_sum_of_fintype _).symm
  exact ⟨fun γ => same γ ▸ (value γ).1, fun γ => same γ ▸ (value γ).2⟩

/-! ## Theorem 3.5, for every level structure whose kernel lies in `4 L` -/

/-- Theorem 3.5, first assertion. -/
theorem injOn_label_nil (h4 : kernel ψ ≤ (4 : ℤ) • L) : (pairs L r ν).InjOn (label S [] ψ) :=
  have := h.lat
  h.injOn_label_of (decides_nil h.posDef) h4

/-- Proof of 3.5: the induced automorphisms fix the class state, the others map it to an orthogonal vector. -/
theorem inner_shift_nil (henc : Stores ρ (occurring V L S [] sStar r ν) enc) (h4 : kernel ψ ≤ (4 : ℤ) • L) (γ : Γ) :
    let x := inner (classState S [] s sStar ψ enc) (shift γ (classState S [] s sStar ψ enc))
    (ρ γ ∈ induced S [] ψ → x = 1) ∧ (ρ γ ∉ induced S [] ψ → x = 0) := by
  have := h.lat
  rw [h.shift_classState henc, ← exists_isIso_twist_iff h.posDef]
  exact ⟨fun ⟨_, iso⟩ => iso.classState_eq h.posDef (decides_nil h.posDef) enc ▸
      h.inner_self (h.injOn_label_nil h4) henc.injOn,
    h.inner_eq_zero h (decides_nil h.posDef) (henc.injOn.mono (Set.union_self _).le)⟩

/-- The same in a finite register. -/
theorem hides_nil [Fintype Λ] (henc : Stores ρ (occurring V L S [] sStar r ν) enc) (h4 : kernel ψ ≤ (4 : ℤ) • L) :
    Hides (permRep Γ Λ) ((induced S [] ψ).comap ρ) (classState S [] s sStar ψ enc) :=
  hides_of_inner (h.inner_shift_nil henc h4)

/-! ## Theorem 33.7 -/

/-- Proof of 33.7 (a): by Lemma 33.6, distinct pairs `(B, T)` give distinct basis states. -/
theorem injOn_label (h4 : kernel ψ ≤ (4 : ℤ) • L) : (pairs L r ν).InjOn (label S Ω ψ) :=
  have := h.lat
  h.injOn_label_of (decides h.posDef) h4

omit [DecidableEq ι] h in
/-- PAPER. Theorem 33.7 (b), in any register and along any `ρ : Γ → Aut V`. -/
theorem equivariant (h : ClassData L S s sStar r ν) (henc : Stores ρ (occurring V L S Ω sStar r ν) enc) (γ : Γ) :
    shift γ (classState S Ω s sStar ψ enc) = classState S Ω s sStar (twist (ρ γ) ψ) enc :=
  h.shift_classState henc γ

omit h in
/-- PAPER. Theorem 33.7 (a), in any register; by Lemma 33.6. -/
theorem orthonormal (h : ClassData L S s sStar r ν) [DecidableEq ι'] (h' : ClassData L' S' s sStar r ν)
    (h4 : kernel ψ ≤ (4 : ℤ) • L) (h4' : kernel ψ' ≤ (4 : ℤ) • L')
    (henc : (occurring V L S Ω sStar r ν ∪ occurring V L' S' Ω' sStar r ν).InjOn enc) :
    let Θ := classState S Ω s sStar ψ enc
    let Θ' := classState S' Ω' s sStar ψ' enc
    inner Θ Θ = 1 ∧ inner Θ' Θ' = 1 ∧ ((∃ g, IsIso S Ω ψ S' Ω' ψ' g) → Θ = Θ') ∧
      ((¬ ∃ g, IsIso S Ω ψ S' Ω' ψ' g) → inner Θ Θ' = 0) :=
  have := h.lat
  have := h'.lat
  ⟨h.inner_self (h.injOn_label h4) (henc.mono Set.subset_union_left),
    h'.inner_self (h'.injOn_label h4') (henc.mono Set.subset_union_right),
    fun ⟨_, iso⟩ => iso.classState_eq h.posDef (decides h.posDef) enc, h.inner_eq_zero h' (decides h.posDef) henc⟩

variable (henc : Stores ρ (occurring V L S Ω sStar r ν) enc) (hψ : IsLevel ψ) (h4 : kernel ψ ≤ (4 : ℤ) • L)
include henc hψ h4

omit h henc hψ h4 in
/-- PAPER. Theorem 33.7 (c), second sentence, in any register and along any `ρ`. -/
theorem inner_shift (h : ClassData L S s sStar r ν) (henc : Stores ρ (occurring V L S Ω sStar r ν) enc)
    (hψ : IsLevel ψ) (h4 : kernel ψ ≤ (4 : ℤ) • L) (γ : Γ) :
    let x := inner (classState S Ω s sStar ψ enc) (shift γ (classState S Ω s sStar ψ enc))
    let induced := ∃ g : GL ι ℚ, (IsIsometry S L S L g ∧ Respects g.1 Ω Ω) ∧ act g.1 (kernel ψ) = kernel ψ ∧
      Induces ψ g (ρ γ)
    (induced → x = 1) ∧ (¬induced → x = 0) := by
  obtain ⟨unit, -, equal, orthogonal⟩ :=
    h.orthonormal h h4 ((hψ.twist (ρ γ)).2.1 ▸ h4) (henc.injOn.mono (Set.union_self _).le)
  have := h.lat
  have iso_iff := exists_isIso_twist_iff (Ω := Ω) (ψ := ψ) (γ := ρ γ) h.posDef
  rw [h.equivariant henc]
  exact ⟨fun mem => equal (iso_iff.2 mem) ▸ unit, fun notMem => orthogonal (mt iso_iff.1 notMem)⟩

/-- The same in a finite register. -/
theorem hides [Fintype Λ] : Hides (permRep Γ Λ) ((induced S Ω ψ).comap ρ) (classState S Ω s sStar ψ enc) :=
  hides_of_inner (h.inner_shift henc hψ h4)

end ClassData

/-- PAPER. Theorem 33.7 as printed: in the space with all basis states `|a, 𝗀, T⟩`, for `Aut V`. It is not used that `Ω`
and `Ω'` have the same type. -/
theorem classStates [DecidableEq ι] (h : ClassData L S s sStar r ν) (h' : ClassData L' S' s sStar r ν)
    (hψ : IsLevel ψ) (_hψ' : IsLevel ψ') (h4 : kernel ψ ≤ (4 : ℤ) • L) (h4' : kernel ψ' ≤ (4 : ℤ) • L') :
    let Θ := theta S Ω s sStar r ν ψ
    let Θ' := theta S' Ω' s sStar r ν ψ'
    (inner Θ Θ = 1 ∧ inner Θ' Θ' = 1 ∧ ((∃ g, IsIso S Ω ψ S' Ω' ψ' g) → Θ = Θ') ∧
      ((¬∃ g, IsIso S Ω ψ S' Ω' ψ' g) → inner Θ Θ' = 0)) ∧
    (∀ γ, shift γ Θ = theta S Ω s sStar r ν (twist γ ψ)) ∧ Stabilizer S Ω s sStar r ν ψ := by
  classical
  have := h.lat
  exact ⟨h.orthonormal h' h4 h4' (Set.injOn_id _), h.equivariant stores_id, fun _ => existsUnique_induces hψ,
    fun _ _ hh hh' _ => Induces.inj h.posDef h4 hh hh', induced S Ω ψ, fun _ => .rfl,
    fun γ => (h.inner_shift stores_id hψ h4 γ).1, fun γ => (h.inner_shift stores_id hψ h4 γ).2⟩

end QL.Pair
