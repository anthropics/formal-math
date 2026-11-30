/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.ClassState
public import QLStatement.P01.Side.Outline
public import QLStatement.P01.Lemmas.Groups.Examples
import QL.P01.Sieve.Group.Params
public import QL.Ket.Measure.L2
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Permutation
import QL.LinAlg.Positive.Factor
import QL.Num.Logs.Basic
import Mathlib.Algebra.Module.ZMod
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Form.Integer

/-! # Stabilizers of forms and of class states (Section 1.2, running text of Section 2, Remark 3.7)

As in `QL.P01.Sieve.Group.ClassState`, vectors of `J^♯` are given by their coordinates in the dual basis; so the bases
of `J^♯` are the elements of `GL_r(ℤ)`, whose columns are the members of the basis. -/

public section

namespace QL.Part1

open Matrix Sieve F2
open scoped InnerProductSpace

section Forms

/-! ## Minkowski's lemma for matrices of finite order -/

section Minkowski

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : GL ι ℤ}

theorem reduce_eq_one_iff {n : ℕ} : reduce ι n h = 1 ↔ ∃ X : Matrix ι ι ℤ, h.1 = 1 + n • X := by
  have entry (i j) : (reduce ι n h).1 i j = (1 : Matrix ι ι (ZMod n)) i j ↔
      (n : ℤ) ∣ h.1 i j - (1 : Matrix ι ι ℤ) i j := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm]
    simp [one_apply]
  simp only [Units.ext_iff, ← Matrix.ext_iff, Units.val_one, entry]
  refine ⟨fun dvd => ?_, fun ⟨X, hX⟩ i j => ⟨X i j, by simp [hX, -nsmul_eq_mul]⟩⟩
  choose X hX using dvd
  exact ⟨of X, fun i j => by simp [← hX]⟩

/-- PAPER. After Proposition 2.1: every `h ∈ GL_r(ℤ)` of finite order with `h ≡ 1` modulo `4` is the identity. -/
theorem eq_one_of_reduce_four {ι : Type} [Fintype ι] [DecidableEq ι] {h : GL ι ℤ} (fin : IsOfFinOrder h)
    (h4 : reduce ι 4 h = 1) : h = 1 := by
  obtain ⟨X, hX⟩ := reduce_eq_one_iff.1 h4
  obtain ⟨n, pos, order⟩ := ((Units.coeHom _).isOfFinOrder fin).exists_pow_eq_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  let A := ratM h.1
  have order : A ^ (n + 1) = 1 := by simpa only [map_pow, map_one] using! congrArg (Int.castRingHom ℚ).mapMatrix order
  have form : (∑ i ∈ Finset.range (n + 1), (A ^ i)ᴴ * A ^ i).PosDef := by
    rw [Finset.sum_range_succ', pow_zero, conjTranspose_one, Matrix.mul_one]
    exact .posSemidef_add (posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _) .one
  refine Units.ext (minkowski form ?_ fun y => ⟨X *ᵥ y, by rw [hX, add_sub_cancel_left, smul_mulVec]⟩)
  have shift : ∑ i ∈ Finset.range (n + 1), (A ^ (i + 1))ᴴ * A ^ (i + 1) =
      ∑ i ∈ Finset.range (n + 1), (A ^ i)ᴴ * A ^ i := by
    rw [Finset.sum_range_succ, order, Finset.sum_range_succ', pow_zero]
  rw [Finset.mul_sum, Finset.sum_mul, ← shift]
  exact Finset.sum_congr rfl fun i _ => by simp only [pow_succ, conjTranspose_mul, Matrix.mul_assoc]; rfl

/-- PAPER. After Proposition 2.3: every `h ∈ GL_r(ℤ)` of finite order with `h ≡ 1` modulo `2` has `h² = 1`. -/
theorem sq_eq_one_of_reduce_two {ι : Type} [Fintype ι] [DecidableEq ι] {h : GL ι ℤ} (fin : IsOfFinOrder h)
    (h2 : reduce ι 2 h = 1) : h ^ 2 = 1 := by
  obtain ⟨X, hX⟩ := reduce_eq_one_iff.1 h2
  refine eq_one_of_reduce_four fin.pow (reduce_eq_one_iff.2 ⟨X + X * X, ?_⟩)
  rw [Units.val_pow_eq_pow_val, hX]
  noncomm_ring

/-- PAPER. Remark 3.7, fourth sentence: every finite subgroup of `GL_r(ℤ)` is mapped injectively to `GL_r(ℤ/4)`. -/
theorem injOn_reduce_four {ι : Type} [Fintype ι] [DecidableEq ι] (K : Subgroup (GL ι ℤ)) [Finite K] :
    Set.InjOn (reduce ι 4) K := by
  intro a ha b hb same
  have fin : IsOfFinOrder (a⁻¹ * b) :=
    (K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨a⁻¹ * b, mul_mem (inv_mem ha) hb⟩ : K)) :)
  refine inv_mul_eq_one.1 (eq_one_of_reduce_four fin ?_)
  rw [map_mul, map_inv, same, inv_mul_cancel]

end Minkowski

/-! ## The map `U ↦ Uᵀ M U` and the stabilizer of `M` -/

variable {r : ℕ} {M : Matrix (Fin r) (Fin r) ℚ} {B U U' : GL (Fin r) ℤ}

theorem mem_formStab : U ∈ formStab M ↔ congrForm M U = M := Iff.rfl

theorem congrForm_mul_of_mem {S : GL (Fin r) ℤ} (hS : S ∈ formStab M) (U : GL (Fin r) ℤ) :
    congrForm M (S * U) = congrForm M U := by
  rw [congrForm_mul, hS]

theorem congrForm_eq_iff : congrForm M U' = congrForm M U ↔ U' * U⁻¹ ∈ formStab M := by
  refine ⟨fun same => ?_, fun mem => ?_⟩
  · rw [mem_formStab, congrForm_mul, same, ← congrForm_mul, mul_inv_cancel, (formStab M).one_mem]
  · rw [← congrForm_mul_of_mem mem U, inv_mul_cancel_right]

theorem posDef_congrForm (hM : M.PosDef) (U : GL (Fin r) ℤ) : (congrForm M U).PosDef :=
  hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U.isUnit.map (Int.castRingHom ℚ).mapMatrix))

/-- The fibers are finite, as the columns of `U` have the squared norms `N j j` for the form `M`. -/
theorem finite_fiber_congrForm (hM : M.PosDef) (N : Matrix (Fin r) (Fin r) ℚ) :
    {U : GL (Fin r) ℤ | congrForm M U = N}.Finite := by
  have diag (U : GL (Fin r) ℤ) (j) : congrForm M U j j = quad M (ratV (U.1ᵀ j)) := by
    rw [congrForm, Matrix.mul_assoc, quad_apply]
    rfl
  refine ((Set.Finite.pi' fun j => finite_quad_le (Matrix.posDef_map_ratCast_iff.2 hM) 0 (N j j)).preimage
    (transpose_injective.comp Units.val_injective).injOn).subset ?_
  rintro U rfl j
  simpa [diag, ← castVec_intCast (Rat.castHom ℝ)] using (quad_map (Rat.castHom ℝ) M (ratV (U.1ᵀ j))).le

theorem finite_formStab (hM : M.PosDef) : Finite (formStab M) := finite_fiber_congrForm hM M

/-- Equivalent forms have conjugate stabilizers. -/
private theorem formStab_congrForm : formStab (congrForm M B) = (formStab M).map (MulAut.conj B).symm := by
  refine Subgroup.ext fun U => .trans ?_ Subgroup.mem_map_equiv.symm
  rw [MulEquiv.symm_symm, MulAut.conj_apply, ← congrForm_eq_iff, congrForm_mul, mem_formStab]

/-! ## Gram matrices of bases of `J^♯` (Remark 3.7) -/

variable {G : Matrix (Fin r) (Fin r) ℤ}

variable (hG : Matrix.PosDef G)
include hG

/-- The isometries of `J^♯`, in the dual basis, are the transposes of the isometries of `J`. -/
theorem mem_formStab_inv : U ∈ formStab (ratM G)⁻¹ ↔ U.1ᵀ ∈ Orth G := by
  let := (hG.map_intCast : (ratM G).PosDef).isUnit.invertible
  rw [mem_formStab, mem_Orth, transpose_transpose, ← (Matrix.map_injective (Int.castRingHom ℚ).injective_int).eq_iff,
    Matrix.map_mul, Matrix.map_mul, congrForm]
  calc (ratM U.1)ᵀ * (ratM G)⁻¹ * ratM U.1 = (ratM G)⁻¹
      ↔ (ratM U.1)ᵀ * (ratM G)⁻¹ * (ratM U.1 * ratM G) = 1 := by
        rw [← Matrix.mul_assoc, ← (Matrix.mul_left_injective_of_invertible (ratM G)).eq_iff, inv_mul_of_invertible]
    _ ↔ ratM U.1 * ratM G * (ratM U.1)ᵀ * (ratM G)⁻¹ = 1 := by rw [mul_eq_one_comm, ← Matrix.mul_assoc]
    _ ↔ ratM U.1 * ratM G * ratM U.1ᵀ = ratM G := by
        rw [mul_inv_eq_iff_eq_mul_of_invertible, Matrix.one_mul]
        rfl

/-- `h ↦ (h⁻¹)ᵀ` is an isomorphism of `O(J^♯)` onto `O(J)`. -/
private theorem nonempty_formStab_equiv : Nonempty (formStab (ratM G)⁻¹ ≃* Orth G) := by
  let φ : formStab (ratM G)⁻¹ →* Orth G :=
    { toFun U := ⟨(U⁻¹).1.1ᵀ, (mem_formStab_inv hG).1 U⁻¹.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' U U' := Subtype.ext (by simp [← transpose_mul]) }
  refine ⟨.ofBijective φ ⟨fun U U' same => ?_, fun h => ?_⟩⟩
  · simpa using Units.ext (transpose_injective (congrArg Subtype.val same))
  · let h' : GL (Fin r) ℤ := .mk'' h.1ᵀ (by simpa using isUnit_det_of_mem_Orth hG h.2)
    exact ⟨⟨h', (mem_formStab_inv hG).2 h.2⟩⁻¹, Subtype.ext (transpose_transpose h.1)⟩

/-- The Gram matrix of a basis of `J^♯` is equivalent to `G⁻¹`. -/
private theorem exists_congrForm {B : Fin r → Pair.dualLat G} (hB : IsBasis (Pair.vecs B) (Pair.dualLat G) ℚ) :
    ∃ U, gramOn (ratM G).bilin (Pair.vecs B) = congrForm (ratM G)⁻¹ U := by
  obtain ⟨U, rfl⟩ : ∃ U, B = dualTuple hG U :=
    ⟨(of fun j => (dualVec hG).symm (B j))ᵀ, funext fun _ => (LinearEquiv.apply_symm_apply ..).symm⟩
  exact ⟨.mk'' U ((isBasis_dualTuple hG).1 hB), gram_dualTuple hG U⟩

omit hG

open Pair in
/-- PAPER. Remark 3.7, first sentence: for the Gram matrix `M` of a basis of `J^♯`, the fibers of `U ↦ Uᵀ M U` are the
right cosets of the stabilizer of `M`, a finite group isomorphic to `O(J)`; for `r ≥ 2` the group `GL_r(ℤ)` is
infinite. -/
theorem congrForm_hides {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) {B : Fin r → dualLat G}
    (hB : IsBasis (vecs B) (dualLat G) ℚ) :
    let M := gramOn (ratM G).bilin (vecs B)
    (∀ U, {U' | congrForm M U' = congrForm M U} = (· * U) '' formStab M) ∧ Finite (formStab M) ∧
    (∃ O : Submonoid (Matrix (Fin r) (Fin r) ℤ), (∀ h, h ∈ O ↔ hᵀ * G * h = G) ∧ Nonempty (formStab M ≃* O)) ∧
    (2 ≤ r → Infinite (GL (Fin r) ℤ)) := by
  obtain ⟨φ⟩ := nonempty_formStab_equiv hG
  obtain ⟨B, form⟩ := exists_congrForm hG hB
  have infinite_GL (hr : 2 ≤ r) : Infinite (GL (Fin r) ℤ) := by
    obtain ⟨i, j, ne⟩ := (Fin.nontrivial_iff_two_le.2 hr).exists_pair_ne
    have unit (c : ℤ) : IsUnit (transvection i j c).det := by simp [det_transvection_of_ne i j ne]
    refine .of_injective (fun c : ℤ => .mk'' (transvection i j c) (unit c)) fun c c' same => ?_
    have same_matrix : transvection i j c = transvection i j c' := congrArg Units.val same
    simpa [transvection] using congrFun₂ same_matrix i j
  rw [form]
  refine ⟨fun U => Set.ext fun U' => ⟨fun same => ?_, ?_⟩, finite_formStab (posDef_congrForm hG.map_intCast.inv B),
    ⟨Sieve.Orth G, fun _ => .rfl,
      ⟨((MulEquiv.subgroupCongr formStab_congrForm).trans (MulEquiv.subgroupMap ..).symm).trans φ⟩⟩, infinite_GL⟩
  · exact ⟨U' * U⁻¹, congrForm_eq_iff.1 same, inv_mul_cancel_right ..⟩
  · rintro ⟨S, hS, rfl⟩
    exact congrForm_mul_of_mem hS U

open Pair in
/-- PAPER. Remark 3.7, fourth sentence: the amplitude of the class state at the basis `B U` depends on `U` only through
`Uᵀ M U`, so the `U` with nonzero amplitude form a union of cosets of the stabilizer. -/
theorem amp_eq_of_congrForm_eq {r ν : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (s sStar : ℝ) (B : Fin r → dualLat G)
    (T : Matrix (Fin r) (Fin ν) ℤ) :
    let M := gramOn (ratM G).bilin (vecs B)
    let f (U : GL (Fin r) ℤ) := amp (ratM G) s sStar (comb B U.1, T)
    (∀ U U', congrForm M U = congrForm M U' → f U = f U') ∧ ∀ U, f U ≠ 0 → ∀ S ∈ formStab M, f (S * U) ≠ 0 := by
  intro M f
  have depends (U U') (same : congrForm M U = congrForm M U') : f U = f U' :=
    amp_congr ((gram_comb ..).trans (same.trans (gram_comb ..).symm)) T
  refine ⟨depends, fun U ne S hS => ?_⟩
  rwa [depends _ U (congrForm_mul_of_mem hS U)]

end Forms

/-! ## The Hilbert space with a given set of basis states -/

open Ket (L2)

namespace StateSpace

variable {X ι Γ A B : Type} [Group Γ] [MulAction Γ A]

open Classical in
/-- `|x⟩` -/
@[expose] noncomputable def ket (x : X) : L2 X := lp.single 2 x 1

variable (B) in
/-- The operator `Δ(g) |a, b⟩ = |g a, b⟩`. -/
@[expose] noncomputable def onFirst (g : Γ) : L2 (A × B) →ₗᵢ[ℂ] L2 (A × B) :=
  L2.perm ((MulAction.toPerm g).prodCongr (.refl B))

theorem onFirst_ket (g : Γ) (x : A × B) : onFirst B g (ket x) = ket (g • x.1, x.2) := by
  refine lp.ext (funext fun y => ?_)
  simp only [onFirst, L2.perm_apply, ket, lp.coeFn_single, Pi.single_apply]
  congr 1
  exact propext (Equiv.symm_apply_eq _)

theorem orthonormal_ket : Orthonormal ℂ (ket : X → L2 X) := by
  classical
  refine orthonormal_iff_ite.2 fun x y => ?_
  simp [ket, lp.inner_single_left, Pi.single_apply]

variable {e e' : ι → X} {c c' : ι → ℂ} {ψ ψ' : L2 X}

/-- A sum over distinct basis states converges in norm if and only if the amplitudes are square-summable. -/
theorem summable_iff (he : e.Injective) : Summable (fun i => c i • ket (e i)) ↔ Summable fun i => ‖c i‖ ^ 2 :=
  (orthonormal_ket.comp e he).orthogonalFamily.summable_iff_norm_sq_summable c

private theorem inner_ket (he : e.Injective) (h : HasSum (fun i => c i • ket (e i)) ψ) (i : ι) :
    ⟪ket (e i), ψ⟫_ℂ = c i := by
  classical
  have single : HasSum (fun j => if i = j then c j else 0) (if i = i then c i else 0) :=
    hasSum_single i fun j hj => ite_eq_right hj.symm
  refine (h.mapL (innerSL ℂ (ket (e i)))).unique ?_
  simpa [orthonormal_iff_ite.1 orthonormal_ket, he.eq_iff] using single

private theorem inner_eq_zero (h : HasSum (fun i => c i • ket (e i)) ψ) (h' : HasSum (fun i => c' i • ket (e' i)) ψ')
    (ne : ∀ i j, e i ≠ e' j) : ⟪ψ, ψ'⟫_ℂ = 0 := by
  have orth (i : ι) : ⟪ψ', ket (e i)⟫_ℂ = 0 := by
    refine inner_eq_zero_symm.1 ((h'.mapL (innerSL ℂ (ket (e i)))).unique ?_)
    simp [orthonormal_ket.inner_eq_zero (ne _ _)]
  refine inner_eq_zero_symm.1 ((h.mapL (innerSL ℂ ψ')).unique ?_)
  simp [orth]

private theorem hasSum_onFirst {e : ι → A × B} {ψ : L2 (A × B)} (h : HasSum (fun i => c i • ket (e i)) ψ)
    (g : Γ) : HasSum (fun i => c i • ket (g • (e i).1, (e i).2)) (onFirst B g ψ) := by
  simpa [onFirst_ket] using h.mapL (onFirst B g).toContinuousLinearMap

end StateSpace

open StateSpace

/-! ## Section 1.2, Class states

They are treated for every lattice `L` with a level structure `ψ`; the text has `L = J^♯` and `ψ = level hG κ`, where
`induced` consists of the automorphisms that isometries of `J` induce (`mem_induced_level`) and `ker ψ ⊆ 4 L` for
`κ ≥ 2` (`kernel_level_le`). -/

section
open Pair
open scoped Pointwise

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] {r : ℕ} (S : Matrix ι ι ℚ) {L : Submodule ℤ (ι → ℚ)}
  (ψ : L →ₗ[ℤ] V) (f : Matrix (Fin r) (Fin r) ℚ → ℂ)

/-- The bases of `L`. -/
abbrev Bases (L : Submodule ℤ (ι → ℚ)) (r : ℕ) : Type := {B : Fin r → L // IsBasis (vecs B) L ℚ}

/-- `(B mod 2^κ J, Gram(B))` -/
@[expose] def basisLabel (B : Bases L r) : (Fin r → V) × Matrix (Fin r) (Fin r) ℚ :=
  (fun i => ψ (B.1 i), gramOn S.bilin (vecs B.1))

/-- The class state `Θ = ∑_B f(Gram(B)) |B mod 2^κ J, Gram(B)⟩` of Section 1.2. -/
@[expose] noncomputable def classVector : L2 ((Fin r → V) × Matrix (Fin r) (Fin r) ℚ) :=
  ∑' B : Bases L r, f (gramOn S.bilin (vecs B.1)) • ket (basisLabel S ψ B)

/-- The sum that defines `Θ` converges in norm. -/
@[expose] def Converges : Prop := Summable fun B : Bases L r => f (gramOn S.bilin (vecs B.1)) • ket (basisLabel S ψ B)

variable {S ψ f} (hS : S.PosDef) [L.IsLattice ℚ]
include hS

/-- Section 1.2: for `κ ≥ 2` a basis of `J^♯` is determined by its Gram matrix and its class modulo `2^κ J`. -/
theorem basisLabel_injective (h4 : kernel ψ ≤ (4 : ℤ) • L) : (basisLabel S ψ (r := r)).Injective := fun B B' same =>
  Subtype.ext (eq_of_entries hS (decides_nil hS) h4 B.2 B'.2 (Prod.mk.inj same).1 (Prod.mk.inj same).2
    (by simp [gramSets]))

omit [DecidableEq ι] in
/-- Section 1.2: the sum converges for every `f` of finite support. -/
theorem converges_of_finite (hf : (Function.support f).Finite) : Converges S ψ f := by
  have finite : ((fun B : Bases L r => gramOn S.bilin (vecs B.1)) ⁻¹' Function.support f).Finite :=
    hf.preimage' fun M _ =>
    ((Set.Finite.pi' fun i => finite_short hS L (M i i)).preimage (f := fun B : Bases L r => vecs B.1)
      fun _ _ _ _ same => Subtype.ext (funext fun i => Subtype.ext (congrFun same i))).subset
      fun B hB i => ⟨(B.1 i).2, Rat.cast_le.2 ((gramOn_apply ..).ge.trans (congrFun₂ hB i i).le)⟩
  exact summable_of_hasFiniteSupport (finite.subset fun B hB => left_ne_zero_of_smul hB)

variable (hf : Converges S ψ f) {γ : V ≃ₗ[ℤ] V}
include hf

/-- Section 1.2: an automorphism of `J^♯ / 2^κ J` that is induced by an isometry of `J` fixes `Θ`, … -/
theorem fixes_of_induces (hγ : γ ∈ induced S [] ψ) :
    onFirst _ γ (classVector S ψ f) = classVector S ψ f := by
  obtain ⟨g, iso⟩ := (exists_isIso_twist_iff hS).2 hγ
  obtain ⟨e, bases, entries⟩ := iso.exists_bases hS (decides_nil (r := r) hS)
  refine ((e.subtypeEquiv bases).hasSum_iff.2 (hasSum_onFirst hf.hasSum γ)).unique (hf.hasSum.congr_fun fun B => ?_)
  obtain ⟨classes, grams, -⟩ := entries B.1 B.2
  simp only [basisLabel, classes, grams]
  rfl

/-- … and every other automorphism maps `Θ` to a vector that is orthogonal to `Θ`. -/
theorem inner_eq_zero_of_not_induces (hγ : γ ∉ induced S [] ψ) :
    ⟪classVector S ψ f, onFirst _ γ (classVector S ψ f)⟫_ℂ = 0 :=
  inner_eq_zero hf.hasSum (hasSum_onFirst hf.hasSum γ) fun B B' same => hγ ((exists_isIso_twist_iff hS).1
    (((decides_nil hS).exists_isIso B.2 B'.2 (Prod.mk.inj same).1 (Prod.mk.inj same).2
      (by simp [gramSets])).imp fun _ => And.left))

/-- Section 1.2: for every `f ≠ 0` for which the sum converges in norm, the stabilizer of `Θ` consists of the
automorphisms that are induced by isometries of `J`. -/
theorem fixes_iff_induces (h4 : kernel ψ ≤ (4 : ℤ) • L) (h0 : ∃ B : Bases L r, f (gramOn S.bilin (vecs B.1)) ≠ 0) :
    onFirst _ γ (classVector S ψ f) = classVector S ψ f ↔ γ ∈ induced S [] ψ := by
  refine ⟨fun fixes => by_contra fun hγ => ?_, fixes_of_induces hS hf⟩
  obtain ⟨B, hB⟩ := h0
  have zero : classVector S ψ f = 0 :=
    inner_self_eq_zero.1 (by simpa only [fixes] using inner_eq_zero_of_not_induces hS hf hγ)
  exact hB ((inner_ket (basisLabel_injective hS h4) hf.hasSum B).symm.trans
    (inner_eq_zero_of_right _ (norm_eq_zero.2 zero)))

end

variable {r k κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

open scoped Pointwise in
/-- PAPER. Section 1.2: for `u` of norm one the reflection `y ↦ y - 2 b(y, u) u` is an isometry `h` of `J` with
`(h - 1) J^♯ ⊆ 2J`. -/
theorem reflection_mem (hG : Matrix.PosDef G) {u : Fin r → ℤ} (hu : quad G u = 1) : ∃ h, hᵀ * G * h = G ∧
    (∀ y ∈ Pair.dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ∧
    ∀ y, h *ᵥ y = y - (2 * G.bilin y u) • u := by
  obtain ⟨isometry, fixes⟩ := (bijOn_one_sub hG).mapsTo (vecMulVec_mul_mem_atoms hG hu).1
  refine ⟨_, isometry, fixesModTwo_iff.2 fixes, fun y => ?_⟩
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mul_mulVec hG, mul_smul, two_smul, two_smul]

open scoped Pointwise in
/-- PAPER. Section 1.2: these isometries form an elementary abelian `2`-group, by Proposition 2.3. -/
theorem fixing_elementary (hG : Matrix.PosDef G) : ∃ F : Subgroup (Matrix (Fin r) (Fin r) ℤ)ˣ,
    (∀ h, h ∈ F ↔ h.1ᵀ * G * h.1 = G ∧ ∀ y ∈ Pair.dualLat G, (ratM h.1 - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ∧
    Finite F ∧ ∀ h : F, h * h = 1 ∧ ∀ h', h * h' = h' * h := by
  have projection (h : fixing hG) : ∃ p ∈ BB G, 1 - 2 • p = h.1.1 :=
    (bijOn_one_sub hG).surjOn ⟨h.2.1, fixesModTwo_iff.1 h.2.2⟩
  choose p mem eq using projection
  have square (h : fixing hG) : h * h = 1 := Subtype.ext <| Units.ext <| by
    have idem : p h * p h = p h := (mem h).1
    change h.1.1 * h.1.1 = 1
    rw [← eq]
    linear_combination (norm := noncomm_ring) 4 • idem
  refine ⟨fixing hG, fun _ => .rfl, ?_, fun h => ⟨square h, fun h' => ?_⟩⟩
  · refine (signs_boolean hG).finite.to_subtype.of_injective (fun h => ⟨p h, mem h⟩) fun h h' same => ?_
    exact Subtype.ext (Units.ext (by rw [← eq, ← eq, Subtype.mk.inj same]))
  · rw [← inv_eq_of_mul_eq_one_right (square (h * h')), _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (square h),
      inv_eq_of_mul_eq_one_right (square h')]

/-- If `G` is invertible over `ℤ`, the classes are the vectors modulo `2^κ`. -/
private theorem exists_cls_equiv {G' : Matrix (Fin r) (Fin r) ℤ} (inv : G * G' = 1) :
    ∃ e : Cls G κ ≃ₗ[ℤ] Fin r → ZMod (2 ^ κ), ∀ y, e (Submodule.Quotient.mk y) = fun i => (y i : ZMod (2 ^ κ)) := by
  let π : (Fin r → ℤ) →ₗ[ℤ] Fin r → ZMod (2 ^ κ) := (Int.castAddHom _).toIntLinearMap.compLeft _
  have mem_ker (y) : y ∈ LinearMap.ker π ↔ ∀ i, (2 : ℤ) ^ κ ∣ y i := by
    simp [π, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ker : LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin = LinearMap.ker π := by
    refine Submodule.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨v, rfl⟩
      exact (mem_ker _).2 fun i => ⟨(G *ᵥ v) i, congrFun (smul_mulVec ((2 : ℤ) ^ κ) G v) i⟩
    · choose v hv using (mem_ker y).1 hy
      refine ⟨G' *ᵥ v, ?_⟩
      rw [mulVecLin_apply, smul_mulVec, mulVec_mulVec, inv, one_mulVec]
      exact (funext hv).symm
  have onto : Function.Surjective π := fun z => ⟨fun i => (z i).cast, funext fun i => ZMod.intCast_zmod_cast _⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (π.quotKerEquivOfSurjective onto), fun _ => rfl⟩

/-- PAPER. Section 1.2: for unimodular `J` the group of automorphisms of `J^♯ / 2^κ J` is `GL_r(ℤ/2^κ)`, … -/
theorem exists_mulEquiv_aut (hG : Matrix.PosDef G) (uni : Pair.dualLat G = ℤ^r) :
    ∃ φ : GL (Fin r) (ZMod (2 ^ κ)) ≃* (Classes G κ ≃ₗ[ℤ] Classes G κ),
      ∀ A (U : Matrix (Fin r) (Fin r) ℤ), U.map Int.cast = A.1 →
        ∀ y, φ A (Submodule.Quotient.mk y) = Submodule.Quotient.mk (U *ᵥ y) := by
  have one : (1 : Matrix (Fin r) (Fin r) ℤ) ∈ nn G := fun y hy => by simpa [← uni] using hy
  obtain ⟨G', inv⟩ := (mem_nn hG).1 one
  obtain ⟨e, he⟩ := exists_cls_equiv (κ := κ) (mul_eq_one_comm.1 inv.symm)
  let ρ : ((Fin r → ZMod (2 ^ κ)) ≃ₗ[ZMod (2 ^ κ)] Fin r → ZMod (2 ^ κ)) ≃* Aut G κ :=
    { toFun A := e ≪≫ₗ A.toAddEquiv.toIntLinearEquiv ≪≫ₗ e.symm
      invFun g := { (e.symm ≪≫ₗ g ≪≫ₗ e).toAddEquiv with map_smul' := ZMod.map_smul (e.symm ≪≫ₗ g ≪≫ₗ e) }
      left_inv A := by ext; simp
      right_inv g := by ext; simp
      map_mul' A B := by ext; simp }
  refine ⟨(GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)).trans ρ,
    fun A U hU y => e.symm_apply_eq.2 ?_⟩
  change A.1 *ᵥ e (Submodule.Quotient.mk y) = _
  rw [he, he, ← hU]
  exact funext fun i => ((Int.castRingHom _).map_mulVec U y i).symm

/-- PAPER. Section 1.2: … which contains the symmetric group `S_r`. -/
theorem perm_injective (hκ : 1 ≤ κ) : Function.Injective
    (permMatrixHom.toHomUnits : Equiv.Perm (Fin r) →* GL (Fin r) (ZMod (2 ^ κ))) := by
  have : Fact (1 < 2 ^ κ) := ⟨Nat.one_lt_two_pow (by omega)⟩
  refine (injective_iff_map_eq_one _).2 fun σ h => inv_eq_one.1 (Equiv.ext fun i => ?_)
  have matrix_eq : σ⁻¹.permMatrix (ZMod (2 ^ κ)) = 1 := congrArg Units.val h
  simpa [PEquiv.toMatrix_apply] using congrFun₂ matrix_eq i i

/-! ## Section 1.2, The hidden subgroup -/

section
open Pair (dualLat)
open scoped Pointwise

private theorem induces_toAut (hG : Matrix.PosDef G) (x : Matrix (Fin r) (Fin r) ℤ) :
    Pair.Induces (level hG (k + 1)) (ratM (1 + 2 • (x * G))) (toAut G k (.ofInt G k x)) :=
  (induces_level_iff hG).2 fun _ _ => ofInt_smul_of_eq hG

private theorem one_add_mem (hG : Matrix.PosDef G) (x : Matrix (Fin r) (Fin r) ℤ) :
    ratM (1 + 2 • (x * G)) ∈ Pair.nn (dualLat G) (dualLat G) := fun y hy => by
  rw [ratM, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), add_mulVec, one_mulVec,
    ← smul_mul_assoc]
  exact add_mem hy (Pair.std_le_sharp ((mem_nn hG).2 ⟨2 • x, rfl⟩ y hy))

private theorem eq_toAut (hG : Matrix.PosDef G) {x : Matrix (Fin r) (Fin r) ℤ} {g : Aut G (k + 1)}
    (h : Pair.Induces (level hG (k + 1)) (ratM (1 + 2 • (x * G))) g) : toAut G k (.ofInt G k x) = g :=
  (induces_toAut hG x).unique (isLevel_level hG) h (one_add_mem hG x)

/-- Section 1.2: `Γ` is the group of the automorphisms `1 + 2X` with `X J^♯ ⊆ J`, a `2`-group … -/
theorem toAut_spec (hG : Matrix.PosDef G) : (toAut G k : Gamma G k → _).Injective ∧
    (∀ g, g ∈ (toAut G k).range ↔ ∃ X ∈ nn G, Pair.Induces (level hG (k + 1)) (ratM (1 + 2 • X)) g) ∧
    IsPGroup 2 (Gamma G k) := by
  refine ⟨fun x y same => ?_, fun g => ⟨?_, fun ⟨X, hX, lift⟩ => ?_⟩, .of_card card_gamma⟩
  · exact (Gamma.faithful hG).eq_of_smul_eq_smul (LinearEquiv.congr_fun same)
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_nn hG).2 ⟨x.lift, rfl⟩, by simpa only [Gamma.ofInt_lift] using induces_toAut (k := k) hG x.lift⟩
  · obtain ⟨x, rfl⟩ := (mem_nn hG).1 hX
    exact ⟨_, eq_toAut hG lift⟩

/-- … with the central series `Γ = Γ_0 ⊃ Γ_1 ⊃ ⋯ ⊃ Γ_(κ-1) = 1`, `Γ_i / Γ_(i+1) ≅ 𝔽₂^(r²)`. -/
theorem central_series (hr : 1 ≤ r) : Subgroup.IsDescendingCentralSeries (Gamma.layer G k) ∧ Gamma.layer G k k = ⊥ ∧
    ∀ i < k, Gamma.layer G k (i + 1) < Gamma.layer G k i ∧ Nonempty
      (Gamma.layer G k i ⧸ (Gamma.layer G k (i + 1)).subgroupOf (Gamma.layer G k i) ≃* Multiplicative (V (r * r))) := by
  refine ⟨⟨Gamma.layer_zero, fun x n hx g => ?_⟩, Gamma.layer_self, fun i hi => ⟨?_, ?_⟩⟩
  · simpa [commutatorElement_def, mul_assoc] using Gamma.commutator_mem_layer (inv_mem hx) g⁻¹
  · refine (Gamma.layer_anti i.le_succ).lt_of_ne fun same => ?_
    have digits : (0 : V (r * r)) = 1 :=
      (Gamma.digit_inj (G := G) hi).1 (by simpa [same] using Gamma.digit_mem_layer 1)
    exact zero_ne_one (congrFun digits ⟨0, Nat.mul_pos hr hr⟩)
  · obtain ⟨φ, -⟩ := exists_layer_equiv (G := G) hi
    exact ⟨φ.symm⟩

variable (hG : Matrix.PosDef G)

omit hG in
private theorem induces_iff (hG : Matrix.PosDef G) {h : Matrix (Fin r) (Fin r) ℤ} (hh : h ∈ Orth G) {g : Gamma G k} :
    (∀ y ∈ dualLat G, ratM (h - 1 - 2 • (g.lift * G)) *ᵥ y ∈ (2 : ℤ) ^ (k + 1) • ℤ^r) ↔
      Pair.Induces (level hG (k + 1)) (ratM h) (toAut G k g) := by
  have own := g.ofInt_lift ▸ induces_toAut (k := k) hG g.lift
  have same (y y' : dualLat G) (e : y' = ratM h *ᵥ y.1) :
      ratM (h - 1 - 2 • (g.lift * G)) *ᵥ y.1 ∈ (2 : ℤ) ^ (k + 1) • ℤ^r ↔
        level hG (k + 1) y' = toAut G k g (level hG (k + 1) y) := by
    rw [← own y ⟨_, one_add_mem hG _ y y.2⟩ rfl, ← sub_eq_zero, ← map_sub, ← kernel_level hG, Pair.mem_kernel, sub_sub,
      ratM, Matrix.map_sub _ (map_sub _), sub_mulVec, ← e]
    exact ⟨fun ⟨_, zero⟩ => zero, fun zero => ⟨_, zero⟩⟩
  exact ⟨fun H y y' e => (same y y' e).1 (H y y.2), fun H y hy =>
    (same ⟨y, hy⟩ ⟨_, (((isIsometry_ratM hG).2 hh).sharp hG.map_intCast).mulVec_mem hy⟩ rfl).2 (H _ _ rfl)⟩

omit hG in
/-- PAPER. Proof of Lemma 2.5 (d): for the action `ρ` of `Γ`, an isometry `h` induces `ρ g` if and only if
`(h - 1 - 2X) J^♯ ⊆ 2^κ J`. -/
theorem inducedBy_iff {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)
    (ρ : Gamma G k →* Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1))
    (acts : ∀ x, InducedBy (ρ (.ofInt G k x)) (1 + 2 • (x * G))) {h : Matrix (Fin r) (Fin r) ℤ}
    (isometry : hᵀ * G * h = G) (g : Gamma G k) : InducedBy (ρ g) h ↔
      ∀ y ∈ dualLat G, ratM (h - 1 - 2 • (g.lift * G)) *ᵥ y ∈ (2 : ℤ) ^ (k + 1) • ℤ^r := by
  have same : toAut G k g = ρ g := g.ofInt_lift ▸ eq_toAut hG ((induces_level_iff hG).2 (acts _))
  rw [induces_iff hG isometry, induces_level_iff, same]
  rfl

omit hG in
/-- PAPER. Section 1.2: `H` consists of the automorphisms `γ = 1 + 2X` that are induced by the isometries `h` with
`(h - 1) J^♯ ⊆ 2J`. -/
theorem mem_signs_iff {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (x : Matrix (Fin r) (Fin r) ℤ)
    (γ : Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1)) (acts : InducedBy γ (1 + 2 • (x * G))) :
    Gamma.ofInt G k x ∈ Gamma.signs G k ↔ ∃ h, hᵀ * G * h = G ∧
      (∀ y ∈ dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ∧ InducedBy γ h := by
  obtain rfl := eq_toAut hG ((induces_level_iff hG).2 acts)
  refine ⟨?_, fun ⟨h, isometry, _, lift⟩ => (mem_hidden_iff_ofDual hG).2 ⟨h, isometry, lift⟩⟩
  rintro ⟨y, hy, same⟩
  obtain ⟨isometry, fixes⟩ := (bijOn_one_sub hG).mapsTo hy
  exact ⟨_, isometry, fixesModTwo_iff.2 fixes, (induces_level_iff hG).1 (by simpa [same] using induces_toAut hG y)⟩

omit hG in
/-- PAPER. P01 Overview, «Informal outline of the methods»: the reflection `h` in a vector `u` of norm one of `J` has
`(h - 1) J^♯ ⊆ 2J` and induces an element `γ = 1 + 2X` of `H`. -/
theorem reflection_induces {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (k : ℕ) {u : Fin r → ℤ}
    (hu : quad G u = 1) : ∃ h, (∀ y, h *ᵥ y = y - (2 * G.bilin y u) • u) ∧ hᵀ * G * h = G ∧
      (∀ y ∈ dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ∧
      ∃ x, ∃ γ : Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1),
        Gamma.ofInt G k x ∈ Gamma.signs G k ∧ InducedBy γ (1 + 2 • (x * G)) ∧ InducedBy γ h := by
  obtain ⟨h, isometry, fixes, formula⟩ := reflection_mem hG hu
  obtain ⟨X, hX, e⟩ := fixesModTwo_iff.1 fixes
  obtain ⟨x, rfl⟩ := (mem_nn hG).1 hX
  have acts : InducedBy (toAut G k (.ofInt G k x)) (1 + 2 • (x * G)) := (induces_level_iff hG).1 (induces_toAut hG x)
  have lift : InducedBy (toAut G k (.ofInt G k x)) h := eq_add_of_sub_eq' e ▸ acts
  exact ⟨h, formula, isometry, fixes, x, _, (mem_signs_iff hG x _ acts).2 ⟨h, isometry, fixes, lift⟩, acts, lift⟩

end

/-- PAPER. Section 1.2: for the parameters of Section 5.1, `2^κ ≥ C R log²(r R)` implies the condition `2^κ ≥ 2 d R` of
Proposition 3.8, and the number of copies of `Θ` is `2^(O(log²(r R)))`. -/
theorem parameters_le {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    (2 * parD r R * R : ℝ) ≤ 1152 * R * Real.log (r * R) ^ 2 ∧ (parN r R : ℝ) ≤ 2 ^ (252 * Real.log (r * R) ^ 2) := by
  have lam_le : (parLam r R : ℝ) ≤ 6 * Real.log (r * R) := by
    have ceil_lt := Nat.ceil_lt_add_one (a := Real.logb 2 (4 * r * R)) (by logs)
    rw [parLam_eq hr hR]
    logs
  refine ⟨?_, le_trans (mod_cast parN_le hr hR : _ ≤ (2 : ℝ) ^ (7 * parLam r R ^ 2)) (by logs)⟩
  calc (2 * parD r R * R : ℝ) = 32 * R * parLam r R ^ 2 := by rw [parD]; push_cast; ring
    _ ≤ 32 * R * (6 * Real.log (r * R)) ^ 2 := by gcongr
    _ = 1152 * R * Real.log (r * R) ^ 2 := by ring

open Real in
/-- PAPER. Overview (class states), on Table 5.1: `2^κ` is of the order of `R log²(r R)`. -/
theorem two_pow_parKappa_mem {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    (2 : ℝ) ^ parKappa r R ∈ Set.Icc (32 * R * log (r * R) ^ 2) (2304 * R * log (r * R) ^ 2) := by
  have reading : (2 * parD r R * R : ℝ) ≤ 2 ^ parKappa r R := mod_cast parKappa_le_iff.1 le_rfl
  have lam_ge : (4 * r * R : ℝ) ≤ 2 ^ parLam r R := mod_cast parLam_le_iff.1 le_rfl
  refine ⟨le_trans ?_ reading, by linarith [two_pow_parKappa_lt hr hR, (parameters_le hr hR).1]⟩
  calc (32 * R * log (r * R) ^ 2 : ℝ) ≤ 32 * R * (parLam r R : ℝ) ^ 2 := by logs
    _ = 2 * parD r R * R := by rw [parD]; push_cast; ring

/-! ## Remark 3.7 -/

open Pair Classical in
/-- PAPER. Remark 3.7, third sentence: for square-summable `α` the sum `ψ = ∑_U α(U) |U mod 2^κ, Uᵀ M U⟩` converges; the
stabilizer, multiplying the first entry from the left, fixes it only if `α` is constant on cosets. -/
theorem const_of_fixed {r κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (hκ : 2 ≤ κ)
    {B : Fin r → dualLat G}
    (hB : IsBasis (vecs B) (dualLat G) ℚ) {α : GL (Fin r) ℤ → ℂ} (hα : Summable fun U => ‖α U‖ ^ 2) :
    let M := gramOn (ratM G).bilin (vecs B)
    ∃ ψ : lp (fun _ : GL (Fin r) (ZMod (2 ^ κ)) × Matrix (Fin r) (Fin r) ℚ => ℂ) 2,
      HasSum (fun U => α U • lp.single 2 (reduce _ (2 ^ κ) U, congrForm M U) 1) ψ ∧
      ((∀ S ∈ formStab M, ∀ a N, ψ (reduce _ (2 ^ κ) S * a, N) = ψ (a, N)) →
        ∀ S ∈ formStab M, ∀ U, α (S * U) = α U) := by
  intro M
  have inj : Function.Injective fun U => (reduce _ (2 ^ κ) U, congrForm M U) := by
    intro U U' same
    have : Finite (formStab M) := (congrForm_hides hG hB).2.1
    obtain ⟨same_class, same_form⟩ := Prod.mk.inj same
    obtain ⟨X, hX⟩ : ∃ X, (U * U'⁻¹).1 = 1 + 2 ^ κ • X :=
      reduce_eq_one_iff.1 (by rw [map_mul, map_inv, same_class, mul_inv_cancel])
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hκ
    have mod_four : reduce _ 4 (U * U'⁻¹) = 1 := reduce_eq_one_iff.2 ⟨2 ^ k • X, by rw [hX, pow_add, mul_smul]; rfl⟩
    exact mul_inv_eq_one.1 (injOn_reduce_four (formStab _) (congrForm_eq_iff.1 same_form) (one_mem _)
      (mod_four.trans (map_one _).symm))
  obtain ⟨ψ, hψ⟩ := (summable_iff inj).2 hα
  have amplitude (U) : α U = ψ (reduce _ (2 ^ κ) U, congrForm M U) := by
    simpa [ket, lp.inner_single_left] using (inner_ket inj hψ U).symm
  refine ⟨ψ, by unfold ket at hψ; convert hψ, fun fixes S hS U => ?_⟩
  rw [amplitude, amplitude, map_mul, congrForm_mul_of_mem hS, fixes S hS]

/-! ## Section 1.2 in the words of `QLStatement` -/

namespace Outline

open Pair (dualLat vecs ofDual)

variable (hG : Matrix.PosDef G) {f : Matrix (Fin r) (Fin r) ℚ → ℂ}
include hG

private theorem entries_eq : entries G κ = basisLabel (ratM G) (level hG κ) := by
  refine funext fun B => Prod.ext (funext fun i => ?_) rfl
  obtain ⟨n, e⟩ := (dualVec hG).surjective (B.1 i)
  have coordinates : ratM G *ᵥ ofDual G n = ratV n := by
    rw [ofDual, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]
  simp [entries, basisLabel, ← e, level_dualVec, coe_dualVec, coordinates, ratV]

private theorem term_eq : term G κ f = fun B =>
    f (gramOn (ratM G).bilin (vecs B.1)) • ket (basisLabel (ratM G) (level hG κ) B) := by
  rw [← entries_eq hG]
  funext B
  rw [term, ket]
  congr!

private theorem isInduced_iff {γ : Aut G κ} : IsInduced γ ↔ γ ∈ Pair.induced (ratM G) [] (level hG κ) := by
  simp only [mem_induced_level, induces_level_iff]
  rfl

omit hG in
private theorem mapsTo_iff {γ : Aut G κ} {Θ Ψ : Space G κ} : MapsTo γ Θ Ψ ↔ Ψ = onFirst _ γ Θ := by
  have value a M : onFirst _ γ Θ (γ ∘ a, M) = Θ (a, M) :=
    congrArg Θ (((MulAction.toPerm γ).prodCongr (.refl _)).symm_apply_apply (a, M))
  refine ⟨fun h => lp.ext (funext fun (a, M) => ?_), fun e a M => e ▸ value a M⟩
  obtain ⟨a, rfl⟩ := γ.surjective.comp_left a
  exact (h a M).trans (value a M).symm

omit hG

/-- PAPER. Section 1.2: for `κ ≥ 2` a basis of `J^♯` is determined by its Gram matrix and its class modulo `2^κ J`. -/
theorem entries_injective (hG : Matrix.PosDef G) (hκ : 2 ≤ κ) : (entries G κ).Injective :=
  have form : (ratM G).PosDef := hG.map_intCast
  have := Pair.isLattice_sharp (L := ℤ^r) form
  entries_eq hG ▸ basisLabel_injective form (kernel_level_le hG hκ)

/-- PAPER. Section 1.2: the sum converges in norm for every `f` of finite support. -/
theorem summable_term (hG : Matrix.PosDef G) (finite : (Function.support f).Finite) : Summable (term G κ f) :=
  have form : (ratM G).PosDef := hG.map_intCast
  have := Pair.isLattice_sharp (L := ℤ^r) form
  term_eq hG ▸ converges_of_finite form finite

/-- PAPER. Section 1.2: an automorphism of `J^♯ / 2^κ J` that is induced by an isometry of `J` fixes `Θ`, and every
other one maps `Θ` to an orthogonal vector; so for `f ≠ 0` the stabilizer of `Θ` consists of the induced
automorphisms. -/
theorem stabilizer (hG : Matrix.PosDef G) (hκ : 2 ≤ κ) (converges : Summable (term G κ f))
    (γ : Classes G κ ≃ₗ[ℤ] Classes G κ) :
    let Θ := ∑' B, term G κ f B
    (∃! Ψ, MapsTo γ Θ Ψ) ∧ (IsInduced γ → MapsTo γ Θ Θ) ∧ (¬IsInduced γ → ∀ Ψ, MapsTo γ Θ Ψ → inner ℂ Θ Ψ = 0) ∧
      ((∃ B : Bases G, f (gramOn (ratM G).bilin (vecs B.1)) ≠ 0) → MapsTo γ Θ Θ → IsInduced γ) := by
  have form : (ratM G).PosDef := hG.map_intCast
  have := Pair.isLattice_sharp (L := ℤ^r) form
  rw [term_eq hG] at converges
  simp only [term_eq hG, mapsTo_iff, isInduced_iff hG]
  exact ⟨existsUnique_eq, fun h => (fixes_of_induces form converges h).symm,
    fun h _ e => e ▸ inner_eq_zero_of_not_induces form converges h,
    fun ne e => (fixes_iff_induces form converges (kernel_level_le hG hκ) ne).1 e.symm⟩

/-- PAPER. Section 1.2: the automorphisms `1 + 2X` with `X J^♯ ⊆ J` form the `2`-group `Γ`. The stabilizer of `Θ` in
`Γ`, which by `stabilizer` consists of the induced automorphisms, is `H`. -/
theorem hidden_subgroup {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) :
    ∃ ρ : Gamma G k →* Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1),
    Function.Injective ρ ∧ (∀ γ, γ ∈ ρ.range ↔ ∃ X ∈ nn G, InducedBy γ (1 + 2 • X)) ∧ IsPGroup 2 (Gamma G k) ∧
      ∀ x, IsInduced (ρ x) ↔ x ∈ Gamma.signs G k := by
  obtain ⟨injective, range, twoGroup⟩ := toAut_spec (k := k) hG
  refine ⟨toAut G k, injective, fun γ => ?_, twoGroup, fun x => ?_⟩
  · simpa only [induces_level_iff, InducedBy] using range γ
  · exact (isInduced_iff hG).trans (SetLike.ext_iff.1 (comap_induced hG) x)

/-- PAPER. Section 1.2: the central series `Γ = Γ_0 ⊃ Γ_1 ⊃ ⋯ ⊃ Γ_(κ-1) = 1` with `Γ_i / Γ_(i+1) ≅ 𝔽₂^(r²)`. -/
theorem series {G : Matrix (Fin r) (Fin r) ℤ} (hr : 1 ≤ r) :
    ∃ N : ℕ → Subgroup (Gamma G k), (∀ i, N i = Gamma.multiples G k i) ∧
    Subgroup.IsDescendingCentralSeries N ∧ N k = ⊥ ∧ ∀ i < k, N (i + 1) < N i ∧
      ∃ _ : ((N (i + 1)).subgroupOf (N i)).Normal,
        Nonempty (N i ⧸ (N (i + 1)).subgroupOf (N i) ≃* Multiplicative (V (r * r))) :=
  have ⟨central, last, layers⟩ := central_series (G := G) (k := k) hr
  ⟨Gamma.layer G k, fun _ => rfl, central, last, fun i hi => ⟨(layers i hi).1, inferInstance, (layers i hi).2⟩⟩

end Outline

end QL.Part1
