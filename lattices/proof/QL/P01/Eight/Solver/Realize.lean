/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Standard
public import QL.Algo.Field.Order.Table
import QL.Cited.LS19.Lattice.Cyclic
import QL.Text.Alg.Semantics.Walk
import QL.NumberField.Order.Embeddings

/-! # The input, the test for invertibility and the main theorem (LS19) -/

public section

namespace QL.LS

open Module Matrix QL.Eight QL.Pair
open scoped TensorProduct ComplexOrder Pointwise

/-! ## The order and the lattice that the input describes (LS19, Sections 1, 3 and 5)
The algebra `A_ℚ` is `ℚ ⊗ A`, the order is held in the basis that a unimodular matrix gives, `A_ℚ` acts on `ℚ ^ m`. -/

section Table

variable {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} {c : Basis (Fin n) ℚ K} {t : Tab n n}
  (mul : ∀ k l, c k * c l = ∑ j, t k j l • c j)
include mul

theorem leftMulMatrix_of_table (k) : Algebra.leftMulMatrix c (c k) = ratM (t k) := by
  ext j l
  simp [Algebra.leftMulMatrix_eq_repr_mul, mul, ratM, Finsupp.single_apply, -zsmul_eq_mul]

theorem trace_mul_star_of_table [Star K] {s : Mat n n} (hs : ∀ k, star (c k) = ∑ j, s j k • c j) (k l) :
    Algebra.trace ℚ K (c k * star (c l)) = gramOf t s k l := by
  have Spectral.trace_mul (j) : Algebra.trace ℚ K (c k * c j) = traceMat t k j := by
    rw [Algebra.trace_eq_matrix_trace c, map_mul, leftMulMatrix_of_table mul, leftMulMatrix_of_table mul,
      ← Matrix.map_mul]
    simp [traceMat, Matrix.trace]
  simp only [hs, Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, Spectral.trace_mul]
  simp [gramOf, Matrix.mul_apply, mul_comm]

end Table

section
variable {A : Type} [CommRing A] {n : ℕ} {bar : A ≃+* A}

/-- The `ℚ`-algebra `A_ℚ` of a CM-order `A`. -/
@[expose] def Rationalized (_ : IsCMOrder n bar) : Type := ℚ ⊗[ℤ] A

namespace Rationalized

variable (h : IsCMOrder n bar)

noncomputable instance : CommRing (Rationalized h) := inferInstanceAs (CommRing (ℚ ⊗[ℤ] A))

noncomputable instance : Algebra ℚ (Rationalized h) := inferInstanceAs (Algebra ℚ (ℚ ⊗[ℤ] A))

/-- The inclusion of `A`. -/
@[expose] noncomputable def incl : A →+* Rationalized h :=
  (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A).toRingHom

/-- The extension of a ring homomorphism into a `ℚ`-algebra whose image commutes. -/
@[expose] noncomputable def lift {B : Type} [Ring B] [Algebra ℚ B] (f : A →+* B) : Rationalized h →ₐ[ℚ] B :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ B) f.toIntAlgHom fun _ _ => Algebra.commutes ..

@[simp] theorem lift_incl {B : Type} [Ring B] [Algebra ℚ B] (f : A →+* B) (a : A) : lift h f (incl h a) = f a :=
  (Algebra.TensorProduct.lift_tmul ..).trans (by simp)

theorem hom_ext {B : Type} [Ring B] [Algebra ℚ B] {f g : Rationalized h →+* B} (e : ∀ a, f (incl h a) = g (incl h a)) :
    f = g := by
  have : f.toRatAlgHom = g.toRatAlgHom := Algebra.TensorProduct.ext (Subsingleton.elim ..) (AlgHom.ext e)
  exact congrArg AlgHom.toRingHom this

variable (b : Basis (Fin n) ℤ A)

/-- The basis of `A` as a basis of `A_ℚ`. -/
@[expose] noncomputable def basis : Basis (Fin n) ℚ (Rationalized h) := b.baseChange ℚ

theorem basis_apply (i) : basis h b i = incl h (b i) := Basis.baseChange_apply ..

theorem repr_incl (a : A) (i) : (basis h b).repr (incl h a) i = b.repr a i :=
  (Basis.baseChange_repr_tmul ..).trans (by simp)

noncomputable instance : StarRing (Rationalized h) where
  star := lift h ((incl h).comp bar)
  star_involutive := by
    have : Module.Free ℤ A := let ⟨e⟩ := h.free; .of_equiv e.toIntLinearEquiv.symm
    have : Module.Finite ℤ A := let ⟨e⟩ := h.free; .equiv e.toIntLinearEquiv.symm
    let f := (lift h ((incl h).comp bar)).toRingHom
    exact RingHom.congr_fun (hom_ext h (f := f.comp f) (g := .id _) fun a => by simp [f, h.bar_bar])
  star_mul x y := (map_mul ..).trans (mul_comm ..)
  star_add := map_add _

theorem star_incl (a : A) : star (incl h a) = incl h (bar a) := lift_incl ..

include b in
theorem isReduced : IsReduced (Rationalized h) :=
  have := h.reduced
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  inferInstanceAs (IsReduced (ℚ ⊗[ℤ] A))

theorem mem_range_incl {x : Rationalized h} : x ∈ (incl h).range ↔ x ∈ Submodule.span ℤ (Set.range (basis h b)) := by
  have image : Set.range (basis h b) = (incl h).toIntAlgHom.toLinearMap '' Set.range b := by
    rw [← Set.range_comp]
    exact congrArg _ (funext (basis_apply h b))
  rw [image, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  rfl

/-- `A` with its basis, inside `A_ℚ`. -/
@[expose, reducible]
noncomputable def cmOrder : CMOrder (Rationalized h) where
  rank := n
  order := (incl h).range
  basis := basis h b
  mem_order _ := mem_range_incl h b
  star_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨bar a, (star_incl h a).symm⟩
  reduced := isReduced h b
  map_star ψ := RingHom.congr_fun <| hom_ext h (f := ψ.comp (starRingEnd _)) (g := (starRingEnd ℂ).comp ψ) fun a => by
    exact (congrArg ψ (star_incl h a)).trans (h.map_bar (ψ.comp (incl h)) a)

end Rationalized

/-! ### The input -/

section Given

variable {x : CMData} {b : Basis (Fin x.n) ℤ A} {ρ : A →+* Matrix (Fin x.m) (Fin x.m) ℚ} (h : x.Gives bar b ρ)
  {U : Mat x.n x.n} (unit : IsUnit U.det)

/-- The basis of `A` that the rows of `U` give. -/
@[expose] noncomputable def changedBasis (b : Basis (Fin x.n) ℤ A) : Basis (Fin x.n) ℤ A :=
  b.map (Matrix.toLinearEquiv b Uᵀ (det_transpose U ▸ unit))

omit h in
private theorem changedBasis_apply (i) : changedBasis unit b i = ∑ k, U i k • b k := by
  simp [changedBasis, Matrix.toLin_self, -zsmul_eq_mul]

open Rationalized in
/-- The order and the lattice that valid data describe. -/
@[expose] noncomputable def inputOf : Input x :=
  letI := cmOrder h.order (changedBasis unit b)
  letI : Module (Rationalized h.order) (Fin x.m → ℚ) :=
    Module.compHom _ ((toLinAlgEquiv' (R := ℚ)).toAlgHom.comp (lift h.order ρ)).toRingHom
  { carrier := Rationalized h.order
    basis := basis h.order b
    lattice :=
      { (ℤ^x.m).toAddSubmonoid with
        smul_mem' := by
          rintro ⟨_, a, rfl⟩ v hv
          change lift h.order ρ (incl h.order a) *ᵥ v ∈ integerVectors _
          exact lift_incl h.order ρ a ▸ h.lattice.maps a v hv } }

theorem basisQ_inputOf (i : Fin x.n) :
    basisQ (inputOf h unit).carrier i = ∑ k, U i k • (inputOf h unit).basis k := by
  change Rationalized.basis h.order (changedBasis unit b) i = ∑ k, U i k • Rationalized.basis h.order b k
  simp only [Rationalized.basis_apply, changedBasis_apply unit i, map_sum, map_zsmul]

private theorem basis_mul (k l) :
    (inputOf h unit).basis k * (inputOf h unit).basis l = ∑ j, x.table k j l • (inputOf h unit).basis j := by
  change Rationalized.basis h.order b k * Rationalized.basis h.order b l = ∑ j, _ • Rationalized.basis h.order b j
  simp only [Rationalized.basis_apply, ← map_mul, ← map_zsmul, ← map_sum, h.table, Algebra.leftMulMatrix_eq_repr_mul,
    b.sum_repr]

private theorem star_basis (k) :
    star ((inputOf h unit).basis k) = ∑ j, x.bar j k • (inputOf h unit).basis j := by
  change star (Rationalized.basis h.order b k) = ∑ j, _ • Rationalized.basis h.order b j
  simp only [Rationalized.basis_apply, Rationalized.star_incl, h.map_bar, map_sum, map_zsmul]

open Rationalized in
theorem is_inputOf : (inputOf h unit).Is where
  indep := (basis h.order b).linearIndependent
  mem _ := mem_range_incl h.order b
  mul := basis_mul h unit
  star_basis := star_basis h unit
  smul k v := by
    change lift h.order ρ (basis h.order b k) *ᵥ v = _
    rw [basis_apply, lift_incl, h.mul]
  lattice _ := .rfl

end Given

theorem posDef_gramOf {x : CMData} (valid : x.Valid) : (ratM (gramOf x.table x.bar)).PosDef :=
  let ⟨_, _, _, b, _, h⟩ := valid
  h.traceForm_eq ▸ (h.order.standard b).posDef

theorem isCMOrder_int : IsCMOrder 1 (RingEquiv.refl ℤ) :=
  ⟨inferInstance, ⟨(AddEquiv.funUnique (Fin 1) ℤ).symm⟩, fun ψ z => by simp⟩

/-- `X` is built from an order and a lattice that the data describe, and from `U`. -/
@[expose] def BuiltFrom {x : CMData} (U : Mat x.n x.n) (X : Input x) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (bar : A ≃+* A) (b : _) (ρ : _) (h : x.Gives bar b ρ) (unit : IsUnit U.det),
    X = inputOf h unit

open Classical Rationalized in
/-- The order and the module that the data describe, with some Gram matrix; for data that describe none, the order
`ℤ`. -/
@[expose] noncomputable def readInput (x : CMData) (U : Mat x.n x.n) : Input x :=
  if h : ∃ X : Input { x with G := 0 }, ∃ G, BuiltFrom (x := { x with G }) U { X with } then { h.choose with } else
    letI := cmOrder isCMOrder_int (.singleton _ ℤ)
    letI : Module (Rationalized isCMOrder_int) (Fin x.m → ℚ) := .compHom _ (lift _ (Int.castRingHom ℚ)).toRingHom
    { carrier := Rationalized isCMOrder_int, basis := 0, lattice := ⊥ }

theorem readInput_gram (x : CMData) (U : Mat x.n x.n) (G) : readInput { x with G } U = { readInput x U with } := by
  unfold readInput
  split <;> rfl

/-- Order and action that belong to one Gram matrix belong to every other for which the data are valid. -/
private theorem gives_of_valid {x : CMData} {G b ρ} (h : CMData.Gives { x with G } bar b ρ) (valid : x.Valid) :
    x.Gives bar b ρ := by
  obtain ⟨A', _, bar', b', ρ', h'⟩ := valid
  refine { h with lattice := { h'.lattice with maps := h.lattice.maps, adjoint := fun a u v => ?_ } }
  have on_basis k : (ratM x.G).bilin (ρ (b k) *ᵥ u) v = (ratM x.G).bilin u (ρ (bar (b k)) *ᵥ v) := by
    simpa only [h.map_bar, h'.map_bar, map_sum, map_zsmul, h.mul, h'.mul] using h'.lattice.adjoint (b' k) u v
  rw [← b.sum_repr a]
  simp only [map_sum, map_zsmul, sum_mulVec, smul_mulVec, LinearMap.sum_apply, LinearMap.smul_apply, on_basis]

variable {x : CMData} {U : Mat x.n x.n} (valid : lsTask.Valid x) (unit : IsUnit U.det)
include valid unit

theorem readInput_eq : BuiltFrom U (readInput x U) := by
  have ⟨A, _, bar, b, ρ, h⟩ := valid
  have built : ∃ X : Input { x with G := 0 }, ∃ G, BuiltFrom (x := { x with G }) U { X with } :=
    ⟨{ inputOf h unit with }, x.G, A, _, bar, b, ρ, h, unit, rfl⟩
  obtain ⟨G, A, _, bar, b, ρ, h, unit, same⟩ := built.choose_spec
  rw [readInput, dite_eq_left built]
  exact ⟨A, _, bar, b, ρ, gives_of_valid h valid, unit, congrArg (fun X => ({ X with } : Input x)) same⟩

theorem is_readInput : (readInput x U).Is := by
  obtain ⟨A, _, bar, b, ρ, h, _, e⟩ := readInput_eq valid unit
  exact e ▸ is_inputOf h unit

theorem basisQ_readInput :
    List.ofFn (basisQ (readInput x U).carrier) = List.ofFn fun i => ∑ k, U i k • (readInput x U).basis k := by
  obtain ⟨A, _, bar, b, ρ, h, _, e⟩ := readInput_eq valid unit
  rw [e]
  exact congrArg List.ofFn (funext (basisQ_inputOf h unit))

end

/-! ## The test for invertibility and the main theorem (LS19, Lemma 10.9, Algorithms 10.10 and 18.6, Theorem 1.5) -/

section Trace

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {y z : K}

/-- The trace form is nondegenerate (the uniqueness in LS19, Proposition 4.1 (i)). -/
theorem eq_of_trace_mul_eq (h : ∀ a, Algebra.trace ℚ K (a * y) = Algebra.trace ℚ K (a * z)) : y = z := by
  by_contra ne
  have pos := trace_mul_star_pos (sub_ne_zero.2 ne)
  rw [mul_comm, mul_sub, map_sub, h, sub_self] at pos
  exact pos.false

/-- If `Tr(a ā z) > 0` for `a ≠ 0`, then `z ≫ 0` (compare LS19, Propositions 4.1 (ii) and 7.2). One takes for `a` a
polynomial in `z` that nearly vanishes where `z` is positive. -/
private theorem totallyPositive_of_trace_pos (real : star z = z)
    (pos : ∀ a ≠ 0, 0 < Algebra.trace ℚ K (a * star a * z)) : TotallyPositive z := by
  obtain ⟨t, value⟩ : ∃ t : (K →+* ℂ) → ℝ, ∀ ψ, ψ z = t ψ :=
    ⟨fun ψ => (ψ z).re, fun ψ => by rw [eq_comm, ← Complex.conj_eq_iff_re, ← map_star_eq, real]⟩
  have : IsArtinianRing K := .of_finite ℚ K
  have unit : IsUnit z := by
    rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    exact fun a kills => by_contra fun ne => (pos a ne).ne' (by rw [mul_right_comm, kills, zero_mul, map_zero])
  let P : Finset (K →+* ℂ) := {ψ | 0 < t ψ}
  let F (s : (K →+* ℂ) → ℝ) : ℝ := ∑ ψ, (∏ φ ∈ P, (t ψ - s φ)) ^ 2 * t ψ
  have on_rat (s : (K →+* ℂ) → ℚ) : 0 ≤ F fun φ => s φ := by
    let a : K := ∏ φ ∈ P, (z - algebraMap ℚ K (s φ))
    have map_a (ψ : K →+* ℂ) : ψ a = (∏ φ ∈ P, (t ψ - s φ) : ℝ) := by simp [a, value]
    have nonneg : 0 ≤ Algebra.trace ℚ K (a * star a * z) := by
      obtain zero | ne := eq_or_ne a 0
      exacts [by simp [zero], (pos a ne).le]
    have sum_eq : (Algebra.trace ℚ K (a * star a * z) : ℂ) = F fun φ => s φ := by
      simp only [trace_eq_sum_hom, map_mul, map_star_eq, map_a, Complex.conj_ofReal, F, Complex.ofReal_sum,
        Complex.ofReal_mul, sq, value]
    rw [← Complex.ofReal_ratCast, Complex.ofReal_inj] at sum_eq
    exact sum_eq ▸ Rat.cast_nonneg.2 nonneg
  have at_t : 0 ≤ F t := (DenseRange.piMap fun _ => Rat.denseRange_cast).induction_on (p := fun s => 0 ≤ F s) t
    (isClosed_le continuous_const (by fun_prop)) on_rat
  have term_nonpos (ψ) : (∏ φ ∈ P, (t ψ - t φ)) ^ 2 * t ψ ≤ 0 := by
    by_cases mem : ψ ∈ P
    · rw [Finset.prod_eq_zero mem (sub_self _), zero_pow two_ne_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by simpa [P] using mem)
  refine fun ψ => ⟨t ψ, by_contra fun notPos => ?_, value ψ⟩
  have term_zero := (Finset.sum_eq_zero_iff_of_nonpos fun ψ _ => term_nonpos ψ).1
    ((Finset.sum_nonpos fun ψ _ => term_nonpos ψ).antisymm at_t) ψ (Finset.mem_univ ψ)
  have t_ne : t ψ ≠ 0 := fun e => (unit.map ψ).ne_zero (by rw [value, e, Complex.ofReal_zero])
  obtain ⟨φ, mem, same⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 term_zero).resolve_right t_ne))
  exact notPos (sub_eq_zero.1 same ▸ (Finset.mem_filter.1 mem).2)

/-- If `Tr(a b̄ z)` is a positive definite symmetric form, in coordinates `χ`, then `z = z̄` and `z ≫ 0`. -/
theorem totallyPositive_of_form {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} (hS : S.PosDef) {χ : K → ι → ℚ}
    (ne : ∀ a ≠ 0, χ a ≠ 0) (form : ∀ a b, S.bilin (χ a) (χ b) = Algebra.trace ℚ K (a * star b * z)) :
    TotallyPositive z := by
  have real : star z = z := eq_of_trace_mul_eq fun a => by
    rw [← trace_star, star_mul', star_star, ← one_mul (star a), ← form, hS.isSymm.bilin_comm, form, star_one, mul_one]
  exact totallyPositive_of_trace_pos real fun a ha => form a a ▸ hS.quad_pos (ne a ha)

/-- The test in step (v) of LS19, Algorithm 10.10. -/
private theorem invertible_iff {I : Submodule (order K) K} (pos : TotallyPositive z) (fg : I.FG) :
    IdealLattice.Invertible (I, Ring.inverse z) ↔ I * conjugate I * .span _ {z} = 1 := by
  have cancel : (Submodule.span (order K) {Ring.inverse z}) * .span _ {z} = 1 := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Ring.inverse_mul_cancel _ pos.isUnit,
      Submodule.one_eq_span]
  refine ⟨fun h => (congrArg (· * _) h.mul_conjugate).trans cancel, fun h => ⟨fg, pos.inverse, ?_⟩⟩
  exact (IsUnit.of_mul_eq_one_right _ cancel).mul_right_cancel (h.trans cancel.symm)

end Trace

attribute [local instance] Input.action

namespace Input

variable {x : CMData} {X : Input x} {e e' : Fin x.m → ℚ} {L L' : IdealLattice X.carrier}

/-- The map `a ↦ a e` is an isomorphism of `L_(I,w)` onto the lattice of the input. -/
structure Realizes (X : Input x) (e : Fin x.m → ℚ) (L : IdealLattice X.carrier) : Prop where
  bijective : Function.Bijective fun a : X.carrier => a • e
  mem : ∀ a, a ∈ L.ideal ↔ a • e ∈ X.lattice
  form : ∀ a b, (ratM x.G).bilin (a • e) (b • e) = L.inner a b

/-- The fractional ideal `{a | a e ∈ L}` of LS19, Lemma 10.9. -/
noncomputable abbrev preimage (X : Input x) (e : Fin x.m → ℚ) : Submodule (order X.carrier) X.carrier :=
  X.lattice.comap ((LinearMap.toSpanSingleton X.carrier _ e).restrictScalars (order X.carrier))

/-- Two realizations differ by a unit (LS19, Theorem 9.3). -/
theorem Realizes.exists_unit (h : X.Realizes e L) (h' : X.Realizes e' L') (pos : TotallyPositive L.weight)
    (pos' : TotallyPositive L'.weight) : ∃ u, IsUnit u ∧ e' = u • e ∧ L = L'.scale u := by
  obtain ⟨u, rfl⟩ := h.bijective.2 e'
  obtain ⟨v, hv⟩ := h'.bijective.2 e
  have inverse : v * u = 1 := h.bijective.1 (by simpa [mul_smul] using hv)
  have inverse_weight : u * star u * Ring.inverse L.weight = Ring.inverse L'.weight := eq_of_trace_mul_eq fun a => by
    have := (h.form (a * u) u).symm.trans (by simpa [mul_smul] using h'.form a 1)
    simpa [IdealLattice.inner, mul_assoc] using this
  refine ⟨u, .of_mul_eq_one_right _ inverse, rfl, IdealLattice.ext (Submodule.ext fun a => ?_) ?_⟩
  · rw [IdealLattice.ideal_scale, Submodule.mem_smul_pointwise_iff_exists, h.mem]
    refine ⟨fun ha => ⟨v * a, (h'.mem _).2 ?_, ?_⟩, fun ⟨b, hb, e⟩ => ?_⟩
    · rwa [smul_smul, mul_right_comm, inverse, one_mul]
    · rw [smul_eq_mul, ← mul_assoc, mul_comm u, inverse, one_mul]
    · simpa [← e, smul_smul, mul_comm] using (h'.mem b).1 hb
  · have cancel := Ring.inverse_mul_cancel _ pos.isUnit
    have cancel' := Ring.inverse_mul_cancel _ pos'.isUnit
    rw [IdealLattice.weight_scale]
    linear_combination -(L.weight * L'.weight) * inverse_weight + u * star u * L'.weight * cancel - L.weight * cancel'

theorem _root_.QL.LS.posDef_of_valid (valid : lsTask.Valid x) : (ratM x.G).PosDef :=
  let ⟨_, _, _, _, _, h⟩ := valid; h.lattice.posDef

namespace Is

variable (hX : X.Is)
include hX

/-- The basis of the input as a basis of `A_ℚ`. -/
@[expose] noncomputable def basisK : Basis (Fin x.n) ℚ X.carrier :=
  .mk hX.indep fun a _ => by
    obtain ⟨d, pos, mem⟩ := exists_den a
    have multiple := Submodule.span_le_restrictScalars ℤ ℚ _ ((hX.mem _).1 mem)
    rwa [Submodule.restrictScalars_mem, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
      Submodule.smul_mem_iff _ (mod_cast pos.ne')] at multiple

@[simp] theorem coe_basisK : ⇑hX.basisK = X.basis := Basis.coe_mk ..

theorem restrictScalars_lattice : X.lattice.restrictScalars ℤ = integerVectors _ := Submodule.ext hX.lattice

theorem fg_lattice : X.lattice.FG :=
  .of_restrictScalars ℤ (hX.restrictScalars_lattice ▸ Submodule.IsLattice.fg)

theorem trace_basis (k l) : Algebra.trace ℚ _ (X.basis k * star (X.basis l)) = gramOf x.table x.bar k l := by
  simpa only [coe_basisK] using trace_mul_star_of_table (c := hX.basisK)
    (by simpa only [coe_basisK, zsmul_eq_mul] using hX.mul)
    (by simpa only [coe_basisK, zsmul_eq_mul] using hX.star_basis) k l

/-- LS19, Lemma 10.9 (i): the map `a ↦ a e₂` is an isomorphism from `A_ℚ` onto `L_ℚ`. -/
theorem bijective_smul (rank_eq : x.m = rank X.carrier) (gen : Generates (.span {(2 : order X.carrier)}) X.lattice e) :
    Function.Bijective fun a : X.carrier => a • e := by
  let f : X.carrier →ₗ[ℚ] Fin x.m → ℚ := (LinearMap.toSpanSingleton X.carrier _ e).restrictScalars ℚ
  have surjective : Function.Surjective f := by
    obtain ⟨r, odd, kills⟩ := Generates.exists_int_smul_le (m := 2) gen
      (hX.restrictScalars_lattice ▸ Submodule.IsLattice.fg (A := ℚ))
    have r_ne : (r : ℚ) ≠ 0 := mod_cast (by omega)
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (kills _ ((hX.lattice _).2 (single_mem_integerVectors i)))
    exact (Submodule.smul_mem_iff _ r_ne).1 ⟨a, by simpa [Int.cast_smul_eq_zsmul, f] using! ha⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_rat, rank_eq])).2 surjective,
    surjective⟩

theorem fg_preimage (injective : Function.Injective fun a : X.carrier => a • e) : (X.preimage e).FG :=
  Submodule.fg_of_fg_map_injective _ injective (hX.fg_lattice.of_le (Submodule.map_comap_le ..))

variable (valid : lsTask.Valid x)
include valid

theorem adjoint (a : X.carrier) (v w) : (ratM x.G).bilin (a • v) w = (ratM x.G).bilin v (star a • w) := by
  obtain ⟨A, _, bar, b, ρ, h⟩ := valid
  have on_basis (k) : (ratM x.G).bilin (X.basis k • v) w = (ratM x.G).bilin v (star (X.basis k) • w) := by
    have := h.lattice.adjoint (b k) v w
    rw [h.map_bar] at this
    simp only [map_sum, map_zsmul, h.mul, sum_mulVec, smul_mulVec] at this
    simp only [hX.star_basis, Finset.sum_smul, smul_assoc, hX.smul, this, map_sum, map_zsmul]
  rw [← hX.basisK.sum_repr a]
  simp only [bilin_apply] at on_basis
  simp only [coe_basisK, Finset.sum_smul, smul_assoc, map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, bilin_apply, on_basis, smul_eq_mul, star_sum, star_rat_smul]

/-- LS19, Lemma 10.9 (ii), (iii). -/
theorem realizes (rank_eq : x.m = rank X.carrier) (gen : Generates (.span {(2 : order X.carrier)}) X.lattice e)
    {z : X.carrier} (hz : ∀ i, Algebra.trace ℚ _ (basisQ _ i * z) = (ratM x.G).bilin (basisQ X.carrier i • e) e) :
    TotallyPositive z ∧ X.Realizes e (X.preimage e, Ring.inverse z) := by
  have bijective := hX.bijective_smul rank_eq gen
  have trace_eq (a) : Algebra.trace ℚ _ (a * z) = (ratM x.G).bilin (a • e) e := by
    rw [← (basisQ _).sum_repr a]
    simp only [Finset.sum_mul, Finset.sum_smul, smul_mul_assoc, smul_assoc, map_sum, map_smul, hz,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have form (a b) : (ratM x.G).bilin (a • e) (b • e) = Algebra.trace ℚ _ (a * star b * z) := by
    rw [trace_eq, mul_comm, mul_smul, hX.adjoint valid (star b), star_star]
  have pos := totallyPositive_of_form (posDef_of_valid valid)
    (fun a ne zero => ne (bijective.1 (zero.trans (zero_smul ..).symm))) form
  exact ⟨pos, bijective, fun _ => .rfl, fun a b => by
    rw [form, ← Ring.inverse_inverse pos.isUnit, Ring.inverse_inverse pos.isUnit.ringInverse]
    rfl⟩

end Is

/-- A generator of `I / 𝔞 I` gives one of `L / 𝔞 L`. -/
theorem Realizes.generates (h : X.Realizes e L) {𝔞 : Ideal (order X.carrier)} {a} (ha : Generates 𝔞 L.ideal a) :
    Generates 𝔞 X.lattice (a • e) := by
  let f := (LinearMap.toSpanSingleton X.carrier _ e).restrictScalars (order X.carrier)
  have image : L.ideal.map f = X.lattice := le_antisymm (Submodule.map_le_iff_le_comap.2 fun a => (h.mem a).1)
    fun v hv => let ⟨a, (ha : a • e = v)⟩ := h.bijective.2 v; ⟨a, (h.mem a).2 (ha ▸ hv), ha⟩
  refine ⟨(h.mem a).1 ha.mem, image.ge.trans ((Submodule.map_mono ha.le).trans_eq ?_)⟩
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, Submodule.map_smul'', image]
  rfl

theorem Realizes.rank_eq (h : X.Realizes e L) : x.m = rank X.carrier := by
  simpa [finrank_rat] using (LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton X.carrier _ e).restrictScalars ℚ) h.bijective).finrank_eq.symm

theorem Realizes.of_scale {u : X.carrier} (unit : IsUnit u) (h : X.Realizes e (L.scale u)) : X.Realizes (u • e) L where
  bijective := by simpa [smul_smul] using! h.bijective.comp (IsUnit.isUnit_iff_mulRight_bijective.1 unit)
  mem a := by rw [smul_smul, mul_comm, ← h.mem, IdealLattice.ideal_scale, mul_mem_smul_iff unit]
  form a b := by rw [smul_smul, smul_smul, h.form, mul_comm a, mul_comm b, IdealLattice.inner_scale unit]

/-! ### Isomorphisms with the standard lattice -/

variable (X e) in
/-- The matrix of `a ↦ a e`. -/
@[expose] def orbitMatrix : Matrix (Fin x.m) (Fin x.n) ℚ := of fun i k => (X.basis k • e) i

section Standard

variable (hX : X.Is) {A : Type} [CommRing A] {bar : A ≃+* A} {b : Basis (Fin x.n) ℤ A}
  {ρ : A →+* Matrix (Fin x.m) (Fin x.m) ℚ} (h : x.Gives bar b ρ)
include hX

private theorem orbitMatrix_mulVec (a : X.carrier) : X.orbitMatrix e *ᵥ hX.basisK.equivFun a = a • e := by
  conv_rhs => rw [← hX.basisK.sum_equivFun a]
  ext i
  simp [orbitMatrix, mulVec, dotProduct, Finset.sum_smul, mul_comm, -Basis.sum_repr]

private theorem equivFun_mem_std {a : X.carrier} :
    hX.basisK.equivFun a ∈ integerVectors _ ↔ a ∈ (1 : IdealLattice X.carrier).ideal := by
  have one : a ∈ (1 : IdealLattice X.carrier).ideal ↔ a ∈ order X.carrier :=
    Submodule.mem_one.trans ⟨fun ⟨b, e⟩ => e ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  rw [one, hX.mem, ← hX.coe_basisK, Basis.mem_span_iff_repr_mem]
  exact forall_congr' fun i => exists_congr fun z => by simp [eq_comm]

private theorem equivFun_basis_mul (k) (a : X.carrier) :
    hX.basisK.equivFun (X.basis k * a) = ratM (x.table k) *ᵥ hX.basisK.equivFun a := by
  rw [← leftMulMatrix_of_table (c := hX.basisK) (by simpa using hX.mul), hX.coe_basisK]
  exact (Algebra.leftMulMatrix_mulVec_repr hX.basisK _ a).symm

include h

private theorem bilin_equivFun (a a' : X.carrier) :
    (traceForm bar b).bilin (hX.basisK.equivFun a) (hX.basisK.equivFun a') =
      (1 : IdealLattice X.carrier).inner a a' := by
  conv_rhs => rw [← hX.basisK.sum_equivFun a, ← hX.basisK.sum_equivFun a']
  simp only [IdealLattice.inner, IdealLattice.weight_one, Ring.inverse_one, mul_one, star_sum, Finset.sum_mul,
    Finset.mul_sum, map_sum, hX.coe_basisK]
  rw [Finset.sum_comm]
  simp only [h.traceForm_eq, ratM, Int.coe_castRingHom, Basis.equivFun_apply, bilin_apply, dotProduct, mulVec,
    map_apply, ← hX.trace_basis, Finset.mul_sum, mul_left_comm, star_rat_smul, Algebra.mul_smul_comm, mul_comm,
    map_smul, smul_eq_mul]

omit hX in
private theorem linear_iff {ψ : Matrix (Fin x.m) (Fin x.n) ℚ} :
    (∀ a, ψ * regular b a = ρ a * ψ) ↔ ∀ k, ψ * ratM (x.table k) = ratM (x.mul k) * ψ := by
  have on_basis (k) : regular b (b k) = ratM (x.table k) := h.table k ▸ rfl
  exact ⟨fun linear k => by rw [← on_basis, ← h.mul, linear],
    fun linear => linear_of_basis (b := b) fun k => by rw [on_basis, h.mul, linear]⟩

/-- The isomorphisms from the standard lattice are the maps `a ↦ a e` (LS19, Theorem 11.1 (i)). -/
theorem Realizes.isAIso (he : X.Realizes e 1) :
    IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM x.G) (integerVectors _) ρ (X.orbitMatrix e) := by
  have lattice {a} : hX.basisK.equivFun a ∈ integerVectors _ ↔ a • e ∈ integerVectors _ :=
    (equivFun_mem_std hX).trans ((he.mem a).trans (hX.lattice _))
  refine ⟨⟨ext fun i j => ?_, Submodule.ext fun v => mem_act.trans ?_⟩, (linear_iff h).2 fun k => ?_⟩
  · have form := (he.form (hX.basisK i) (hX.basisK j)).trans (bilin_equivFun hX h ..).symm
    rw [← orbitMatrix_mulVec hX, ← orbitMatrix_mulVec hX, sesq_mulVec] at form
    rw [Basis.equivFun_apply, Basis.equivFun_apply, Basis.repr_self, Basis.repr_self] at form
    simpa [bilin_apply, Finsupp.single_eq_pi_single, -mulVec_mulVec] using form
  · obtain ⟨a, rfl⟩ := he.bijective.2 v
    simp only [hX.basisK.equivFun.surjective.exists, orbitMatrix_mulVec hX, lattice]
    exact ⟨fun ⟨_, mem, e⟩ => e ▸ mem, fun mem => ⟨a, mem, rfl⟩⟩
  · refine ext_iff_mulVec.2 (hX.basisK.equivFun.surjective.forall.2 fun a => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← equivFun_basis_mul hX, orbitMatrix_mulVec hX, orbitMatrix_mulVec hX,
      mul_smul, hX.smul]

theorem realizes_one {ψ}
    (iso : IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM x.G) (integerVectors _) ρ ψ) :
    X.Realizes (ψ *ᵥ hX.basisK.equivFun 1) 1 := by
  have apply (a : X.carrier) : a • ψ *ᵥ hX.basisK.equivFun 1 = ψ *ᵥ hX.basisK.equivFun a := by
    rw [← orbitMatrix_mulVec hX]
    congr 1
    ext i k
    rw [orbitMatrix, of_apply, hX.smul, mulVec_mulVec, ← (linear_iff h).1 iso.linear, ← mulVec_mulVec,
      ← equivFun_basis_mul hX, mul_one, ← hX.coe_basisK, Basis.equivFun_apply, Basis.repr_self]
    simp [Finsupp.single_eq_pi_single]
  obtain ⟨φ, left, right⟩ := iso.isometry.exists_inv (h.order.standard b).posDef
  have left_inv (u) : φ *ᵥ ψ *ᵥ u = u := by rw [mulVec_mulVec, left, one_mulVec]
  have right_inv (v) : ψ *ᵥ φ *ᵥ v = v := by rw [mulVec_mulVec, right, one_mulVec]
  refine ⟨?_, fun a => ?_, fun a a' => ?_⟩
  · simp only [apply]
    exact (Function.bijective_iff_has_inverse.2 ⟨_, left_inv, right_inv⟩).comp hX.basisK.equivFun.bijective
  · rw [apply, ← equivFun_mem_std hX, hX.lattice]
    exact ⟨iso.isometry.mulVec_mem,
      fun mem => by simpa only [left_inv] using (iso.isometry.inv left right).mulVec_mem mem⟩
  · rw [apply, apply, iso.isometry.pair_eq, bilin_equivFun hX h]

end Standard

end Input

/-! ### The algorithms -/

open Alg Routines

theorem trace_mul_solution {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (τ : Fin (rank K) → ℚ)
    (i) : Algebra.trace ℚ K (basisQ K i * (basisQ K).equivFun.symm ((Algebra.traceMatrix ℚ (basisQ K))⁻¹ *ᵥ τ)) =
      τ i := by
  have injective : Function.Injective (Algebra.traceMatrix ℚ (basisQ K)).mulVec := by
    simp only [Function.Injective, (basisQ K).equivFun.surjective.forall, Algebra.traceMatrix_of_basis_mulVec]
    refine fun y z same => congrArg _ (eq_of_trace_mul_eq fun a => ?_)
    rw [← (basisQ K).sum_repr a]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, mul_comm (basisQ K _), congrFun same]
  have unit := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 injective)
  rw [mul_comm, ← congrFun (Algebra.traceMatrix_of_basis_mulVec ..) i, LinearEquiv.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ unit, one_mulVec]

variable [Routines] {S : Interface} {ans : AllowedAnswers S} {x : CMData}

/-- LS19, Proposition 10.11: Algorithm 10.10 decides whether the lattice is invertible. -/
theorem sure_realize {X : Input x} (hX : X.Is) (valid : lsTask.Valid x) :
    (realize X (Algebra.traceMatrix ℚ (basisQ X.carrier))⁻¹ : Alg S _).Sure ans fun o =>
    (∀ p ∈ o, p.2.Invertible ∧ X.Realizes p.1 p.2) ∧ ((∃ e L, L.Invertible ∧ X.Realizes e L) → o.isSome) := by
  have finite := cardQuot_span_two_ne_zero (K := X.carrier)
  obtain ⟨found, complete⟩ := generator_spec hX.fg_lattice finite
  walk [realize]
  · next rank_ne => exact ⟨nofun, fun ⟨_, _, _, h⟩ => absurd h.rank_eq (by simpa using rank_ne)⟩
  · next not_found =>
    refine ⟨nofun, fun ⟨_, _, hL, h⟩ => ?_⟩
    obtain ⟨a, ha⟩ := hL.exists_generates finite
    simpa [not_found] using complete ⟨_, h.generates ha⟩
  · next rank_eq _ e he =>
    obtain ⟨pos, h⟩ := hX.realizes valid (by simpa using rank_eq) (found e he) (trace_mul_solution _)
    have passes := invertible_iff pos (hX.fg_preimage h.bijective.1)
    split_ifs with test
    · exact ⟨fun _ hp => Option.mem_some_iff.1 hp ▸ ⟨passes.2 test, h⟩, fun _ => rfl⟩
    refine ⟨nofun, fun ⟨_, _, hL, h'⟩ => absurd (passes.1 ?_) test⟩
    obtain ⟨u, unit, -, same⟩ := h.exists_unit h' pos.inverse hL.pos
    exact same ▸ hL.scale unit

end QL.LS
