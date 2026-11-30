/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Plain
import QL.P01.Eight.Solver.Principal
public import QL.P01.Eight.Solver.Methods
import QL.Close.Short.FP
public import QLStatement.P01.Side.RankOne
import QL.P01.LongCircuits.Bridge
import QL.P01.Sharp.Circuit.Trusted
import QL.P01.Eight.Solver.InputPoly
import QL.P01.Eight.End.Standard
import QL.Lattice.Ideal.Basic
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Algebra.Negacyclic.Conjugate
public import QL.Algebra.RootsOfUnity

/-! # The case `u = 1` in classical polynomial time: Theorem 31.5, if `ζ` acts as an isometry, and Corollary 39.8 -/

public section

namespace QL.RankOne

open Matrix Module NumberField QL.Pair QL.LS QL.Sharp FractionalIdeal Alg
open QL.NumberFields hiding coordQ
open scoped Pointwise

/-! ## `ℤ[ζ]` as a CM-order -/

namespace Cyclotomic

theorem conj_root (a : ℕ) : conj a (root a) = (root a)⁻¹ := IsCyclotomicExtension.fromZetaAut_spec ..

/-- The automorphism `ζ ↦ ζ⁻¹` is complex conjugation under every embedding. -/
instance : Facts where
  map_conj a σ x := by
    refine DFunLike.congr_fun (((primitive a).powerBasis ℚ).algHom_ext (f := σ.toRatAlgHom.comp (conj a).toAlgHom)
      (g := ((starRingEnd ℂ).comp σ).toRatAlgHom) ?_) x
    simpa [conj_root] using Complex.inv_eq_conj (((primitive a).map_of_injective σ.injective).norm'_eq_one (by simp))

variable {a : ℕ}

theorem basisQ_eq (k : Fin (2 ^ a)) : basisQ (Cyclotomic a) k = root a ^ (k : ℕ) :=
  (Basis.localizationLocalization_apply ..).trans (by simp [powers]; rfl)

private theorem coordQ_pow (n : ℕ) (l : Fin (2 ^ a)) : coordQ (root a ^ n) l = Negacyclic.powCoef n l :=
  Negacyclic.repr_eq_powCoef (f := .id _) Function.injective_id
    ((primitive a).pow (by positivity) (pow_succ ..)).eq_neg_one_of_two_right basisQ_eq rfl l

private theorem table_eq :
    table (Cyclotomic a) = fun k : Fin (2 ^ a) => of fun l j => Negacyclic.powCoef (k + j.1) l := by
  ext k l j
  have entry := coordQ_basis_mul k j l
  rw [basisQ_eq, basisQ_eq, ← pow_add, coordQ_pow] at entry
  exact_mod_cast entry.symm

private theorem starMat_eq : starMat (Cyclotomic a) = of fun l k => Negacyclic.powCoef (2 * 2 ^ a - k.1) l := by
  ext l k
  have ne := (primitive a).ne_zero (by positivity)
  have period : root a ^ (2 * 2 ^ a) = 1 := pow_succ' 2 a ▸ (primitive a).pow_eq_one
  have power : star (basisQ (Cyclotomic a) k) = root a ^ (2 * 2 ^ a - k : ℕ) := by
    have le : (k : ℕ) ≤ 2 * 2 ^ a := k.2.le.trans (Nat.le_mul_of_pos_left _ two_pos)
    rw [pow_sub₀ _ ne le, period, one_mul, basisQ_eq, ← inv_pow, ← conj_root, ← map_pow]
    rfl
  rw [starMat, of_apply, power, ← Basis.equivFun_apply, ← coordQ, coordQ_pow]
  rfl

/-- The description of `ℤ[ζ]` is computed from `e`. -/
theorem poly_one {Γ : Ctx} {a : Γ.ι → ℕ} (dim : PolyEnum Γ fun i => Fin (2 ^ a i)) :
    Poly Γ fun i => (1 : Cyclotomic (a i)) := by
  refine poly_one_of_data ?_ ?_
  · simp only [table_eq, Negacyclic.powCoef]
    poly
  · simp only [starMat_eq, Negacyclic.powCoef]
    poly

end Cyclotomic

open RankOne.Cyclotomic

/-! ## Correctness -/

section
variable {a : ℕ} {S : Interface}

local notation "K" => Cyclotomic a

variable {G G' Z Z' : Square a ℤ} {B B' : Square a ℚ} {L L' : IdealLattice (Cyclotomic a)}
  {χ χ' : Cyclotomic a ≃ₗ[ℚ] Fin (2 ^ a) → ℚ} {v v' : Cyclotomic a}

private theorem inv_mulVec (coords : ∀ x, B *ᵥ coordQ x = χ x) (x) : B⁻¹ *ᵥ χ x = coordQ x := by
  have unit : IsUnit B := mulVec_surjective_iff_isUnit.1 fun u => ⟨coordQ (χ.symm u), by simp only [coords]; simp⟩
  rw [← coords, inv_mulVec_cancel _ ((isUnit_iff_isUnit_det B).1 unit)]

private theorem ext_basis {V : Type} [AddCommGroup V] [Module ℚ V] (f g : K →ₗ[ℚ] V)
    (h : ∀ k : Fin (2 ^ a), f (root a ^ k.1) = g (root a ^ k.1)) (x) : f x = g x :=
  DFunLike.congr_fun ((basisQ K).ext fun k => basisQ_eq k ▸ h k) x

/-- The map `x ↦ x b`, where `b` is the first vector of the basis. -/
private theorem exists_equiv (valid : Valid G Z) : ∃ χ : K ≃ₗ[ℚ] Fin (2 ^ a) → ℚ,
    χ 1 = Pi.single 0 1 ∧ ∀ (k : ℕ) x, χ (root a ^ k * x) = ratM Z ^ k *ᵥ χ x := by
  let ρ : K →ₐ[ℚ] Square a ℚ := ((primitive a).powerBasis ℚ).lift (ratM Z) (by
    rw [IsPrimitiveRoot.powerBasis_gen, ← Polynomial.cyclotomic_eq_minpoly_rat (primitive a) (by positivity)]
    simpa [cyclotomic_two_pow, add_eq_zero_iff_eq_neg] using! map_pow_eq_neg_one (Int.castRingHom ℚ) valid.module)
  have on_root : ρ (root a) = ratM Z := by simpa using ((primitive a).powerBasis ℚ).lift_gen (ratM Z) _
  let f : K →ₗ[ℚ] Fin (2 ^ a) → ℚ := (mulVecBilin ℚ ℚ).flip (Pi.single 0 1) ∘ₗ ρ.toLinearMap
  have mul (t x) : f (t * x) = ρ t *ᵥ f x := by simp [f]
  have first : f 1 = Pi.single 0 1 := by simp [f, -mulVec_single]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x zero => by_contra fun ne => by
    simpa [zero, ne, first] using mul x⁻¹ x
  exact ⟨f.linearEquivOfInjective inj (by simp [finrank_rat]; rfl), first,
    fun k x => (mul ..).trans (by rw [map_pow, on_root]; rfl)⟩

section
variable (power : ∀ (k : ℕ) x, χ (root a ^ k * x) = ratM Z ^ k *ᵥ χ x)
include power

/-- The preimage of the lattice is the fractional ideal that the preimages of the basis generate. -/
private theorem mem_span_iff (x) :
    x ∈ Submodule.span (order K) (.range fun j => χ.symm (Pi.single j 1)) ↔ χ x ∈ integerVectors _ := by
  have stable {t} (ht : t ∈ order K) {x} (hx : χ x ∈ integerVectors _) : χ (t * x) ∈ integerVectors _ := by
    replace ht := (CMOrder.mem_order t).1 ht
    induction ht using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨k, rfl⟩ := h
      rw [show CMOrder.basis k = _ from basisQ_eq k, power]
      exact Matrix.map_pow Z (Int.castRingHom ℚ) k ▸ map_mulVec_mem_std (Z ^ k.1) hx
    | zero => simp
    | add _ _ _ _ h h' => simpa [add_mul] using add_mem h h'
    | smul n _ _ h => simpa [-zsmul_eq_mul] using zsmul_mem h n
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ h => exact h.elim fun j e => e ▸ χ.apply_symm_apply _ ▸ single_mem_integerVectors j
    | zero => simp
    | add _ _ _ _ h h' => exact map_add χ .. ▸ add_mem h h'
    | smul t _ _ h => exact stable t.2 h
  · choose z hz using hx
    rw [← χ.symm_apply_apply x, ← Finset.univ_sum_single (χ x), map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hz, ← mul_one (z j : ℚ), ← smul_eq_mul, Pi.single_smul', map_smul, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _

/-- As `ζ` acts as an isometry, the form is `Tr(x ȳ z)` as soon as this holds for `y = 1`. -/
private theorem pair_eq_trace (valid : Valid G Z) {z : K}
    (trace_eq : ∀ x, Algebra.trace ℚ K (x * z) = (ratM G).bilin (χ x) (χ 1)) (x y) :
    (ratM G).bilin (χ x) (χ y) = Algebra.trace ℚ K (x * star y * z) := by
  have invariant : (ratM Z)ᵀ * ratM G * ratM Z = ratM G := by
    simpa only [Matrix.map_mul] using! congrArg ratM valid.isometry
  have isometry (k : ℕ) (x y) :
      (ratM G).bilin (χ (root a ^ k * x)) (χ (root a ^ k * y)) = (ratM G).bilin (χ x) (χ y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_comm, pow_add, mul_assoc, mul_assoc, power 1, power 1, pow_one, ← ih]
      exact isFormMap_mulVecLin invariant ..
  refine ext_basis ((ratM G).bilin (χ x) ∘ₗ χ.toLinearMap)
    (Algebra.trace ℚ K ∘ₗ .mulRight ℚ z ∘ₗ .mulLeft ℚ x ∘ₗ (conj a).toLinearMap) (fun k => ?_) y
  have shifted := isometry k (x * (root a ^ k.1)⁻¹) 1
  rw [mul_comm x, mul_inv_cancel_left₀ (pow_ne_zero _ ((primitive a).ne_zero (by simp))), mul_one] at shifted
  simpa [conj_root, trace_eq, bilin_apply, mul_comm x] using shifted

end

/-- PAPER. Section 31.6: a lattice of rank `e` on which `ζ` acts as an isometry is isomorphic to a fractional ideal `I`
with a form `Tr(x ȳ/w)`, where `w` is totally positive. The ideal that is computed contains `1`. -/
theorem sure_ideal {ans : AllowedAnswers S} (valid : Valid G Z) :
    (ideal (Algebra.traceMatrix ℚ (basisQ K))⁻¹ G Z).Sure ans fun p =>
      ∃ χ, Models G Z p.1.1 p.2 χ ∧ 1 ∈ p.2.ideal ∧ p.1.2 = p.1.1⁻¹ := by
  obtain ⟨χ, first, power⟩ := exists_equiv valid
  let B : Square a ℚ := (of fun k : Fin (2 ^ a) => (ratM Z ^ (k : ℕ))ᵀ 0)ᵀ
  have column (k : Fin (2 ^ a)) : B *ᵥ Pi.single k 1 = χ (root a ^ k.1) := by
    rw [← mul_one (root a ^ _), power, first, mulVec_single_one, mulVec_single_one]
    rfl
  have coords (x : K) : B *ᵥ coordQ x = χ x := ext_basis (B.mulVecLin ∘ₗ (basisQ K).equivFun.toLinearMap) χ.toLinearMap
    (fun k => by
      simpa [← basisQ_eq, Finsupp.single_eq_pi_single, -mulVec_single, -basisQ_apply] using column k) x
  have generator (j) : (basisQ K).equivFun.symm (B⁻¹ᵀ j) = χ.symm (Pi.single j 1) := by
    rw [LinearEquiv.symm_apply_eq, ← coordQ, ← inv_mulVec coords, χ.apply_symm_apply, mulVec_single_one]
    rfl
  refine .step_bind (.step_bind (.step_bind (.step_bind (.step ⟨χ, ?_⟩))))
  have traces := @trace_mul_solution K _ _ _ _ ((Bᵀ * ratM G * B)ᵀ 0)
  generalize (basisQ K).equivFun.symm ((Algebra.traceMatrix ℚ (basisQ K))⁻¹ *ᵥ _) = z at traces ⊢
  have trace_eq (x) : Algebra.trace ℚ K (x * z) = (ratM G).bilin (χ x) (χ 1) := by
    refine (ext_basis (Algebra.trace ℚ K ∘ₗ .mulRight ℚ z) ((ratM G).bilin.flip (χ 1) ∘ₗ χ.toLinearMap)
      (fun k => ?_) x).trans (bilin_apply _ (χ x) (χ 1))
    have entry := (sesq_mulVec (.id ℚ) (ratM G) B (Pi.single k 1) (Pi.single 0 1)).symm
    rw [column, column] at entry
    simpa [← basisQ_eq, traces, bilin_apply, -basisQ_apply] using entry
  have form := pair_eq_trace power valid trace_eq
  have pos := totallyPositive_of_form valid.form.map_intCast (fun _ => χ.map_ne_zero_iff.2) form
  have mem := funext generator ▸ mem_span_iff power
  refine ⟨⟨coords, power, mem, fun x y => ?_, pos.inverse, Submodule.fg_span (Set.finite_range _)⟩,
    (mem 1).2 (first ▸ single_mem_integerVectors 0 :), rfl⟩
  exact (form x y).trans (congrArg _ (congrArg _ (Ring.inverse_inverse pos.isUnit).symm))

/-- PAPER. Section 31.6: the linear isometries are the multiplications by the `v` with `v I = I'` and `v v̄ = w'/w`,
that is, with `L' = L.scale v`. -/
theorem mem_isomPi_iff (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ') {g : Square a ℚ} :
    g ∈ Exchange.IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z') ↔
      ∃ v, L' = L.scale v ∧ ∀ x, g *ᵥ χ x = χ' (v * x) := by
  have onto (v) (apply : ∀ x, g *ᵥ χ x = χ' (v * x)) : act g
    (integerVectors _) = integerVectors _ ↔ L'.ideal = v • L.ideal := by
    simp only [SetLike.ext_iff, χ'.surjective.forall, mem_act, χ.surjective.exists, apply, ← h.mem, ← h'.mem,
      χ'.injective.eq_iff, mem_smul_iff, iff_comm]
  refine ⟨fun ⟨isometry, linear⟩ => ?_, fun ⟨v, scaled, apply⟩ => ⟨⟨ext fun i j => ?_, ?_⟩, ?_⟩⟩
  · let φ : K →ₗ[ℚ] K := χ'.symm.toLinearMap ∘ₗ g.mulVecLin ∘ₗ χ.toLinearMap
    have apply (x) : g *ᵥ χ x = χ' (φ 1 * x) := by
      refine χ'.symm_apply_eq.1 (ext_basis φ (.mulLeft ℚ (φ 1)) (fun k => χ'.injective ?_) x)
      simpa [φ, mul_comm, h'.root, ← (SemiconjBy.pow_right linear k).eq] using congrArg g.mulVec (h.root k 1)
    have weight : φ 1 * star (φ 1) * L'.weight⁻¹ = L.weight⁻¹ := eq_of_trace_mul_eq fun x => by
      simpa [apply, h.form, h'.form, IdealLattice.inner, mul_assoc, mul_left_comm] using isometry.pair_eq (χ x) (χ 1)
    refine ⟨φ 1, IdealLattice.ext ((onto _ apply).1 isometry.onto) ?_, apply⟩
    rw [mul_inv_eq_iff_eq_mul₀ h'.pos.isUnit.ne_zero] at weight
    rw [IdealLattice.weight_scale, weight, mul_right_comm, inv_mul_cancel₀ h.pos.isUnit.ne_zero, one_mul]
  · have unit : IsUnit v := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (scaled ▸ h'.pos.isUnit :))
    have form (x y) : (gᵀ * ratM G' * g).bilin (χ x) (χ y) = (ratM G).bilin (χ x) (χ y) := by
      refine (isFormMap_mulVecLin (g := g) rfl ..).symm.trans ?_
      rw [mulVecLin_apply, mulVecLin_apply, apply, apply, h'.form, h.form, scaled, IdealLattice.inner_scale unit]
    simpa [bilin_apply] using form (χ.symm (Pi.single i 1)) (χ.symm (Pi.single j 1))
  · exact (onto v apply).2 (scaled ▸ rfl)
  · refine ext_iff_mulVec.2 (χ.surjective.forall.2 fun x => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← pow_one (ratM Z), ← pow_one (ratM Z'), ← h.root, apply, apply, ← h'.root,
      mul_left_comm]

/-- The inverse of the fractional ideal. -/
private theorem Models.inverse (h : Models G Z B L χ) : L.ideal * (1 / L.ideal) = 1 ∧ (1 / L.ideal).FG := by
  let I : FractionalIdealOf K := ⟨L.ideal, isFractional_of_fg h.fg⟩
  have mem : χ.symm (Pi.single 0 1) ∈ I := (h.mem _).2 (χ.apply_symm_apply _ ▸ single_mem_integerVectors 0)
  have ne : I ≠ 0 := fun zero =>
    χ.symm.map_ne_zero_iff.2 (Pi.single_ne_zero_iff.2 one_ne_zero) ((mem_zero_iff _).1 (zero ▸ mem))
  have inverse : ((I⁻¹ : FractionalIdealOf K) : Submodule (𝓞 K) K) = (1 / L.ideal :) :=
    (coe_inv_of_ne_zero _ ne).trans (by rw [IsLocalization.coeSubmodule_top]; rfl)
  exact inverse ▸ ⟨(coe_mul I I⁻¹).symm.trans ((congrArg _ (mul_inv_cancel₀ ne)).trans coe_one),
    fg_of_isNoetherianRing le_rfl I⁻¹⟩

/-- What LS19, Theorem 1.3 finds for `I'' = I' I⁻¹` and `w'/w`. -/
private theorem scale_iff (h : Models G Z B L χ) : L' = L.scale v ↔
    L'.ideal * (1 / L.ideal) = .span _ {v} ∧ v * star v = L'.weight * Ring.inverse L.weight := by
  rw [IdealLattice.ext_iff, IdealLattice.ideal_scale, smul_eq_span_mul, IdealLattice.weight_scale,
    (IsUnit.of_mul_eq_one_right _ h.inverse.1).mul_left_inj.symm, mul_assoc, h.inverse.1, mul_one, Ring.inverse_eq_inv,
    eq_mul_inv_iff_mul_eq₀ h.pos.isUnit.ne_zero, eq_comm (b := L'.weight)]

/-- PAPER. Section 31.6: if `I'' Ī''` is not generated by `w'/w`, there is no `v`. -/
theorem mul_conjugate_of_scale (h : Models G Z B L χ) (hv : L' = L.scale v) :
    L'.ideal * (1 / L.ideal) * conjugate (L'.ideal * (1 / L.ideal)) = .span _ {L'.weight * Ring.inverse L.weight} := by
  obtain ⟨span, norm⟩ := (scale_iff h).1 hv
  have principal : L'.ideal * (1 / L.ideal) = v • 1 := by rw [span, smul_eq_span_mul, mul_one]
  rw [principal, conjugate_smul, conjugate_one, LS.smul_mul_smul, smul_eq_span_mul, mul_one, mul_one, norm]

/-- What the steps from `I`, `w`, `I'`, `w'` to `v` need. -/
private structure Fit (L L' : IdealLattice (Cyclotomic a)) : Prop where
  fg : L.ideal.FG
  fg' : L'.ideal.FG
  fg_inv : (1 / L.ideal).FG
  pos : TotallyPositive (L'.weight * Ring.inverse L.weight)

private theorem fit (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ') : Fit L L' :=
  ⟨h.fg, h'.fg, h.inverse.2, h'.pos.mul h.pos.inverse⟩

/-- PAPER. Section 31.6: the test, and otherwise LS19, Theorem 1.3, decide whether there is a `v`. -/
theorem sure_relative [Routines] {ans : AllowedAnswers S} (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ') :
    (relative L L').Sure ans fun o => (∀ v ∈ o, L' = L.scale v) ∧ ((∃ v, L' = L.scale v) → o.isSome) := by
  refine .step_bind (.step_bind (.step_bind ?_))
  split
  · next fails => exact .pure ⟨nofun, fun ⟨v, hv⟩ => (of_decide_eq_true fails (mul_conjugate_of_scale h hv)).elim⟩
  · next passes =>
    simp only [scale_iff h]
    exact sure_principal ⟨(fit h h').fg'.mul (fit h h').fg_inv, (fit h h').pos, by simpa using passes⟩

/-- PAPER. Section 31.6: the other solutions are the products of one solution with the powers of `ζ`. -/
theorem scale_iff_eq_pow_mul (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ') (hv : L' = L.scale v) :
    L' = L.scale v' ↔ ∃ j : ℕ, v' = root a ^ j * v := by
  obtain ⟨span, norm⟩ := (scale_iff h).1 hv
  rw [scale_iff h, span, ← norm]
  constructor
  · rintro ⟨span', norm'⟩
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (span' ▸ Submodule.mem_span_singleton_self v')
    have finite : IsOfFinOrder u := isOfFinOrder_iff_mul_star.2 <| Subtype.ext <|
      mul_right_cancel₀ (norm ▸ (fit h h').pos.isUnit.ne_zero) <| by
        simpa [Subring.smul_def, mul_mul_mul_comm] using norm'
    have : NeZero (orderOf (u : K)) := ⟨((order K).subtype.toMonoidHom.isOfFinOrder finite).orderOf_pos.ne'⟩
    have dvd := Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf (u : K))
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 2 ^ (a + 1)), ite_eq_left (Nat.even_pow.2 (by simp))] at dvd
    obtain ⟨j, -, power⟩ := (primitive a).eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 dvd)
    exact ⟨j, power ▸ rfl⟩
  · rintro ⟨j, rfl⟩
    let ζ : order K := ⟨root a, (primitive a).isIntegral (by positivity)⟩
    have finite : IsOfFinOrder (ζ ^ j) :=
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, Subtype.ext (primitive a).pow_eq_one⟩).pow
    have unit : (ζ ^ j : K) * star (ζ ^ j : K) = 1 := congrArg Subtype.val (isOfFinOrder_iff_mul_star.1 finite)
    exact ⟨(Submodule.span_singleton_smul_eq finite.isUnit v).symm, by rw [star_mul', mul_mul_mul_comm, unit, one_mul]⟩

/-- The group that `ζ` generates. -/
private theorem exists_group (valid : Valid G Z) : ∃ H, Generates [ratM Z] H ∧ Iso.IsTwoGroup H ∧
    ∀ j : ℕ, ∃ α ∈ H, α.1 = ratM Z ^ j := by
  have period : ratM Z ^ 2 ^ (a + 1) = 1 := by
    rw [pow_succ, pow_mul, show ratM Z ^ 2 ^ a = -1 from map_pow_eq_neg_one _ valid.module, neg_one_sq]
  let ζ : GL (Fin (2 ^ a)) ℚ := Units.ofPowEqOne _ _ period (by positivity)
  have order : ζ ^ 2 ^ (a + 1) = 1 := Units.ext period
  refine ⟨Subgroup.zpowers ζ, ?_, ⟨_, rfl, ?_, fun g => ⟨a + 1, ?_⟩⟩, fun j => ⟨ζ ^ j, ⟨j, by simp⟩, rfl⟩⟩
  · rw [Pair.Generates, Subgroup.zpowers_eq_closure]
    congr 2 with h
    simp [Units.ext_iff, ζ]
  · exact finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, order⟩)
  · obtain ⟨_, j, rfl⟩ := g
    refine Subtype.ext (show (ζ ^ j) ^ 2 ^ (a + 1) = 1 from ?_)
    rw [← zpow_natCast, zpow_comm, zpow_natCast, order, _root_.one_zpow]

private theorem Valid.mem_aut (valid : Valid G Z) :
    ratM Z ∈ Exchange.IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G) (integerVectors _) (ratM Z) := by
  have unit : IsUnit Z := (isUnit_pow_iff (NeZero.ne (2 ^ a))).1 (valid.module ▸ isUnit_one.neg)
  refine ⟨Iso.isIsometry_iff.1 ⟨unit, ?_⟩, rfl⟩
  simpa only [Matrix.map_mul] using! congrArg ratM valid.isometry

/-- If there is no `v`, the list of the `φ_i` is empty. -/
private theorem solves_nil (valid : Valid G Z) (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ')
    (none : ∀ v, L' ≠ L.scale v) : Solves G G' Z Z' ([], [ratM Z]) := by
  obtain ⟨H, generates, two, -⟩ := exists_group valid
  refine ⟨nofun, by simpa using valid.mem_aut, H, generates, two, fun g hg => ?_⟩
  obtain ⟨v, scaled, -⟩ := (mem_isomPi_iff h h').1 hg
  exact (none v scaled).elim

private theorem solves_singleton (valid : Valid G Z) (h : Models G Z B L χ) (h' : Models G' Z' B' L' χ')
    (hv : L' = L.scale v) : Solves G G' Z Z' ([B' * Algebra.leftMulMatrix (basisQ K) v * B⁻¹], [ratM Z]) := by
  obtain ⟨H, generates, two, powers⟩ := exists_group valid
  generalize hφ : B' * Algebra.leftMulMatrix (basisQ K) v * B⁻¹ = φ
  have apply (x) : φ *ᵥ χ x = χ' (v * x) := by
    rw [← hφ, ← mulVec_mulVec, ← mulVec_mulVec, inv_mulVec h.coords, ← QL.equivFun_mul, ← coordQ, h'.coords]
  have mem := (mem_isomPi_iff h h').2 ⟨v, hv, apply⟩
  obtain ⟨ψ, left, -⟩ := mem.1.exists_inv valid.form.map_intCast
  refine ⟨by simpa using mem, by simpa using valid.mem_aut, H, generates, two, fun g hg => ?_⟩
  obtain ⟨v', scaled, apply'⟩ := (mem_isomPi_iff h h').1 hg
  obtain ⟨j, rfl⟩ := (scale_iff_eq_pow_mul h h' hv).1 scaled
  obtain ⟨α, member, power⟩ := powers j
  have product : g = φ * α.1 := ext_iff_mulVec.2 <| χ.surjective.forall.2 fun x => by
    rw [apply', ← mulVec_mulVec, power, ← h.root, apply, mul_comm _ v, mul_assoc]
  refine ⟨(0, ⟨α, member⟩), product, fun p hp => Prod.ext (Fin.eq_zero _) (Subtype.ext (Units.ext ?_))⟩
  have same : φ * p.2.1.1 = φ * α.1 := by simpa [product] using hp.symm
  simpa only [← Matrix.mul_assoc, left, Matrix.one_mul] using congrArg (ψ * ·) same

theorem sure_text [Routines] {ans : AllowedAnswers S} (valid : Valid G Z) (valid' : Valid G' Z') :
    (text G G' Z Z').Sure ans (Solves G G' Z Z') := by
  refine .step_bind <| .step_bind <| (sure_ideal valid).bind fun p ⟨χ, h, _, inverse⟩ =>
    (sure_ideal valid').bind fun p' ⟨χ', h', _⟩ => ?_
  refine (sure_relative h h').bind fun o ⟨found, complete⟩ => .step ?_
  cases o with
  | none => exact solves_nil valid h h' fun v hv => nomatch complete ⟨v, hv⟩
  | some v => exact inverse ▸ solves_singleton valid h h' (found v rfl)

end

/-! ## Time -/

section
variable {Γ : Ctx} {a : Γ.ι → ℕ} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {G G' Z Z' : ∀ i, Square (a i) ℤ}

/-- The lattice `L_(I,1/z)`. -/
@[poly 2000] private theorem poly_lattice_inverse {I : ∀ i, Submodule (order (Cyclotomic (a i))) (Cyclotomic (a i))}
    {z : ∀ i, Cyclotomic (a i)} (hI : Poly Γ I) (hz : Poly Γ z) :
    Poly Γ (β := fun i => IdealLattice (Cyclotomic (a i))) fun i => (I i, Ring.inverse (z i)) :=
  poly_idealLattice hI (TableAlg.poly_inverse hz) (hz.congr fun _ => by
    simp [IdealLattice.weight, Ring.inverse_eq_inv'])

private theorem feas_ideal {T : ∀ i, Square (a i) ℚ} (h1 : Poly Γ fun i => (1 : Cyclotomic (a i))) (hT : Poly Γ T)
    (hG : Poly Γ G) (hZ : Poly Γ Z) : Feas Γ (pace := pace) ans fun i => ideal (T i) (G i) (Z i) := by
  have dim := hG.enum_of_matrix
  poly [ideal, ratM]

/-- The inverse of a fractional ideal that contains `1` lies in the order. -/
private theorem poly_frac_inv {I : ∀ i, Submodule (order (Cyclotomic (a i))) (Cyclotomic (a i))} (hI : Poly Γ I)
    (fg : ∀ i, (I i).FG) (one : ∀ i, 1 ∈ I i) : Poly Γ fun i => 1 / I i := by
  have h1 := poly_one_of_frac hI
  have quotient : Poly Γ fun i => (1 : Submodule _ (Cyclotomic (a i))).colon (I i) :=
    poly_colon .self h1 (poly_frac_one h1) hI (fun _ => fg_one) fg
  refine (poly_toFrac quotient).congr fun i => ?_
  ext x
  rw [Submodule.mem_div_iff_forall_mul_mem]
  refine ⟨?_, fun h => ⟨⟨x, mem_one_iff.1 (by simpa using h 1 (one i))⟩, Submodule.mem_colon.2 h, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact Submodule.mem_colon.1 hy

variable [Routines] [Routines.Fast]

private theorem feas_relative {L L' : ∀ i, IdealLattice (Cyclotomic (a i))} (hL : Poly Γ L) (hL' : Poly Γ L')
    (fit : ∀ i, Fit (L i) (L' i)) (one : ∀ i, 1 ∈ (L i).ideal) :
    Feas Γ (pace := pace) ans fun i => relative (L i) (L' i) := by
  have fg i := (fit i).fg'.mul (fit i).fg_inv
  have product i := (fg i).mul (fg_conjugate (fg i))
  simp only [relative, Alg.bind_eq]
  keep quotient := poly_frac_mul (poly_ideal hL') (poly_frac_inv (poly_ideal hL) (fit · |>.fg) one) (fit · |>.fg')
    (fit · |>.fg_inv)
  keep weight := by poly
  have inverse : Poly Γ fun i => Ring.inverse ((L' i).weight * Ring.inverse (L i).weight) :=
    ((poly_weight hL).ring_mul (poly_inverse_weight hL')).congr fun _ => by simp [Ring.inverse_eq_inv']
  refine .step_test (by poly) (by poly)
    (feas_principal (poly_idealLattice quotient.weaken⁺ weight.weaken⁺ inverse.weaken⁺) fun p =>
      ⟨fg _, (fit _).pos, not_not.1 p.2⟩)

theorem feas_text (hG : Poly Γ G) (hG' : Poly Γ G') (hZ : Poly Γ Z) (hZ' : Poly Γ Z')
    (valid : ∀ i, Valid (G i) (Z i)) (valid' : ∀ i, Valid (G' i) (Z' i)) :
    Feas Γ (pace := pace) ans fun i => text (G i) (G' i) (Z i) (Z' i) := by
  simp only [text, Alg.bind_eq]
  keep one := poly_one hG.enum_of_matrix
  keep traces := Described.poly_traceInverse one
  refine .bind (feas_ideal one traces hG hZ) (.bind (by poly [feas_ideal])
    (.bind (feas_relative Poly.var.weaken.snd Poly.var.snd (fun p => ?_) fun p => ?_) (by poly [ratM])))
  · obtain ⟨χ, h, -⟩ := sure_ideal (valid _) _ p.1.2.2
    obtain ⟨χ', h', -⟩ := sure_ideal (valid' _) _ p.2.2
    exact fit h h'
  · exact (sure_ideal (valid _) _ p.1.2.2).elim fun _ h => h.2.1

end

/-! ## The program -/

/-- There are inputs: `ℤ²` with the rotation by a right angle. -/
instance : Nonempty Instance :=
  have valid : Valid (a := 1) 1 (show Matrix (Fin 2) (Fin 2) ℤ from !![0, -1; 1, 0]) :=
    ⟨posDef_map_intCast_iff.1 (by simpa using PosDef.one (R := ℚ)), by decide, by decide⟩
  ⟨⟨1, _, _, _, _, valid, valid⟩⟩

theorem exists_solvedBy : ∃ᵈ (s : Machine.Source) (C : ℕ), SolvedBy s.plain C := by
  let data (x : Instance) := (x.G, x.G', x.Z, x.Z')
  have input : Poly (.given data) data := .given
  have fast : Brisk (.given data) (fun _ => ⊤) fun x => text (S := noInterface) x.G x.G' x.Z x.Z' :=
    feas_text input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd (·.valid) (·.valid')
  obtain ⟨s, C, runs⟩ := fast.exists_fp fun _ => sure_val _
  obtain ⟨E, -, events⟩ := fast.events
  refine ⟨s, C, _, runs C le_rfl, fun x => ?_⟩
  have := Halts.of_events (events x)
  exact (sure_text x.valid x.valid').val

end QL.RankOne

/-! ## Corollary 39.8 for `u = 1` -/

namespace QL.Iso

open Matrix Module QL.Pair QL.Eight Alg

/-- The orthogonal sum of one copy of the standard `A`-lattice is the standard `A`-lattice. -/
private theorem isStdIso_one {A : Type} [CommRing A] {bar : A ≃+* A} {n m : ℕ} {b : Basis (Fin n) ℤ A}
    {S : Matrix (Fin m) (Fin m) ℚ} {ρ : A →+* Matrix (Fin m) (Fin m) ℚ} {φ : Matrix (Fin 1 × Fin n) (Fin m) ℚ} :
    IsStdIso bar b 1 S (integerVectors _) ρ φ ↔
      IsAIso S (integerVectors _) ρ (traceForm bar b) (integerVectors _) (regular b) (of fun k => φ (0, k)) := by
  have form : φᵀ * copies 1 _ (traceForm bar b) * φ =
      (of fun k => φ (0, k))ᵀ * traceForm bar b * of fun k => φ (0, k) := by
    ext
    simp [copies, mul_apply, Fintype.sum_prod_type]
  have onto : act φ (integerVectors _) = integerVectors _ ↔ act (of fun k => φ (0, k))
    (integerVectors _) = integerVectors _ := by
    simp only [SetLike.ext_iff, mem_act]
    refine ((Equiv.uniqueProd (Fin n) (Fin 1)).arrowCongr (.refl ℚ)).forall_congr fun y =>
      iff_congr (exists_congr fun x => and_congr_right' ?_) ?_
    · simp [funext_iff, mulVec]
    · exact Prod.forall.trans Fin.forall_fin_one
  have linear (a) : φ * ρ a = copies 1 _ (regular b a) * φ ↔
      (of fun k => φ (0, k)) * ρ a = regular b a * of fun k => φ (0, k) := by
    simp [← Matrix.ext_iff, copies, mul_apply, Fintype.sum_prod_type, Fin.forall_fin_one]
  exact ⟨fun h => ⟨⟨form ▸ h.isometry.form, onto.1 h.isometry.onto⟩, fun a => (linear a).1 (h.linear a)⟩,
    fun h => ⟨⟨form ▸ h.isometry.form, onto.2 h.isometry.onto⟩, fun a => (linear a).2 (h.linear a)⟩⟩

/-- Section 31.1, Further results, and after Corollary 39.8, on the machine. -/
theorem exists_standardRankOne : ∃ᵈ (s : Machine.Source) (C : ℕ), StandardRankOne s.plain C := by
  let data (x : {x : CMData // x.Valid}) := x.1
  have fast : Brisk (.given data) (fun _ => ⊤) fun x => LS.isomorphism (S := noInterface) x.1 :=
    LS.feas_isomorphism .given (·.2)
  obtain ⟨s, C, runs⟩ := fast.exists_fp fun _ => sure_val _
  obtain ⟨E, -, events⟩ := fast.events
  refine ⟨s, C, _, runs C le_rfl, fun x A _ bar b ρ gives => ?_⟩
  have := Halts.of_events (events x)
  obtain ⟨found, none⟩ := (LS.sure_isomorphism x.2).val A bar b _ gives
  have hG : Matrix.PosDef x.1.G := posDef_map_intCast_iff.1 gives.lattice.posDef
  refine ⟨fun φ hφ => ?_, fun nothing φ iso => ?_⟩
  · obtain ⟨Φ, rfl⟩ := exists_int_of_mulVec_mem_std fun _ => (found φ hφ).isometry.mulVec_mem
    exact ⟨Φ, rfl, (isStdIso_iff hG (Φ := of fun p => Φ p.2)).1 (isStdIso_one.2 (found _ hφ))⟩
  · obtain ⟨ψ, std⟩ := exists_isStdIso (b := b) hG iso
    exact none nothing _ (isStdIso_one.1 std)

end QL.Iso
