/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Ideals
public import QLStatement.P01.Text.Decoding.Samples
import QL.P01.MLWE.Lattice
import QL.P01.MLWE.Data
public import QL.P01.MLWE.Uniform

/-! The `ℤ`-basis of `Λ_A` (text after Definition 12.1): the vectors `ζⁱ (f, Â f)` and `ζⁱ (0, q f')`; the Gram matrix,
the matrix of `ζ` and the target `t = (0, u)` in this basis. -/

namespace QL.MLWE

open Matrix Negacyclic

variable {n q d m : ℕ} [NeZero n]

@[simp] public theorem red_liftQ [NeZero q] (x : NegacyclicMod n q) : reduceCoefficients q (liftQ x) = x :=
  coefficients_injective (funext fun j => by simp [liftQ])

@[simp] public theorem modQ_liftQ [NeZero q] {ι : Type} (u : ι → NegacyclicMod n q) :
    reduceVector q (fun i => liftQ (u i)) = u :=
  funext fun _ => red_liftQ _

/-- For every representative `Â` of `A` the columns of `basisOf q Â` generate `Λ_A` over `R`. -/
theorem mem_qary_map_iff {Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n)} {z : Fin d ⊕ Fin m → Negacyclic ℤ n} :
    z ∈ qary (Â.map (reduceCoefficients q)) ↔ ∃ x, basisOf q Â *ᵥ x = z := by
  have hA (x : Fin d → Negacyclic ℤ n) (i : Fin m) :
      reduceCoefficients q ((Â *ᵥ x) i) = (Â.map (reduceCoefficients q) *ᵥ reduceVector q x) i := by
    simp [mulVec, dotProduct]
  refine ⟨fun h => ?_, ?_⟩
  · have (i : Fin m) : ∃ y, y * (q : Negacyclic ℤ n) = z (.inr i) - (Â *ᵥ z ∘ Sum.inl) i :=
      Ideal.mem_span_singleton'.1 (reduce_eq_reduce_iff.1 ((congrFun h i).trans (hA _ i).symm))
    choose y hy using this
    refine ⟨Sum.elim (z ∘ Sum.inl) y, ?_⟩
    ext (i | i) <;> simp [basisOf, fromBlocks_mulVec, mul_comm, hy]
  · rintro ⟨x, rfl⟩
    ext i
    simp [basisOf, fromBlocks_mulVec, hA, Function.comp_def]

/-- The vectors `ζⁱ (f, Â f)` and `ζⁱ (0, q f')`. -/
@[expose] public noncomputable def basisVec (q : ℕ) (Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n))
    (p : Fin n × (Fin d ⊕ Fin m)) : Fin d ⊕ Fin m → Negacyclic ℤ n :=
  zeta ℤ n ^ (p.1 : ℕ) • p.2.elim (fun f => Sum.elim (Pi.single f 1) (Â *ᵥ Pi.single f 1))
    fun f' => Sum.elim 0 (q • Pi.single f' 1)

private theorem basisVec_eq (Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n)) (j : Fin n) (p : Fin d ⊕ Fin m) :
    basisVec q Â (j, p) = basisOf q Â *ᵥ (zeta ℤ n ^ (j : ℕ) • Pi.single p 1) := by
  rw [mulVec_smul, basisVec]
  congr 1
  rcases p with f | f <;> ext (i | i) <;> simp [basisOf, Pi.single_apply, diagonal_apply, one_apply]

/-- After Definition 12.1: for every representative `Â` of `A` these vectors form a `ℤ`-basis of `Λ_A`. -/
public theorem basisVec_spec (hq : q ≠ 0) (Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n)) :
    LinearIndependent ℤ (basisVec q Â) ∧
      Submodule.span ℤ (Set.range (basisVec q Â)) = (qary (Â.map (reduceCoefficients q))).restrictScalars ℤ := by
  let φ := (basisOf q Â).mulVecLin.restrictScalars ℤ
  let b := (basis ℤ n).smulTower (Pi.basisFun (Negacyclic ℤ n) (Fin d ⊕ Fin m))
  have e : basisVec q Â = φ ∘ b := by
    funext ⟨j, p⟩
    simp [φ, b, basis_apply, basisVec_eq, mulVec_smul]
  rw [e, Set.range_comp, Submodule.span_image, b.span_eq]
  refine ⟨b.linearIndependent.map' φ (LinearMap.ker_eq_bot'.2 fun x hx => ?_),
    Submodule.ext fun z => by simp [φ, mem_qary_map_iff]⟩
  have hφ : φ x = Sum.elim (x ∘ .inl) (Â *ᵥ x ∘ .inl + q • x ∘ .inr) := by
    ext (i | i) <;> simp [φ, basisOf, fromBlocks_mulVec]
  rw [hφ] at hx
  have h₁ : x ∘ .inl = 0 := funext fun i => congrFun hx (.inl i)
  have h₂ : q • x ∘ Sum.inr = 0 := funext fun i => by simpa [h₁] using congrFun hx (.inr i)
  exact funext fun
    | .inl i => congrFun h₁ i
    | .inr i => congrFun ((smul_eq_zero_iff_right (Int.natCast_ne_zero.2 hq)).1 ((natCast_zsmul ..).trans h₂)) i

public theorem mem_qary_iff [NeZero q] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)}
    {z : Fin d ⊕ Fin m → Negacyclic ℤ n} :
    z ∈ qary A ↔ ∃ x, basisR A *ᵥ x = z := by
  have e : (A.map liftQ).map (reduceCoefficients q) = A := by ext1; simp
  rw [basisR, ← mem_qary_map_iff, e]

private theorem basisQ_mulVec (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (x : Fin ((d + m) * n) → ℤ) (p) :
    (basisQ A *ᵥ fun l => (x l : ℚ)) p = ((basisR A *ᵥ rowsEquiv.symm (x ∘ (ix d m n).symm)) p.1).coefficients p.2 := by
  rw [← rowsEquiv_apply, ← expand_mulVec, LinearEquiv.apply_symm_apply, basisQ, expand_map, submatrix_mulVec_equiv]
  exact ((Int.castRingHom ℚ).map_mulVec ..).symm

/-- The point with the coordinates `x`, as a combination over `R`. -/
public theorem pointOf_eq (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (x : Fin ((d + m) * n) → ℤ) :
    pointOf (basisQ A) x = basisR A *ᵥ rowsEquiv.symm (x ∘ (ix d m n).symm) :=
  funext fun i => coefficients_injective
    (funext fun j => by rw [pointOf, coefficients_ofCoefficients, basisQ_mulVec, Rat.num_intCast])

/-- The basis in which the algorithm of Corollary 12.2 writes `Λ_A` is this basis, for the representative with
coefficients in `[0, q)`. -/
public theorem pointOf_single (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (l : Fin ((d + m) * n)) :
    pointOf (basisQ A) (Pi.single l 1) = basisVec q (A.map liftQ) (ix d m n l).swap := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (ix d m n).symm.surjective l
  rw [pointOf_eq, Equiv.apply_symm_apply, Prod.swap_prod_mk, basisVec_eq, basisR]
  congr 1
  refine rowsEquiv.symm_apply_eq.2 (funext fun ⟨p', j'⟩ => ?_)
  obtain rfl | ne := eq_or_ne p' p
  · simp [Pi.single_apply, coefficients_zeta_pow]
  · simp [ne]

/-- From coordinates in the basis to Euclidean space. -/
@[expose] public noncomputable def realize (ω : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    (Fin ((d + m) * n) → ℚ) →ₗ[ℚ] EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) where
  toFun x := WithLp.toLp 2 fun p => weight d m ω p.1 * ((basisQ A *ᵥ x) p : ℚ)
  map_add' x y := by ext p; simp [mulVec_add, mul_add]
  map_smul' c x := by ext p; simp [mulVec_smul, Rat.smul_def, mul_left_comm]

variable {ω : ℝ} {ωsq : ℚ} (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))

theorem basisQ_mul_zetaMat : basisQ A * zetaMat d m n = expand (scalar _ (zeta ℚ n)) * basisQ A := by
  rw [basisQ, zetaMat, submatrix_mul_equiv, ← expandHom_apply, ← expandHom_apply, ← map_mul,
    ← (scalar_commute _ (fun _ => .all ..) _).eq, map_mul]
  rfl

theorem det_basisR : (expand ((basisR A).map toRat)).det = ((q : ℚ) ^ m) ^ n := by
  rw [det_expand, ← RingHom.mapMatrix_apply, ← RingHom.map_det, basisR, basisOf, det_fromBlocks_zero₁₂]
  simp [map_natCast, ← diagonal_natCast, pow_right_comm]

theorem basisQ_injective [NeZero q] : Function.Injective (basisQ A).mulVec := fun x y h => by
  have := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det (expand ((basisR A).map toRat))).2 (by simp [det_basisR, NeZero.ne]))
  simp only [basisQ, submatrix_mulVec_equiv, Function.comp_id] at h
  exact (ix d m n).symm.surjective.injective_comp_right (this h)

theorem bijective_coords : Function.Bijective fun x : Fin ((d + m) * n) → ℤ => rowsEquiv.symm (x ∘ (ix d m n).symm) :=
  rowsEquiv.symm.bijective.comp (ix d m n).symm.bijective.comp_right

public theorem basisQ_mulVec_intCast (x : Fin ((d + m) * n) → ℤ) (p : (Fin d ⊕ Fin m) × Fin n) :
    (basisQ A *ᵥ fun l => (x l : ℚ)) p = (pointOf (basisQ A) x p.1).coefficients p.2 := by
  rw [pointOf_eq, basisQ_mulVec]

theorem dotProduct_gramA (x y : Fin ((d + m) * n) → ℚ) : x ⬝ᵥ gramA (basisQ A) ωsq *ᵥ y =
    ∑ p, Sum.elim (fun _ => ωsq) (fun _ => 1) p.1 * ((basisQ A *ᵥ x) p * (basisQ A *ᵥ y) p) := by
  rw [gramA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, mulVec_diagonal, mul_left_comm]

public theorem realize_intCast (x : Fin ((d + m) * n) → ℤ) :
    realize ω A (fun l => (x l : ℚ)) = embedVec (weight d m ω) (pointOf (basisQ A) x) := by
  ext p
  simp [realize, basisQ_mulVec_intCast]

public theorem inner_realize (h : ω ^ 2 = ωsq) (x y : Fin ((d + m) * n) → ℚ) :
    inner ℝ (realize ω A x) (realize ω A y) = (x ⬝ᵥ gramA (basisQ A) ωsq *ᵥ y : ℚ) := by
  rw [dotProduct_gramA, PiLp.inner_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i | i, j⟩ - <;> simp [realize, weight, ← h] <;> ring

public theorem realize_zetaMat (x : Fin ((d + m) * n) → ℚ) :
    realize ω A (zetaMat d m n *ᵥ x) = zetaVec _ n (realize ω A x) := by
  ext p
  simp only [realize, LinearMap.coe_mk, AddHom.coe_mk, mulVec_mulVec, basisQ_mul_zetaMat, zetaVec_apply]
  rw [← mulVec_mulVec, expand_zeta_mulVec]
  split_ifs <;> simp

public theorem realize_target [NeZero q] (u : Fin m → NegacyclicMod n q) :
    realize ω A (target d u) = point ω 0 fun i => liftQ (u i) := by
  have h : (q : ℚ) • target d u = fun l =>
      ((rowsEquiv (Sum.elim 0 fun i => liftQ (u i)) (ix d m n l) : ℤ) : ℚ) := by
    ext l
    cases h : (ix d m n l).1 <;> simp [target, h, mul_div_cancel₀, NeZero.ne]
  refine smul_right_injective _ (NeZero.ne (q : ℚ)) ?_
  simp only [← map_smul, h, realize_intCast, Nat.cast_smul_eq_nsmul, ← map_nsmul]
  congr 1
  ext (i | i) <;> simp [pointOf_eq, basisR, basisOf, fromBlocks_mulVec, Function.comp_def, ← Pi.zero_def]

public theorem mem_latA_iff [NeZero q] {y : EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n)} :
    y ∈ latA ω A ↔ ∃ x : Fin ((d + m) * n) → ℤ, realize ω A (fun l => (x l : ℚ)) = y := by
  simp only [latA, mem_modLat, mem_qary_iff, realize_intCast, pointOf_eq, exists_exists_eq_and]
  exact bijective_coords.2.exists

public theorem realize_injective [NeZero q] (hω : ω ≠ 0) : Function.Injective (realize ω A) := by
  refine fun x y h => basisQ_injective A (funext fun p => ?_)
  have hw : weight d m ω p.1 ≠ 0 := by cases p.1 <;> simp [weight, hω]
  exact_mod_cast mul_left_cancel₀ hw (congrArg (· p) h)

public theorem posDef_gramA [NeZero q] (h : 0 < ωsq) : (gramA (basisQ A) ωsq).PosDef := by
  refine PosDef.conjTranspose_mul_mul_same (.diagonal ?_) (basisQ_injective A)
  rintro ⟨i | i, j⟩ <;> simp [h]

/-- (12.1) in coordinates: `solutionOf` is a bijection from `ℤ^(kn)` onto the solutions. -/
public theorem bijOn_solutionOf [NeZero q] (u : Fin m → NegacyclicMod n q) :
    Set.BijOn (solutionOf (basisQ A) u) Set.univ {p | IsSolution A u p.1 p.2} := by
  have h := bijOn_solutions A fun i => liftQ (u i)
  rw [modQ_liftQ] at h
  have e {x p} : solutionOf (basisQ A) u x = p ↔
      pointOf (basisQ A) x = Sum.elim p.1 ((fun i => liftQ (u i)) - p.2) := by
    simp [solutionOf, Prod.ext_iff, funext_iff, sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hx⟩ := h.surjOn (mem_qary_iff.2 ⟨_, (pointOf_eq ..).symm⟩ : pointOf (basisQ A) x ∈ _)
    rwa [e.2 hx.symm]
  · have : (fun l => (x l : ℚ)) = fun l => (y l : ℚ) := realize_injective A one_ne_zero <| by
      rw [realize_intCast, realize_intCast, e.1 hxy, ← e.1 rfl]
    exact funext fun l => Int.cast_injective (congrFun this l)
  · obtain ⟨x, hx⟩ := bijective_coords.2.exists.1 (mem_qary_iff.1 (h.mapsTo hp))
    exact ⟨x, trivial, e.2 ((pointOf_eq ..).trans hx)⟩

/-- The distance from the target is the norm of the solution. -/
public theorem norm_target_sub [NeZero q] (u : Fin m → NegacyclicMod n q) (x : Fin ((d + m) * n) → ℤ) :
    ‖realize ω A (target d u) - realize ω A (fun l => (x l : ℚ))‖ =
      normW ω (solutionOf (basisQ A) u x).1 (solutionOf (basisQ A) u x).2 := by
  rw [realize_target, realize_intCast, ← norm_point_sub ω fun i => liftQ (u i)]
  congr 3
  ext (i | i) <;> simp [solutionOf]

end QL.MLWE
