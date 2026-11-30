/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Separating
public import QL.Algo.Field.Given.Base
public import QL.Algo.Field.Roots.Poly
import Mathlib.LinearAlgebra.Lagrange
import QL.Algo.Field.Roots.Interpolate
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Logs.Basic
import QL.Data.Matrix.Det
import QL.LinAlg.Matrix.Inverse

/-! # A primitive element of a number field, its conjugates and their approximations -/

public section

namespace QL.NumberFields

open NumberField Module Matrix Polynomial Roots

section One

variable {K : Type} [Field K] [NumberField K] [Based K]

variable (K) in
/-- The primitive element `γ`. -/
@[expose] noncomputable def primitive : K := candidate K (separating K)

variable (K) in
/-- The coefficients of the characteristic polynomial of the primitive element. -/
@[expose] noncomputable def primPoly : Fin (finrank ℚ K + 1) → ℤ := charCoeffs (primitive K)

theorem map_charpoly (x : K) :
    (Algebra.leftMulMatrix (basisQ K) x).charpoly.map (Rat.castHom ℂ) = ∏ σ : K →+* ℂ, (X - C (σ x)) := by
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective (Rat.castHom ℂ).injective).mono ?_)
  rintro _ ⟨r, rfl⟩
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap ℚ K r - x)
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ => σ (algebraMap ℚ K r - x)) _ fun _ => rfl,
    Algebra.norm_eq_matrix_det (basisQ K), map_sub, AlgHom.commutes] at h
  rw [Set.mem_ofPred_eq, eval_map, eval₂_at_apply, eval_charpoly, eval_prod]
  exact h.trans (by simp)

theorem powerMat_mulVec (x : K) (p : Fin (finrank ℚ K) → ℚ) :
    powerMat x *ᵥ p = coordQ (∑ j, (p j : K) * x ^ (j : ℕ)) := by
  ext i
  simp only [← Rat.smul_def, coordQ, map_sum, map_smul]
  simp [powerMat, mulVec, dotProduct, mul_comm]

private theorem eval_ofFn {m : ℕ} (v : Fin m → ℂ) (y : ℂ) : (ofFn m v).eval y = ∑ j, v j * y ^ (j : ℕ) := by
  simp [ofFn_eq_sum_monomial, eval_finsetSum]

private theorem ofFn_eq_zero {m : ℕ} {v : Fin m → ℂ} (h : ofFn m v = 0) (j) : v j = 0 := by
  rw [← ofFn_coeff_eq_val_of_lt v j.2, h, coeff_zero]

private theorem eq_sum_powers {x : K} (h : (powerMat x).det ≠ 0) (y : K) :
    ∑ j, (((powerMat x)⁻¹ *ᵥ coordQ y) j : K) * x ^ (j : ℕ) = y := (basisQ K).equivFun.injective <| by
  rw [← coordQ, ← powerMat_mulVec, mulVec_inv_cancel _ h.isUnit]

/-- The test: the powers of `x` are a basis if and only if the conjugates of `x` are distinct. -/
theorem det_powerMat_ne_zero_iff (x : K) : (powerMat x).det ≠ 0 ↔ Function.Injective fun σ : K →+* ℂ => σ x := by
  refine ⟨fun h φ ψ (e : φ x = ψ x) => RingHom.ext fun y => by rw [← eq_sum_powers h y]; simp [e], fun h h0 => ?_⟩
  obtain ⟨p, hp, e⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [powerMat_mulVec, coordQ, LinearEquiv.map_eq_zero_iff] at e
  refine hp (funext fun j => Rat.cast_eq_zero.1 (ofFn_eq_zero (v := fun j => (p j : ℂ))
    (eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ h.injOn ?_ fun σ _ => ?_) j))
  · simpa [Embeddings.card] using ofFn_degree_lt fun j => (p j : ℂ)
  · simpa [eval_ofFn] using congrArg σ e

/-- The conjugates are distinct if and only if the characteristic polynomial is squarefree. -/
theorem squarefree_charpoly_iff (x : K) : Squarefree (Algebra.leftMulMatrix (basisQ K) x).charpoly ↔
    Function.Injective fun σ : K →+* ℂ => σ x := by
  rw [← PerfectField.separable_iff_squarefree, ← separable_map (Rat.castHom ℂ), map_charpoly,
    separable_prod_X_sub_C_iff]

/-- Proof of P01 Lemma 29.8 (b): for some `t ≤ n³` the numbers `z_σ` are distinct, as for `σ ≠ σ'` the polynomial
`∑ (σ(o_i) - σ'(o_i)) X^i` is nonzero, of degree below `n`. -/
theorem exists_candidate : ∃ t ≤ finrank ℚ K ^ 3, Function.Injective fun σ : K →+* ℂ => σ (candidate K t) := by
  set n := finrank ℚ K
  let g (p : (K →+* ℂ) × (K →+* ℂ)) := ofFn n fun i => p.1 (basisQ K i) - p.2 (basisQ K i)
  have hg (p) (hp : p ∈ Finset.univ.offDiag) : g p ≠ 0 :=
    fun h => (Finset.mem_offDiag.1 hp).2.2 (RingHom.ext fun y => by
    rw [← (basisQ K).sum_equivFun y]
    simp only [map_sum, map_rat_smul, fun i => sub_eq_zero.1 (ofFn_eq_zero h i)])
  have hd : (∏ p ∈ Finset.univ.offDiag, g p).natDegree < Fintype.card (Fin (n ^ 3 + 1)) := by
    refine (natDegree_prod_le ..).trans_lt ((Finset.sum_le_card_nsmul _ _ n fun p _ =>
      (ofFn_natDegree_lt finrank_pos _).le).trans_lt ?_)
    simp only [Finset.offDiag_card, Finset.card_univ, Embeddings.card, smul_eq_mul, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right n (Nat.sub_le (n * n) n)]
  by_contra! h
  refine Finset.prod_ne_zero_iff.2 hg (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun t : Fin (n ^ 3 + 1) => ((t : ℕ) : ℂ)) (Nat.cast_injective.comp Fin.val_injective) (fun t => ?_) hd)
  obtain ⟨σ, σ', e, ne⟩ := Function.not_injective_iff.1 (h t (Nat.lt_succ_iff.1 t.2))
  rw [eval_prod]
  refine Finset.prod_eq_zero (i := (σ, σ')) (by simpa using ne) ?_
  simpa [g, eval_ofFn, element, Algebra.smul_def, candidate, mul_comm, mul_sub, sub_eq_zero] using e

theorem injective_primitive : Function.Injective fun σ : K →+* ℂ => σ (primitive K) := by
  classical
  obtain ⟨t, ht, h⟩ := exists_candidate (K := K)
  rw [primitive, separating, ← squarefree_charpoly_iff]
  cases e : (List.range (finrank ℚ K ^ 3 + 1)).find? fun t => Squarefree (charPoly (candidate K t)) with
  | none => simpa [squarefree_charpoly_iff, h] using List.find?_eq_none.1 e t (by simpa using Nat.lt_succ_of_le ht)
  | some s => simpa using List.find?_some e

private theorem det_primitive : (powerMat (primitive K)).det ≠ 0 := (det_powerMat_ne_zero_iff _).2 injective_primitive

private theorem map_primPoly :
    (ofFn _ (primPoly K)).map (Int.castRingHom ℚ) = (Algebra.leftMulMatrix (basisQ K) (primitive K)).charpoly := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℤ, Algebra.leftMulMatrix (basisQ K) (primitive K) = A.map (Int.castRingHom ℚ) := by
    rw [primitive]
    generalize separating K = t
    exact ⟨of fun l j => ∑ i : Fin _, (t : ℤ) ^ (i : ℕ) * mulTable (given (K := K)).o i j l, by
      ext; simp only [QL.leftMulMatrix_eq_table, coordQ_basis_mul, candidate, coordQ_elt]; simp [dotProduct]⟩
  rw [hA, charpoly_map]
  congr 1
  ext i
  by_cases h : i < finrank ℚ K + 1
  · rw [ofFn_coeff_eq_val_of_lt _ h, primPoly, charCoeffs, charPoly, hA, charpoly_map, coeff_map]
    simp
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by simp; omega)]

theorem map_primPoly_complex :
    (ofFn _ (primPoly K)).map (Int.castRingHom ℂ) = ∏ σ : K →+* ℂ, (X - C (σ (primitive K))) := by
  rw [← map_charpoly, ← map_primPoly, Polynomial.map_map]
  congr 1

theorem roots_primPoly : ((ofFn _ (primPoly K)).map (Int.castRingHom ℂ)).roots =
    Finset.univ.val.map fun σ : K →+* ℂ => σ (primitive K) := by
  rw [map_primPoly_complex, ← roots_multiset_prod_X_sub_C (Multiset.map _ _), Multiset.map_map]
  rfl

/-- The coefficients of the polynomial `P` of degree less than `n` with `x = P(γ)`. -/
@[expose] noncomputable def powerCoords (x : K) : Fin (finrank ℚ K) → ℚ := (powerMat (primitive K))⁻¹ *ᵥ coordQ x

theorem sum_powerCoords (x : K) : ∑ j, (powerCoords x j : K) * primitive K ^ (j : ℕ) = x :=
  eq_sum_powers det_primitive x

/-- Proof of P01 Lemma 29.8 (b): `|z_σ| ≤ 2^B`, where `B` is the bit length of `γ`. -/
theorem norm_primitive_le (σ : K →+* ℂ) : ‖σ (primitive K)‖ ≤ 2 ^ leafCount (primitive K) :=
  (norm_le_house _ σ).trans (TableAlg.house_le_leafCount _)

private theorem leafCount_candidate_le {t : ℕ} (ht : t ∈ List.range (finrank ℚ K ^ 3 + 1)) :
    leafCount (candidate K t) ≤ 3 * leafCount (1 : K) := by
  replace ht := Nat.le_of_lt_succ (List.mem_range.1 ht)
  have power (i : Fin (finrank ℚ K)) : t ^ (i : ℕ) ≤ 2 ^ (finrank ℚ K * 3 * finrank ℚ K) := by logs
  have size := TableAlg.leafCount_le_of_coord (x := candidate K t) (fun i => leafCount_rat_le_of_le (j := 0)
    (by rw [candidate, ← coordQ, coordQ_elt]; norm_cast)
    (by rw [candidate, ← coordQ, coordQ_elt, abs_of_nonneg (by positivity)]; exact_mod_cast power i)) 1
  have := Described.dim_pow_four_le (1 : K)
  have := Nat.pow_le_pow_right (finrank_pos (R := ℚ) (M := K)) (by norm_num : 3 ≤ 4)
  have := Nat.le_self_pow three_ne_zero (finrank ℚ K)
  nlinarith

/-- Proof of P01 Lemma 29.8 (b): `B ≤ poly(β)`. -/
theorem leafCount_primitive_le : leafCount (primitive K) ≤ 3 * leafCount (1 : K) := by
  classical
  rw [primitive, separating]
  cases e : (List.range (finrank ℚ K ^ 3 + 1)).find? fun t => Squarefree (charPoly (candidate K t)) with
  | none => exact leafCount_candidate_le (by simp)
  | some t => exact leafCount_candidate_le (List.mem_of_find?_eq_some e)

private theorem ht_powerMat (x : K) : Ht (leafCount (1 : K) + finrank ℚ K * leafCount x) (powerMat x) :=
  (((HtOn.elem x).prod (finrank ℚ K)).coord 1).ht fun i j => ⟨_, i, ⟨.replicate j x, by simp, by simp, by simp⟩, rfl⟩

theorem abs_primPoly_le (i) : |primPoly K i| ≤ 2 ^ (finrank ℚ K * (leafCount (primitive K) + 1)) := by
  have monic := monic_prod_X_sub_C (fun σ : K →+* ℂ => σ (primitive K)) Finset.univ
  have degree : (∏ σ : K →+* ℂ, (X - C (σ (primitive K)))).natDegree = finrank ℚ K := by
    rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C (σ (primitive K))]
    simp [Embeddings.card]
  have bound := coeff_bdd_of_roots_le (B := 2 ^ leafCount (primitive K)) (RingHom.id ℂ) monic (IsAlgClosed.splits _)
    degree.le (fun z hz => by
      rw [Polynomial.map_id, ← map_primPoly_complex, roots_primPoly] at hz
      obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hz
      exact norm_primitive_le σ) i
  rw [Polynomial.map_id, ← map_primPoly_complex, coeff_map, ofFn_coeff_eq_val_of_lt _ i.2,
    max_eq_left (one_le_pow₀ one_le_two)] at bound
  have choose : ((finrank ℚ K).choose (finrank ℚ K / 2) : ℝ) ≤ 2 ^ finrank ℚ K := mod_cast Nat.choose_le_two_pow ..
  have : (|primPoly K i| : ℝ) ≤ 2 ^ (finrank ℚ K * (leafCount (primitive K) + 1)) := by
    rw [mul_comm, pow_mul, pow_succ, mul_pow]
    exact le_trans (by simpa using bound) (by gcongr)
  exact_mod_cast this

theorem _root_.QL.HtOn.powerCoords {m : ℕ} {S : K → Prop} (h : HtOn m S) :
    HtOn (11 * finrank ℚ K ^ 2 * leafCount (1 : K) + m) fun q => ∃ x j, S x ∧ q = powerCoords x j := by
  refine ((HtOn.dot (ν := Fin (finrank ℚ K)) (ht_powerMat (primitive K)).inv (h.coord 1)
    Nat.lt_two_pow_self.le).mono ?_).of_le ?_
  · rintro _ ⟨x, j, hx, rfl⟩
    exact ⟨_, _, fun l => ⟨j, l, rfl⟩, fun l => ⟨x, l, hx, rfl⟩, rfl⟩
  · obtain ⟨n, s, hn, hs⟩ := exists_degree_eq_succ K
    grw [Fintype.card_fin, leafCount_primitive_le, hn, hs]
    ring_nf
    omega

/-- Proof of P01 Lemma 29.8 (b): the discriminant is a nonzero integer, hence `|z_σ - z_σ'| ≥ 2^(-n²(B+1))`. -/
theorem le_norm_primitive_sub {σ σ' : K →+* ℂ} (h : σ ≠ σ') :
    (2 ^ (finrank ℚ K ^ 2 * (leafCount (primitive K) + 1)) : ℝ)⁻¹ ≤ ‖σ (primitive K) - σ' (primitive K)‖ := by
  have roots : (ofFn _ (primPoly K)).aroots ℂ = _ := roots_primPoly
  have monic : (ofFn _ (primPoly K)).Monic :=
    monic_of_injective (f := Int.castRingHom ℚ) Int.cast_injective (map_primPoly (K := K) ▸ charpoly_monic _)
  have degree : (ofFn _ (primPoly K)).natDegree = finrank ℚ K := by
    rw [← monic.natDegree_map (Int.castRingHom ℚ), map_primPoly, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have diam : ∀ z ∈ (ofFn _ (primPoly K)).aroots ℂ, ∀ z' ∈ (ofFn _ (primPoly K)).aroots ℂ,
      ‖z - z'‖ ≤ 2 ^ (leafCount (primitive K) + 1) := by
    simp only [roots, Multiset.mem_map]
    rintro _ ⟨τ, -, rfl⟩ _ ⟨τ', -, rfl⟩
    exact (norm_sub_le_of_le (norm_primitive_le τ) (norm_primitive_le τ')).trans_eq (by ring)
  have := one_le_mul_dist (z := σ (primitive K)) (z' := σ' (primitive K))
    (roots ▸ Finset.univ.nodup.map injective_primitive) (one_le_pow₀ one_le_two) diam
    (by simp [roots]) (by simp [roots]) (injective_primitive.ne h)
  rw [inv_le_iff_one_le_mul₀' (by positivity), mul_comm (_ ^ 2), pow_mul]
  simpa [monic.leadingCoeff, degree] using this

/-- Proof of P01 Lemma 29.8 (b): `|f'(z_σ)| ≥ 2^(-n³(B+1))`. -/
theorem le_norm_derivative (σ : K →+* ℂ) : (2 ^ (finrank ℚ K ^ 3 * (leafCount (primitive K) + 1)) : ℝ)⁻¹ ≤
    ‖(((ofFn _ (primPoly K)).map (Int.castRingHom ℂ)).derivative).eval (σ (primitive K))‖ := by
  classical
  rw [map_primPoly_complex, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun σ : K →+* ℂ => σ (primitive K)) (Finset.mem_univ σ), Lagrange.eval_nodal, norm_prod]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun τ hτ =>
    le_norm_primitive_sub (Finset.ne_of_mem_erase hτ).symm)
  rw [Finset.prod_const, inv_pow, ← pow_mul, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
    Embeddings.card]
  refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans_eq (by ring)

private theorem squarefree_primPoly : Squarefree ((ofFn _ (primPoly K)).map (Int.castRingHom ℚ)) :=
  map_primPoly (K := K) ▸ (squarefree_charpoly_iff _).2 injective_primitive

/-- A list of the zeros is a list of the embeddings. -/
private theorem exists_of_zeros {y : List ℂ} (hy : (y : Multiset ℂ) = (ofFn _ (primPoly K)).aroots ℂ) :
    ∃ s : List (K →+* ℂ), (s : Multiset (K →+* ℂ)) = Finset.univ.val ∧ s.map (· (primitive K)) = y := by
  rw [show (ofFn _ (primPoly K)).aroots ℂ = _ from roots_primPoly] at hy
  have inv := Function.leftInverse_invFun (injective_primitive (K := K))
  refine ⟨y.map (Function.invFun _), by rw [← Multiset.map_coe, hy, Multiset.map_map, inv.comp_eq_id,
    Multiset.map_id], ?_⟩
  rw [List.map_map, List.map_congr_left (g := id), List.map_id]
  intro x hx
  obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 (hy ▸ Multiset.mem_coe.2 hx)
  exact congrArg (· (primitive K)) (inv σ)

seal Roots.approx

/-- For every `q` the conjugates of `γ` are approximated with absolute error at most `2^(-q)`. -/
theorem exists_approx_primitive (q : ℕ) : ∃ s : List (K →+* ℂ), (s : Multiset (K →+* ℂ)) = Finset.univ.val ∧
    ((task _).run (primPoly K, q)).Forall₂ (fun w σ => ‖w.toC - σ (primitive K)‖ ≤ (2 ^ q)⁻¹) s := by
  obtain ⟨_, zeros, near⟩ := Common.Search.Method.spec (A := task _) (primPoly K, q) squarefree_primPoly
  obtain ⟨s, hs, rfl⟩ := exists_of_zeros zeros
  exact ⟨s, hs, List.forall₂_map_right_iff.1 near⟩

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] {a : ∀ i, K i}
  {n : Γ.ι → ℕ}

@[poly] theorem poly_powerMat (ha : Poly Γ a) : Poly Γ fun i => powerMat (a i) := by
  have hn := enum_degree ha
  have powers : Poly Γ fun i (j : Fin (finrank ℚ (K i))) => coordQ (a i ^ j.1) :=
    .lam hn (TableAlg.poly_coord (.ring_pow ha.weaken (Poly.var.un_fin_val hn.un.bd.weaken)))
  refine .resize (.transpose hn powers.matrix_of) (((PBd.const 10).mul (ha.leafCount.pow 2)).of_le fun i =>
    (((ht_powerMat (a i)).mono ?_).leafCount_le_of_degree (K := K i) (m := 3 * leafCount (a i)) le_rfl le_rfl).trans ?_)
  all_goals have one := TableAlg.leafCount_one_le (a i)
  · obtain ⟨n, -, hn, -⟩ := exists_degree_eq_succ (K i)
    grw [hn, one]
    ring_nf
    omega
  · nlinarith [(enc (a i)).size_pos]

variable (h1 : Poly Γ fun i => (1 : K i))
include h1

theorem poly_candidate (hn : Poly Γ n) : Poly Γ fun i => candidate (K i) (n i) :=
  have hd := enum_degree h1
  poly_elt h1 (.lam hd (hn.weaken.rat_natCast.rat_pow (Poly.var.un_fin_val hd.un.bd.weaken)))

/-- The test is `det_powerMat_ne_zero_iff`: the conjugates are distinct, that is, `f` is squarefree. -/
theorem poly_separating : Poly Γ fun i => separating (K i) := by
  have hd := un_degree h1
  refine .option_getD (.list_find? (by poly) ?_) (.const 0)
  simp only [squarefree_charpoly_iff, ← det_powerMat_ne_zero_iff]
  exact ((Poly.det (.const 1) (poly_powerMat ((poly_candidate h1.weaken .var).resize
    (((PBd.const 3).mul h1.leafCount).weaken.of_le fun p => leafCount_candidate_le p.2.2)))).ne (.const 0)).decide

theorem poly_primitive_of (ht : Poly Γ fun i => separating (K i)) : Poly Γ fun i => primitive (K i) :=
  .resize (poly_candidate h1 ht) (((PBd.const 3).mul h1.leafCount).of_le fun _ => leafCount_primitive_le)

@[poly] theorem poly_charCoeffs (ha : Poly Γ a) : Poly Γ fun i => charCoeffs (a i) := by
  have hn := enum_degree h1
  have matrix := TableAlg.poly_leftMulMatrix ha
  have : Poly Γ fun i => charCoeff (Algebra.leftMulMatrix (basisQ (K i)) (a i)) := by poly [charCoeff]
  exact (this.fun_map (φ := fun _ (q : ℚ) => q.num) Poly.var.rat_num).congr fun i =>
    funext fun j => congrArg Rat.num (charCoeff_eq ..)

end QL.NumberFields
