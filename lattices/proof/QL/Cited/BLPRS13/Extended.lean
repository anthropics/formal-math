/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.First
public import QL.Gauss.Continuous.Coord
import QL.Prob.Measure.Kernel
import QL.Prob.Measure.PiMix
import QL.Prob.Test.Planted
import QL.Text.Party.Near
import QL.Poly.Tactic.Enc.Derive

/-! # BLPRS13, Section 4.2: extended LWE

Elements of `q⁻¹ℤ` and of `𝕋_q` are held times `q`. The letters are those of Lemma 4.9: `k`, `n` stand for the numbers
`n`, `m` of this section. -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common Real

variable {Ω : Type} {k n q t : ℕ} {ε α r ξ : ℝ}

/-! ## The problem -/

section
variable [NeZero q]

/-- The tuples `(A, (b_i), (⟨e_i, z⟩))`; `A` is given by its columns. -/
abbrev Ext (k n q t : ℕ) : Type := (Fin n → Fin k → ZMod q) × (Fin t → Fin n → ZMod q) × (Fin t → ℤ)

/-- `Aᵀ s + e` -/
@[expose] def noisy (A : Fin n → Fin k → ZMod q) (s : Fin k → ZMod q) (e : Fin n → ℤ) : Fin n → ZMod q :=
  fun j => A j ⬝ᵥ s + e j

/-- BLPRS13 Definition 4.4, first case. -/
@[expose] noncomputable def extLwe (k q t : ℕ) [NeZero q] (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) : PMF (Ext k n q t) :=
  (uniformLaw ((Fin n → Fin k → ZMod q) × (Fin t → Fin k → ZMod q))).bind fun p =>
    (PMF.pi fun _ : Fin t => χ).map fun e =>
    (p.1, fun i => noisy p.1 (p.2 i) (e i), fun i => e i ⬝ᵥ z)

/-- BLPRS13 Definition 4.4, second case. -/
@[expose] noncomputable def extUnif (k q t : ℕ) [NeZero q] (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) : PMF (Ext k n q t) :=
  (uniformLaw ((Fin n → Fin k → ZMod q) × (Fin t → Fin n → ZMod q))).bind fun p =>
    (PMF.pi fun _ : Fin t => χ).map fun e =>
    (p.1, p.2, fun i => e i ⬝ᵥ z)

/-- An algorithm for extended LWE: it draws `ω`, asks for samples for the vector `vec ω` and applies `test ω`. -/
structure ExtAlg (Ω : Type) (k n q t : ℕ) where
  /-- the law of `ω` -/
  law : PMF Ω
  /-- the vector `z` that is chosen -/
  vec : Ω → Fin n → ℤ
  /-- the probability of accepting a tuple -/
  test : Ω → Ext k n q t → ℝ
  isAccept : ∀ ω, IsAcceptanceFunction (test ω)

/-- The advantage of an algorithm for extended LWE. -/
@[expose] noncomputable def ExtAlg.adv (𝒜 : ExtAlg Ω k n q t) (χ : PMF (Fin n → ℤ)) : ℝ :=
  |𝒜.law.expectation fun ω => (extLwe k q t χ (𝒜.vec ω)).expectation (𝒜.test ω) -
    (extUnif k q t χ (𝒜.vec ω)).expectation (𝒜.test ω)|

end

/-! ## The quality of a set of vectors, and of `{0, 1}^n` -/

section
/-- The matrix `ξ² I - U' U'ᵀ`. -/
@[expose] noncomputable def slack [NeZero n] (ξ : ℝ) (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  ξ ^ 2 • 1 - dropCol (U.map (↑)) * (dropCol (U.map (↑)))ᵀ

/-- BLPRS13 Definition 4.5: what is asked of `U`. -/
structure Quality [NeZero n] (ξ : ℝ) (z : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimodular : IsUnit U
  orth : z ᵥ* dropCol U = 0
  /-- The largest singular value of `U'` is at most `ξ`. -/
  le : (slack ξ U).PosSemidef

/-- The coordinates may be permuted. -/
theorem Quality.submatrix [NeZero n] {z : Fin n → ℤ} {U : Matrix (Fin n) (Fin n) ℤ} (h : Quality ξ z U)
    (σ : Equiv.Perm (Fin n)) : Quality ξ (z ∘ σ) (U.submatrix σ id) where
  unimodular := by
    rw [isUnit_iff_isUnit_det, det_permute]
    exact (Units.isUnit _).mul ((isUnit_iff_isUnit_det _).1 h.unimodular)
  orth := funext fun j => (Equiv.sum_comp σ fun i => z i * dropCol U i j).trans (congrFun h.orth j)
  le := by
    convert h.le.submatrix σ using 1
    ext i j
    simp [slack, dropCol, updateCol_apply, mul_apply, one_apply]

/-- `‖x U‖ ≤ ‖x‖ + ‖x N‖ ≤ 2 ‖x‖` for the diagonal part `I` and the off-diagonal part `-N` of `U`. -/
private theorem norm_vecMul_bidiagonal_le (k : ℕ) (x : Fin (n + 1) → ℝ) :
    ‖(WithLp.toLp 2 (x ᵥ* (bidiagonal (n + 1) k).map (↑)) : EuclideanSpace ℝ _)‖ ≤
      2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ _)‖ := by
  let shift : Fin (n + 1) → ℝ := Fin.cons 0 fun j => if j.1 + 1 < k then x j.castSucc else 0
  have parts : x ᵥ* (bidiagonal (n + 1) k).map (↑) = x - shift := by
    ext j
    have entry (i) : x i * (bidiagonal (n + 1) k i j : ℝ) =
        (if i = j then x i else 0) - if i.1 + 1 = j.1 ∧ j.1 < k then x i else 0 := by
      simp only [bidiagonal, of_apply]
      split_ifs with diag above <;> simp
      omega
    simp only [vecMul, dotProduct, map_apply, entry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.sub_apply, sub_right_inj]
    cases j using Fin.cases with
    | zero => simp [shift]
    | succ j =>
      rw [Finset.sum_eq_single j.castSucc (fun i _ ne => ite_eq_right fun h => ne (Fin.ext (by simpa using h.1)))
        (by simp)]
      simp [shift]
  have shorter : ‖(WithLp.toLp 2 shift : EuclideanSpace ℝ _)‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ _)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    rw [show (WithLp.toLp 2 shift : EuclideanSpace ℝ _) 0 = 0 from rfl, sq, zero_mul, zero_add]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
    simp only [shift, Fin.cons_succ]
    split_ifs <;> simp [sq_nonneg]
  rw [parts, WithLp.toLp_sub]
  linarith [norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ _) (WithLp.toLp 2 shift)]

/-- Claim 4.6 when the first `k` coordinates are `1` and the others are `0`. -/
private theorem quality_bidiagonal [NeZero n] (k : ℕ) :
    Quality 2 (fun j : Fin n => if j.1 < k then 1 else 0) (bidiagonal n k) where
  unimodular := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular fun i j (lt : j < i) => by
      have below : ¬i.1 + 1 = j.1 := by have := Fin.lt_def.1 lt; omega
      simp [bidiagonal, lt.ne', below]]
    simp [bidiagonal]
  orth := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    ext j
    cases j using Fin.cases with
    | zero => simp [vecMul, dotProduct, dropCol]
    | succ j =>
      have ne : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
      rw [vecMul, dotProduct, Finset.sum_eq_add j.castSucc j.succ ne (fun i _ hi => ?_) (by simp) (by simp)]
      · simp only [dropCol, updateCol_ne j.succ_ne_zero, bidiagonal, of_apply, ne, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> simp_all
        omega
      · have : ¬i.1 = j.1 := fun e => hi.1 (Fin.ext e)
        simp [dropCol, bidiagonal, hi.2, this]
  le := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simp only [slack, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        transpose_one, transpose_mul, transpose_transpose]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have bound := pow_le_pow_left₀ (norm_nonneg _) (norm_vecMul_bidiagonal_le k x) 2
    have dropped : ∑ j, (x ᵥ* dropCol (n := n + 1) ((bidiagonal (n + 1) k).map (↑))) j ^ 2 ≤
        ∑ j, (x ᵥ* (bidiagonal (n + 1) k).map (↑)) j ^ 2 := Finset.sum_le_sum fun j _ => by
      by_cases h : j = 0 <;> simp [vecMul, dotProduct, dropCol, h, sq_nonneg]
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at bound
    rw [star_trivial, slack, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← mulVec_mulVec,
      dotProduct_mulVec, mulVec_transpose]
    simp only [dotProduct, ← sq, smul_eq_mul]
    linarith

theorem onesFirst_perm (z : Fin n → Bool) : (onesFirst z).Perm (List.finRange n) := List.filter_append_perm ..

private theorem abs_mul_abs (k : ℕ) (i i' c : Fin n) : |bidiagonal n k i c| * |bidiagonal n k i' c| +
    bidiagonal n k i c * bidiagonal n k i' c = if i = i' then 2 * |bidiagonal n k i c| else 0 := by
  simp only [bidiagonal, of_apply, Fin.ext_iff]
  split_ifs <;> simp <;> omega

section
variable [NeZero n] (z : Fin n → Bool)

private theorem val_place (i : Fin n) : (place z i : ℕ) = (onesFirst z).idxOf i :=
  Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem ((onesFirst_perm z).mem_iff.2 (List.mem_finRange i))).trans_eq
    ((onesFirst_perm z).length_eq.trans List.length_finRange))

private theorem place_injective : (place z).Injective := fun i j e =>
  (List.idxOf_inj ((onesFirst_perm z).mem_iff.2 (List.mem_finRange i))).1
    ((val_place z i).symm.trans ((congrArg Fin.val e).trans (val_place z j)))

private theorem place_lt_weight (i : Fin n) : place z i < weight z ↔ z i = true := by
  rw [val_place, onesFirst, weight]
  cases h : z i
  · rw [List.idxOf_append_of_notMem (by simp [h])]
    simp
  · rw [List.idxOf_append_of_mem (by simp [h])]
    simpa using List.idxOf_lt_length_of_mem (by simp [h])

/-- BLPRS13 Claim 4.6. -/
theorem quality_binU : Quality 2 (binVec z) (binU z) := by
  have sorted : binVec z = (fun j : Fin n => if j.1 < weight z then 1 else 0) ∘ place z := by
    funext j
    simp only [binVec, Function.comp, place_lt_weight]
    cases z j <;> rfl
  exact sorted ▸ (quality_bidiagonal (weight z)).submatrix
    (.ofBijective _ (Finite.injective_iff_bijective.1 (place_injective z)))

/-! A factor of `4 I - U' U'ᵀ`, by which the vector `f` of Lemma 4.7 is sampled. -/

private theorem dropCol_binU (i j : Fin n) :
    dropCol (binU z) i j = if j = 0 then 0 else bidiagonal n (weight z) (place z i) j := by
  simp [dropCol, updateCol_apply, binU]

theorem binD_nonneg (i) : 0 ≤ binD (binV (binU z)) i := by
  have entry (j) :
      binV (binU z) i j ≤ (if place z i = j then 1 else 0) + if (place z i).1 + 1 = j.1 then 1 else 0 := by
    simp only [binV, map_apply, dropCol_binU, bidiagonal, of_apply]
    split_ifs <;> simp_all
  have above : (Finset.univ.filter fun j : Fin n => (place z i).1 + 1 = j.1).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => Fin.ext ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have row := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => entry j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_boole] at row
  unfold binD
  omega

private theorem binV_mul_add :
    binV (binU z) * (binV (binU z))ᵀ + dropCol (binU z) * (dropCol (binU z))ᵀ =
      diagonal fun i => 4 - binD (binV (binU z)) i := by
  ext i i'
  have term (j) : binV (binU z) i j * binV (binU z) i' j + dropCol (binU z) i j * dropCol (binU z) i' j =
      if i = i' then 2 * binV (binU z) i j else 0 := by
    simp only [binV, map_apply, dropCol_binU]
    split
    · simp
    · simp only [abs_mul_abs, (place_injective z).eq_iff]
  simp only [Matrix.add_apply, mul_apply, transpose_apply, ← Finset.sum_add_distrib, term, diagonal_apply, binD]
  split <;> simp [Finset.mul_sum]

/-- PAPER. Paper 4, proof of Corollary 8.3: `4 I - U' U'ᵀ - V Vᵀ` is a diagonal matrix with entries in `{0, 2, 4}`; `V`
holds the absolute values of the entries of `U'`. -/
theorem diagonal_binD {n : ℕ} [NeZero n] (z : Fin n → Bool) :
    4 - dropCol (binU z) * (dropCol (binU z))ᵀ - binV (binU z) * (binV (binU z))ᵀ = diagonal (binD (binV (binU z))) ∧
      ∀ i, binD (binV (binU z)) i ∈ ({0, 2, 4} : Set ℤ) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [sub_sub, add_comm, binV_mul_add, ← diagonal_ofNat, diagonal_sub]
    simp
  · have count : 0 ≤ ∑ j, binV (binU z) i j := Finset.sum_nonneg fun j _ => abs_nonneg _
    have nonneg := binD_nonneg z i
    simp only [binD, Set.mem_insert_iff, Set.mem_singleton_iff] at nonneg ⊢
    omega

/-- An explicit factorization of `4 I - U' U'ᵀ`. -/
theorem slack_binU :
    slack 2 (binU z) = (binV (binU z)).map (↑) * ((binV (binU z)).map (↑))ᵀ +
      diagonal fun i => (binD (binV (binU z)) i : ℝ) := by
  ext i i'
  have cast (i j) : dropCol ((binU z).map (↑)) i j = ((dropCol (binU z) i j : ℤ) : ℝ) := by
    by_cases first : j = 0 <;> simp [dropCol, first]
  have entry := congrArg ((↑) : ℤ → ℝ) (congrFun₂ (binV_mul_add z) i i')
  by_cases same : i = i' <;> simp [slack, mul_apply, cast, same] at entry ⊢ <;> linarith

end

end

variable [NeZero q]

/-! ## Lemma 4.7: from first-is-errorless LWE to extended LWE -/

/-- The map (4.2) of Lemma 4.7: `f ∼ D_(α (ξ² I - U' U'ᵀ)^(1/2))`, and `y = q (b' + c)` for `b' = U b + f`. -/
@[expose] noncomputable def hint [NeZero n] (z : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) (ξ α r : ℝ)
    (x : Fin n → Pair k q) : Measure (Ext k n q 1) :=
  let b : Fin n → ℝ := U.map (↑) *ᵥ fun j => (x j).2.rep
  ((normalVec (α ^ 2 • slack ξ U)).bind fun f => (zGauss (q * r) ((q : ℝ) • (b + f))).toMeasure).map fun y =>
    (fun j => ∑ l, (U j l : ZMod q) • (x l).1, fun _ j => y j,
      fun _ => ⌊(fun j => (z j : ℝ)) ⬝ᵥ ((fun j => (y j : ℝ)) - (q : ℝ) • b)⌋)

section
variable {z : Fin n → ℤ} {U : Matrix (Fin n) (Fin n) ℤ}

/-- The law of `q (b' + c)`, for `b' = b + f` with `f ∼ Φ`, and `c ∼ D_(q⁻¹ℤ^n-b',r)`. -/
private noncomputable abbrev rounded (q : ℕ) (Φ : Measure (Fin n → ℝ)) (r : ℝ) (b : Fin n → ℝ) : Measure (Fin n → ℤ) :=
  Φ.bind fun f => (zGauss (q * r) ((q : ℝ) • (b + f))).toMeasure

private theorem isRandom_rounded {q : ℕ} (Φ : Measure (Fin n → ℝ)) [IsProbabilityMeasure Φ] (r : ℝ) :
    IsRandom (rounded q Φ r) where
  measurable := Measurable.measurable_bind_left ((isRandom_zGauss _).measurable.comp (by fun_prop))
  prob b := ((isRandom_zGauss _).comp (by fun_prop)).isProbabilityMeasure_bind

/-- Vectors that differ by an element of `q⁻¹ℤ^n` define the same coset. -/
private theorem rounded_add (hr : 0 < r) (Φ : Measure (Fin n → ℝ)) {b b' : Fin n → ℝ} {w : Fin n → ℤ}
    (h : (q : ℝ) • b' = (q : ℝ) • b + fun j => (w j : ℝ)) : rounded q Φ r b' = (rounded q Φ r b).map (· + w) := by
  have width_pos : 0 < q * r := mul_pos (Nat.cast_pos.2 (NeZero.pos q)) hr
  have round : Measurable fun f => (zGauss (q * r) ((q : ℝ) • (b + f))).toMeasure :=
    (isRandom_zGauss _).measurable.fun_comp (by fun_prop)
  rw [Measure.map_bind _ round (measurable_of_countable _)]
  refine congrArg Φ.bind (funext fun f => ?_)
  rw [smul_add, h, add_right_comm, ← smul_add, zGauss_add width_pos,
    PMF.toMeasure_map _ _ (measurable_of_countable _)]

/-- `A Uᵀ` -/
private def turn (U : Matrix (Fin n) (Fin n) ℤ) (A : Fin n → Fin k → ZMod q) : Fin n → Fin k → ZMod q :=
  fun j => ∑ l, (U j l : ZMod q) • A l

private theorem turn_dotProduct {q : ℕ} (A : Fin n → Fin k → ZMod q) (s : Fin k → ZMod q) :
    (fun j => turn U A j ⬝ᵥ s) = U.map (↑) *ᵥ fun j => A j ⬝ᵥ s := by
  funext j
  simp only [turn, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

private theorem bijective_mulVec (hU : IsUnit U) : Function.Bijective (U.map ((↑) : ℤ → ZMod q) *ᵥ ·) :=
  Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit (hU.map (Int.castRingHom (ZMod q)).mapMatrix))

private theorem bijective_turn (hU : IsUnit U) : Function.Bijective (turn (k := k) (q := q) U) := by
  refine Finite.injective_iff_bijective.1 fun A A' h => ?_
  have rows (i) : (A · i) = (A' · i) := (bijective_mulVec hU).1 (funext fun j => by
    simpa [turn, mulVec, dotProduct] using congrFun₂ h j i)
  exact funext₂ fun j i => congrFun (rows i) j

/-- The input `(A, e' + e)`, for `e' ∈ 𝕋_q^n`. -/
private noncomputable def input (A : Fin n → Fin k → ZMod q) (b : Fin n → ZMod q) (e : Fin n → ℝ) :
    Fin n → Pair k q :=
  fun j => (A j, ZMod.toAddCircle (b j) + (e j : UnitAddCircle))

private theorem measurable_input (A : Fin n → Fin k → ZMod q) (b) : Measurable (input A b) := by
  unfold input
  fun_prop

/-- The output, as a function of `v = q (U e + f + c)`. -/
private def output (z : Fin n → ℤ) (A : Fin n → Fin k → ZMod q) (b : Fin n → ZMod q) (v : Fin n → ℤ) : Ext k n q 1 :=
  (A, fun _ j => b j + v j, fun _ => v ⬝ᵥ z)

private theorem exists_mul_rep_eq (b : ZMod q) (e : ℝ) :
    ∃ w : ℤ, q * (ZMod.toAddCircle b + (e : UnitAddCircle)).rep = q * e + w ∧ (w : ZMod q) = b := by
  refine ⟨b.val - q * ⌊b.val / q + e⌋, ?_, by simp⟩
  rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add, rep_coe, Int.fract]
  push_cast
  field

private theorem extLwe_one (χ : PMF (Fin n → ℤ)) : (extLwe k q 1 χ z).toMeasure =
    (uniformLaw _).mix fun s => (uniformLaw _).mix fun A => (χ.map (output z A fun j => A j ⬝ᵥ s)).toMeasure := by
  rw [extLwe, ← PMF.mix_toMeasure, PMF.mix_uniform_prod, PMF.mix_comm,
    ← PMF.mix_uniform_comp (Equiv.funUnique (Fin 1) (Fin k → ZMod q)).symm.bijective]
  same_draws [PMF.pi_unique]

private theorem extUnif_one (χ : PMF (Fin n → ℤ)) : (extUnif k q 1 χ z).toMeasure =
    (uniformLaw _).mix fun b => (uniformLaw _).mix fun A => (χ.map (output z A b)).toMeasure := by
  rw [extUnif, ← PMF.mix_toMeasure, PMF.mix_uniform_prod, PMF.mix_comm (uniformLaw (Fin n → ZMod q))]
  congr 1 with A : 1
  rw [← PMF.mix_uniform_comp (Equiv.funUnique (Fin 1) (Fin n → ZMod q)).symm.bijective]
  simp only [PMF.pi_unique, PMF.map_comp, PMF.toMeasure_map_eq_mix_dirac]
  rw [PMF.mix_comm, PMF.mix_comm (uniformLaw _)]
  congr 1 with v : 1
  rw [← PMF.mix_uniform_comp (Equiv.addRight fun j => (v j : ZMod q)).bijective]
  rfl

/-- The width of the `j`-th coordinate of `e`: the first one is zero. -/
private noncomputable abbrev width (α : ℝ) (j : Fin n) : ℝ := if j.1 = 0 then 0 else α

/-- The law of `e`. -/
private noncomputable abbrev noise (n : ℕ) (α : ℝ) : Measure (Fin n → ℝ) := .pi fun j => realGaussian (width α j)

private theorem map_input (A : Fin n → Fin k → ZMod q) (b : Fin n → ZMod q) : (noise n α).map (input A b) =
    .pi fun j => (realGaussian (width α j)).map fun e : ℝ => (A j, ZMod.toAddCircle (b j) + (e : UnitAddCircle)) :=
  Measure.pi_map_pi (f := fun j (e : ℝ) => (A j, ZMod.toAddCircle (b j) + (e : UnitAddCircle))) (by fun_prop)

private theorem firstLwe_eq : firstLwe k n q (Lwe.torusNoise α) =
    (uniformLaw _).mix fun s => (uniformLaw _).mix fun A => (noise n α).map (input A fun j => A j ⬝ᵥ s) := by
  have error (j : Fin n) : (if j.1 = 0 then .dirac 0 else Lwe.torusNoise α) = Lwe.torusNoise (width α j) := by
    split <;> simp [*, Lwe.torusNoise, Measure.map_dirac' AddCircle.measurable_mk']
  simp only [firstLwe, error, torusSample_eq_mix, pi_mix, map_input, PMF.pi_uniform]

/-- The law of `e' + e`, for uniform `e' ∈ 𝕋_q` and `e ∼ D_w`. -/
private noncomputable abbrev smoothed (q : ℕ) [NeZero q] (w : ℝ) : Measure UnitAddCircle :=
  (uniformLaw (ZMod q)).mix fun b => (realGaussian w).map fun e : ℝ => ZMod.toAddCircle b + (e : UnitAddCircle)

/-- By Lemma 2.6, uniform input is close to `(A, e' + e)`. -/
private theorem tv_firstUnif (hε : 0 < ε) (hn : 1 ≤ n) (hα : etaBound n ε / q ≤ α) : (firstUnif k n q).totalVariation
    ((uniformLaw _).mix fun b => (uniformLaw _).mix fun A => (noise n α).map (input A b)) ≤ ε / 2 := by
  let target (j : Fin n) : Measure UnitAddCircle :=
    if j.1 = 0 then (uniformLaw (ZMod q)).toMeasure.map ZMod.toAddCircle else volume
  have _ (j) : IsProbabilityMeasure (target j) := by
    unfold target
    split <;> infer_instance
  have entry (j) : (target j).totalVariation (smoothed q (width α j)) ≤ ε / n / 2 := by
    unfold target width
    split
    · simpa [smoothed, PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.toMeasure_map_eq_mix_dirac]
        using by positivity
    · rw [Measure.tv_comm]
      refine tv_uniformLaw_add_realGaussian (by positivity) (le_trans ?_ hα)
      gcongr
      exact etaBound_one_div_le hε hn
  have sample (w : ℝ) : (uniformLaw (Fin k → ZMod q)).toMeasure.prod (smoothed q w) = (uniformLaw (ZMod q)).mix fun b =>
      (uniformLaw _).mix fun a => (realGaussian w).map fun e : ℝ => (a, ZMod.toAddCircle b + (e : UnitAddCircle)) := by
    rw [PMF.toMeasure_prod_eq_mix, PMF.mix_comm]
    congr 1 with a : 1
    rw [PMF.map_mix _ _ measurable_prodMk_left]
    congr 1 with b : 1
    exact Measure.map_map measurable_prodMk_left (by fun_prop)
  have product : ((uniformLaw _).mix fun b => (uniformLaw _).mix fun A => (noise n α).map (input A b)) =
      Measure.pi fun j : Fin n => (uniformLaw (Fin k → ZMod q)).toMeasure.prod (smoothed q (width α j)) := by
    simp only [sample, pi_mix, map_input, PMF.pi_uniform]
  rw [product]
  calc _ ≤ ∑ j,
    ((uniformLaw _).toMeasure.prod (target j)).totalVariation
        ((uniformLaw _).toMeasure.prod (smoothed q (width α j))) :=
        Measure.tv_pi_le ..
    _ ≤ ∑ _ : Fin n, ε / n / 2 :=
        Finset.sum_le_sum fun j _ => (Measure.tv_prod_le ..).trans (by simpa using entry j)
    _ = ε / 2 := by simp; field_simp

variable [NeZero n]

theorem isRandom_hint (z U) (ξ α r : ℝ) : IsRandom (hint (k := k) (n := n) (q := q) z U ξ α r) := by
  let b (x : Fin n → Pair k q) : Fin n → ℝ := U.map (↑) *ᵥ fun j => (x j).2.rep
  have center : Measurable b := by
    unfold b mulVec dotProduct
    fun_prop
  have matrix : Measurable fun p : (Fin n → Pair k q) × (Fin n → ℤ) => turn U fun l => (p.1 l).1 :=
    (measurable_of_countable (turn U)).comp (by fun_prop)
  have residues : Measurable fun (y : Fin n → ℤ) (_ : Fin 1) j => (y j : ZMod q) := measurable_of_countable _
  have inner : Measurable fun p : (Fin n → Pair k q) × (Fin n → ℤ) =>
      (fun j => (z j : ℝ)) ⬝ᵥ ((fun j => (p.2 j : ℝ)) - (q : ℝ) • b p.1) := by
    unfold dotProduct
    fun_prop
  exact ((isRandom_rounded _ r).comp center).map₂
    (matrix.prodMk ((residues.comp measurable_snd).prodMk (.of_eval fun _ => inner.floor)))

private instance (μ : Measure (Fin n → Pair k q)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.bind (hint z U ξ α r)) :=
  (isRandom_hint ..).isProbabilityMeasure_bind

/-- `⟨z, U e⟩ = 0` if the first coordinate of `e` is zero. -/
private theorem Quality.dotProduct_mulVec (hU : Quality ξ z U) {e : Fin n → ℝ} (he : e 0 = 0) :
    (fun j => (z j : ℝ)) ⬝ᵥ (U.map (↑) *ᵥ e) = 0 := by
  rw [Matrix.dotProduct_mulVec]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j 0 with rfl | ne
  · rw [he, mul_zero]
  · have column : ∑ i, z i * U i j = 0 := by simpa [vecMul, dotProduct, dropCol, ne] using congrFun hU.orth j
    refine mul_eq_zero_of_left ?_ _
    simp only [vecMul, dotProduct, map_apply]
    exact_mod_cast column

/-- On the input `(A, e' + e)` the map returns `(A Uᵀ, U e' + v, ⟨v, z⟩)`, for `v = U e + f + c`. -/
private theorem hint_input (hU : Quality ξ z U) (hr : 0 < r) (A : Fin n → Fin k → ZMod q) (b) {e : Fin n → ℝ}
    (he : e 0 = 0) : hint z U ξ α r (input A b e) = (rounded q (normalVec (α ^ 2 • slack ξ U)) r
      (U.map (↑) *ᵥ e)).map (output z (turn U A) (U.map (↑) *ᵥ b)) := by
  choose w real_eq residue_eq using fun j => exists_mul_rep_eq (b j) (e j)
  have reps : ((q : ℝ) • fun j => (input A b e j).2.rep) = (q : ℝ) • e + fun j => (w j : ℝ) := funext real_eq
  have coset : (q : ℝ) • (U.map (↑) *ᵥ fun j => (input A b e j).2.rep : Fin n → ℝ) =
      (q : ℝ) • (U.map (↑) *ᵥ e) + fun j => ((U *ᵥ w) j : ℝ) := by
    rw [← mulVec_smul, reps, mulVec_add, mulVec_smul]
    simp [funext_iff, mulVec, dotProduct]
  refine (congrArg (Measure.map _) (rounded_add hr _ coset)).trans ?_
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1 with v : 1
  refine Prod.ext rfl (Prod.ext (funext₂ fun _ j => ?_) (funext fun _ => ?_))
  · simp [output, mulVec, dotProduct, residue_eq, add_comm]
  · simp only [output, Function.comp, coset, dotProduct_sub, dotProduct_add, dotProduct_smul, hU.dotProduct_mulVec he]
    rw [Int.floor_eq_iff]
    simp [dotProduct, mul_add, Finset.sum_add_distrib, mul_comm]

/-- `U e + f` is a spherical Gaussian. -/
private theorem map_noise (hU : Quality ξ z U) :
    ((noise n α).prod (normalVec (α ^ 2 • slack ξ U))).map (fun p => U.map (↑) *ᵥ p.1 + p.2) =
      .pi fun _ => realGaussian (α * ξ) := by
  let U' : Matrix (Fin n) (Fin n) ℝ := dropCol (U.map (↑))
  have columns : U.map (↑) * diagonal (width α) = α • U' := by
    ext i j
    by_cases h : j = 0 <;> simp [U', dropCol, h, mul_comm]
  have covariance : U.map (↑) * diagonal (fun j => width α j ^ 2) * (U.map (↑))ᵀ = α ^ 2 • (U' * U'ᵀ) :=
    calc _ = U.map (↑) * diagonal (width α) * (U.map (↑) * diagonal (width α))ᵀ := by
          simp only [transpose_mul, diagonal_transpose, sq, ← diagonal_mul_diagonal, Matrix.mul_assoc]
      _ = _ := by rw [columns, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have turned : (noise n α).map (U.map (↑) *ᵥ ·) = normalVec (α ^ 2 • (U' * U'ᵀ)) := by
    rw [noise, ← normalVec_diagonal, normalVec_map (posSemidef_diagonal_iff.2 fun _ => sq_nonneg _), covariance]
  have sum : α ^ 2 • (U' * U'ᵀ) + α ^ 2 • slack ξ U = (α * ξ) ^ 2 • 1 := by
    rw [slack]
    module
  have gram : (U' * U'ᵀ).PosSemidef := posSemidef_self_mul_conjTranspose U'
  rw [← normalVec_smul_one, ← sum, ← normalVec_add (gram.smul (sq_nonneg α)) (hU.le.smul (sq_nonneg α)), ← turned,
    ← Measure.map_id (μ := normalVec _),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

/-- By Lemma 2.10, `U e + f + c` is close to a discrete Gaussian. -/
private theorem tv_bind_rounded (hU : Quality ξ z U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : etaBound n ε / q ≤ r) :
    ((noise n α).bind fun e => rounded q (normalVec (α ^ 2 • slack ξ U)) r (U.map (↑) *ᵥ e)).totalVariation
      (zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0).toMeasure ≤ 8 * ε := by
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have round := (isRandom_zGauss (ι := Fin n) (q * r)).measurable
  have scale : (Measure.pi fun _ : Fin n => realGaussian (α * ξ)).map ((q : ℝ) • ·) =
      .pi fun _ => realGaussian (q * (α * ξ)) := by
    simp only [← realGaussian_map_const_mul (q : ℝ) (α * ξ)]
    exact Measure.pi_map_pi (f := fun _ (e : ℝ) => q * e) (by fun_prop)
  have law : ((noise n α).bind fun e => rounded q (normalVec (α ^ 2 • slack ξ U)) r (U.map (↑) *ᵥ e)) =
      (Measure.pi fun _ => realGaussian (q * (α * ξ))).bind fun x => (zGauss (q * r) x).toMeasure := by
    rw [← scale, ← map_noise hU, Measure.map_map (by fun_prop) (by fun_prop), Measure.bind_map _ (by fun_prop) round,
      Measure.prod_bind _ _ (round.fun_comp (by fun_prop))]
    rfl
  have total : q * √(α ^ 2 * ξ ^ 2 + r ^ 2) = √((q * (α * ξ)) ^ 2 + (q * r) ^ 2) := by
    rw [← sqrt_sq q_pos.le, ← sqrt_mul (sq_nonneg _), sqrt_sq q_pos.le]
    ring_nf
  rw [law, total]
  exact tv_realGaussian_bind_zGauss hε hε'.le NeZero.one_le ((div_le_iff₀' q_pos).1 hr) _

/-- The output for given `A` and `e'`. -/
private theorem tv_input (hU : Quality ξ z U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : etaBound n ε / q ≤ r)
    (A : Fin n → Fin k → ZMod q) (b) : (((noise n α).map (input A b)).bind (hint z U ξ α r)).totalVariation
      ((zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0).map (output z (turn U A) (U.map (↑) *ᵥ b))).toMeasure ≤ 8 * ε := by
  have r_pos : 0 < r := hr.trans_lt' (div_pos (etaBound_pos hε NeZero.one_le) (Nat.cast_pos.2 (NeZero.pos q)))
  have round : IsRandom fun e => rounded q (normalVec (α ^ 2 • slack ξ U)) r (U.map (↑) *ᵥ e) :=
    (isRandom_rounded ..).comp (by fun_prop)
  have := round.isProbabilityMeasure_bind (μ := noise n α)
  have first_zero : ∀ᵐ e ∂noise n α, e 0 = 0 :=
    (measurePreserving_eval _ (0 : Fin n)).quasiMeasurePreserving.ae (p := (· = 0)) (by simp [width])
  rw [Measure.bind_map _ (measurable_input A b) (isRandom_hint ..).measurable,
    Measure.bind_congr_right (first_zero.mono fun e he => hint_input hU r_pos A b he),
    ← Measure.map_bind _ round.measurable (measurable_of_countable _),
    ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  exact (Measure.tv_map_le _ _ (measurable_of_countable _)).trans (tv_bind_rounded hU hε hε' hr)

/-- The output for `e' = b A`: `A Uᵀ` is uniform. -/
private theorem tv_mix_input (hU : Quality ξ z U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : etaBound n ε / q ≤ r)
    {b b' : (Fin n → Fin k → ZMod q) → Fin n → ZMod q} (hb : ∀ A, b' (turn U A) = U.map (↑) *ᵥ b A) :
    (((uniformLaw _).mix fun A => (noise n α).map (input A (b A))).bind (hint z U ξ α r)).totalVariation
      ((uniformLaw _).mix fun A =>
      ((zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0).map (output z A (b' A))).toMeasure) ≤ 8 * ε := by
  rw [PMF.bind_mix _ _ (isRandom_hint ..).measurable,
    ← PMF.mix_uniform_comp (bijective_turn hU.unimodular) fun A => PMF.toMeasure _]
  exact PMF.tv_mix_mix_le _ _ _ fun A => hb A ▸ tv_input hU hε hε' hr A (b A)

/-- BLPRS13 Lemma 4.7, valid equations. -/
theorem tv_hint_lwe (hU : Quality ξ z U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : etaBound n ε / q ≤ r) :
    ((firstLwe k n q (Lwe.torusNoise α)).bind (hint z U ξ α r)).totalVariation
      (extLwe k q 1 (zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0) z).toMeasure ≤ 8 * ε := by
  rw [firstLwe_eq, extLwe_one, PMF.bind_mix _ _ (isRandom_hint ..).measurable]
  exact PMF.tv_mix_mix_le _ _ _ fun s => tv_mix_input hU hε hε' hr fun A => turn_dotProduct A s

/-- BLPRS13 Lemma 4.7, uniform input. -/
theorem tv_hint_unif (hU : Quality ξ z U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hα : etaBound n ε / q ≤ α)
    (hr : etaBound n ε / q ≤ r) :
    ((firstUnif k n q).bind (hint z U ξ α r)).totalVariation
      (extUnif k q 1 (zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0) z).toMeasure ≤ 17 / 2 * ε := by
  let ν : Measure (Fin n → Pair k q) :=
    (uniformLaw _).mix fun b => (uniformLaw _).mix fun A => (noise n α).map (input A b)
  have near : ((firstUnif k n q).bind (hint z U ξ α r)).totalVariation (ν.bind (hint z U ξ α r)) ≤ ε / 2 :=
    ((isRandom_hint ..).tv_bind_le ..).trans (tv_firstUnif hε NeZero.one_le hα)
  have out : (ν.bind (hint z U ξ α r)).totalVariation
      (extUnif k q 1 (zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0) z).toMeasure ≤ 8 * ε := by
    rw [extUnif_one, PMF.bind_mix _ _ (isRandom_hint ..).measurable,
      ← PMF.mix_uniform_comp (bijective_mulVec hU.unimodular) fun b => PMF.mix _ _]
    exact PMF.tv_mix_mix_le _ _ _ fun b => tv_mix_input hU hε hε' hr fun _ => rfl
  exact (Measure.tv_triangle ..).trans ((add_le_add near out).trans_eq (by ring))

/-- The test that the reduction of Lemma 4.7 makes of `𝒜`; `U ω` is the matrix for the vector that `𝒜` chooses. -/
@[expose] noncomputable def ExtAlg.afterHint (𝒜 : ExtAlg Ω k n q 1) (U : Ω → Matrix (Fin n) (Fin n) ℤ) (ξ α r : ℝ)
    (x : Fin n → Pair k q) : ℝ :=
  𝒜.law.expectation fun ω => after (hint (𝒜.vec ω) (U ω) ξ α r) (𝒜.test ω) x

theorem ExtAlg.isAccept_afterHint [Finite Ω] (𝒜 : ExtAlg Ω k n q 1) (U) (ξ α r : ℝ) :
    IsAcceptanceFunction (𝒜.afterHint U ξ α r) :=
  .ex (fun ω => (𝒜.isAccept ω).after (isRandom_hint ..)) _

/-- BLPRS13 Lemma 4.7: the loss in advantage. -/
theorem ExtAlg.adv_afterHint [Finite Ω] (𝒜 : ExtAlg Ω k n q 1) {U : Ω → Matrix (Fin n) (Fin n) ℤ}
    (hU : ∀ ω, Quality ξ (𝒜.vec ω) (U ω)) (hε : 0 < ε) (hε' : ε < 1 / 2) (hα : etaBound n ε / q ≤ α)
    (hr : etaBound n ε / q ≤ r) :
    𝒜.adv (zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0) - 33 / 2 * ε ≤
      BLPRS.adv (𝒜.afterHint U ξ α r) (firstLwe k n q (Lwe.torusNoise α)) (firstUnif k n q) := by
  set χ : PMF (Fin n → ℤ) := zGauss (q * √(α ^ 2 * ξ ^ 2 + r ^ 2)) 0
  let S (ω) := after (hint (𝒜.vec ω) (U ω) ξ α r) (𝒜.test ω)
  have hS (ω) : IsAcceptanceFunction (S ω) := (𝒜.isAccept ω).after (isRandom_hint ..)
  have close (ω) (μ : Measure (Fin n → Pair k q)) [IsProbabilityMeasure μ] (ν : PMF (Ext k n q 1)) :
      |∫ x, S ω x ∂μ - ν.expectation (𝒜.test ω)| ≤ (μ.bind (hint (𝒜.vec ω) (U ω) ξ α r)).totalVariation
        ν.toMeasure := by
    rw [(𝒜.isAccept ω).integral_after (isRandom_hint ..), ← PMF.integral_eq_ex]
    exact (𝒜.isAccept ω).abs_integral_sub_le_tv ..
  let gap (ω) := ∫ x, S ω x ∂firstLwe k n q (Lwe.torusNoise α) - ∫ x, S ω x ∂firstUnif k n q
  let gap' (ω) := (extLwe k q 1 χ (𝒜.vec ω)).expectation (𝒜.test ω) - (extUnif k q 1 χ (𝒜.vec ω)).expectation (𝒜.test ω)
  have gaps (ω) : |gap' ω - gap ω| ≤ 33 / 2 * ε := by
    have lwe := abs_le.1 ((close ω _ _).trans (tv_hint_lwe (hU ω) hε hε' hr))
    have uniform := abs_le.1 ((close ω _ _).trans (tv_hint_unif (hU ω) hε hε' hα hr))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have mean : BLPRS.adv (𝒜.afterHint U ξ α r) (firstLwe k n q (Lwe.torusNoise α)) (firstUnif k n q) =
      |𝒜.law.expectation gap| := by
    rw [PMF.HasEx.ex_sub, ← IsAcceptanceFunction.integral_ex hS, ← IsAcceptanceFunction.integral_ex hS]
    rfl
  calc |𝒜.law.expectation gap'| - 33 / 2 * ε ≤
    |𝒜.law.expectation gap'| - |𝒜.law.expectation gap' - 𝒜.law.expectation gap| := by
        gcongr
        exact PMF.abs_ex_sub_ex_le fun ω _ => gaps ω
    _ ≤ |𝒜.law.expectation gap| := by linarith [abs_sub_abs_le_abs_sub (𝒜.law.expectation gap') (𝒜.law.expectation gap)]
    _ = _ := mean.symm

end

/-! ## Lemma 4.8: from one secret to many -/

deriving instance Enc for SpreadCoins

/-- The choices as a tuple. -/
@[expose] def SpreadCoins.equiv :
    Fin t × (Fin t → Fin k → ZMod q) × (Fin t → Fin n → ZMod q) ≃ SpreadCoins k n q t where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun c := (c.place, c.secrets, c.masks)

instance : Fintype (SpreadCoins k n q t) := .ofEquiv _ SpreadCoins.equiv

instance [NeZero t] : Nonempty (SpreadCoins k n q t) := ⟨⟨0, 0, 0⟩⟩

/-- The map of Lemma 4.8. -/
@[expose] noncomputable def spread (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) (c : SpreadCoins k n q t) (x : Ext k n q 1) :
    PMF (Ext k n q t) := (PMF.pi fun _ : Fin t => χ).map fun e =>
  (x.1, fun i => if i < c.place then noisy x.1 (c.secrets i) (e i) else if i = c.place then x.2.1 0 else c.masks i,
    fun i => if i = c.place then x.2.2 0 else e i ⬝ᵥ z)

section
variable (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ)

private theorem uniformLaw_bind_pi {S R : Type} [Fintype S] [Nonempty S] (F : Fin t → S → PMF R) :
    ((uniformLaw (Fin t → S)).bind fun s => PMF.pi fun i => F i (s i)) = PMF.pi fun i => (uniformLaw S).bind (F i) := by
  rw [PMF.pi_bind, ← PMF.pi_uniform]

/-- The law of `(b_i, ⟨e_i, z⟩)` given `A`, in the first case. -/
private noncomputable def validRow (A : Fin n → Fin k → ZMod q) : PMF ((Fin n → ZMod q) × ℤ) :=
  (uniformLaw (Fin k → ZMod q)).bind fun s => χ.map fun e => (noisy A s e, e ⬝ᵥ z)

variable (q) in
/-- The same in the second case. -/
private noncomputable def randomRow : PMF ((Fin n → ZMod q) × ℤ) :=
  (uniformLaw (Fin n → ZMod q)).bind fun u => χ.map fun e => (u, e ⬝ᵥ z)

/-- The tuple with the matrix `A` and the pairs `w i`. -/
private def tuple (p : (Fin n → Fin k → ZMod q) × (Fin t → (Fin n → ZMod q) × ℤ)) : Ext k n q t :=
  (p.1, fun i => (p.2 i).1, fun i => (p.2 i).2)

private theorem extLwe_eq :
    extLwe k q t χ z = ((uniformLaw _).bind fun A => (PMF.pi fun _ => validRow χ z A).map (A, ·)).map tuple := by
  same_draws [extLwe, validRow, PMF.uniform_prod, ← uniformLaw_bind_pi, ← PMF.map_pi]

private theorem extUnif_eq :
    extUnif k q t χ z = ((uniformLaw _).bind fun A => (PMF.pi fun _ => randomRow q χ z).map (A, ·)).map tuple := by
  same_draws [extUnif, randomRow, PMF.uniform_prod, ← uniformLaw_bind_pi, ← PMF.map_pi]

variable (k q t) in
/-- The hybrid `H_j`. -/
private noncomputable def hybrid (j : ℕ) : PMF (Ext k n q t) :=
  (Cryptography.Ind.common Fin.val j (uniformLaw _) (fun _ _ => randomRow q χ z) fun A _ => validRow χ z A).map tuple

private theorem hybrid_zero : hybrid k q t χ z 0 = extUnif k q t χ z := by
  rw [hybrid, Cryptography.Ind.common_zero, extUnif_eq]

private theorem hybrid_last : hybrid k q t χ z t = extLwe k q t χ z := by
  rw [hybrid, Cryptography.Ind.common_of_lt (h := Fin.is_lt), extLwe_eq]

/-- The map for `i* = j`, with the other choices drawn. -/
private noncomputable def spreadAt (j : Fin t) (x : Ext k n q 1) : PMF (Ext k n q t) :=
  (uniformLaw (Fin t → Fin k → ZMod q)).bind fun s =>
    (uniformLaw (Fin t → Fin n → ZMod q)).bind fun u => spread χ z ⟨j, s, u⟩ x

/-- The given pair stands in the place `j`; the pairs before it are as in the first case, the others as in the
second. -/
private theorem spreadAt_eq (j : Fin t) (x : Ext k n q 1) : spreadAt χ z j x =
    (Cryptography.Ind.plant Fin.val j (fun _ _ => randomRow q χ z) (fun A _ => validRow χ z A) (x.1, x.2.1 0,
      x.2.2 0)).map
      tuple := by
  let pair (i : Fin t) (s : Fin k → ZMod q) (u : Fin n → ZMod q) (e : Fin n → ℤ) : (Fin n → ZMod q) × ℤ :=
    (if i < j then noisy x.1 s e else if i = j then x.2.1 0 else u, if i = j then x.2.2 0 else e ⬝ᵥ z)
  have rows (i : Fin t) : (if i = j then .pure (x.2.1 0, x.2.2 0) else if i.1 < j then validRow χ z x.1 else
      randomRow q χ z) = (uniformLaw _).bind fun s => (uniformLaw _).bind fun u => χ.map (pair i s u) := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · simp [pair, validRow, lt, lt.ne]
    · simp only [pair, lt_irrefl, ite_true, ite_false, PMF.bind_const]
      exact (PMF.map_const ..).symm
    · simp [pair, randomRow, gt.ne', gt.not_gt]
  same_draws [Cryptography.Ind.plant, Cryptography.Ind.planted, rows, ← uniformLaw_bind_pi, ← PMF.map_pi]

/-- An input with one pair of the law `ν A`. -/
private theorem bind_spreadAt (j : Fin t) (ν : (Fin n → Fin k → ZMod q) → PMF ((Fin n → ZMod q) × ℤ)) :
    (((uniformLaw _).bind fun A => (PMF.pi fun _ => ν A).map (A, ·)).map tuple).bind (spreadAt χ z j) =
      (((uniformLaw _).bind fun A => (ν A).map (A, ·)).bind
        (Cryptography.Ind.plant Fin.val j (fun _ _ => randomRow q χ z) fun A _ => validRow χ z A)).map tuple := by
  same_draws [spreadAt_eq] with A
  conv_rhs => rw [← PMF.map_pi_apply (fun _ : Fin 1 => ν A) 0, PMF.bind_map]
  rfl

/-- For `i* = j` (counted from zero), the first case gives `H_(j+1)`. -/
private theorem extLwe_bind_spreadAt (j : Fin t) :
    (extLwe k q 1 χ z).bind (spreadAt χ z j) = hybrid k q t χ z (j + 1) := by
  rw [extLwe_eq, bind_spreadAt]
  exact congrArg _ (Cryptography.Ind.bind_plant_right _ _ (fun A _ => validRow χ z A) Fin.val_injective)

/-- The second case gives `H_j`. -/
private theorem extUnif_bind_spreadAt (j : Fin t) :
    (extUnif k q 1 χ z).bind (spreadAt χ z j) = hybrid k q t χ z j := by
  rw [extUnif_eq, bind_spreadAt]
  exact congrArg _ (Cryptography.Ind.bind_plant_left _ (fun _ _ => randomRow q χ z) _ Fin.val_injective)

end

variable [NeZero t]

/-- The test `T` after the reduction of Lemma 4.8. -/
@[expose] noncomputable def afterSpread (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) (T : Ext k n q t → ℝ)
    (x : Ext k n q 1) : ℝ :=
  (uniformLaw (SpreadCoins k n q t)).expectation fun c => (spread χ z c x).expectation T

/-- BLPRS13 Lemma 4.8, for each `z` and with signs. -/
theorem ex_afterSpread (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) {T : Ext k n q t → ℝ} (hT : IsAcceptanceFunction T) :
    t * ((extLwe k q 1 χ z).expectation (afterSpread χ z T) - (extUnif k q 1 χ z).expectation (afterSpread χ z T)) =
      (extLwe k q t χ z).expectation T - (extUnif k q t χ z).expectation T := by
  have ex_bind {β : Type} (μ : PMF β) (κ : β → PMF (Ext k n q t)) :
      (μ.bind κ).expectation T = μ.expectation fun x => (κ x).expectation T :=
    PMF.HasEx.ex_bind (.of_bdd (.of_mem_Icc hT.mem))
  have coins (x) : ((uniformLaw (SpreadCoins k n q t)).bind fun c => spread χ z c x) =
      (uniformLaw (Fin t)).bind fun j => spreadAt χ z j x := by
    same_draws [← PMF.map_uniform_equiv SpreadCoins.equiv, PMF.uniform_prod]
  have mean (μ : PMF (Ext k n q 1)) :
      t * μ.expectation (afterSpread χ z T) = ∑ j, (μ.bind (spreadAt χ z j)).expectation T := by
    unfold afterSpread
    simp only [← ex_bind, coins]
    rw [PMF.bind_comm, ex_bind, PMF.ex_uniform_eq_div, Fintype.card_fin, mul_div_cancel₀ _ (NeZero.ne _)]
  let accepts (j : ℕ) := (hybrid k q t χ z j).expectation T
  calc _ = ∑ j : Fin t, (accepts (j + 1) - accepts j) := by
        simp only [mul_sub, mean, extLwe_bind_spreadAt, extUnif_bind_spreadAt, Finset.sum_sub_distrib, accepts]
    _ = accepts t - accepts 0 :=
        (Fin.sum_univ_eq_sum_range (fun j => accepts (j + 1) - accepts j) t).trans (Finset.sum_range_sub ..)
    _ = _ := by simp only [accepts, hybrid_zero, hybrid_last]

/-- The algorithm `𝓑` that the reduction of Lemma 4.8 makes of `𝒜`. -/
@[expose] noncomputable def ExtAlg.spread (𝒜 : ExtAlg Ω k n q t) (χ : PMF (Fin n → ℤ)) : ExtAlg Ω k n q 1 where
  law := 𝒜.law
  vec := 𝒜.vec
  test ω := afterSpread χ (𝒜.vec ω) (𝒜.test ω)
  isAccept ω := .of_countable fun _ => PMF.ex_mem_Icc _ fun _ => PMF.ex_mem_Icc _ (𝒜.isAccept ω).mem

/-- BLPRS13 Lemma 4.8: `t Adv[𝓑] = Adv[𝒜]`. -/
theorem ExtAlg.adv_spread (𝒜 : ExtAlg Ω k n q t) (χ : PMF (Fin n → ℤ)) : t * (𝒜.spread χ).adv χ = 𝒜.adv χ := by
  simp only [adv, ← fun ω => ex_afterSpread χ (𝒜.vec ω) (𝒜.isAccept ω), PMF.ex_const_mul, abs_mul, Nat.abs_cast]
  rfl

end QL.BLPRS
