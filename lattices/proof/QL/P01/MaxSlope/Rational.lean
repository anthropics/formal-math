/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MaxSlope.Flag
import QL.P01.Form.Orbit
import QL.P01.Weyl.Places
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Rational representations of `GL_δ(ℂ)`; the Hilbert–Mumford criterion (25.8, 25.12, 25.13) -/

public section Definitions

namespace QL

open Matrix Filter Topology

variable {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Regular functions and rational representations -/

namespace regularFun

open MvPolynomial

variable {f : GL (Fin δ) ℂ → ℂ}

theorem inv_det_mem : (fun g => g.1.det⁻¹) ∈ regularFun δ := Algebra.subset_adjoin (.inl rfl)

/-- A polynomial in regular functions is a regular function. -/
theorem eval_mem {σ : Type*} {f : σ → GL (Fin δ) ℂ → ℂ} (hf : ∀ i, f i ∈ regularFun δ) (q : MvPolynomial σ ℂ) :
    (fun g => eval (f · g) q) ∈ regularFun δ := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using! algebraMap_mem (regularFun δ) a
  | add p q hp hq => simpa using! add_mem hp hq
  | mul_X p i hp => simpa using! mul_mem hp (hf i)

private theorem eval_det (g : GL (Fin δ) ℂ) : eval (fun p => g.1 p.1 p.2) (genMat δ ℂ).det = g.1.det :=
  ((ev g.1).map_det _).trans (congrArg det (map_ev g.1))

private theorem eval_adjugate (g : GL (Fin δ) ℂ) (a b : Fin δ) :
    eval (fun p => g.1 p.1 p.2) ((genMat δ ℂ).adjugate a b) = g.1.adjugate a b := by
  have := congrFun₂ ((ev g.1).map_adjugate (genMat δ ℂ)) a b
  rwa [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_ev] at this

theorem comp_inv_mem (hf : f ∈ regularFun δ) : (fun g => f g⁻¹) ∈ regularFun δ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain rfl | ⟨p, rfl⟩ := hf
    · simpa [eval_det] using eval_mem (fun p : Fin δ × Fin δ => entry_mem p.1 p.2) (genMat δ ℂ).det
    · have := eval_mem (fun p : Fin δ × Fin δ => entry_mem p.1 p.2) ((genMat δ ℂ).adjugate p.1 p.2)
      simpa [eval_adjugate, inv_def] using! mul_mem inv_det_mem this
  | algebraMap a => exact algebraMap_mem _ a
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

/-- A regular function is a polynomial divided by a power of the determinant. -/
theorem exists_eq (hf : f ∈ regularFun δ) : ∃ (k : ℕ) (p : MvPolynomial (Fin δ × Fin δ) ℂ),
    ∀ g, f g = (g.1.det ^ k)⁻¹ * eval (fun q => g.1 q.1 q.2) p := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain rfl | ⟨p, rfl⟩ := hf
    exacts [⟨1, 1, by simp⟩, ⟨0, X p, by simp⟩]
  | algebraMap a => exact ⟨0, C a, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨k, p, h⟩ := h
    obtain ⟨k', p', h'⟩ := h'
    refine ⟨k + k', (genMat δ ℂ).det ^ k' * p + (genMat δ ℂ).det ^ k * p', fun g => ?_⟩
    have := g.det_ne_zero
    simp only [Pi.add_apply, h, h', map_add, map_mul, map_pow, eval_det, pow_add]
    field_simp
  | mul _ _ _ _ h h' =>
    obtain ⟨k, p, h⟩ := h
    obtain ⟨k', p', h'⟩ := h'
    refine ⟨k + k', p * p', fun g => ?_⟩
    simp only [Pi.mul_apply, h, h', map_mul]
    ring

/-- Finitely many regular functions have a common denominator. -/
theorem exists_forall_eq {σ : Type*} [Finite σ] {f : σ → GL (Fin δ) ℂ → ℂ} (hf : ∀ i, f i ∈ regularFun δ) :
    ∃ (k : ℕ) (p : σ → MvPolynomial (Fin δ × Fin δ) ℂ),
      ∀ i g, f i g = (g.1.det ^ k)⁻¹ * eval (fun q => g.1 q.1 q.2) (p i) := by
  choose k p h using fun i => exists_eq (hf i)
  obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
  refine ⟨N, fun i => (genMat δ ℂ).det ^ (N - k i) * p i, fun i g => ?_⟩
  have := g.det_ne_zero
  rw [h, map_mul, map_pow, eval_det, pow_sub₀ _ this (hN ⟨i, rfl⟩)]
  field_simp

end regularFun

namespace RatRep

variable (ρ : RatRep δ ι) (ρ' : RatRep δ κ)

theorem exists_act_eq : ∃ (k : ℕ) (P : Matrix ι ι (MvPolynomial (Fin δ × Fin δ) ℂ)), ∀ g : GL (Fin δ) ℂ,
    ρ.act g = (g.1.det ^ k)⁻¹ • P.map (MvPolynomial.eval fun p => g.1 p.1 p.2) := by
  obtain ⟨k, p, h⟩ := regularFun.exists_forall_eq fun q : ι × ι => ρ.regular q.1 q.2
  exact ⟨k, of fun i j => p (i, j), fun g => Matrix.ext fun i j => h (i, j) g⟩

theorem mulVec_regular (x : ι → ℂ) (i : ι) : (fun g => (ρ.act g *ᵥ x) i) ∈ regularFun δ := by
  have := sum_mem (S := regularFun δ) fun j (_ : j ∈ Finset.univ) => Subalgebra.smul_mem _ (ρ.regular i j) (x j)
  convert this using 2
  simp [mulVec, dotProduct, mul_comm]

/-- The direct sum. -/
@[expose] noncomputable def sum : RatRep δ (ι ⊕ κ) where
  act :=
    { toFun g := fromBlocks (ρ.act g) 0 0 (ρ'.act g)
      map_one' := by simp
      map_mul' g g' := by simp [fromBlocks_multiply] }
  regular := by
    rintro (i | i) (j | j)
    exacts [ρ.regular i j, zero_mem _, zero_mem _, ρ'.regular i j]

/-- The dual representation, in the dual basis. -/
@[expose] noncomputable def dual : RatRep δ ι where
  act :=
    { toFun g := (ρ.act g⁻¹)ᵀ
      map_one' := by simp
      map_mul' g g' := by simp }
  regular i j := regularFun.comp_inv_mem (ρ.regular j i)

end RatRep

/-! ## One-parameter subgroups -/

instance : unitsZero.NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨t, ht, h0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) hs).and self_mem_nhdsWithin).exists
  exact ⟨Units.mk0 t h0, ht⟩

/-- The characters `t ↦ t^m` of `ℂˣ` are different. -/
theorem eq_of_forall_zpow_eq {m n : ℤ} (h : ∀ t : ℂˣ, (t : ℂ) ^ m = (t : ℂ) ^ n) : m = n :=
  zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num)
    (by simpa using congrArg norm (h (.mk0 2 two_ne_zero)))

theorem prod_zpow {ι : Type} [Fintype ι] (t : ℂˣ) (n : ι → ℤ) : ∏ a, (t : ℂ) ^ n a = (t : ℂ) ^ ∑ a, n a := by
  norm_cast
  exact (map_sum (zpowersHom ℂˣ t).toAdditiveRight n .univ).symm

theorem tendsto_zpow_mul_iff {c : ℂ} {n : ℤ} :
    Tendsto (fun t : ℂˣ => (t : ℂ) ^ n * c) unitsZero (𝓝 0) ↔ (c ≠ 0 → 0 < n) := by
  have pow (m : ℕ) : Tendsto (fun t : ℂˣ => (t : ℂ) ^ m) unitsZero (𝓝 (0 ^ m)) := tendsto_comap.pow m
  refine ⟨fun h hc => by_contra fun hn => ?_, fun h => ?_⟩
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (not_lt.1 hn)
    exact hc (by simpa using (pow m).mul h)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (h hc).le
    simpa [zero_pow (Int.natCast_pos.1 (h hc)).ne'] using (pow m).mul_const c

theorem tendsto_mulVec_zero {ι κ : Type} [Fintype ι] {α : Type*} {l : Filter α} {f : α → ι → ℂ} (A : Matrix κ ι ℂ)
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun t => A *ᵥ f t) l (𝓝 0) :=
  mulVec_zero A ▸ ((continuous_const.matrix_mulVec continuous_id).tendsto 0).comp h

namespace OnePS

theorem DiagIn.eq {θ : OnePS δ} {B : GL (Fin δ) ℂ} {x : Fin δ → ℤ} (h : θ.DiagIn B x) (t : ℂˣ) :
    (θ.hom t).1 = B.1 * diagonal (fun a => (t : ℂ) ^ x a) * (B⁻¹).1 := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  ext i a
  rw [mul_diagonal, mul_comm _ (_ ^ _)]
  exact congrFun (h t a) i

variable (θ : OnePS δ) {k : ℕ} {P : Matrix (Fin δ) (Fin δ) (Polynomial ℂ)}

/-- If `θ(t) = t^(-k) P(t)`, the coefficients of the columns of `P` are eigenvectors of `θ`. -/
private theorem mulVec_coeff (hP : ∀ t : ℂˣ, (θ.hom t).1 = ((t : ℂ) ^ k)⁻¹ • P.map (Polynomial.eval (t : ℂ)))
    (j : Fin δ) (s : ℕ) (u : ℂˣ) :
    (θ.hom u).1 *ᵥ (fun i => (P i j).coeff s) = (u : ℂ) ^ (s - k : ℤ) • fun i => (P i j).coeff s := by
  ext i
  have identity : ∑ l, Polynomial.C ((θ.hom u).1 i l) * P l j =
      Polynomial.C ((u : ℂ) ^ k)⁻¹ * (P i j).comp (Polynomial.C (u : ℂ) * Polynomial.X) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t ht => ?_)
    obtain ⟨t, rfl⟩ : ∃ v : ℂˣ, v = t := ⟨Units.mk0 t ht, rfl⟩
    have h := congrArg Units.val (θ.hom.map_mul u t)
    rw [Units.val_mul, hP t, hP (u * t), Matrix.mul_smul] at h
    refine mul_left_cancel₀ (inv_ne_zero (pow_ne_zero k ht)) ?_
    simpa [mul_apply, Polynomial.eval_finsetSum, mul_pow, mul_assoc] using congrFun₂ h.symm i j
  have h := congrArg (Polynomial.coeff · s) identity
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at h
  refine h.trans ?_
  rw [zpow_sub₀ u.ne_zero, zpow_natCast, zpow_natCast, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every one-parameter subgroup is diagonal in some basis. -/
theorem exists_diagIn : ∃ B x, θ.DiagIn B x := by
  obtain ⟨k, P, hP⟩ := θ.laurent
  let S : Set (Fin δ → ℂ) := {v | ∃ n : ℤ, ∀ t : ℂˣ, (θ.hom t).1 *ᵥ v = (t : ℂ) ^ n • v}
  have spans : ⊤ ≤ Submodule.span ℂ S := by
    rw [← (Pi.basisFun ℂ (Fin δ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have sum_coeff : Pi.basisFun ℂ (Fin δ) j =
        ∑ s ∈ Finset.range ((Finset.univ.sup fun i => (P i j).natDegree) + 1), fun i => (P i j).coeff s := by
      ext i
      have h := congrFun₂ (hP 1) i j
      rw [map_one, Matrix.smul_apply, map_apply, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun i => (P i j).natDegree) (Finset.mem_univ i)))] at h
      simpa [one_apply, Pi.single_apply] using h
    exact sum_coeff ▸ sum_mem fun s _ => Submodule.subset_span ⟨_, θ.mulVec_coeff hP j s⟩
  obtain ⟨s, subset, span_eq, indep⟩ := exists_linearIndependent ℂ S
  obtain ⟨B, rfl⟩ := exists_range_basisVec (s := s) indep (span_eq ▸ spans)
  choose x hx using fun a => subset ⟨a, rfl⟩
  exact ⟨B, x, fun t a => hx a t⟩

end OnePS

/-- For every basis and all exponents there is a one-parameter subgroup. -/
theorem exists_onePS (B : GL (Fin δ) ℂ) (x : Fin δ → ℤ) : ∃ θ : OnePS δ, θ.DiagIn B x := by
  let f : ℂˣ →* Matrix (Fin δ) (Fin δ) ℂ :=
    { toFun t := B.1 * diagonal (fun a => (t : ℂ) ^ x a) * (B⁻¹).1
      map_one' := by simp
      map_mul' t u := by simp [mul_zpow, ← diagonal_mul_diagonal, mul_assoc] }
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ a, 0 ≤ x a + k := ⟨∑ a, (x a).natAbs, fun a => by
    have := Finset.single_le_sum (f := fun a => (x a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega⟩
  refine ⟨⟨f.toHomUnits, k, B.1.map Polynomial.C * diagonal (fun a => Polynomial.X ^ (x a + k).toNat) *
    (B⁻¹).1.map Polynomial.C, fun t => ?_⟩, fun t a => ?_⟩
  · have e (a : Fin δ) : (t : ℂ) ^ x a = ((t : ℂ) ^ k)⁻¹ * (t : ℂ) ^ (x a + k).toNat := by
      rw [← zpow_natCast _ (Int.toNat _), Int.toNat_of_nonneg (hk a), zpow_add₀ t.ne_zero, zpow_natCast]
      field_simp
    ext i j
    simp [f, e, mul_apply, diagonal_apply, Polynomial.eval_finsetSum, Finset.mul_sum, mul_assoc,
      mul_left_comm (B.1 i _), mul_comm (B.1⁻¹ _ j)]
  · have e : f t * B.1 = B.1 * diagonal fun a => (t : ℂ) ^ x a := Units.inv_mul_cancel_right _ _
    ext i
    exact (congrFun₂ e i a).trans ((mul_diagonal ..).trans (mul_comm ..))

end QL

end Definitions

/-! ## The Hilbert–Mumford criterion (Fact 25.13)

If `0` is in the Zariski closure of the orbit, a valuation ring of the function field of `GL_δ`, the diagonal form of
the generic matrix over it and Gordan's lemma give a one-parameter subgroup that contracts the point. Otherwise a mean
over `U(δ)` gives an invariant polynomial. -/

namespace QL

open Matrix hiding zpow_mul mul_inv_rev
open MvPolynomial MeasureTheory

variable {δ n : ℕ} {ι : Type}

/-! ### The diagonal form over a valuation ring; Gordan's lemma -/

/-- A square matrix over a valued field is diagonal up to invertible matrices over the valuation ring. -/
theorem exists_eq_mul_diagonal_mul {K : Type} [Field K] (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) :
    ∃ (k k' : Matrix (Fin n) (Fin n) O) (a : Fin n → K), IsUnit k ∧ IsUnit k' ∧
      M = k.map O.subtype * diagonal a * k'.map O.subtype := by
  induction n with
  | zero => exact ⟨1, 1, 0, isUnit_one, isUnit_one, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨⟨i, j⟩, hp⟩ := Finite.exists_max fun p : Fin (n + 1) × Fin (n + 1) => O.valuation (M p.1 p.2)
    by_cases h0 : M i j = 0
    · refine ⟨1, 1, 0, isUnit_one, isUnit_one, ?_⟩
      ext a b
      simpa [h0] using hp (a, b)
    have hO (a b) : M a b / M i j ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hp (a, b)) zero_le
    let e (i : Fin (n + 1)) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
      ((finSuccEquiv' i).trans (Equiv.optionEquivSumPUnit _)).symm
    have he (i) (u : Unit) : e i (.inr u) = i := by simp [e]
    obtain ⟨k, k', a, hk, hk', h⟩ := ih (of fun a b =>
      M (e i (.inl a)) (e j (.inl b)) - M (e i (.inl a)) j * M i (e j (.inl b)) / M i j)
    let B : Matrix (Fin n) Unit O := of fun a _ => ⟨_, hO (e i (.inl a)) j⟩
    let C : Matrix Unit (Fin n) O := of fun _ b => ⟨_, hO i (e j (.inl b))⟩
    have hN : M.submatrix (e i) (e j) = (fromBlocks k B 0 1).map O.subtype * diagonal (Sum.elim a fun _ => M i j) *
        (fromBlocks k' 0 C 1).map O.subtype := by
      simp only [← fromBlocks_diagonal, fromBlocks_map, fromBlocks_multiply, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, Matrix.one_mul, ← h]
      ext (a | a) (b | b) <;> simp [B, C, he, mul_apply, h0, diagonal]
      all_goals field_simp
      ring
    refine ⟨(fromBlocks k B 0 1).submatrix (e i).symm (e i).symm, (fromBlocks k' 0 C 1).submatrix (e i).symm (e j).symm,
      Sum.elim a (fun _ => M i j) ∘ (e i).symm, ?_, ?_, ?_⟩
    · simp [isUnit_fromBlocks_zero₂₁, hk]
    · simp [isUnit_fromBlocks_zero₁₂, hk']
    · rw [← submatrix_map, ← submatrix_map, ← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← hN]
      simp

/-- Gordan's lemma: if finitely many Laurent monomials are less than `1` at a point of an ordered group, a linear form
with integer coefficients is positive at their exponents. -/
theorem exists_sum_mul_pos {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {S : Set (Fin n → ℤ)} (hS : S.Finite)
    {a : Fin n → Γ} (ha : ∀ i, a i ≠ 0) (h : ∀ w ∈ S, ∏ i, a i ^ w i < 1) :
    ∃ m : Fin n → ℤ, ∀ w ∈ S, 0 < ∑ i, w i * m i := by
  induction n with
  | zero => exact ⟨0, fun w hw => by simpa using h w hw⟩
  | succ n ih =>
    have hP : {w ∈ S | 0 < w 0}.Finite := hS.subset fun _ h => h.1
    have hN : {w ∈ S | w 0 < 0}.Finite := hS.subset fun _ h => h.1
    obtain ⟨m, hm⟩ := ih (a := Fin.tail a) (((hS.subset (Set.sep_subset S (· 0 = 0))).union
      (hP.image2 (fun w u => -u 0 • w + w 0 • u) hN)).image Fin.tail) (fun i => ha _) (by
      have e (c : Fin (n + 1) → ℤ) (hc : c 0 = 0) : ∏ i, Fin.tail a i ^ Fin.tail c i = ∏ i, a i ^ c i := by
        simp [Fin.prod_univ_succ, hc, Fin.tail]
      rintro _ ⟨_, hc | ⟨w, hw, u, hu, rfl⟩, rfl⟩
      · exact e _ hc.2 ▸ h _ hc.1
      · have p (c : Fin (n + 1) → ℤ) : 0 < ∏ i, a i ^ c i :=
          zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ha i))
        have : ∏ i, a i ^ (-u 0 • w + w 0 • u) i = (∏ i, a i ^ w i) ^ (-u 0) * (∏ i, a i ^ u i) ^ w 0 := by
          simp only [← Finset.prod_zpow, ← Finset.prod_mul_distrib, ← zpow_mul, ← zpow_add₀ (ha _), Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mul_comm, add_comm]
        rw [e _ (by simp [mul_comm]), this]
        exact mul_lt_one_of_lt_of_le (zpow_lt_one₀ (p w) (h w hw.1) (neg_pos.2 hu.2))
          (zpow_lt_one₀ (p u) (h u hu.1) hw.2).le)
    let f (w : Fin (n + 1) → ℤ) : ℤ := ∑ i : Fin n, w i.succ * m i
    obtain ⟨q, hq, hq'⟩ := (hP.image fun w => -(f w : ℚ) / w 0).exists_between' (hN.image fun w => -(f w : ℚ) / w 0) (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
      have comb_pos : 0 < -u 0 * f w + w 0 * f u := by
        simpa only [f, Finset.mul_sum, ← Finset.sum_add_distrib, Fin.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, mul_assoc] using hm _ ⟨_, .inr ⟨w, hw, u, hu, rfl⟩, rfl⟩
      replace comb_pos : (0 : ℚ) < -u 0 * f w + w 0 * f u := mod_cast comb_pos
      simp only
      rw [← neg_div_neg_eq (-(f u : ℚ)), div_lt_div_iff₀ (mod_cast hw.2) (mod_cast neg_pos.2 hu.2)]
      linarith)
    refine ⟨Fin.cons q.num fun i => q.den * m i, fun w hw => ?_⟩
    have between : (0 : ℚ) < w 0 * q + f w := by
      rcases lt_trichotomy (w 0) 0 with h0 | h0 | h0
      · have := hq' _ ⟨w, ⟨hw, h0⟩, rfl⟩
        rw [lt_div_iff_of_neg (by exact_mod_cast h0)] at this
        linarith
      · simpa [h0] using show 0 < f w from hm _ ⟨w, .inl ⟨hw, h0⟩, rfl⟩
      · have := hq _ ⟨w, ⟨hw, h0⟩, rfl⟩
        rw [div_lt_iff₀ (by exact_mod_cast h0)] at this
        linarith
    have sum_eq : ∑ i, w i * (Fin.cons q.num fun i => q.den * m i : Fin (n + 1) → ℤ) i =
        w 0 * q.num + q.den * f w := by
      simp [Fin.sum_univ_succ, f, Finset.mul_sum, mul_left_comm]
    rw [sum_eq, ← Int.cast_pos (R := ℚ)]
    push_cast
    rw [← Rat.mul_den_eq_num]
    linarith [mul_pos between (Nat.cast_pos.2 q.pos : (0 : ℚ) < q.den)]

/-! ### A point with `0` in the Zariski closure of its orbit is contracted by a one-parameter subgroup -/

section Polynomial

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
  (P : Matrix ι ι (MvPolynomial (Fin δ × Fin δ) ℂ))

/-- The value of a matrix of polynomials at a matrix. -/
noncomputable def evalMat (γ : Matrix (Fin δ) (Fin δ) R) : Matrix ι ι R := P.map (aeval fun p => γ p.1 p.2)

/-- The coefficient of `z ^ s` in the value at the diagonal matrix with the entries `z`. -/
noncomputable def wtPart (R : Type) [CommRing R] [Algebra ℂ R] (s : Fin δ →₀ ℕ) : Matrix ι ι R :=
  (evalMat P (diagonal X : Matrix _ _ (MvPolynomial (Fin δ) ℂ))).map fun p => algebraMap ℂ R (p.coeff s)

theorem evalMat_map (f : R →ₐ[ℂ] R') (γ : Matrix (Fin δ) (Fin δ) R) : evalMat P (γ.map f) = (evalMat P γ).map f := by
  ext i j
  exact (comp_aeval_apply _ f _).symm

theorem wtPart_map (f : R →ₐ[ℂ] R') (s : Fin δ →₀ ℕ) : (wtPart P R s).map f = wtPart P R' s := by
  ext i j
  exact f.commutes _

theorem evalMat_diagonal (a : Fin δ → R) :
    evalMat P (diagonal a) = (evalMat P (diagonal X : Matrix _ _ (MvPolynomial (Fin δ) ℂ))).map (aeval a) := by
  rw [← evalMat_map, diagonal_map (map_zero _)]
  simp

variable [Fintype ι]

theorem exists_evalMat_diagonal : ∃ T : Finset (Fin δ →₀ ℕ), ∀ a : Fin δ → ℂ,
    evalMat P (diagonal a) = ∑ s ∈ T, (∏ i, a i ^ s i) • wtPart P ℂ s := by
  let D := evalMat P (diagonal X : Matrix _ _ (MvPolynomial (Fin δ) ℂ))
  refine ⟨Finset.univ.biUnion fun q : ι × ι => (D q.1 q.2).support, fun a => Matrix.ext fun i j => ?_⟩
  rw [evalMat_diagonal, map_apply, aeval_def, eval₂_eq', Matrix.sum_apply]
  refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun q : ι × ι => (D q.1 q.2).support)
    (Finset.mem_univ (i, j))) fun s _ hs => ?_).trans (Finset.sum_congr rfl fun s _ => mul_comm _ _)
  rw [notMem_support_iff.1 hs, map_zero, zero_mul]

theorem coeff_aeval_C_mul_X (a : Fin δ → R) (p : MvPolynomial (Fin δ) ℂ) (s : Fin δ →₀ ℕ) :
    (aeval (fun i => X i * C (a i) : Fin δ → MvPolynomial (Fin δ) R) p).coeff s =
      (∏ i, a i ^ s i) * algebraMap ℂ R (p.coeff s) := by
  induction p using MvPolynomial.induction_on' with
  | add p q h h' => simp [h, h', mul_add]
  | monomial u c =>
    have e : (aeval (fun i => X i * C (a i) : Fin δ → MvPolynomial (Fin δ) R) (monomial u c)) =
        monomial u ((∏ i, a i ^ u i) * algebraMap ℂ R c) := by
      rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      simp [mul_pow, Finset.prod_mul_distrib, MvPolynomial.algebraMap_apply]
      ring
    rw [e, coeff_monomial, coeff_monomial]
    split_ifs with h <;> simp [h]

/-- The values at complex invertible matrices are multiplicative. -/
def IsMul : Prop := ∀ g g' : GL (Fin δ) ℂ, evalMat P (g.1 * g'.1) = evalMat P g.1 * evalMat P g'.1

variable {P}

theorem evalMat_mul (hP : IsMul P) (γ γ' : Matrix (Fin δ) (Fin δ) R) :
    evalMat P (γ * γ') = evalMat P γ * evalMat P γ' := by
  let f : MvPolynomial (Bool × Fin δ × Fin δ) ℂ →ₐ[ℂ] R := aeval fun p => cond p.1 γ γ' p.2.1 p.2.2
  let x (b : Bool) : Matrix (Fin δ) (Fin δ) (MvPolynomial (Bool × Fin δ × Fin δ) ℂ) := of fun i j => X (b, i, j)
  have e (b : Bool) : cond b γ γ' = (x b).map f := by ext; simp [f, x]
  have hx (b : Bool) : (x b).det ≠ 0 := fun h => by
    have h' := (aeval fun p : Bool × Fin δ × Fin δ => (1 : Matrix (Fin δ) (Fin δ) ℂ) p.2.1 p.2.2).map_det (x b)
    rw [h, map_zero, show AlgHom.mapMatrix _ (x b) = 1 by ext; simp [x], det_one] at h'
    exact zero_ne_one h'
  rw [show γ = _ from e true, show γ' = _ from e false, ← Matrix.map_mul, evalMat_map, evalMat_map, evalMat_map,
    ← Matrix.map_mul]
  refine congrArg (·.map f) (Matrix.ext fun i j => eq_of_eval_eq_of_ne_zero (mul_ne_zero (hx true) (hx false))
    fun z hz => ?_)
  rw [← aeval_eq_eval, map_mul, AlgHom.map_det, AlgHom.map_det, mul_ne_zero_iff] at hz
  have := hP (.mkOfDetNeZero _ hz.1) (.mkOfDetNeZero _ hz.2)
  change evalMat P ((x true).map (aeval z) * (x false).map (aeval z)) =
    evalMat P ((x true).map (aeval z)) * evalMat P ((x false).map (aeval z)) at this
  rw [← Matrix.map_mul, evalMat_map, evalMat_map, evalMat_map, ← Matrix.map_mul] at this
  exact congrFun₂ this i j

theorem wtPart_mul (hP : IsMul P) (a : Fin δ → R) (s : Fin δ →₀ ℕ) :
    wtPart P R s * evalMat P (diagonal a) = (∏ i, a i ^ s i) • wtPart P R s := by
  let f : R →ₐ[ℂ] MvPolynomial (Fin δ) R := IsScalarTower.toAlgHom ℂ R _
  have h := evalMat_mul hP (diagonal fun i => X i * C ((1 : Fin δ → R) i)) ((diagonal a).map f)
  rw [evalMat_map, diagonal_map (map_zero f), diagonal_mul_diagonal, evalMat_diagonal] at h
  conv_rhs at h => rw [evalMat_diagonal]
  ext i j
  have h' := congrArg (·.coeff s) (congrFun₂ h i j)
  simp only [Pi.one_apply, C_1, mul_one] at h'
  refine Eq.trans ?_ (h'.symm.trans (coeff_aeval_C_mul_X a _ s))
  rw [mul_apply, mul_apply, coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := coeff_aeval_C_mul_X (1 : Fin δ → R) (evalMat P (diagonal X) i l) s
  simp only [Pi.one_apply, C_1, mul_one, one_pow, Finset.prod_const_one, one_mul] at this
  rw [mul_comm, mul_comm _ (Matrix.map _ f l j)]
  exact ((coeff_C_mul ..).trans (by rw [map_apply, this]; rfl)).symm

end Polynomial

/-- If no polynomial without constant term is `1` at `v`, the coordinates of `v` lie in the maximal ideal of a valuation
ring. -/
theorem exists_valuationSubring {K : Type} [Field K] [Algebra ℂ K] {v : ι → K}
    (h : ∀ Q : MvPolynomial ι ℂ, Q.constantCoeff = 0 → aeval v Q ≠ 1) :
    ∃ O : ValuationSubring K, (∀ c, algebraMap ℂ K c ∈ O) ∧ ∀ i, v i ∈ O.nonunits := by
  let f := (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] K).toRingHom
  obtain ⟨O, hO, hO'⟩ := ((RingHom.ker constantCoeff).map f.rangeRestrict).image_subset_nonunits_valuationSubring <| by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective]
    exact fun ⟨Q, hQ, e⟩ => h Q hQ (congrArg Subtype.val e)
  exact ⟨O, fun c => hO ⟨C c, by simp [f]⟩, fun i =>
    hO' ⟨_, Ideal.mem_map_of_mem _ (show X i ∈ _ from constantCoeff_X ..), aeval_X v i⟩⟩

/-- A complex point of the variety on which the residue of an invertible matrix over a local ring lies. -/
theorem exists_point {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℂ O] {u : Matrix (Fin δ) (Fin δ) O}
    (hu : IsUnit u) : ∃ g : GL (Fin δ) ℂ, ∀ q : MvPolynomial (Fin δ × Fin δ) ℂ,
      aeval (fun p => u p.1 p.2) q ∈ IsLocalRing.maximalIdeal O → aeval (fun p => g.1 p.1 p.2) q = 0 := by
  let φ : MvPolynomial (Fin δ × Fin δ) ℂ →ₐ[ℂ] O := aeval fun p => u p.1 p.2
  have map_φ : (genMat δ ℂ).map φ = u := by ext; simp [φ]
  have det_notMem : (genMat δ ℂ).det ∉ vanishingIdeal ℂ (zeroLocus ℂ ((IsLocalRing.maximalIdeal O).comap φ)) := by
    rw [vanishingIdeal_zeroLocus_eq_radical, (Ideal.IsPrime.comap φ).radical, Ideal.mem_comap, AlgHom.map_det,
      AlgHom.mapMatrix_apply, map_φ, IsLocalRing.notMem_maximalIdeal]
    exact (isUnit_iff_isUnit_det _).1 hu
  simp only [mem_vanishingIdeal_iff, not_forall] at det_notMem
  obtain ⟨z, zero, det_ne⟩ := det_notMem
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply] at det_ne
  exact ⟨.mkOfDetNeZero _ det_ne, fun q hq => by simpa using zero q hq⟩

variable [Fintype ι] [DecidableEq ι]

section Weights

variable {K : Type} [Field K] [Algebra ℂ K] {O : ValuationSubring K}
  {P : Matrix ι ι (MvPolynomial (Fin δ × Fin δ) ℂ)} {k : ℕ}

/-- Let `G = u a u'` with `u`, `u'` over `O` and `a` diagonal. If the coordinates of `G x` lie in the maximal ideal, so
do those of the weight components of `a u' x`. -/
theorem valuation_wtPart_lt_one [Algebra ℂ O] [IsScalarTower ℂ O K] (hP : IsMul P)
    (one : evalMat P (1 : Matrix (Fin δ) (Fin δ) ℂ) = 1) (u : GL (Fin δ) O) {u' : Matrix (Fin δ) (Fin δ) O}
    {a : Fin δ → K} {x : ι → O} (det_ne : (u.1.map O.subtype * diagonal a * u'.map O.subtype).det ≠ 0)
    (small : ∀ i, (((u.1.map O.subtype * diagonal a * u'.map O.subtype).det ^ k)⁻¹ •
      evalMat P (u.1.map O.subtype * diagonal a * u'.map O.subtype) *ᵥ O.subtype ∘ x : ι → K) i ∈ O.nonunits)
    (s : Fin δ →₀ ℕ) (i : ι) :
    O.valuation ((∏ l, a l ^ ((s l : ℤ) - k)) * (wtPart P O s *ᵥ evalMat P u' *ᵥ x) i) < 1 := by
  let f := IsScalarTower.toAlgHom ℂ O K
  change (u.1.map f * diagonal a * u'.map f).det ≠ 0 at det_ne
  change ∀ i, (((u.1.map f * diagonal a * u'.map f).det ^ k)⁻¹ •
    evalMat P (u.1.map f * diagonal a * u'.map f) *ᵥ f ∘ x : ι → K) i ∈ O.nonunits at small
  have det_map (M : Matrix (Fin δ) (Fin δ) O) : (M.map f).det = f M.det := (f.map_det M).symm
  have map_mulVec (M : Matrix ι ι O) (w : ι → O) : f ∘ (M *ᵥ w) = M.map f *ᵥ f ∘ w :=
    funext (RingHom.map_mulVec (f : O →+* K) M w)
  have inv_mul : evalMat P ((u⁻¹).1.map f) * evalMat P (u.1.map f) = 1 := by
    rw [← evalMat_mul hP, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero f) (map_one f),
      ← Matrix.map_one (Algebra.ofId ℂ K) (map_zero _) (map_one _), evalMat_map, one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [det_mul, det_mul, det_diagonal, det_map, det_map] at det_ne small
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] at det_ne
  obtain ⟨⟨hu, ha⟩, hu'⟩ := det_ne
  choose mem small using fun i => O.mem_nonunits_iff_exists_mem_maximalIdeal.1 (small i)
  let w : ι → O := fun j => ⟨_, mem j⟩
  have component : (∏ l, a l ^ ((s l : ℤ) - k)) • f ∘ (wtPart P O s *ᵥ evalMat P u' *ᵥ x) =
      f ∘ ((((u.1.det * u'.det) ^ k) • (wtPart P O s * evalMat P (u⁻¹).1)) *ᵥ w) := by
    have cancel : evalMat P ((u⁻¹).1.map f) * evalMat P (u.1.map f * diagonal a * u'.map f) =
        evalMat P (diagonal a) * evalMat P (u'.map f) := by
      rw [evalMat_mul hP, evalMat_mul hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul, Matrix.one_mul]
    rw [map_mulVec, map_mulVec, map_mulVec]
    change _ = _ *ᵥ ((_ : K) • evalMat P (u.1.map f * diagonal a * u'.map f) *ᵥ f ∘ x)
    rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, wtPart_map, ← evalMat_map, ← evalMat_map]
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.smul_mul, Matrix.mul_assoc, cancel]
    rw [← Matrix.mul_assoc, wtPart_mul hP, Matrix.smul_mul, smul_mulVec, smul_mulVec, smul_smul, smul_smul]
    congr 1
    have := Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => ha l
    simp only [zpow_sub₀ (ha _), zpow_natCast, Finset.prod_div_distrib, Finset.prod_pow, map_pow, map_mul, mul_pow]
    field_simp
  exact (congrArg O.valuation (congrFun component i)).trans_lt
    ((O.valuation_lt_one_iff _).1 (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (small j)))

/-- If the coordinates of `G x` lie in the maximal ideal of a valuation ring, then in a suitable basis a linear form
is positive at the weights of `x`. -/
theorem exists_weights (hO : ∀ c, algebraMap ℂ K c ∈ O) (hP : IsMul P)
    (one : evalMat P (1 : Matrix (Fin δ) (Fin δ) ℂ) = 1) {G : Matrix (Fin δ) (Fin δ) K} (hG : G.det ≠ 0) {x : ι → ℂ}
    (small : ∀ i, ((G.det ^ k)⁻¹ • evalMat P G *ᵥ algebraMap ℂ K ∘ x : ι → K) i ∈ O.nonunits)
    (T : Finset (Fin δ →₀ ℕ)) :
    ∃ (g : GL (Fin δ) ℂ) (m : Fin δ → ℤ), ∀ s ∈ T, wtPart P ℂ s *ᵥ evalMat P g.1 *ᵥ x ≠ 0 →
      0 < ∑ i, ((s i : ℤ) - k) * m i := by
  let : Algebra ℂ O := ((algebraMap ℂ K).codRestrict O.toSubring hO).toAlgebra
  have : IsScalarTower ℂ O K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨u, u', a, ⟨u, rfl⟩, hu', rfl⟩ := exists_eq_mul_diagonal_mul O G
  let y (s : Fin δ →₀ ℕ) : ι → O := wtPart P O s *ᵥ evalMat P u' *ᵥ algebraMap ℂ O ∘ x
  have ha (l) : a l ≠ 0 := fun e => hG (by simp [Finset.prod_eq_zero (Finset.mem_univ l) e])
  obtain ⟨m, hm⟩ := exists_sum_mul_pos (S := (fun s l => (s l : ℤ) - k) ''
      {s | s ∈ T ∧ ∃ i, y s i ∉ IsLocalRing.maximalIdeal O}) ((T.finite_toSet.subset fun _ h => h.1).image _)
      (a := fun l => O.valuation (a l)) (fun l => (Valuation.ne_zero_iff _).2 (ha l)) <| by
    rintro _ ⟨s, ⟨-, i, hi⟩, rfl⟩
    have lt := valuation_wtPart_lt_one hP one u (x := algebraMap ℂ O ∘ x) hG small s i
    rw [map_mul, (O.valuation_eq_one_iff _).1 (IsLocalRing.notMem_maximalIdeal.1 hi), mul_one, map_prod] at lt
    simpa only [map_zpow₀] using lt
  obtain ⟨g, hg⟩ := exists_point hu'
  have aeval_eq {R : Type} [CommRing R] [Algebra ℂ R] (γ : Matrix (Fin δ) (Fin δ) R) (s i) :
      aeval (fun p => γ p.1 p.2) ((wtPart P _ s *ᵥ evalMat P (genMat δ ℂ) *ᵥ C ∘ x) i) =
        (wtPart P R s *ᵥ evalMat P γ *ᵥ algebraMap ℂ R ∘ x) i := by
    let ψ : MvPolynomial (Fin δ × Fin δ) ℂ →ₐ[ℂ] R := aeval fun p => γ p.1 p.2
    have map_gen : (genMat δ ℂ).map ψ = γ := by ext; simp [ψ]
    rw [← wtPart_map P ψ, show evalMat P γ = _ from map_gen ▸ evalMat_map P ψ _]
    simp [mulVec, dotProduct, ψ]
  refine ⟨g, m, fun s hs ne => hm _ ⟨s, ⟨hs, by_contra fun h => ne (funext fun i => ?_)⟩, rfl⟩⟩
  refine (aeval_eq g.1 s i).symm.trans (hg _ ?_)
  rw [aeval_eq]
  exact not_not.1 fun h' => h ⟨i, h'⟩

end Weights

namespace RatRep

variable {ρ : RatRep δ ι} {x : ι → ℂ} {k : ℕ} {P : Matrix ι ι (MvPolynomial (Fin δ × Fin δ) ℂ)}
  (hρ : ∀ g : GL (Fin δ) ℂ, ρ.act g = (g.1.det ^ k)⁻¹ • evalMat P g.1)
include hρ

theorem isMul : IsMul P := fun g g' => by
  have := ρ.act.map_mul g g'
  rw [hρ, hρ, hρ, smul_mul_smul_comm, Units.val_mul, det_mul, mul_pow, ← mul_inv] at this
  exact smul_right_injective _ (inv_ne_zero (mul_ne_zero (pow_ne_zero _ g.det_ne_zero)
    (pow_ne_zero _ g'.det_ne_zero))) this

/-- The generic point of the orbit satisfies only the equations of the orbit. -/
theorem exists_generic : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (G : Matrix (Fin δ) (Fin δ) K),
    G.det ≠ 0 ∧ ∀ Q : MvPolynomial ι ℂ, aeval ((G.det ^ k)⁻¹ • evalMat P G *ᵥ algebraMap ℂ K ∘ x) Q = 1 →
      ∀ g, eval (ρ.act g *ᵥ x) Q = 1 := by
  let A := MvPolynomial (Fin δ × Fin δ) ℂ
  let d : A := (genMat δ ℂ).det
  let R := Localization.Away d
  have : IsDomain R := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (det_mvPolynomialX_ne_zero _ _))
  let G : Matrix (Fin δ) (Fin δ) R := (genMat δ ℂ).map (IsScalarTower.toAlgHom ℂ A R)
  let v : ι → R := (IsLocalization.Away.invSelf d : R) ^ k • evalMat P G *ᵥ algebraMap ℂ R ∘ x
  have specialize {F : Type} [Field F] [Algebra ℂ F] (ψ : R →ₐ[ℂ] F) : (G.map ψ).det ≠ 0 ∧
      (fun i => ψ (v i)) = ((G.map ψ).det ^ k)⁻¹ • evalMat P (G.map ψ) *ᵥ algebraMap ℂ F ∘ x := by
    have mul_inv : (G.map ψ).det * ψ (IsLocalization.Away.invSelf d) = 1 := by
      rw [← map_one ψ, ← IsLocalization.Away.mul_invSelf (S := R) d, map_mul]
      exact congrArg (· * _) ((ψ.comp (IsScalarTower.toAlgHom ℂ A R)).map_det _).symm
    refine ⟨left_ne_zero_of_mul_eq_one mul_inv, funext fun i => ?_⟩
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_right mul_inv, evalMat_map]
    simp [v, mulVec, dotProduct]
  let ψ := IsScalarTower.toAlgHom ℂ R (FractionRing R)
  refine ⟨FractionRing R, inferInstance, inferInstance, G.map ψ, (specialize ψ).1, fun Q hQ g => ?_⟩
  let φ : A →ₐ[ℂ] ℂ := aeval fun p => g.1 p.1 p.2
  have map_φ : (genMat δ ℂ).map φ = g.1 := by ext; simp [φ, A]
  let χ : R →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := .powers d) (f := φ) <| by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply, map_φ]
    exact (pow_ne_zero _ g.det_ne_zero).isUnit
  have map_χ : G.map χ = g.1 := map_φ ▸ Matrix.ext fun i j => IsLocalization.lift_eq _ _
  rw [← (specialize ψ).2, ← comp_aeval_apply, ← map_one ψ] at hQ
  have := congrArg χ (IsFractionRing.injective R _ hQ)
  rwa [comp_aeval_apply, (specialize χ).2, map_χ, map_one, ← smul_mulVec, ← hρ] at this

/-- The action of a one-parameter subgroup, by weights. -/
theorem act_mulVec_eq {T : Finset (Fin δ →₀ ℕ)}
    (hT : ∀ a : Fin δ → ℂ, evalMat P (diagonal a) = ∑ s ∈ T, (∏ i, a i ^ s i) • wtPart P ℂ s) {θ : OnePS δ}
    {g : GL (Fin δ) ℂ} {m : Fin δ → ℤ} (hθ : θ.DiagIn g⁻¹ m) (t : ℂˣ) :
    ρ.act (θ.hom t) *ᵥ x = ρ.act g⁻¹ *ᵥ (g.1.det ^ k)⁻¹ •
      ∑ s ∈ T, (t : ℂ) ^ (∑ i, ((s i : ℤ) - k) * m i) • wtPart P ℂ s *ᵥ evalMat P g.1 *ᵥ x := by
  have det_ne : (diagonal fun a => (t : ℂ) ^ m a).det ≠ 0 := by simp [Finset.prod_ne_zero_iff, zpow_ne_zero]
  rw [show θ.hom t = g⁻¹ * .mkOfDetNeZero _ det_ne * g from Units.ext (hθ.eq t), map_mul, map_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, hρ g, smul_mulVec, mulVec_smul, hρ (.mkOfDetNeZero _ det_ne), smul_mulVec]
  congr 2
  change ((diagonal fun a => (t : ℂ) ^ m a).det ^ k)⁻¹ • evalMat P (diagonal fun a => (t : ℂ) ^ m a) *ᵥ _ = _
  rw [hT, sum_mulVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mulVec, smul_smul, det_diagonal, ← prod_zpow]
  congr 1
  simp only [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, mul_comm _ (m _),
    zpow_mul, zpow_sub₀ (zpow_ne_zero _ t.ne_zero), zpow_natCast, div_eq_inv_mul]

omit hρ in
/-- If no polynomial without constant term is `1` on the orbit of `x`, a one-parameter subgroup contracts `x`. -/
theorem exists_contracts (h : ¬∃ Q : MvPolynomial ι ℂ, Q.constantCoeff = 0 ∧ ∀ g, eval (ρ.act g *ᵥ x) Q = 1) :
    ∃ θ : OnePS δ, ρ.Contracts θ x := by
  obtain ⟨k, P, hρ⟩ : ∃ k P, ∀ g, ρ.act g = (g.1.det ^ k)⁻¹ • evalMat P g.1 := ρ.exists_act_eq
  obtain ⟨K, _, _, G, hG, generic⟩ := exists_generic (x := x) hρ
  obtain ⟨O, hO, small⟩ := exists_valuationSubring fun Q hQ e => h ⟨Q, hQ, generic Q e⟩
  obtain ⟨T, hT⟩ := exists_evalMat_diagonal P
  obtain ⟨g, m, hm⟩ := exists_weights hO (isMul hρ) (by simpa using (hρ 1).symm) hG small T
  obtain ⟨θ, hθ⟩ := exists_onePS g⁻¹ m
  refine ⟨θ, (tendsto_mulVec_zero _ ?_).congr fun t => (act_mulVec_eq hρ hT hθ t).symm⟩
  rw [← smul_zero (g.1.det ^ k)⁻¹, ← Finset.sum_const_zero (s := T)]
  refine (tendsto_finsetSum _ fun s hs => tendsto_pi_nhds.2 fun i => ?_).const_smul _
  exact tendsto_zpow_mul_iff.2 fun ne => hm s hs (Function.ne_iff.2 ⟨i, ne⟩)

end RatRep

/-! ### Invariant polynomials -/

variable (ρ : RatRep δ ι) (x : ι → ℂ)

/-- A regular function that vanishes on `U(δ)` is zero. -/
theorem regularFun.eq_zero_of_unitary {f : GL (Fin δ) ℂ → ℂ} (hf : f ∈ regularFun δ)
    (h : ∀ κ : unitaryGroup (Fin δ) ℂ, f (Unitary.toUnits κ) = 0) (g : GL (Fin δ) ℂ) : f g = 0 := by
  obtain ⟨k, F, hF⟩ := regularFun.exists_eq hf
  refine (hF g).trans (mul_eq_zero_of_right _ (ev_eq_zero_of_unitary (fun κ hκ => ?_) _))
  exact (mul_eq_zero.1 ((hF _).symm.trans (h ⟨κ, hκ⟩))).resolve_left
    (inv_ne_zero (pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)))

theorem regularFun.continuous_unitary {f : GL (Fin δ) ℂ → ℂ} (hf : f ∈ regularFun δ) :
    Continuous fun κ : unitaryGroup (Fin δ) ℂ => f (Unitary.toUnits κ) := by
  obtain ⟨k, F, hF⟩ := regularFun.exists_eq hf
  have val : Continuous fun κ : unitaryGroup (Fin δ) ℂ => (Unitary.toUnits κ).1 := continuous_subtype_val
  simp only [hF]
  exact .mul (.inv₀ (val.matrix_det.pow k) fun κ => pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _))
    (F.continuous_eval.comp (continuous_pi fun p => val.matrix_elem p.1 p.2))

/-- A polynomial that `U(δ)` fixes is invariant. -/
theorem isInvariant_of_unitary {I : MvPolynomial ι ℂ}
    (h : ∀ (κ : unitaryGroup (Fin δ) ℂ) (y : ι → ℂ), eval (ρ.act (Unitary.toUnits κ) *ᵥ y) I = eval y I) :
    ρ.IsInvariant I := fun g y => by
  have regular := regularFun.eval_mem (ρ.mulVec_regular y) (I - C (eval y I))
  simpa [sub_eq_zero] using regularFun.eq_zero_of_unitary regular (fun κ => by simp [h]) g

/-- The mean of a continuous family of linear substitutions in a polynomial is a polynomial. -/
theorem exists_eval_eq_integral {ι : Type} [Fintype ι] {G : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] {A : G → Matrix ι ι ℂ} (hA : Continuous A)
    (P : MvPolynomial ι ℂ) : ∃ I : MvPolynomial ι ℂ, ∀ y, eval y I = ∫ κ, eval (A κ *ᵥ y) P ∂μ := by
  let Q : MvPolynomial ι C(G, ℂ) := aeval (fun i => ∑ j, C ⟨fun κ => A κ i j, hA.matrix_elem i j⟩ * X j) P
  have e (y : ι → ℂ) (κ : G) : eval (A κ *ᵥ y) P = ∑ m ∈ Q.support, Q.coeff m κ * ∏ i, y i ^ m i := by
    have : eval (A κ *ᵥ y) P = eval₂Hom (ContinuousMap.evalAlgHom ℂ ℂ κ).toRingHom y Q := by
      unfold Q
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        simp [mulVec, dotProduct]
    rw [this, coe_eval₂Hom, eval₂_eq']
    rfl
  refine ⟨∑ m ∈ Q.support, monomial m (∫ κ, Q.coeff m κ ∂μ), fun y => ?_⟩
  simp only [e, map_sum, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rw [integral_finsetSum _ fun m _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  simp only [integral_mul_const]

/-- A polynomial without constant term that is `1` on the orbit of `x` can be replaced by an invariant one. -/
theorem RatRep.exists_isInvariant {P : MvPolynomial ι ℂ} (h0 : P.constantCoeff = 0)
    (h : ∀ g : GL (Fin δ) ℂ, MvPolynomial.eval (ρ.act g *ᵥ x) P = 1) :
    ∃ I : MvPolynomial ι ℂ, ρ.IsInvariant I ∧ I.constantCoeff = 0 ∧ MvPolynomial.eval x I = 1 := by
  borelize ↥(unitaryGroup (Fin δ) ℂ)
  obtain ⟨μ, _, _⟩ := exists_invariant_prob (unitaryGroup (Fin δ) ℂ)
  have hc : Continuous fun κ : unitaryGroup (Fin δ) ℂ => ρ.act (Unitary.toUnits κ) :=
    continuous_matrix fun i j => regularFun.continuous_unitary (ρ.regular i j)
  obtain ⟨I, hI⟩ := exists_eval_eq_integral μ (hc.comp continuous_inv) P
  refine ⟨I, isInvariant_of_unitary ρ fun κ y => ?_, ?_, by simp [hI, h, -map_inv]⟩
  · rw [hI, hI, ← integral_mul_left_eq_self _ κ]
    simp only [Function.comp, mulVec_mulVec, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  · rw [← eval_zero, hI]
    simp [h0]

/-- The homogeneous components of an invariant polynomial are invariant. -/
theorem isInvariant_homogeneousComponent {I : MvPolynomial ι ℂ} (h : ρ.IsInvariant I) (n : ℕ) :
    ρ.IsInvariant (homogeneousComponent n I) := fun g y => by
  let s : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval fun i => ∑ j, C (ρ.act g i j) * X j
  have e (J : MvPolynomial ι ℂ) (y : ι → ℂ) : eval y (s J) = eval (ρ.act g *ᵥ y) J := by
    induction J using MvPolynomial.induction_on <;> simp_all [s, mulVec, dotProduct]
  have hs (m : ℕ) : (s (homogeneousComponent m I)).IsHomogeneous m := by
    simpa using (homogeneousComponent_isHomogeneous m I).aeval _ fun i =>
      IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  have hI : s I = I := MvPolynomial.funext fun y => (e I y).trans (h g y)
  rw [← e]
  congr 1
  conv_rhs => rw [← hI, ← sum_homogeneousComponent I, map_sum, map_sum]
  simp only [homogeneousComponent_of_mem (hs _), Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hn), map_zero]

/-- PAPER. Fact 25.13, the Hilbert–Mumford criterion, for the group `GL_δ(ℂ)`. -/
public theorem RatRep.hilbertMumford (h : ¬∃ θ : OnePS δ, ρ.Contracts θ x) :
    ∃ (n : ℕ) (I : MvPolynomial ι ℂ), 0 < n ∧ I.IsHomogeneous n ∧ ρ.IsInvariant I ∧ MvPolynomial.eval x I ≠ 0 := by
  obtain ⟨P, h0, h1⟩ := not_not.1 (mt exists_contracts h)
  obtain ⟨I, hI, h0, h1⟩ := ρ.exists_isInvariant x h0 h1
  rw [← sum_homogeneousComponent I, map_sum] at h1
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  refine ⟨n, _, Nat.pos_of_ne_zero ?_, homogeneousComponent_isHomogeneous n I,
    isInvariant_homogeneousComponent ρ hI n, hn⟩
  rintro rfl
  exact hn (by rw [homogeneousComponent_zero, eval_C]; exact h0)

end QL
