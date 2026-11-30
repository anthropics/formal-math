/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Poly.Relative
import QL.P01.Data.Checked
import QL.P01.Data.Poly.Form
import QL.P01.Data.Check.Text
import QL.P01.Data.Input.Euclid
import QL.LinAlg.Positive.Complex
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Lemmas.LatticeOver
import QL.P01.Data.Input.Place
public import QL.Data.Real.Basic
public import QL.Algo.Lattice.Given.Basic
public import QL.P01.Data.Input.Bits
public import QL.Lattice.Hermitian.Filtration.Canonical
import QL.LinAlg.Positive.NormLe
import QL.Lattice.Hermitian.Product.Two

/-! # Degrees, submodules, elements and kernels have few bits (Lemma C.6 (b)-(e)) -/

public section

namespace QL

open NumberField Module Matrix Real Euclid

namespace LatData

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {U : LatData (EN k) ι} (W : U.lat.Saturated)

variable (U) in
/-- The Gram matrix of `tr ∘ h` in the `ℤ`-basis of `M`. -/
@[expose] noncomputable def zGram : Matrix (Fin (Enumeration.card U.ZIdx)) (Fin (Enumeration.card U.ZIdx)) ℚ :=
  trGram U.T U.zBasis

variable (U) in
theorem posDef_zGram : (zGram U).PosDef := posDef_trGram U.pos U.isZBasis_zBasis.indep

/-- Proof of C.6 (b), (c): the subgroup `relSub W` of `ℤ^l`, with the Gram matrix `zGram U`, has the determinant of
`W`. -/
theorem covol_relSub : covolume (latOf (vecsOf (zGram U)) (relSub W)) = U.lat.metric.covol W.1 := by
  have hb := isGram_vecsOf (posDef_zGram U)
  have fg := U.lat.fg_of_le W.2.le
  refine (sq_eq_sq₀ (hb.isLat _).covol_pos.le (U.lat.metric.covol_pos fg).le).1 ?_
  rw [hb.covol_sq, U.lat.metric.covol_sq (hnfZBasis W), Rat.cast_det]
  congr 1
  ext i j
  have e (i) : (hnfZBasis W i : ι → EN k) = ∑ p, (relHNF W i p : ℚ) • U.zBasis p := by
    simp [hnfZBasis, relVec, latticePoint_apply, Int.cast_smul_eq_zsmul]
  refine .trans ?_ (congrArg₂ U.lat.metric.inner (e i) (e j)).symm
  rw [U.over.inner_eq, ← dotProduct_trGram, map_apply, gramOf, rowsGram, gramQ_apply]
  rfl

/-- Proof of C.6 (b), (c): hence `covol(W)²` is at least the `g N`-th power of the least eigenvalue of the Gram matrix
of `tr ∘ h`. -/
theorem pow_le_covol_sq {τ : ℝ} (h0 : 0 ≤ τ) (hτ : ∀ x, τ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (zGram U).map (↑) *ᵥ x) :
    τ ^ (moduleRank W.1 * 2 ^ k) ≤ U.lat.metric.covol W.1 ^ 2 := by
  have hb₀ := isGram_vecsOf (PosDef.one : (1 : Matrix (Fin (Enumeration.card U.ZIdx)) _ ℚ).PosDef)
  rw [← covol_relSub, ← finrank_relSub]
  exact (le_mul_of_one_le_right (by positivity) (one_le_covol_sq hb₀ _)).trans
    (pow_mul_covol_sq_le (isGram_vecsOf (posDef_zGram U)) hb₀ _ h0 hτ)

/-- Proof of C.6 (b), second assertion: by Lemma 15.5 (a), for eigenvalues at least `2^(-m)`. -/
theorem deg_le {m : ℕ} (hτ : ∀ x : _ → ℝ, (2 ^ m)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (zGram U).map (↑) *ᵥ x) :
    U.lat.metric.degree W.1 ≤ (Fintype.card ι * (m + 1) : ℕ) := by
  have logs := log_le_log (by positivity) (pow_le_covol_sq W (by positivity) hτ)
  rw [U.lat.metric.covol_eq_exp (U.lat.fg_of_le W.2.le), log_pow, log_pow, log_mul (by positivity) (exp_ne_zero _),
    log_exp, log_rpow two_pos, log_inv, log_pow] at logs
  push_cast at logs ⊢
  have rank : (moduleRank W.1 : ℝ) ≤ Fintype.card ι := mod_cast moduleRank_le_card W.1
  have log_le : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have nonneg : 0 ≤ moduleRank W.1 * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two)
  refine le_of_mul_le_mul_left (a := 2 * 2 ^ k) ?_ (by positivity)
  calc _ ≤ 2 ^ k * (moduleRank W.1 * (m + 1)) * log 2 := by linarith
    _ ≤ 2 ^ k * (Fintype.card ι * (m + 1)) * 2 := by gcongr; linarith
    _ = _ := by ring

omit [DecidableEq ι] [Enumeration ι] in
/-- Proof of C.6 (c): by Lemma 15.5 (a), a lower bound for the degree is an upper bound for the determinant. -/
theorem covol_le {n : ℕ} (h : -(n : ℝ) ≤ U.lat.metric.degree W.1) :
    U.lat.metric.covol W.1 ≤ 2 ^ (2 ^ k * (Fintype.card ι + 2 * n)) := by
  have rank : (moduleRank W.1 : ℝ) ≤ Fintype.card ι := mod_cast moduleRank_le_card W.1
  have nonneg : (0 : ℝ) ≤ moduleRank W.1 := Nat.cast_nonneg _
  have power : (2 : ℝ) ^ (moduleRank W.1 * (2 ^ k - 1) / 2 : ℝ) ≤ 2 ^ (2 ^ k * Fintype.card ι) := by
    rw [← rpow_natCast 2 (_ * Fintype.card ι)]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    calc _ ≤ (moduleRank W.1 * 2 ^ k : ℝ) := by linarith [mul_nonneg nonneg (pow_nonneg zero_le_two k)]
      _ ≤ _ := by rw [mul_comm]; gcongr
  have degree : exp (-(2 ^ k * U.lat.metric.degree W.1)) ≤ 2 ^ (2 ^ k * (2 * n)) := by
    have scaled : -(2 ^ k * U.lat.metric.degree W.1) ≤ (2 ^ k * n : ℕ) := by
      rw [← mul_neg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
      linarith
    rw [mul_left_comm]
    exact (exp_le_exp.2 scaled).trans (exp_natCast_le_two_pow _)
  rw [U.lat.metric.covol_eq_exp (U.lat.fg_of_le W.2.le), mul_add, pow_add]
  gcongr

/-- Proof of C.6 (c): the same for the Gram determinant of `W` as a subgroup of `ℤ^l`. -/
theorem det_relSub_le {n : ℕ} (h : -(n : ℝ) ≤ U.lat.metric.degree W.1) :
    (gramOf (zGram U) (relSub W)).det ≤ 2 ^ (2 * (2 ^ k * (Fintype.card ι + 2 * n))) := by
  rw [← Rat.cast_le (K := ℝ), ← (isGram_vecsOf U.posDef_zGram).covol_sq, covol_relSub, Rat.cast_pow, pow_mul']
  exact pow_le_pow_left₀ (U.lat.metric.covol_pos (U.lat.fg_of_le W.2.le)).le (covol_le W h) 2

variable {ρ : Type} (U) (χ : ρ → ι → EN k)

/-- The matrix of the functionals `χ` in the `ℤ`-basis of `M` and the basis `(θ_j)`. -/
@[expose] noncomputable def funMat : Matrix (ρ × Fin (2 ^ k)) (Fin (Enumeration.card U.ZIdx)) ℚ :=
  of fun p q => coord (χ p.1 ⬝ᵥ U.zBasis q) p.2

variable {U χ W}

/-- Proof of C.6 (e), first sentence: `M ∩ J` is the kernel of an integer matrix `A` that represents the multiples `d χ`
of the functionals. -/
theorem relSub_eq_ker (hW : ∀ x, x ∈ W.1 ↔ x ∈ U.lat.carrierModule ∧ ∀ p, χ p ⬝ᵥ x = 0) {d : ℕ} (hd : 0 < d)
    {A : Matrix (ρ × Fin (2 ^ k)) (Fin (Enumeration.card U.ZIdx)) ℤ} (hA : ∀ p q, d * funMat U χ p q = A p q) :
    relSub W = LinearMap.ker A.mulVecLin := by
  ext z
  have e (p j) : ((A *ᵥ z) (p, j) : ℚ) = d * coord (χ p ⬝ᵥ latticePoint U.zBasis z) j := by
    simp only [latticePoint_apply, dotProduct_sum, dotProduct_smul, ← Int.cast_smul_eq_zsmul ℚ, coord_sum_smul, mulVec,
      Finset.mul_sum]
    simp [dotProduct, ← hA, funMat, mul_left_comm, mul_comm]
  refine (hW _).trans ((and_iff_right (U.isZBasis_zBasis.mem_iff.2 ⟨z, rfl⟩)).trans ?_)
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Prod.forall, Pi.zero_apply, ← Int.cast_eq_zero (α := ℚ), e,
    mul_eq_zero, Nat.cast_eq_zero, hd.ne', false_or]
  exact forall_congr' fun p => ⟨fun h j => by simp [h, coord], fun h => coord_injective (funext fun j => by
    simpa [coord] using h j)⟩

/-- Proof of C.6 (e): the entries of the HNF basis of `M ∩ J`, by the height of the matrix of the functionals. -/
theorem abs_relHNF_le [Enumeration ρ] (hW : ∀ x, x ∈ W.1 ↔ x ∈ U.lat.carrierModule ∧ ∀ p, χ p ⬝ᵥ x = 0) {m : ℕ}
    (h : Ht m (funMat U χ)) (i j) :
    |relHNF W i j| ≤
      2 ^ (Enumeration.card U.ZIdx + (Enumeration.card U.ZIdx + 2 * (m + m)) * Enumeration.card U.ZIdx) := by
  obtain ⟨d, h0, hd, h⟩ := ht_rat.1 h
  choose A hA using fun p q => (h p q).1
  have entries (p q) : |A p q| ≤ 2 ^ (m + m) := (Int.cast_le (R := ℚ)).1 <| by
    push_cast
    rw [← hA, abs_mul, pow_add, Nat.abs_cast]
    exact mul_le_mul (mod_cast hd) (h p q).2 (abs_nonneg _) (by positivity)
  unfold relHNF
  generalize e : relSub W = X at i
  obtain rfl := e.symm.trans (relSub_eq_ker (A := of A) hW h0 hA)
  exact (abs_hnfOf_ker_le (of A) entries i j).trans (pow_le_pow_right₀ one_le_two (by gcongr; exact min_le_left ..))

end LatData

/-- A term of the canonical filtration has degree at least `min (0, deg M)`, by concavity of the polygon. -/
theorem HermitianLattice.IsTerm.min_le_deg {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι]
    {M : HermitianLattice E ι} {W : M.Saturated} (hW : M.IsTerm W) : min 0 M.deg ≤ M.metric.degree W.1 := by
  have := M.degree.concave_polygon.min_le (M.degree.rk_le_top W)
  rwa [Degree.polygon_zero, Degree.polygon_top, hW.polygon_rk] at this

private theorem HermitianLattice.IsTerm.neg_le_deg {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι]
    {M : HermitianLattice E ι} {W : M.Saturated} (hW : M.IsTerm W) {n : ℕ} (h : |M.deg| ≤ n) :
    -(n : ℝ) ≤ M.metric.degree W.1 :=
  (le_min (neg_nonpos.2 n.cast_nonneg) (abs_le.1 h).1).trans hW.min_le_deg

private theorem placeLe_of_sq {k a y : ℕ} {ι : Type} {x : ι → EN k}
    (h : ∀ (v : Place (EN k)) j, v (x j) ^ 2 ≤ 2 ^ a * (2 ^ y) ^ 2) : PlaceLe x (2 ^ (a + y)) := fun v j => by
  refine abs_le_of_sq_le_sq ((h v j).trans ?_) (by positivity)
  rw [pow_add, mul_pow]
  gcongr
  exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

/-! ## Families of lattices -/

section
variable {Γ : Ctx} {k y : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {U : ∀ i, LatData (EN (k i)) (ι i)} (hk : PolyU Γ fun i => 2 ^ k i)
  (hι : PolyEnum Γ ι) (hU : Poly Γ U)
include hk hι hU

/-- Lemma C.6 (b), first assertion: the number `exp(-2N deg M)` is computed (C.4 (c)), so it has few bits. -/
theorem PBdR.lat_deg [∀ i, Enc.Injective (ι i)] : PBdR Γ fun i => (U i).lat.deg :=
  have number := Poly.expDeg hk hι (LatData.poly_T hU) (.data_mod hk hι hU) fun i => (U i).pos
  (PLog.ratCast number.rat_inv).div_natCast.congr fun i => ((U i).over.deg_eq_log (U i).lat.finitelyGenerated).symm

theorem PBdR.lat_mu [∀ i, Enc.Injective (ι i)] : PBdR Γ fun i => (U i).lat.slopeOfLattice :=
  (lat_deg hk hι hU).div_natCast

omit hι in
private theorem exists_ht_zGram : ∃ m, PBd Γ m ∧ ∀ i, Ht (m i) (U i).zGram :=
  have basis := hk.bd.add hU.bits_bd
  have form := (LatData.poly_T hU).leafCount
  ⟨_, by poly, fun i => ht_trGram (U i).T (U i).ht_zBasis⟩

/-- Lemma C.6 (b), second assertion. -/
theorem exists_deg_le : ∃ n, PBd Γ n ∧ ∀ i (W : (U i).lat.Saturated), (U i).lat.metric.degree W.1 ≤ n i := by
  obtain ⟨m, hm, height⟩ := exists_ht_zGram hk hU
  have order : PBd Γ fun i => Fintype.card (Fin (Enumeration.card (U i).ZIdx)) :=
    (PBd.card_zIdx hk hι).of_le fun _ => (Fintype.card_fin _).le
  exact ⟨_, by poly, fun i W => LatData.deg_le W ((height i).eigen_ge (U i).posDef_zGram)⟩

omit hU [∀ i, DecidableEq (ι i)] in
private theorem pbd_covol (hy : PBd Γ y) : PBd Γ fun i => 2 * (2 ^ k i * (Fintype.card (ι i) + 2 * y i)) := by poly

/-- Lemma C.6 (c), by C.1 (c) for `W` as a subgroup of `ℤ^l`. -/
theorem Small.relSub (hy : PBd Γ y) : Small Γ (fun i => Submodule ℤ (Fin (Enumeration.card (U i).ZIdx) → ℤ)) fun i X =>
    ∃ W : (U i).lat.Saturated, -(y i : ℝ) ≤ (U i).lat.metric.degree W.1 ∧ X = LatData.relSub W := by
  obtain ⟨m, hm, height⟩ := exists_ht_zGram hk hU
  refine (Small.sublattice_ht (.card_zIdx hk hι) hm height (fun i => (U i).posDef_zGram) (pbd_covol hk hι hy)).mono ?_
  rintro i _ ⟨W, hW, rfl⟩
  exact LatData.det_relSub_le W hW

/-- Lemma C.6 (e): `W = M ∩ J`, where `J` is the intersection of the kernels of the functionals in `l`. -/
theorem Small.kernel {l : ∀ i, List (ι i → EN (k i))} (hl : Poly Γ l) :
    Small Γ (fun i => Submodule ℤ (Fin (Enumeration.card (U i).ZIdx) → ℤ)) fun i X => ∃ W : (U i).lat.Saturated,
      (∀ x, x ∈ W.1 ↔ x ∈ (U i).lat.carrierModule ∧ ∀ u ∈ l i, u ⬝ᵥ x = 0) ∧ X = LatData.relSub W := by
  have functionals i : Ht (leafCount (l i)) (of (l i).get) :=
    (htOn_entries (l i)).ht fun j a => ⟨_, (l i).get_mem j, a, rfl⟩
  have matrix i : Ht _ ((U i).funMat (l i).get) :=
    HtOn.ht (((functionals i).mul (U i).ht_zBasis.transpose).coordHt fun _ => id) fun p q =>
      ⟨_, ⟨p.1, q, rfl⟩, p.2, rfl⟩
  have height := ((hl.leafCount.add (hk.bd.add hU.bits_bd)).add hι.card_bd).add (.const 1)
  have hn := PBd.card_zIdx (U := U) hk hι
  have rows := Small.finPi hn
    (.int_abs_le_two_pow (hn.add ((hn.add ((PBd.const 2).mul (height.add height))).mul hn)))
  refine (rows.prod (rows.list hn)).of_leafCount_le ?_
  rintro i _ ⟨W, hW, rfl⟩
  exact ⟨(0, List.ofFn (LatData.relHNF W)), ⟨by simp, List.length_ofFn.trans_le (finrank_le_dim _),
    List.forall_mem_ofFn_iff.2 (LatData.abs_relHNF_le
      (fun x => (hW x).trans (by rw [List.forall_mem_iff_get])) (matrix i))⟩, le_rfl⟩

/-- The space of a saturated submodule is small if the entries of its HNF basis are, as this basis spans it. -/
private theorem Small.span_of_entries (hy : PBd Γ y) :
    Small Γ (fun i => Submodule (EN (k i)) (ι i → EN (k i))) fun i S =>
      ∀ j l, |LatData.relHNF ((U i).lat.saturatedCut S) j l| ≤ 2 ^ y i := by
  have order := PBd.card_zIdx (U := U) hk hι
  have projector i (W : (U i).lat.Saturated) (hW : ∀ j l, |LatData.relHNF W j l| ≤ 2 ^ y i) :=
    (((Ht.intCast hW).mul' (U i).ht_zBasis).mono (Nat.le_add_right _ (Fintype.card (ι i)))).projOf_span
      (Nat.le_add_left ..)
  refine (Small.ht (.en_one hk) hι hι (by poly)).of_leafCount_le fun i S hS =>
    ⟨_, projector i ((U i).lat.saturatedCut S) hS, le_of_eq (congrArg leafCount (?_ : S = _))⟩
  calc S = ((U i).lat.saturatedCut S).span := (HermitianLattice.span_saturatedCut S).symm
    _ = _ := (LatData.span_relVec _).symm
    _ = _ := congrArg (Submodule.span _ <| Set.range ·) (funext fun j => funext fun a => by
      simp [LatData.relVec, latticePoint_apply, mul_apply])

omit hk hι hU [∀ i, Enc (ι i)] in
/-- The HNF basis as a list of rows. -/
theorem Small.written_of_relSub {P : ∀ i, (U i).lat.Saturated → Prop}
    (h : Small Γ _ fun i X => ∃ W, P i W ∧ X = LatData.relSub W) :
    Small Γ (fun _ => List (List ℤ)) fun i H => ∃ S, P i ((U i).lat.saturatedCut S) ∧ H = (U i).written S :=
  (h.image (f := fun _ X => List.ofFn fun j => List.ofFn (QL.hnfOf X j))
    (Poly.var.hnfOf.rows.fun_map (φ := fun _ => List.ofFn) Poly.var.ofFn_fun).ofFn_fun).mono
      fun _ _ ⟨_, hS, e⟩ => ⟨_, ⟨_, hS, rfl⟩, e⟩

/-- Lemma C.6 (c), for a saturated submodule that is given by its span. -/
theorem Small.sat_span (hy : PBd Γ y) : Small Γ (fun i => Submodule (EN (k i)) (ι i → EN (k i))) fun i S =>
    -(y i : ℝ) ≤ (U i).lat.metric.degree ((U i).lat.intersection S) :=
  have ⟨_, hm, height⟩ := exists_ht_zGram hk hU
  (span_of_entries hk hι hU (by poly [pbd_covol, PBd.card_zIdx])).mono fun i S hS =>
    abs_hnfOf_le (U i).posDef_zGram (height i) (LatData.det_relSub_le ((U i).lat.saturatedCut S) hS)

/-- The same for a saturated submodule that is given by its HNF basis. -/
theorem Small.sat_sub (hy : PBd Γ y) : Small Γ (fun i => (U i).Sub) fun i S =>
    -(y i : ℝ) ≤ (U i).lat.metric.degree ((U i).lat.intersection S) :=
  (written_of_relSub (relSub hk hι hU hy)).of_leafCount_le fun i S hS => ⟨(U i).written S, ⟨S, hS, rfl⟩, le_rfl⟩

variable [∀ i, Enc.Injective (ι i)]

section Element
variable (hy : PBd Γ y)
include hy

/-- Lemma C.6 (d), for a vector of norm at most `2^y`. -/
theorem Small.vector : Small Γ (fun i => ι i → EN (k i)) fun i x =>
    x ∈ (U i).lat.carrierModule ∧ ∀ v : Place (EN (k i)), √(v (x ⬝ᵥ (U i).T *ᵥ x)) ≤ 2 ^ y i := by
  refine (mem_span hk ((hι.card_bd.add (Poly.matrix_inv (LatData.poly_T hU)).leafCount).add hy) hι
    (Poly.data_zBasis hk hι hU).bits_bd).mono fun i x h => ⟨(U i).isZBasis_zBasis.spannedLattice_eq.ge h.1,
      placeLe_of_sq fun v j => (sq_le_of_vector (U i).pos (placeLe_uncurry_leafCount _) h.2 v j).trans ?_⟩
  rw [pow_add]
  gcongr
  exact_mod_cast Nat.lt_two_pow_self.le

/-- Lemma C.6 (d), for an `𝓞`-valued functional of norm at most `2^y`. -/
theorem Small.functional : Small Γ (fun i => ι i → EN (k i)) fun i u => u ∈ dualModule (U i).lat.carrierModule ∧
    ∀ (v : Place (EN (k i))) (x : ι i → ℝ), |atPlace v u ⬝ᵥ x| ≤ 2 ^ y i * √(x ⬝ᵥ (U i).T.map v *ᵥ x) :=
  (mem_span hk (by poly) hι (Poly.zb (.data_dual hk hι hU)).bits_bd).mono fun i _ h =>
    ⟨(span_int_zb (U i).lat.dual.finitelyGenerated).ge h.1,
      placeLe_of_sq (sq_le_of_functional (placeLe_uncurry_leafCount _) (by positivity) h.2)⟩

/-- Lemma C.6 (d), for an `𝓞`-valued bilinear form of norm at most `2^y`. -/
theorem Small.form : Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i))) fun i F =>
    (U i).lat.HasIntegralValues F ∧ ∀ v : Place (EN (k i)), NormLe ((U i).T.map v) (F.map v) (2 ^ y i) :=
  (of_uncurry hι (mem_span hk (by poly) (hι.prod hι)
    (Poly.zb (.data_forms hk hι hU)).bits_bd)).mono fun i _ h =>
      ⟨(span_int_zb ((U i).lat.tensor (U i).lat).dual.finitelyGenerated).ge
        (HermitianLattice.oValued_iff_mem_dualMod.1 h.1),
          pow_add (2 : ℝ) .. ▸ placeLe_of_normLe (placeLe_uncurry_leafCount _) (by positivity) h.2⟩

open scoped MatrixOrder in
/-- The same for an integral form `F ≤ s T` with `s ≤ 2^y`: it has norm at most `s`. -/
theorem Small.integralForm : Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i))) fun i F =>
    (U i).lat.IsIntegralForm F ∧ ∃ s : ℚ, s ≤ 2 ^ y i ∧ TotLe F ((s : EN (k i)) • (U i).T) :=
  (form hk hι hU hy).mono fun i _ ⟨h, _, hs, h'⟩ => ⟨h.val, fun v => normLe_of_le ((U i).pos v)
    (h.totPos v).posSemidef ((totLe_smul_iff.1 h' v).trans
      (smul_le_smul_of_nonneg_right (mod_cast hs) ((U i).pos v).posSemidef.nonneg))⟩

end Element

/-- Proposition 24.1 (b): the size of the terms of the canonical filtration. -/
theorem Small.term_span : Small Γ (fun i => Submodule (EN (k i)) (ι i → EN (k i))) fun i S =>
    (U i).lat.IsTerm ((U i).lat.saturatedCut S) :=
  have ⟨_, hn, e⟩ := PBdR.lat_deg hk hι hU
  (Small.sat_span hk hι hU hn).mono fun i _ hS => hS.neg_le_deg (e i)

/-- The same for the HNF bases. -/
theorem Small.term_sub : Small Γ (fun i => (U i).Sub) fun i S => (U i).lat.IsTerm ((U i).lat.saturatedCut S) :=
  have ⟨_, hn, e⟩ := PBdR.lat_deg hk hι hU
  (Small.sat_sub hk hι hU hn).mono fun i _ hS => hS.neg_le_deg (e i)

end

/-! ## Closed forms -/

/-- The lattices of positive rank over the rings `𝓞_N`. -/
private abbrev Lattice : Type := {p : Σ k r, LatData (EN k) (Fin r) // 0 < p.2.1}

private noncomputable abbrev lattices : Ctx := .ofBits fun p : Lattice => p.1.2.2

private theorem poly_U : Poly lattices fun p => p.1.2.2 := Ctx.Has.self.poly

private theorem poly_N : PolyU lattices fun p => 2 ^ p.1.1 := poly_U.lat_degree fun p => p.2

private theorem poly_r : PolyEnum lattices fun p => Fin p.1.2.1 := (LatData.poly_T poly_U).enum_of_matrix

private theorem two_le (p : Lattice) : 2 ≤ lattices.sz p := (p.1.2.2.le_bits p.2).2.2

private theorem sz_le (p : Lattice) {β : ℕ} (short : bitLength p.1.2.2 ≤ β) : lattices.sz p ≤ β :=
  (le_max_right ..).trans short

/-- PAPER. Lemma C.6 (b). -/
theorem invariants_degree : ∃ C : ℕ, ∀ k r (U : LatData (EN k) (Fin r)) β, 0 < r → bitLength U ≤ β →
    |U.lat.deg| ≤ β ^ C ∧ ∀ W : U.lat.Saturated, U.lat.metric.degree W.1 ≤ β ^ C := by
  obtain ⟨m, hm, abs_le⟩ := PBdR.lat_deg poly_N poly_r poly_U
  obtain ⟨n, hn, deg_le⟩ := exists_deg_le poly_N poly_r poly_U
  obtain ⟨C, hC⟩ := (hm.max hn).exists_le_pow two_le
  refine ⟨C, fun k r U β hr short => ?_⟩
  let p : Lattice := ⟨⟨k, r, U⟩, hr⟩
  have ⟨whole, part⟩ := max_le_iff.1 ((hC p).trans (Nat.pow_le_pow_left (sz_le p short) C))
  exact ⟨(abs_le p).trans (mod_cast whole), fun W => (deg_le p W).trans (mod_cast part)⟩

/-- A bound in the size and in `⌈G⌉`, in the printed form. -/
private theorem exists_le_add_pow {m : (lattices.all fun _ => UnaryNumber).ι → ℕ}
    (h : PBd (lattices.all fun _ => UnaryNumber) m) :
    ∃ C : ℕ, ∀ (p : Lattice) β (G : ℝ), bitLength p.1.2.2 ≤ β → 0 ≤ G →
      (m ⟨p, ⟨⌈G⌉₊⟩, trivial⟩ : ℝ) ≤ (β + G) ^ C := by
  obtain ⟨C, hC⟩ := h.exists_le_add_pow two_le
  refine ⟨C, fun p β G short nonneg => (hC p G nonneg).trans ?_⟩
  gcongr
  exact sz_le p short

/-- PAPER. Lemma C.6 (c). -/
theorem invariants_sub : ∃ C : ℕ, ∀ k r (U : LatData (EN k) (Fin r)) β, 0 < r → bitLength U ≤ β →
    ∀ (W : U.lat.Saturated) (G : ℝ), 0 ≤ G → U.lat.metric.degree W.1 ≥ -G → (bitLength (LatData.relHNF W) : ℝ) ≤
      (β + G) ^ C := by
  have small :=
    Small.relSub (Γ := lattices.all fun _ => UnaryNumber) poly_N.weaken poly_r.weaken poly_U.weaken (PolyU.bd .var)
  obtain ⟨m, hm, le⟩ := small.exists_bitLength_le
  obtain ⟨C, hC⟩ := exists_le_add_pow hm
  refine ⟨C, fun k r U β hr short W G hG hW => le_trans (Nat.cast_le.2 ?_) (hC ⟨⟨k, r, U⟩, hr⟩ β G short hG)⟩
  exact le ⟨⟨⟨k, r, U⟩, hr⟩, ⟨⌈G⌉₊⟩, trivial⟩ _ ⟨W, (neg_le_neg (Nat.le_ceil G)).trans hW, rfl⟩

/-- PAPER. Lemma C.6 (d): a vector, an `𝓞`-valued functional, an `𝓞`-valued bilinear form. -/
theorem invariants_element : ∃ C : ℕ, ∀ k r (U : LatData (EN k) (Fin r)) β, 0 < r → bitLength U ≤ β → ∀ Y : ℝ, 1 ≤ Y →
    (∀ x ∈ U.lat.carrierModule, (∀ v : Place (EN k), √(v (x ⬝ᵥ U.T *ᵥ x)) ≤ Y) → (bitLength x : ℝ) ≤ (β + log Y) ^ C) ∧
    (∀ u ∈ dualModule U.lat.carrierModule,
      (∀ (v : Place (EN k)) (x : Fin r → ℝ), |atPlace v u ⬝ᵥ x| ≤ Y * √(x ⬝ᵥ U.T.map v *ᵥ x)) →
      (bitLength u : ℝ) ≤ (β + log Y) ^ C) ∧
    ∀ F, U.lat.HasIntegralValues F → (∀ v : Place (EN k), NormLe (U.T.map v) (F.map v) Y) →
      (bitLength F : ℝ) ≤ (β + log Y) ^ C := by
  have hy : PBd (lattices.all fun _ => UnaryNumber) fun p => 2 * p.2.1.n := by poly
  obtain ⟨_, h₁, vector⟩ := (Small.vector poly_N.weaken poly_r.weaken poly_U.weaken hy).exists_bitLength_le
  obtain ⟨_, h₂, functional⟩ := (Small.functional poly_N.weaken poly_r.weaken poly_U.weaken hy).exists_bitLength_le
  obtain ⟨_, h₃, form⟩ := (Small.form poly_N.weaken poly_r.weaken poly_U.weaken hy).exists_bitLength_le
  obtain ⟨C, hC⟩ := exists_le_add_pow ((h₁.max h₂).max h₃)
  refine ⟨C, fun k r U β hr short Y hY => ?_⟩
  have bound := hC ⟨⟨k, r, U⟩, hr⟩ β _ short (log_nonneg hY)
  simp only [Nat.cast_max, max_le_iff] at bound
  obtain ⟨⟨vectors, functionals⟩, forms⟩ := bound
  have le := le_two_pow_ceil_log (one_pos.trans_le hY)
  let p : (lattices.all fun _ => UnaryNumber).ι := ⟨⟨⟨k, r, U⟩, hr⟩, ⟨⌈log Y⌉₊⟩, trivial⟩
  refine ⟨fun x hx h => ?_, fun u hu h => ?_, fun F hF h => ?_⟩
  · exact (Nat.cast_le.2 (vector p x ⟨hx, fun v => (h v).trans le⟩)).trans vectors
  · exact (Nat.cast_le.2 (functional p u ⟨hu, fun v x => (h v x).trans (by gcongr)⟩)).trans functionals
  · exact (Nat.cast_le.2 (form p F ⟨hF, fun v => (h v).mono le⟩)).trans forms

/-- PAPER. Lemma C.6 (e): `W = M ∩ J`, where `J` is the intersection of the kernels of the functionals in `l`. -/
theorem invariants_kernel : ∃ C : ℕ, ∀ k r (U : LatData (EN k) (Fin r)) β, 0 < r → bitLength U ≤ β →
    ∀ (l : List (Fin r → EN k)) β', l.length ≤ U.lat.rank → bitLength l ≤ β' → ∀ W : U.lat.Saturated,
      (∀ x, x ∈ W.1 ↔ x ∈ U.lat.carrierModule ∧ ∀ u ∈ l, u ⬝ᵥ x = 0) → bitLength (LatData.relHNF W) ≤ (β + β') ^ C := by
  have (p : Lattice) : NeZero p.1.2.1 := ⟨p.2.ne'⟩
  let Γ := Ctx.ofBits fun p : Σ p : Lattice, List (Fin p.1.2.1 → EN p.1.1) => (p.1.1.2.2, p.2)
  have h : Poly Γ fun p => (p.1.1.2.2, p.2) := Ctx.Has.self.poly
  obtain ⟨m, hm, le⟩ := (Small.kernel (h.fst.lat_degree fun p => p.1.2) (LatData.poly_T h.fst).enum_of_matrix h.fst
    h.snd).exists_bitLength_le
  obtain ⟨C, hC⟩ := hm.exists_le_pow fun p => (two_le p.1).trans (Nat.le_add_right ..)
  refine ⟨C, fun k r U β hr short l β' _ short' W hW => (le ⟨⟨⟨k, r, U⟩, hr⟩, l⟩ _ ⟨W, hW, rfl⟩).trans ?_⟩
  have total : bits (U, l) ≤ β + β' := add_le_add ((le_max_right ..).trans short) ((le_max_right ..).trans short')
  exact (hC _).trans (Nat.pow_le_pow_left total C)

end QL
