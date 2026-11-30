/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Sis
import QL.P01.MLWE.Poly
import QL.P01.Dense.Short
import QL.Lattice.Module.Ideals
public import QL.Algo.Lattice.Given.Enc
import QL.P01.Decode.Lattice.VJ
public import QL.Data.Real.Fun
import Mathlib.Analysis.InnerProductSpace.Trace
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Quadratic
import QL.Lattice.Smoothing.Subspace
public import QL.Algebra.Negacyclic.Embed
public import QL.Algebra.Negacyclic.Mod
import QL.Algebra.Negacyclic.Norm
import QL.Lattice.Euclid.Minkowski

/-! # Module-SIS: the mathematics of Theorem D (a), of its proof and of the text after Theorem D -/

public section

/-- PAPER. Proof of Theorem D (a), last sentence: the bound for `k_* ≤ k + 1 ≤ 2k` is of the asserted form. -/
theorem QL.ModuleLattices.steps_succ_le {C n k κ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hκ : 1 ≤ κ) :
    steps C n (k + 1) κ ≤ steps (16 * C) n k κ := by
  have double : k + 1 ≤ 2 * k := by omega
  have dimension : samplingRank C n (k + 1) ≤ samplingRank (16 * C) n k :=
    calc samplingRank C n (k + 1) ≤ (2 * n) ^ (C * (2 * k) ^ 2) * 2 ^ (C * (2 * k) ^ 4) := by
          unfold samplingRank
          gcongr
      _ = (2 * n) ^ (4 * C * k ^ 2) * 2 ^ (16 * C * k ^ 4) := by ring_nf
      _ ≤ _ := by
          unfold samplingRank
          gcongr
          omega
  have pos : 1 ≤ samplingRank C n (k + 1) := Nat.mul_pos (by positivity) (by positivity)
  unfold steps
  gcongr
  exacts [one_le_two, by omega, mod_cast (by omega), by omega]

/-- PAPER. Table 2, for the programs on tables of words: `2^(C (k² lg 2n + k⁴)²) β^C` is of the form
`2^(C' log² m_*) β^C'`, with `C' = 2 C`. -/
theorem QL.ModuleLattices.two_rpow_mul_le {C a k β : ℕ} {x : ℝ} (hβ : 1 ≤ β) (nonneg : 0 ≤ x)
    (le : x ≤ k ^ 2 * (a + 1) + k ^ 4) : (2 : ℝ) ^ (C * x ^ 2) * β ^ C ≤
      2 ^ ((2 * C : ℕ) * Real.log (samplingRank (2 * C) (2 ^ a) k) ^ 2) * β ^ (2 * C) := by
  have log_eq : Real.log (samplingRank (2 * C) (2 ^ a) k) = 2 * C * Real.log 2 * (k ^ 2 * (a + 1) + k ^ 4) := by
    rw [samplingRank, ← pow_succ', ← pow_mul, ← pow_add, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain rfl | pos := C.eq_zero_or_pos
  · simp
  have one_le : 1 ≤ 2 * C * Real.log 2 := by nlinarith [Real.log_two_gt_d9, (Nat.one_le_cast (α := ℝ)).2 pos]
  rw [log_eq]
  gcongr
  exacts [one_le_two, by omega, le.trans (le_mul_of_one_le_left (by positivity) one_le), mod_cast hβ, by omega]

namespace QL.SIS

section
open Euclid MLWE Matrix Real Negacyclic

section
variable {n q d k : ℕ} [NeZero n]

/-- The module lattice `M` of Step 1. -/
@[expose]
noncomputable def lat (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin k × Fin n)) :=
  modLat 1 (kernelMod A)

/-- The vector of `R^k` with the coefficients `x`. -/
@[expose] noncomputable def ofCoords : (Fin (k * n) → ℤ) ≃ₗ[ℤ] (Fin k → Negacyclic ℤ n) :=
  LinearEquiv.funCongrLeft ℤ ℤ finProdFinEquiv ≪≫ₗ rowsEquiv.symm

@[simp] theorem coef_ofCoords (x : Fin (k * n) → ℤ) (i j) :
    (ofCoords x i).coefficients j = x (finProdFinEquiv (i, j)) := by
  simp [ofCoords]

/-- The standard basis `ζʲ eᵢ` of `R^k`, as points. -/
@[expose] noncomputable def stdVecs (n k : ℕ) (l : Fin (k * n)) : EuclideanSpace ℝ (Fin k × Fin n) :=
  EuclideanSpace.single (finProdFinEquiv.symm l) 1

variable (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q))

theorem vecOf_eq (x : Fin (k * n) → ℤ) : vecOf x = ofCoords x := rfl

theorem kerCoords_eq_comap : kerCoords A = ((kernelMod A).restrictScalars ℤ).comap ofCoords.toLinearMap :=
  Submodule.span_eq (((kernelMod A).restrictScalars ℤ).comap ofCoords.toLinearMap)

private theorem ofCoords_single (i : Fin k) (j : Fin n) :
    ofCoords (Pi.single (finProdFinEquiv (i, j)) 1) = Pi.single i (zeta ℤ n ^ (j : ℕ)) := by
  refine funext fun i' => Negacyclic.coefficients_injective (funext fun j' => ?_)
  by_cases h : i' = i <;> simp [Pi.single_apply, h, coefficients_zeta_pow]

theorem latPoint_stdVecs (x : Fin (k * n) → ℤ) : latticePoint (stdVecs n k) x = embedVec 1 (ofCoords x) := by
  ext p
  rw [latticePoint_apply, ← finProdFinEquiv.sum_comp]
  simp [stdVecs, Pi.single_apply, -finProdFinEquiv_symm_apply]

theorem realizes_std : (std n k).Realizes (stdVecs n k) (modLat 1 ⊤) (zetaVec _ n) := by
  have o : Orthonormal ℝ (stdVecs n k) :=
    EuclideanSpace.orthonormal_single.comp _ finProdFinEquiv.symm.injective
  have e (x : Fin (k * n) → ℚ) (p) : rationalPoint (stdVecs n k) x p = x (finProdFinEquiv p) := by
    rw [pt_apply, ← finProdFinEquiv.sum_comp]
    simp [stdVecs, Pi.single_apply, -finProdFinEquiv_symm_apply]
  refine ⟨⟨?_, o.linearIndependent⟩, ?_, fun x => ?_⟩
  · rw [gram_eq_one_iff_orthonormal.2 o, std, Matrix.map_one _ Rat.cast_zero Rat.cast_one]
  · ext y
    simp only [latOf, Submodule.mem_map, Submodule.mem_top, true_and, mem_modLat, latPoint_stdVecs]
    exact ((ofCoords (n := n)).surjective.exists (p := fun z => embedVec 1 z = y)).symm
  · ext p
    rw [zetaVec_apply, e, e, std, submatrix_mulVec_equiv, Function.comp_apply, Equiv.symm_apply_apply,
      expand_zeta_mulVec]
    split_ifs <;> simp

theorem latOf_kerCoords : latOf (stdVecs n k) (kerCoords A) = lat A := by
  rw [latOf, show latticePoint (stdVecs n k) = embedVec 1 ∘ₗ ofCoords.toLinearMap from LinearMap.ext latPoint_stdVecs,
    Submodule.map_comp, kerCoords_eq_comap, Submodule.map_comap_eq_of_surjective ofCoords.surjective]
  rfl

/-- PAPER. Proof of Theorem D (a), Step 1, first sentence, in coefficients: `M` contains `q R^k` and has index at most
`q^(dn)` in `R^k`. -/
theorem index_kerCoords {n q d k : ℕ} [NeZero n] (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) (hq : q ≠ 0) :
    (∀ x, (q : ℤ) • x ∈ kerCoords A) ∧ (kerCoords A).toAddSubgroup.index ≠ 0 ∧
      (kerCoords A).toAddSubgroup.index ≤ q ^ (d * n) := by
  have index_eq : (kerCoords A).toAddSubgroup.index = (kernelMod A).toAddSubgroup.index := by
    rw [kerCoords_eq_comap]
    exact AddSubgroup.index_comap_of_surjective (kernelMod A).toAddSubgroup
      (f := ofCoords.toLinearMap.toAddMonoidHom) ofCoords.surjective
  refine ⟨fun x => ?_, by simpa [index_eq] using index_kernelMod A hq⟩
  rw [kerCoords_eq_comap, Submodule.mem_comap, map_smul, Nat.cast_smul_eq_nsmul,
    ← Nat.cast_smul_eq_nsmul (Negacyclic ℤ n)]
  exact smul_mem_kernelMod A (ofCoords x)

/-- The determinant of `M` is its index in `R^k`, which is at most `q^(dn)`. -/
theorem covol_lat_le (hq : q ≠ 0) : covolume (lat A) ≤ q ^ (d * n) := by
  rw [lat, covol_modLat (w := 1) (fun _ => one_ne_zero) (index_kernelMod A hq).1]
  simpa using (Nat.cast_le (α := ℝ)).2 (index_kernelMod A hq).2

theorem vecNorm_ofCoords_sq (x : Fin (k * n) → ℤ) : vectorNorm (ofCoords x) ^ 2 = (normSq x : ℤ) := by
  rw [vectorNorm_eq_norm_embedVec, EuclideanSpace.real_norm_sq_eq, Int.cast_sum]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp

end

/-- PAPER. Table 2, the row of Theorem D (a): the bound `Φ q^(d/k)` is less than `q` only if (and if) `q^(1 - d/k) >
Φ`. -/
theorem mul_rpow_lt_iff {q d k : ℕ} {Φ : ℝ} (hq : q ≠ 0) :
    Φ * (q : ℝ) ^ ((d : ℝ) / k) < q ↔ Φ < (q : ℝ) ^ (1 - (d : ℝ) / k) := by
  rw [rpow_sub (by positivity), rpow_one, lt_div_iff₀ (by positivity)]

/-- PAPER. Text after Theorem D: the trivial solutions, `q` times a vector of the standard basis, have both norms equal
to `q`; this exceeds the first bound of (a) if `q^(1 - d/k) > Φ_(kn)`, and the second if `q^(1 - d/k) > Φ^∞_(kn)`. -/
theorem trivial_solution {n q d k : ℕ} [NeZero n] (hq : q ≠ 0) (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q))
    (i : Fin k) {y : Fin k → Negacyclic ℤ n} (hy : y = Pi.single i (q : Negacyclic ℤ n)) :
    A *ᵥ reduceVector q y = 0 ∧ vectorNorm y = q ∧
      IsGreatest (Set.range fun p : Fin k × Fin n => |(y p.1).coefficients p.2|) q ∧
      (Phi (k * n) < (q : ℝ) ^ (1 - (d : ℝ) / k) → Phi (k * n) * (q : ℝ) ^ ((d : ℝ) / k) < q) ∧
      (supFactor (k * n) < (q : ℝ) ^ (1 - (d : ℝ) / k) → supFactor (k * n) * (q : ℝ) ^ ((d : ℝ) / k) < q) := by
  have coords : y = ofCoords (Pi.single (finProdFinEquiv (i, 0)) q) := by
    have scaled : Pi.single (finProdFinEquiv (i, 0)) (q : ℤ) =
        q • (Pi.single (finProdFinEquiv (i, 0)) 1 : Fin (k * n) → ℤ) := by simp [← Pi.single_smul]
    rw [hy, scaled, map_nsmul, ofCoords_single]
    simp [← Pi.single_smul]
  have kernel : y ∈ kernelMod A := by simpa [hy, ← Pi.single_smul] using smul_mem_kernelMod A (Pi.single i 1)
  refine ⟨kernel, ?_, ⟨⟨(i, 0), ?_⟩, ?_⟩, (mul_rpow_lt_iff hq).2, (mul_rpow_lt_iff hq).2⟩ <;> rw [coords]
  · refine (pow_left_inj₀ (vectorNorm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 ((vecNorm_ofCoords_sq _).trans ?_)
    simp [normSq, Pi.single_apply]
  · simp
  · rintro _ ⟨p, rfl⟩
    simp only [coef_ofCoords, Pi.single_apply]
    split_ifs <;> simp

section
variable {a q d k : ℕ} (hq : q ≠ 0) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q))
include hq

theorem isModLat_lat : IsModLat (2 ^ a) k (lat A) (zetaVec _ (2 ^ a)) := by
  simpa [lat] using isModLat_modLat (w := 1) (fun _ => one_ne_zero) (index_kernelMod A hq).1

/-- Step 1: `nd₁ M ≤ nd M ≤ q^(d/k)`. -/
theorem nd_lat_le (hk : 1 ≤ k) :
    successiveNormalizedDet (lat A) 1 ≤ normalizedDet (lat A) ∧ normalizedDet (lat A) ≤ (q : ℝ) ^ ((d : ℝ) / k) := by
  have h := isModLat_lat hq A
  have hr : latticeRank (lat A) ≠ 0 := by rw [h.rk_eq]; positivity
  have h0 := h.isLat.rk_eq_zero_iff.not.1 hr
  refine ⟨(ENNReal.ofReal_le_ofReal_iff h.isLat.nd_pos.le).1 ((h.isLat.ndj_one h0).trans_le (iInf₂_le _ ⟨le_rfl, h0⟩)),
    le_of_pow_le_pow_left₀ hr (by positivity) ?_⟩
  rw [h.isLat.nd_pow, h.rk_eq, pow_mul, ← rpow_mul_natCast q.cast_nonneg, div_mul_cancel₀ _ (by positivity),
    rpow_natCast, ← pow_mul]
  exact covol_lat_le A hq

/-- Text after Theorem D: Minkowski's first theorem. -/
theorem exists_short (hk : 1 ≤ k) :
    ∃ y ∈ kernelMod A, y ≠ 0 ∧ vectorNorm y ≤ √(k * (2 ^ a : ℕ)) * (q : ℝ) ^ ((d : ℝ) / k) := by
  have h := isModLat_lat hq A
  have hr : 0 < latticeRank (lat A) := by rw [h.rk_eq]; positivity
  obtain ⟨_, ⟨y, hy, rfl⟩, h0, e⟩ := exists_shortest h.isLat (h.isLat.one_le_rk_iff.1 hr)
  refine ⟨y, hy, fun e => h0 (by rw [e, map_zero]), (vectorNorm_eq_norm_embedVec y).trans_le (e.trans_le ?_)⟩
  grw [lam_one_le_sqrt_mul_nd h.isLat, (nd_lat_le hq A hk).2, h.rk_eq, Nat.cast_mul]

end

/-- PAPER. Theorem D (a): `IsKernelVector` is `IsSolution`, in rows of coefficients. -/
theorem isKernelVector_iff {n q d k : ℕ} [NeZero n] {A : Matrix (Fin (d * k)) (Fin n) ℤ} {y : Fin k → Negacyclic ℤ n}
    {B : ℝ} :
    IsKernelVector q A B (.of fun i => (y i).coefficients) ↔ IsSolution (matOfRows (m := d) (D := k) q A) B y := by
  have ne_zero : (Matrix.of fun i => (y i).coefficients) ≠ 0 ↔ y ≠ 0 :=
    not_congr ⟨fun e => funext fun i => coefficients_eq_zero.1 (congrFun e i),
      fun e => funext fun i => coefficients_eq_zero.2 (congrFun e i)⟩
  have kernel (i) : ∑ j, QL.ofCoefficients (A (finProdFinEquiv (i, j))) * QL.ofCoefficients (y j).coefficients ∈
      Ideal.span {((q : ℤ) : Negacyclic ℤ n)} ↔ (matOfRows (m := d) (D := k) q A *ᵥ reduceVector q y) i = 0 := by
    rw [Int.cast_natCast, ← ker_reduce, RingHom.mem_ker, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun j _ => ?_)
    exact (congrArg (fun z => reduceCoefficients q (_ * z)) (ofCoefficients_coefficients _)).trans (map_mul ..)
  have norm : √(∑ j, QL.normSq (y j).coefficients : ℤ) = vectorNorm y := by
    simp [vectorNorm, Negacyclic.squaredNorm, QL.normSq]
  exact ⟨fun h => ⟨ne_zero.1 h.ne_zero, funext fun i => (kernel i).1 (h.kernel i), norm ▸ h.two_le⟩,
    fun h => ⟨ne_zero.2 h.ne_zero, fun i => (kernel i).2 (congrFun h.kernel i), norm ▸ h.two_le⟩⟩

/-- PAPER. Theorem D (a): `IsShortSolution` is `IsShort`, in rows of coefficients. -/
theorem isShortSolution_iff {n q d k : ℕ} [NeZero n] {A : Matrix (Fin (d * k)) (Fin n) ℤ} {y : Fin k → Negacyclic ℤ n} :
    IsShortSolution q A (.of fun i => (y i).coefficients) ↔ IsShort (matOfRows (m := d) (D := k) q A) y :=
  ⟨fun h => ⟨isKernelVector_iff.1 h.toIsKernelVector, h.sup_le⟩,
    fun h => ⟨isKernelVector_iff.2 h.toIsSolution, h.sup_le⟩⟩

/-- Step 1: `M` has determinant at most `q^(dn)`; the determinant of its Gram matrix is the square. -/
theorem det_kerCoords_le {n q d k : ℕ} [NeZero n] (hq : q ≠ 0) (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    (gramOf 1 (kerCoords A)).det ≤ (q ^ (d * n)) ^ 2 := by
  have pos := (realizes_std.isLat (kerCoords A)).covol_pos
  have gram : covolume (latOf _ (kerCoords A)) ^ 2 = ((gramOf 1 (kerCoords A)).det : ℚ) :=
    realizes_std.toIsGram.covol_sq _
  rw [latOf_kerCoords] at pos gram
  rw [← Rat.cast_le (K := ℝ), ← gram]
  push_cast
  grw [covol_lat_le A hq]

private theorem kerCoords_eq {n q d k : ℕ} [NeZero n] (hq : q ≠ 0) (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    kerCoords A = (rowSpan (diagonal fun _ => (q : ℤ))).comap
      ((expand (A.map liftQ)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).mulVecLin := by
  have := NeZero.mk hq
  ext x
  have e : x ∘ finProdFinEquiv = rowsEquiv (ofCoords x) := by ext; simp
  have (i : Fin d) : (A *ᵥ reduceVector q (ofCoords x)) i = 0 ↔
      ∀ j, (q : ℤ) ∣ ((A.map liftQ *ᵥ ofCoords x) i).coefficients j := by
    rw [← reduce_eq_zero_iff]
    simp [mulVec, dotProduct]
  rw [kerCoords_eq_comap]
  change A *ᵥ _ = 0 ↔ _
  rw [Submodule.mem_comap, Matrix.mem_span_row, funext_iff, mulVecLin_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e,
    expand_mulVec]
  simp only [Pi.zero_apply, funext_iff, vecMul_diagonal]
  rw [← Classical.skolem (p := fun l z => z * (q : ℤ) = _), ← finProdFinEquiv.forall_congr_right, Prod.forall]
  refine forall_congr' fun i => (this i).trans <| forall_congr' fun j => ?_
  simp [dvd_iff_exists_eq_mul_left, eq_comm, -finProdFinEquiv_symm_apply]

variable {Γ : Ctx} {n q d k : Γ.ι → ℕ}

@[poly] theorem _root_.QL.Poly.sisOfCoords [∀ i, NeZero (n i)] {x : ∀ i, Fin (k i * n i) → ℤ} (hn : PolyU Γ n)
    (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => ofCoords (x i) :=
  .cyc_coefVec_symm (.fin hk) hn (.lam (.prod (.fin hk) (.fin hn)) (hx.weaken.app (by poly)))

private theorem poly_prodEquiv_symm (hn : PolyU Γ n) :
    Poly (Γ.all fun i => Fin (k i * n i)) fun p => finProdFinEquiv.symm p.2.1 := by poly

theorem poly_std [∀ i, NeZero (n i)] (hn : PolyU Γ n) (hk : PolyU Γ k) : Poly Γ fun i => std (n i) (k i) :=
  have he := PolyEnum.fin (hk.un_mul hn)
  have hζ := Poly.diagonal (.fun_const (.fin hk) (.cyc_zeta hn (.const (1 : ℚ)))) (Poly.cyc_one hn (.const 1)).ring_zero
  .given_mk (.matrix_one (.const 1) he)
    (.submatrix he he (.cyc_expand hn (.fin hk) hζ) (poly_prodEquiv_symm hn) (poly_prodEquiv_symm hn))

/-- Step 1: a `ℤ`-basis of `M` is obtained by the computation of a Hermite normal form. -/
@[poly] theorem poly_kerCoords [∀ i, NeZero (n i)] {A : ∀ i, Matrix (Fin (d i)) (Fin (k i)) (NegacyclicMod (n i) (q i))}
    (hn : PolyU Γ n) (hq : Poly Γ q) (hd : PolyU Γ d) (hk : PolyU Γ k) (hA : Poly Γ A) (q0 : ∀ i, q i ≠ 0) :
    Poly Γ fun i => kerCoords (A i) :=
  have he := PolyEnum.fin (hk.un_mul hn)
  have he' := PolyEnum.fin (hd.un_mul hn)
  (Poly.int_comap_mulVecLin he (.submatrix he' he
      (.cyc_expand hn (.fin hk) (hA.matrix_map (φ := fun _ => liftQ) Poly.var.liftQ))
      (poly_prodEquiv_symm hn :) (poly_prodEquiv_symm hn :))
    (.rowSpan he' (.diagonal (.fun_const he' hq.int_natCast) (.const _)))).congr
    fun i => (kerCoords_eq (q0 i) _).symm

end

/-! ## Module-SIS: the width and the bounds; the probability that a sample is kept (proof of Theorem D (a), Steps 2,
4) -/

open Euclid Real

/-- `ς²`, from `D = λ^(2g)`. -/
@[expose] noncomputable def widthSq (r g : ℕ) (D : ℚ) : ℚ :=
  app ((√r + 7) ^ 2 / (2 * π) * (D : ℝ) ^ (g : ℝ)⁻¹) 10 - 1 / 1024

/-- `τ²`, from `D = λ^(2g)`. -/
@[expose]
noncomputable def twoSq (r g : ℕ) (D : ℚ) : ℚ := app ((√r + 7) ^ 4 / (2 * π) ^ 2 * (D : ℝ) ^ (g : ℝ)⁻¹) 2 - 1 / 4

/-- `τ'²`, from `D = λ^(2g)`. -/
@[expose] noncomputable def supSq (r g : ℕ) (D : ℚ) : ℚ :=
  app ((√r + 7) ^ 2 * log (16 * r : ℕ) / π ^ 2 * (D : ℝ) ^ (g : ℝ)⁻¹) 2 - 1 / 4

private theorem mul_sqrt_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 * b ≤ c * d) : a * √b ≤ √c * √d := by
  rw [← sqrt_sq ha, ← sqrt_mul (sq_nonneg _), ← sqrt_mul hc]
  exact sqrt_le_sqrt h

private theorem lt_log_32 : 3.4657 < log 32 := by interval

/-- A margin `1 + δ` between `a` and `b` leaves the room `2 δ a²` between their squares. -/
private theorem sq_add_le_sq {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (margin : (1 + δ) * a ≤ b) :
    a ^ 2 + 2 * (δ * a ^ 2) ≤ b ^ 2 :=
  calc a ^ 2 + 2 * (δ * a ^ 2) ≤ ((1 + δ) * a) ^ 2 := by nlinarith [sq_nonneg (δ * a)]
    _ ≤ b ^ 2 := by gcongr

/-- If `s + 6.97 ≤ s + 7` holds with the margin `1 + 0.03 / (s + 7)`, then a number `W` that is at most `2⁻⁹` below
`(s + 7)² L / (2π)` is still large enough. -/
private theorem width_sq {s L W : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ L) (margin : (1 + 0.03 / (s + 7)) * (s + 6.97) ≤ s + 7)
    (h : (s + 7) ^ 2 / (2 * π) * L - 1 / 512 ≤ W) : (s + 6.97) ^ 2 * L ≤ 2 * π * W := by
  have wide : 0.03 ≤ 0.03 / (s + 7) * (s + 6.97) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have room := sq_add_le_sq (by positivity) (by positivity) margin
  calc (s + 6.97) ^ 2 * L ≤ ((s + 7) ^ 2 - 0.06) * L := by gcongr; linarith
    _ ≤ (s + 7) ^ 2 * L - 2 * π / 512 := by linarith [pi_le_four]
    _ = 2 * π * ((s + 7) ^ 2 / (2 * π) * L - 1 / 512) := by field
    _ ≤ 2 * π * W := by gcongr

/-- If `a (s + 7) ≤ 2π F` holds with the margin `1 + δ`, then a number `V` that is at most `1/2` below `(F l)²` is
still large enough. -/
private theorem bound_sq {s l W a δ F V : ℝ} (hs : 0 ≤ s) (hl : 1 ≤ l) (hW : 0 < W)
    (hW' : 2 * π * W ≤ (s + 7) ^ 2 * l ^ 2) (ha : 0 < a) (hδ : 0 ≤ δ) (margin : (1 + δ) * (a * (s + 7)) ≤ 2 * π * F)
    (wide : 16 ≤ δ * (a * (s + 7)) ^ 2) (h : (F * l) ^ 2 - 1 / 2 ≤ V) : 0 < √V ∧ a * √W ≤ √(2 * π) * √V := by
  have squares : a ^ 2 * W ≤ 2 * π * V := by
    refine le_of_mul_le_mul_left ?_ two_pi_pos
    have pi_sq : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    have room := sq_add_le_sq (by positivity) hδ margin
    calc 2 * π * (a ^ 2 * W) = a ^ 2 * (2 * π * W) := by ring
      _ ≤ a ^ 2 * ((s + 7) ^ 2 * l ^ 2) := by gcongr
      _ = (a * (s + 7)) ^ 2 * l ^ 2 := by ring
      _ ≤ ((2 * π * F) ^ 2 - 32) * l ^ 2 := by gcongr; linarith
      _ ≤ (2 * π * F) ^ 2 * l ^ 2 - (2 * π) ^ 2 / 2 := by linarith [one_le_pow₀ (n := 2) hl]
      _ = (2 * π) ^ 2 * ((F * l) ^ 2 - 1 / 2) := by ring
      _ ≤ (2 * π) ^ 2 * V := by gcongr
      _ = 2 * π * (2 * π * V) := by ring
  exact ⟨sqrt_pos.2 (pos_of_mul_pos_right ((by positivity : 0 < a ^ 2 * W).trans_le squares) two_pi_pos.le),
    mul_sqrt_le ha.le two_pi_pos.le squares⟩

/-- Step 2: `x = log (16 r) ≥ log 32`. -/
private theorem log_32_le {r : ℕ} (hr : 2 ≤ r) : log 32 ≤ log (16 * r) := log_le_log (by norm_num) (by norm_cast; omega)

/-- Step 2: `1 + (2x)^(1/2) < 2 x^(1/2)` for `x = log (16 r) ≥ log 32`, with a margin. -/
private theorem sqrt_log_margin {r : ℕ} (hr : 2 ≤ r) :
    (1 + 1 / 50) * (1 + √(2 * log (16 * r))) ≤ 2 * √(log (16 * r)) := by
  have : 1.86 ≤ √(log (16 * r)) := le_sqrt_of_sq_le (by linarith [lt_log_32, log_32_le hr])
  have : √2 ≤ 1.415 := sqrt_le_iff.2 (by norm_num)
  rw [sqrt_mul zero_le_two]
  nlinarith

private theorem two_pi_mul_supFactor (r : ℕ) : 2 * π * supFactor r = 2 * √(log (16 * r)) * (√r + 7) := by
  unfold supFactor
  field_simp

/-- PAPER. Proof of Theorem D (a), Step 2: in `√r + 6.97 < √r + 7` and in the two inequalities that leave room for `τ`
and `τ'` the right-hand side is at least `1 + 1/poly(r)` times the left-hand side. -/
theorem widths_margin {r : ℕ} (hr : 2 ≤ r) : (1 + 0.03 / (√r + 7)) * (√r + 6.97) ≤ √r + 7 ∧
    (1 + 1 / (√r + 7)) * ((√r + 3.17) * (√r + 7)) ≤ 2 * π * Phi r ∧
    (1 + 1 / 50) * ((1 + √(2 * log (16 * r))) * (√r + 7)) ≤ 2 * π * supFactor r := by
  have share {c : ℝ} (hc : c ≤ 7) : 1 / (√r + 7) * (√r + c) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    gcongr
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 0.03 * share (c := 6.97) (by norm_num)
  · rw [Phi, mul_div_cancel₀ _ two_pi_pos.ne', sq, ← mul_assoc]
    gcongr
    linarith [share (c := 3.17) (by norm_num)]
  · rw [two_pi_mul_supFactor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sqrt_log_margin hr) (by positivity)

/-- PAPER. Proof of Theorem D (a), Step 2: the strict inequalities that leave room for `τ` and `τ'`. -/
theorem widths_room {r : ℕ} (hr : 2 ≤ r) : log 32 ≤ log (16 * r) ∧ 1 + √(2 * log (16 * r)) < 2 * √(log (16 * r)) ∧
    (√r + 3.17) * (√r + 7) < 2 * π * Phi r ∧ (1 + √(2 * log (16 * r))) * (√r + 7) < 2 * π * supFactor r := by
  have sup : 1 + √(2 * log (16 * r)) < 2 * √(log (16 * r)) :=
    (lt_mul_of_one_lt_left (by positivity) (by norm_num)).trans_le (sqrt_log_margin hr)
  refine ⟨log_32_le hr, sup, ?_, ?_⟩
  · rw [Phi, mul_div_cancel₀ _ two_pi_pos.ne', sq]
    gcongr
    norm_num
  · rw [two_pi_mul_supFactor]
    gcongr

/-- PAPER. Proof of Theorem D (a), Step 2, «Such numbers exist»: there are even rational ones. -/
theorem exists_isWidths {r : ℕ} {l : ℝ} (hr : 2 ≤ r) (hl : 0 < l) : ∃ ς τ τ' : ℚ, IsWidths r l ς τ τ' := by
  obtain ⟨-, -, room_two, room_sup⟩ := widths_room hr
  have root_pos : 0 < √(2 * π) := sqrt_pos.2 two_pi_pos
  obtain ⟨ς, lt_width, width_lt⟩ := exists_rat_btwn
    (show (√r + 6.97) * l / √(2 * π) < (√r + 7) * l / √(2 * π) by gcongr; norm_num)
  have width_pos : (0 : ℝ) < ς := lt_trans (by positivity) lt_width
  rw [div_lt_iff₀' root_pos] at lt_width
  rw [lt_div_iff₀' root_pos] at width_lt
  have bound {a b : ℝ} (ha : 0 < a) (room : a * (√r + 7) < 2 * π * b) :
      ∃ t : ℚ, (0 : ℝ) < t ∧ a * ς ≤ √(2 * π) * t ∧ t ≤ b * l := by
    have window : a * ς / √(2 * π) < b * l :=
      calc a * ς / √(2 * π) = a * (√(2 * π) * ς) / (√(2 * π) * √(2 * π)) := by field
        _ < a * ((√r + 7) * l) / (√(2 * π) * √(2 * π)) := by gcongr
        _ = a * (√r + 7) * l / (2 * π) := by rw [mul_self_sqrt two_pi_pos.le, mul_assoc]
        _ < 2 * π * b * l / (2 * π) := by gcongr
        _ = b * l := by field
    obtain ⟨t, lt_t, t_lt⟩ := exists_rat_btwn window
    exact ⟨t, lt_trans (by positivity) lt_t, ((div_lt_iff₀' root_pos).1 lt_t).le, t_lt.le⟩
  obtain ⟨τ, pos_two, le_two, two_le⟩ := bound (by positivity) room_two
  obtain ⟨τ', pos_sup, le_sup, sup_le⟩ := bound (by positivity) room_sup
  exact ⟨ς, τ, τ', width_pos, pos_two, pos_sup, lt_width.le, width_lt.le, le_two, two_le, le_sup, sup_le⟩

/-- Step 2 for any approximations `W`, `T`, `S` of the three squares: the margins absorb their errors. -/
private theorem isWidths_of {r : ℕ} {l W T S : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hW : |W - (√r + 7) ^ 2 / (2 * π) * l ^ 2| ≤ 2⁻¹ ^ 10)
    (hT : |T - (√r + 7) ^ 4 / (2 * π) ^ 2 * l ^ 2| ≤ 2⁻¹ ^ 2)
    (hS : |S - (√r + 7) ^ 2 * log (16 * r) / π ^ 2 * l ^ 2| ≤ 2⁻¹ ^ 2) :
    IsWidths r l √(W - 1 / 1024) √(T - 1 / 4) √(S - 1 / 4) := by
  have hx := lt_log_32.trans_le (log_32_le hr)
  have hu : 2.63 ≤ √(2 * log (16 * r)) := le_sqrt_of_sq_le (by linarith)
  have hs : 1 ≤ √r := one_le_sqrt.2 (mod_cast one_le_two.trans hr)
  obtain ⟨margin_width, margin_two, margin_sup⟩ := widths_margin hr
  rw [abs_le] at hW
  have le_width := width_sq (W := W - 1 / 1024) (sqrt_nonneg _) (one_le_pow₀ (n := 2) hl) margin_width (by linarith)
  have width_le : 2 * π * (W - 1 / 1024) ≤ (√r + 7) ^ 2 * l ^ 2 :=
    calc _ ≤ 2 * π * ((√r + 7) ^ 2 / (2 * π) * l ^ 2) := by gcongr; linarith
      _ = _ := by field
  have width_pos : 0 < W - 1 / 1024 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) le_width) two_pi_pos.le
  have two_sq : (√r + 7) ^ 4 / (2 * π) ^ 2 * l ^ 2 = (Phi r * l) ^ 2 := by
    unfold Phi
    ring
  have sup_sq : (√r + 7) ^ 2 * log (16 * r) / π ^ 2 * l ^ 2 = (supFactor r * l) ^ 2 := by
    rw [supFactor, mul_pow, div_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ log (16 * r))]
  rw [two_sq, abs_le] at hT
  rw [sup_sq, abs_le] at hS
  have wide_two : 16 ≤ 1 / (√r + 7) * ((√r + 3.17) * (√r + 7)) ^ 2 :=
    calc (16 : ℝ) ≤ (1 + 3.17) ^ 2 * (1 + 7) := by norm_num
      _ ≤ (√r + 3.17) ^ 2 * (√r + 7) := by gcongr
      _ = _ := by field_simp
  have wide_sup : 16 ≤ 1 / 50 * ((1 + √(2 * log (16 * r))) * (√r + 7)) ^ 2 :=
    calc (16 : ℝ) ≤ 1 / 50 * ((1 + 2.63) * (1 + 7)) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨pos_two, le_two⟩ := bound_sq (V := T - 1 / 4) (sqrt_nonneg _) hl width_pos width_le (by positivity)
    (by positivity) margin_two wide_two (by linarith)
  obtain ⟨pos_sup, le_sup⟩ := bound_sq (V := S - 1 / 4) (sqrt_nonneg _) hl width_pos width_le (by positivity)
    (by positivity) margin_sup wide_sup (by linarith)
  refine ⟨sqrt_pos.2 width_pos, pos_two, pos_sup, ?_, ?_, le_two, ?_, le_sup, ?_⟩
  · simpa only [sqrt_sq (one_pos.trans_le hl).le] using mul_sqrt_le (by positivity) two_pi_pos.le le_width
  · rw [← sqrt_mul two_pi_pos.le]
    exact sqrt_le_iff.2 ⟨by positivity, by rwa [mul_pow]⟩
  · exact sqrt_le_iff.2 ⟨by unfold Phi; positivity, by linarith⟩
  · exact sqrt_le_iff.2 ⟨by unfold supFactor; positivity, by linarith⟩

/-- Step 2: the numbers that are computed, for `λ ≥ 1`. -/
theorem isWidths {r g : ℕ} {D : ℚ} {l : ℝ} (hr : 2 ≤ r) (hg : 1 ≤ g) (hl : 1 ≤ l) (hD : l ^ (2 * g) = D) :
    IsWidths r l √(widthSq r g D) √(twoSq r g D) √(supSq r g D) := by
  have e : (D : ℝ) ^ (g : ℝ)⁻¹ = l ^ 2 := by rw [← hD, pow_mul, pow_rpow_inv_natCast (by positivity) (by omega)]
  simp only [widthSq, twoSq, supSq, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  refine isWidths_of hr hl ?_ ?_ ?_ <;> rw [← e]
  · exact app_spec ..
  · exact app_spec ..
  · rw [show (16 * r : ℝ) = (16 * r : ℕ) by simp]
    exact app_spec ..

noncomputable instance : widthsTask.Method where
  out p := (widthSq p.1 p.2.1 p.2.2, twoSq p.1 p.2.1 p.2.2, supSq p.1 p.2.1 p.2.2)
  spec _ h _ hl hD := isWidths h.1 h.2.1 hl hD

theorem widthsTask_run (r g : ℕ) (D : ℚ) : widthsTask.run (r, g, D) = (widthSq r g D, twoSq r g D, supSq r g D) := rfl

/-- Step 2, last line: `ς ≥ ς_ε(rk X) λ` for `ε = 2⁻⁴`, as `(14 log(2/ε))^(1/2) ≤ 6.97`. -/
theorem IsWidths.minWidth_mul_le {r g : ℕ} {l ς τ τ' : ℝ} (h : IsWidths r l ς τ τ') (hl : 0 ≤ l) (hg : g ≤ r) :
    minWidth (1 / 16) g * l ≤ ς := by
  rw [minWidth, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  refine le_trans ?_ h.le_width
  gcongr
  exact sqrt_log_sixteenth_le

/-- The bounds of Lemma A.2 at the width `ς` lie below `t`. -/
private theorem tail_le_sq {ς a b t : ℝ} (nonneg : 0 ≤ a * ς) (le : a * ς ≤ √(2 * π) * b) (lt : b < t) :
    ς ^ 2 / (2 * π) * a ^ 2 ≤ t ^ 2 := by logs

section

open InnerProductSpace
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {X : Submodule ℤ (EuclideanSpace ℝ ι)}

/-- Step 4, second item: the square of a coefficient of `y` is `⟨y, B y⟩` for a symmetric operator `B ≥ 0` on `X_ℝ`
(extended by zero on the orthogonal complement) with `Tr B = ‖B‖ ≤ 1`. -/
theorem exists_coeff_operator (X : Submodule ℤ (EuclideanSpace ℝ ι)) (i : ι) :
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι, B.IsPositive ∧ (∀ y, B y ∈ linearSpan X) ∧
      (∀ y ∈ (linearSpan X)ᗮ, B y = 0) ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) B = ‖B‖ ∧ ‖B‖ ≤ 1 ∧ ∀ y ∈ linearSpan X, y i ^ 2 = ⟪y, B y⟫ := by
  set v := (linearSpan X).starProjection (EuclideanSpace.basisFun ι ℝ i)
  have hv : v ∈ linearSpan X := (linearSpan X).starProjection_apply_mem _
  have norm_le : ‖v‖ ≤ 1 :=
    ((linearSpan X).norm_starProjection_apply_le _).trans_eq ((EuclideanSpace.basisFun ι ℝ).norm_eq_one i)
  refine ⟨rankOne ℝ v v, isPositive_rankOne_self v, fun y => (linearSpan X).smul_mem _ hv, fun y hy =>
    ?_, by simp [trace_rankOne, sq], by simpa using (mul_le_of_le_one_right (norm_nonneg _) norm_le).trans norm_le,
      fun y hy => ?_⟩
  · rw [rankOne_apply, Submodule.inner_right_of_mem_orthogonal hv hy, zero_smul]
  · have : ⟪v, y⟫ = y i := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy,
        EuclideanSpace.basisFun_inner]
    rw [rankOne_apply, inner_smul_right, real_inner_comm v, this, sq]

/-- Step 4, second item: if `B = 0` the coefficient is `0`; otherwise Lemma A.2 (b) applies to `B`. -/
theorem pr_coeff_le (hX : IsDiscreteLattice X) {ς τ' x : ℝ} (hs : 0 < ς) (hτ : 0 < τ') (hx : 0 ≤ x)
    (h : (1 + √(2 * x)) * ς ≤ √(2 * π) * τ') (i : ι) :
    (latticeGaussian X ς 0).prob {y | τ' < |(y : EuclideanSpace ℝ ι) i|} ≤ exp (-x) := by
  obtain ⟨B, hB, -, -, trace_eq, norm_le, sq_eq⟩ := exists_coeff_operator X i
  obtain rfl | ne_zero := eq_or_ne B 0
  · rw [Set.eq_empty_of_forall_notMem (s := {y | _}) fun y hy => ?_, PMF.pr_empty]
    · positivity
    have : (y : EuclideanSpace ℝ ι) i = 0 := by simpa using sq_eq y (Submodule.subset_span y.2)
    exact hτ.not_gt (by simpa [this] using hy)
  have tail := latticeLaw_quad_tail hX hs (zero_mem _) hB ne_zero hx
  rw [neg_zero, ← rhoCoset_zero, div_self (rhoCoset_pos hX hs 0).ne', one_mul, trace_eq] at tail
  refine (PMF.pr_mono _ fun y hy => ?_).trans tail
  have root_le : √‖B‖ + √(2 * x * ‖B‖) ≤ 1 + √(2 * x) :=
    add_le_add (sqrt_le_one.2 norm_le) (sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) norm_le))
  rw [Set.mem_ofPred_eq, sub_zero, ← sq_eq y (Submodule.subset_span y.2), ← sq_abs ((y : EuclideanSpace ℝ ι) i)]
  exact tail_le_sq (by positivity) ((mul_le_mul_of_nonneg_right root_le hs.le).trans h) hy

variable {l ς τ τ' : ℝ} (h : IsWidths (Fintype.card ι) l ς τ τ') (hX : IsDiscreteLattice X)
include h hX

omit h in
private theorem rk_le_card : latticeRank X ≤ Fintype.card ι :=
  hX.rk_eq_finrank_linearSpan ▸ (Submodule.finrank_le _).trans_eq finrank_euclideanSpace

/-- Step 4, first item, by Lemma A.2 (b) as in Step 2 of the proof of Corollary 13.2. -/
theorem IsWidths.pr_long_le : (latticeGaussian X ς 0).prob {y | τ < ‖(y : EuclideanSpace ℝ ι)‖} ≤ exp (-5) := by
  have rank := rk_le_card hX
  have between : (√(latticeRank X) + 3.17) * ς ≤ √(2 * π) * τ := by
    refine le_trans ?_ h.le_two
    gcongr
    exact h.pos.le
  refine (PMF.pr_mono _ fun y long => ?_).trans (dense_far_zero_le hX h.pos between)
  rw [Set.mem_ofPred_eq] at long ⊢
  exact long.le

/-- Step 4, second item: each of the `r` coefficients exceeds `τ'` with probability at most `e^(-x) = 1/(16 r)`. -/
theorem IsWidths.pr_coeffs_le [Nonempty ι] :
    (latticeGaussian X ς 0).prob {y | ∃ i, τ' < |(y : EuclideanSpace ℝ ι) i|} ≤ 1 / 16 := by
  have one_le : (1 : ℝ) ≤ 16 * Fintype.card ι := by norm_cast; linarith [Fintype.card_pos (α := ι)]
  calc _ ≤ ∑ i, (latticeGaussian X ς 0).prob {y | τ' < |(y : EuclideanSpace ℝ ι) i|} :=
        (latticeGaussian X ς 0).pr_le_sum_of_subset fun _ hy => hy
    _ ≤ ∑ _ : ι, exp (-log (16 * Fintype.card ι)) :=
        Finset.sum_le_sum fun i _ => pr_coeff_le hX h.pos h.pos_sup (log_nonneg one_le) h.le_sup i
    _ = 1 / 16 := by
        rw [exp_neg, exp_log (one_pos.trans_le one_le), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field

variable (h0 : X ≠ ⊥) (hl : 0 < l) (le : determinantSmoothing X ≤ l)
include h0 hl le

/-- Step 4, third item: `λ₁(X*) ≥ 1/λ`, and Lemma A.7 applies to the subspace `0`. -/
theorem IsWidths.pr_zero_le : (latticeGaussian X ς 0).prob {y | y = 0} ≤ 3 / 4 := by
  have dual_long (y) (hy : y ∈ dual X) (ne : y ≠ 0) : l⁻¹ ≤ ‖y‖ :=
    (inv_le_lam_dual hX hl le h0).trans (lam_one_le hy ne)
  have rank := rk_le_card hX
  refine (PMF.pr_mono _ fun y zero => ?_).trans (latticeGaussian_subspace_le_of_dual hX h.pos (V := ⊥) dual_long ?_
    fun e => h0 (eq_bot_iff.2 fun y hy => e (Submodule.subset_span hy)))
  · simpa using zero
  · rw [← div_eq_mul_inv, le_div_iff₀ hl]
    exact le_trans (by gcongr; norm_num) h.le_width

/-- Step 4: a vector `y ~ D_{X,ς}` violates the conditions of Step 3 with probability at most `3/4 + e⁻⁵ + 1/16`. -/
theorem IsWidths.pr_le :
    (latticeGaussian X ς 0).prob
      {y | ¬(y ≠ 0 ∧ ‖(y : EuclideanSpace ℝ ι)‖ ≤ τ ∧ ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ τ')} ≤
      3 / 4 + exp (-5) + 1 / 16 := by
  have : Nonempty ι := by
    by_contra empty
    rw [not_nonempty_iff] at empty
    exact h0 (eq_bot_iff.2 fun y _ => Subsingleton.elim ..)
  refine le_trans ((PMF.pr_mono _ fun y bad => ?_).trans (PMF.pr_union_le ..))
    (add_le_add ((PMF.pr_union_le ..).trans (add_le_add (h.pr_zero_le hX h0 hl le) (h.pr_long_le hX)))
      (h.pr_coeffs_le hX))
  simpa [or_assoc, or_iff_not_imp_left] using bad

end

/-- Step 4: a sample is kept with probability more than `0.11`, and all twelve fail with probability less than `1/4`. -/
theorem success_bounds : 0.11 < 1 - 3 / 4 - exp (-5) - 1 / 16 - 1 / 16 ∧ (0.89 : ℝ) ^ 12 < 1 / 4 := by interval

variable {Γ : Ctx} {r g : Γ.ι → ℕ} {D : Γ.ι → ℚ} (hr : PolyU Γ r) (hg : PolyU Γ g) (hD : Poly Γ D) (D0 : ∀ i, 0 < D i)
include hr hg hD D0

omit hr in
/-- `λ² = D^(1/g)`. -/
private theorem polyA_root : PolyA Γ fun i => app ((D i : ℝ) ^ (g i : ℝ)⁻¹) :=
  (PolyA.logRat hD).rpow (.invNat hg.toPoly) (fun i => mod_cast D0 i) (PLog.ratCast hD)
    (.of_abs_le 1 fun i => by rw [abs_inv, Nat.abs_cast]; simpa using Nat.cast_inv_le_one _)

derive_poly widthSq twoSq supSq [polyA_root]

end QL.SIS
