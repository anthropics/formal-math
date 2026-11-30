/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.ModuleTrial.Free
import QL.P02.Sis.Comb
public import QL.P02.Cut.Dilation
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Order.Chebyshev
import QL.Analysis.Matrix.OpNorm
public import QLStatement.P02.Lemmas.Ideal
import QL.Algebra.Negacyclic.Conjugate
import QL.Algebra.Negacyclic.PowerOfTwo
public import QL.Algebra.Negacyclic.Product

/-! # Paper 2, Section 10: `𝒪 = ℤ[x]/(x^N + 1)` acting on `ℚ^n`, `n = N d`; bases modulo `q` (Lemma 10.8)

The coordinate `k N + j` of `ℚ^n` is the coefficient of `x^j` in the entry `k` of `(ℚ𝒪)^d`. -/

public section

namespace QL.P02

open Euclid Module Real Submodule Matrix

variable {N n p q a : ℕ}

/-! ## The action of `𝒪` -/

/-- The action of `ℚ𝒪` on `ℚ^n`, `n = d N`. -/
private noncomputable def action [NeZero N] (d : ℕ) : Negacyclic ℚ N →+* QMat (d * N) :=
  ((reindexRingEquiv ℚ finProdFinEquiv).toRingHom.comp Negacyclic.expandHom).comp (scalar (Fin d))

private theorem action_zeta [NeZero N] {d : ℕ} : action d (zeta ℚ N) = xMatrix N (d * N) := by
  have index (k l : Fin d) (i j : Fin N) : i.1 + N * k = j + N * l ↔ k = l ∧ i = j :=
    Fin.ext_iff.symm.trans (finProdFinEquiv.injective.eq_iff (a := (k, i)) (b := (l, j))) |>.trans Prod.ext_iff
  ext p p'
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨l, j⟩, rfl⟩ := finProdFinEquiv.surjective p'
  have entry : action d (zeta ℚ N) (finProdFinEquiv (k, i)) (finProdFinEquiv (l, j)) =
      if k = l then (Negacyclic.powCoef (j + 1) i : ℚ) else 0 := by
    by_cases h : k = l <;> simp [action, Negacyclic.expand, h, ← pow_succ', Negacyclic.coefficients_pow]
  rw [entry, xMatrix, of_apply, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, add_right_comm,
    Nat.add_mul_mod_self_left, Negacyclic.powCoef]
  rcases (Nat.succ_le_of_lt j.2).eq_or_lt with (last : j.1 + 1 = N) | inside
  · simpa [last, NeZero.pos N, add_comm N, ← ite_and, eq_comm (a := 0)] using
      if_congr (by simpa using (index k l i 0).symm) rfl rfl
  · simpa [Nat.mod_eq_of_lt inside, Nat.div_eq_of_lt inside, ← ite_and] using
      if_congr (by simpa [Fin.ext_iff, eq_comm] using (index k l i ⟨_, inside⟩).symm) rfl rfl

private theorem action_conj [NeZero N] {d : ℕ} (c : Negacyclic ℚ N) :
    action d (Negacyclic.conjugate c) = (action d c)ᵀ := by
  simp [action, Negacyclic.expand_scalar_conjugate, -scalar_apply]

private theorem action_toRat [NeZero N] {d : ℕ} (c : Negacyclic ℤ N) :
    action d (Negacyclic.toRat c) = actMat (d * N) c.coefficients := by
  conv_lhs => rw [c.eq_sum]
  simp [actMat, action_zeta, Int.cast_smul_eq_zsmul]

/-- PAPER. P02 Section 10, first paragraph: `x` acts by an orthogonal matrix with `x^N = -1`. -/
theorem isRoot_xMatrix (hN : 0 < N) (hn : N ∣ n) : IsRoot N (xMatrix N n) := by
  obtain ⟨d, rfl⟩ := hn
  have := NeZero.of_pos hN
  rw [mul_comm, ← action_zeta]
  exact ⟨hN, by rw [← action_conj, ← map_mul, Negacyclic.conjugate_zeta_mul, map_one],
    by rw [← map_pow, zeta_pow_card, map_neg, map_one]⟩

theorem lin_actMat (c : Fin N → ℤ) (y) :
    lin (matR (actMat n c)) y = ∑ j, c j • lin (matR (xMatrix N n) ^ (j : ℕ)) y := by
  have cast : matR (actMat n c) = ∑ j, (c j : ℝ) • matR (xMatrix N n) ^ (j : ℕ) := by
    simp only [← Matrix.map_pow]
    ext
    simp [actMat, Matrix.sum_apply]
  rw [cast, lin, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

theorem IsMod.actMat_mem {M : Submodule ℤ (Vec (Fin n))} (h : IsMod (xMatrix N n) M) (c : Fin N → ℤ) {y} (hy : y ∈ M) :
    lin (matR (actMat n c)) y ∈ M :=
  lin_actMat c y ▸ sum_mem fun j _ => zsmul_mem (h.pow_mem j hy) _

section
variable [NeZero N] (hn : N ∣ n)
include hn

theorem actMat_coef (c : Negacyclic ℤ N) :
    actMat n c.coefficients = Negacyclic.eval ℤ (isRoot_xMatrix (NeZero.pos N) hn).pow c := by
  simp [Negacyclic.eval_eq, actMat, Int.cast_smul_eq_zsmul]

theorem actMat_coef_mul (c c' : Negacyclic ℤ N) :
    actMat n (c * c').coefficients = actMat n c.coefficients * actMat n c'.coefficients := by
  simp only [actMat_coef hn, map_mul]

/-- The transpose of the matrix of `c` is the matrix of `c̄`. -/
theorem actMat_conjCoef (c : Fin N → ℤ) : actMat n (conjCoef c) = (actMat n c)ᵀ := by
  obtain ⟨d, rfl⟩ := hn
  rw [mul_comm, ← Negacyclic.coefficients_ofCoefficients (conjCoef c), Negacyclic.ofCoefficients_conjCoef,
    ← action_toRat, Negacyclic.map_conjugate,
    action_conj, action_toRat, Negacyclic.coefficients_ofCoefficients]

/-- `‖c y‖² ≤ N ‖c‖² ‖y‖²` -/
theorem norm_actMat_le (c : Fin N → ℤ) (y : Vec (Fin n)) :
    ‖lin (matR (actMat n c)) y‖ ^ 2 ≤ N * (∑ j, c j ^ 2 : ℤ) * ‖y‖ ^ 2 := by
  have triangle : ‖lin (matR (actMat n c)) y‖ ≤ (∑ j, |(c j : ℝ)|) * ‖y‖ := by
    rw [lin_actMat, Finset.sum_mul]
    refine (norm_sum_le ..).trans_eq ?_
    simp only [← Int.cast_smul_eq_zsmul ℝ, norm_smul, norm_eq_abs, (isRoot_xMatrix (NeZero.pos N) hn).norm_act_pow]
  have cauchy : (∑ j, |(c j : ℝ)|) ^ 2 ≤ N * ∑ j, (c j : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |(c j : ℝ)|)
  grw [triangle, mul_pow, cauchy]
  simp

theorem IsInv.actMat_mem {W : Submodule ℝ (Vec (Fin n))} (h : IsInv (xMatrix N n) W) (c : Fin N → ℤ) {y} (hy : y ∈ W) :
    lin (matR (actMat n c)) y ∈ W ∧ lin (matR (actMat n c))ᵀ y ∈ W := by
  have mem (c : Fin N → ℤ) : lin (matR (actMat n c)) y ∈ W :=
    lin_actMat c y ▸ sum_mem fun j _ => zsmul_mem (h.pow_mem j hy) _
  exact ⟨mem c, by simpa only [actMat_conjCoef hn, matR, transpose_map] using mem (conjCoef c)⟩

end

/-- A nonzero element of `𝒪` is invertible in the field `ℚ𝒪`. -/
theorem isUnit_actMat (hn : 2 ^ a ∣ n) {c : Fin (2 ^ a) → ℤ} (hc : c ≠ 0) : IsUnit (actMat n c).det := by
  obtain ⟨d, rfl⟩ := hn
  rw [mul_comm, ← Negacyclic.coefficients_ofCoefficients c, ← action_toRat, ← isUnit_iff_isUnit_det]
  exact (Negacyclic.isUnit_map ⟨a, rfl⟩ ℚ (Negacyclic.ofCoefficients_eq_zero.not.2 hc)).map _

/-! ## Module lattices in coordinates -/

/-- The matrix of `X` in the basis `B`, for row coordinates. -/
@[expose] noncomputable def inBasis (X : QMat n) (B : List (QVec n)) : Matrix (Fin B.length) (Fin B.length) ℤ :=
  of fun i l => (coords B (X *ᵥ B[i]) l).num

section
variable {X : QMat n} {B : List (QVec n)} (hB : Indep B) (h : IsMod X (latL B))
include hB h

theorem IsMod.inBasis_mul : ratM (inBasis X B) * rowsOf B = rowsOf B * Xᵀ := by
  funext i
  have mem : X *ᵥ B[i] ∈ listSpan ℤ B :=
    mem_spanZ.2 (vecR_mulVec X _ ▸ h.le ⟨_, mem_spanZ.1 (subset_span (List.getElem_mem _)), rfl⟩)
  have row : ratM (inBasis X B) i = coords B (X *ᵥ B[i]) := funext fun l => by
    obtain ⟨z, hz⟩ := (hB.coords_int (spanZ_le_spanQ mem)).1 mem l
    change (((coords B (X *ᵥ B[i]) l).num : ℤ) : ℚ) = _
    rw [hz, Rat.num_intCast]
  change ratM (inBasis X B) i ᵥ* rowsOf B = B[i] ᵥ* Xᵀ
  rw [row, hB.coords_vecMul (spanZ_le_spanQ mem), vecMul_transpose]

theorem IsMod.inBasis_pow_mul (j : ℕ) : ratM (inBasis X B ^ j) * rowsOf B = rowsOf B * (X ^ j)ᵀ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ratM, Matrix.map_mul, Matrix.mul_assoc, h.inBasis_mul hB, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← transpose_mul, pow_succ']

theorem IsMod.pow_mulVec (j : ℕ) (c : Fin B.length → ℤ) :
    (X ^ j) *ᵥ ((fun i => (c i : ℚ)) ᵥ* rowsOf B) = (fun i => ((c ᵥ* inBasis X B ^ j) i : ℚ)) ᵥ* rowsOf B := by
  rw [← vecMul_transpose, vecMul_vecMul, ← h.inBasis_pow_mul hB, ← vecMul_vecMul]
  exact congrArg (· ᵥ* rowsOf B) (funext fun i => (RingHom.map_vecMul (Int.castRingHom ℚ) ..).symm)

theorem IsMod.inBasis_pow (hX : X ^ N = -1) : inBasis X B ^ N = -1 := by
  ext i l
  have image := h.pow_mulVec hB N (Pi.single i 1)
  rw [hX, neg_mulVec, one_mulVec, ← neg_vecMul] at image
  have entry := congrFun (vecMul_injective_iff.2 (indep_iff_rat.1 hB) image) l
  simp only [Pi.neg_apply, single_one_vecMul, row_apply] at entry
  rw [← Int.cast_inj (α := ℚ), ← entry]
  simp [one_apply, Pi.single_apply, eq_comm]

end

section
variable {B : List (QVec n)} (hn : 2 ^ a ∣ n) (hB : Indep B) (h : IsMod (xMatrix (2 ^ a) n) (latL B))
include hn hB h

private theorem IsMod.inBasis_xMatrix_pow : inBasis (xMatrix (2 ^ a) n) B ^ 2 ^ a = -1 :=
  h.inBasis_pow hB (isRoot_xMatrix (Nat.two_pow_pos a) hn).pow

omit hn hB h in
/-- PAPER. P02 Lemma 10.8, hypothesis: the rank of a module lattice is a multiple of `N`. -/
theorem IsMod.dvd_length (hn : 2 ^ a ∣ n) (hB : Indep B) (h : IsMod (xMatrix (2 ^ a) n) (latL B)) :
    2 ^ a ∣ B.length := by
  obtain ⟨r, -, rank, -⟩ := exists_orbit Nat.prime_two (h.inBasis_xMatrix_pow hn hB)
  exact rank ▸ dvd_mul_left ..

/-- P02 Lemma 10.8, proof: `M / p M` is free of rank `k'` over `𝒪 / p 𝒪`. The coordinates in the basis `B` identify
`M / p M` with `𝔽_p^k`, on which `x` acts by the reduction of `inBasis`. -/
theorem IsMod.exists_free_mod [Fact p.Prime] :
    ∃ (hY : (inBasis (xMatrix (2 ^ a) n) B).map (Int.cast : ℤ → ZMod p) ^ 2 ^ a = -1)
      (g : Fin (B.length / 2 ^ a) → Fin B.length → ZMod p), Function.Bijective
        fun c : Fin (B.length / 2 ^ a) → Negacyclic (ZMod p) (2 ^ a) => ∑ i,
          g i ᵥ* Negacyclic.eval (ZMod p) hY (c i) := by
  have hX := h.inBasis_xMatrix_pow hn hB
  obtain ⟨r, e, hr, free⟩ := exists_free (p := p) Fact.out hX (ZMod p) fun t => cast_ne_zero_of_isCoprime
  obtain rfl : r = B.length / 2 ^ a := by rw [← hr, Nat.mul_div_cancel _ (Nat.two_pow_pos a)]
  exact ⟨Matrix.map_pow_eq_neg_one (Int.castRingHom (ZMod p)) hX, _, free _⟩

/-- P02 Proposition 10.10, proof: the span `V` of `M` is a free module of rank `k'` over `𝒪 ⊗ ℝ`. -/
theorem IsMod.exists_free_span :
    ∃ (hx : matR (xMatrix (2 ^ a) n) ^ 2 ^ a = -1) (g : Fin (B.length / 2 ^ a) → Vec (Fin n)),
      Set.BijOn (fun c : Fin (B.length / 2 ^ a) → Negacyclic ℝ (2 ^ a) => ∑ i, lin (Negacyclic.eval ℝ hx (c i)) (g i))
      Set.univ
        (spanL B) := by
  have root := isRoot_xMatrix (Nat.two_pow_pos a) hn
  have hX := h.inBasis_xMatrix_pow hn hB
  have hx := root.matR_pow
  have hY := Matrix.map_pow_eq_neg_one (Int.castRingHom ℝ) hX
  obtain ⟨r, e, hr, free⟩ := exists_free Nat.prime_two hX ℝ fun t ht =>
    Int.cast_ne_zero.2 (ne_zero_of_isCoprime Nat.prime_two ht)
  obtain rfl : r = B.length / 2 ^ a := by rw [← hr, Nat.mul_div_cancel _ (Nat.two_pow_pos a)]
  let T := Fintype.linearCombination ℝ (fam B)
  have point (w) : T w = WithLp.toLp 2 (w ᵥ* matR (rowsOf B)) := by
    ext j
    simp [T, Fintype.linearCombination_apply, vecMul, dotProduct, rowsOf, fam]
  have power (j : ℕ) : realM (inBasis (xMatrix (2 ^ a) n) B) ^ j * matR (rowsOf B) =
      matR (rowsOf B) * (matR (xMatrix (2 ^ a) n) ^ j)ᵀ := by
    simpa only [Matrix.map_mul, map_intCast_map, Matrix.map_pow, transpose_map] using
      congrArg matR (h.inBasis_pow_mul hB j)
  have action (c w) : lin (Negacyclic.eval ℝ hx c) (T w) = T (w ᵥ* Negacyclic.eval ℝ hY c) := by
    have intertwined : Negacyclic.eval ℝ hY c * matR (rowsOf B) = matR (rowsOf B) * (Negacyclic.eval ℝ hx c)ᵀ := by
      simp only [Negacyclic.eval_eq, Matrix.sum_mul, Matrix.smul_mul, power, transpose_sum, transpose_smul,
        Matrix.mul_sum, Matrix.mul_smul]
    rw [point, point, vecMul_vecMul, intertwined, ← vecMul_vecMul, vecMul_transpose]
    rfl
  have coordinates : Set.BijOn T Set.univ (spanL B) := by
    rw [spanL, ← Fintype.range_linearCombination, LinearMap.coe_range, ← Set.image_univ]
    exact hB.fintypeLinearCombination_injective.injOn.bijOn_image
  refine ⟨hx, fun i => T fun j => e i j, ?_⟩
  simp only [action, ← map_sum]
  exact coordinates.comp (free hY).bijOn_univ

/-- P02 Proposition 10.10, proof: so the trace of the action of `c ∈ 𝒪` on `V` is `k'` times the trace of `c` from `ℚ𝒪`
to `ℚ`. -/
theorem IsMod.trace_actMat (c : Negacyclic ℤ (2 ^ a)) : (projL B * actMat n c.coefficients).trace =
    (B.length / 2 ^ a : ℕ) * Algebra.trace ℚ (Negacyclic ℚ (2 ^ a)) (Negacyclic.map (Int.castRingHom ℚ) c) := by
  obtain ⟨hx, g, free⟩ := h.exists_free_span hn hB
  let c' := Negacyclic.map (Int.castRingHom ℝ) c
  have real : matR (actMat n c.coefficients) = Negacyclic.eval ℝ hx c' := by
    simp only [Negacyclic.eval_eq, actMat, ← Matrix.map_pow]
    ext
    simp [c', Matrix.sum_apply]
  let φ : (Fin (B.length / 2 ^ a) → Negacyclic ℝ (2 ^ a)) →ₗ[ℝ] spanL B :=
    { toFun d := ⟨_, free.mapsTo (Set.mem_univ d)⟩
      map_add' d d' := Subtype.ext (by simp [lin, Finset.sum_add_distrib])
      map_smul' t d := Subtype.ext (by simp [lin, Finset.smul_sum]) }
  let e := LinearEquiv.ofBijective φ ⟨fun d d' same => free.injOn trivial trivial (congrArg Subtype.val same),
    fun v => (free.surjOn v.2).imp fun d hd => Subtype.ext hd.2⟩
  have onV : (spanL B).orthogonalProjectionOnto.toLinearMap ∘ₗ lin (Negacyclic.eval ℝ hx c') ∘ₗ (spanL B).subtype =
      e.conj (DistribSMul.toLinearMap ℝ _ c') := by
    refine LinearMap.ext (e.surjective.forall.2 fun d => ?_)
    have action : lin (Negacyclic.eval ℝ hx c') (e d) = e (c' • d) := by
      change lin _ (φ d).1 = (φ (c' • d)).1
      simp [φ, map_sum]
    simp [action]
  have projected : lin (matR (projL B * actMat n c.coefficients)) =
      (spanL B).subtype ∘ₗ (spanL B).orthogonalProjectionOnto.toLinearMap ∘ₗ lin (Negacyclic.eval ℝ hx c') :=
    LinearMap.ext fun v => by rw [matR, Matrix.map_mul, lin_mul, act_projL, ← real]; rfl
  rw [← Rat.cast_inj (α := ℝ)]
  calc _ = LinearMap.trace ℝ _ (lin (matR (projL B * actMat n c.coefficients))) := by
        rw [lin, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
        exact AddMonoidHom.map_trace (Rat.castHom ℝ) _
    _ = (B.length / 2 ^ a : ℕ) * Algebra.trace ℝ _ c' := by
        rw [projected, LinearMap.trace_comp_comm', LinearMap.comp_assoc, onV, LinearMap.trace_conj', trace_smul_pi]
    _ = _ := by simp [Negacyclic.trace_eq, c']

end

/-! ## Lemma 10.8 -/

variable {B : List (QVec n)}

/-- The coefficient vectors in a row. -/
@[expose] def inRow [NeZero N] (c : Fin (B.length / N) → Fin N → ℤ) : Fin B.length → ℤ := fun r =>
  if h : r.1 / N < B.length / N then c ⟨r.1 / N, h⟩ ⟨r.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ else 0

/-- The image of `𝒪^k'` has index prime to `q` in `M`. -/
theorem Frame.Good.index_coprime (hp : p.Prime) {g : Frame N p B} (hg : g.Good) (e : ℕ) :
    (LinearMap.range g.mat.vecMulLinear).toAddSubgroup.index.Coprime (p ^ e) := by
  rw [range_vecMulLinear, AddSubgroup.index_eq_card]
  change (Nat.card (_ ⧸ rowSpan g.mat)).Coprime _
  rw [card_quotient_rowSpan (ne_zero_of_isCoprime hp hg)]
  exact (Int.isCoprime_iff_nat_coprime.1 hg).pow_right e

/-- A vector with the coordinates `w / q` lies in `M` if and only if `w = 0` modulo `q`. -/
private theorem Indep.smul_vecMul_mem [NeZero q] (hB : Indep B) (w : Fin B.length → ℤ) :
    (q : ℚ)⁻¹ • (fun l => (w l : ℚ)) ᵥ* rowsOf B ∈ listSpan ℤ B ↔ (fun l => (w l : ZMod q)) = 0 := by
  rw [hB.coords_int ((listSpan ℚ B).smul_mem _ (vecMul_rowsOf_mem B _)), coords_smul, hB.coords_eq, funext_iff]
  refine forall_congr' fun l => ?_
  rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.smul_apply, smul_eq_mul]
  refine exists_congr fun z => ?_
  rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 (NeZero.ne q))]
  exact_mod_cast Iff.rfl

variable (hn : 2 ^ a ∣ n) (hB : Indep B) (h : IsMod (xMatrix (2 ^ a) n) (latL B))

/-- The index `i N + j`. -/
private def IsMod.index : Fin (B.length / 2 ^ a) × Fin (2 ^ a) ≃ Fin B.length :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel (h.dvd_length hn hB)))

include hn hB h

private theorem inRow_eq (c : Fin (B.length / 2 ^ a) → Fin (2 ^ a) → ℤ) :
    inRow c = (fun i => c i.1 i.2) ∘ (h.index hn hB).symm :=
  funext fun r => dite_eq_left ((h.index hn hB).symm r).1.2

variable (g : Frame (2 ^ a) p B)

private theorem Frame.mat_eq : g.mat =
    (rowOrbit (2 ^ a) (inBasis (xMatrix (2 ^ a) n) B) fun i j => (g i j).val).submatrix (h.index hn hB).symm id := by
  ext r l
  have lt : r.1 / 2 ^ a < B.length / 2 ^ a := ((h.index hn hB).symm r).1.2
  have image := h.pow_mulVec hB (r.1 % 2 ^ a) fun j => (g ⟨_, lt⟩ j).val
  simp only [Int.cast_natCast] at image
  rw [Frame.mat, of_apply, dite_eq_left lt, Frame.vec, image, hB.coords_eq, Rat.num_intCast]
  rfl

/-- The map `(c_i) ↦ ∑ c_i g_i` in coordinates. -/
theorem Frame.sum_actMat (c : Fin (B.length / 2 ^ a) → Fin (2 ^ a) → ℤ) :
    ∑ i, actMat n (c i) *ᵥ g.vec i = (fun l => ((inRow c ᵥ* g.mat) l : ℚ)) ᵥ* rowsOf B := by
  have coordinates : inRow c ᵥ* g.mat =
      (fun i => c i.1 i.2) ᵥ* rowOrbit (2 ^ a) (inBasis (xMatrix (2 ^ a) n) B) fun i j => (g i j).val := by
    rw [g.mat_eq hn hB h, inRow_eq hn hB h, submatrix_vecMul_equiv]
    simp [Function.comp_def]
  have image (i) (j : ℕ) := h.pow_mulVec hB j fun l => (g i l).val
  simp only [Int.cast_natCast] at image
  simp only [coordinates, actMat, sum_mulVec, smul_mulVec, Frame.vec, image, ← smul_vecMul, ← sum_vecMul]
  congr 1
  ext l
  simp [vecMul_eq_sum, Fintype.sum_prod_type, rowOrbit, Finset.sum_apply]

/-- The determinant is prime to `p` if and only if the `g_i` generate `M / p M` over `𝒪 / p 𝒪`. -/
theorem Frame.good_iff [Fact p.Prime] :
    g.Good ↔ (rowOrbit (2 ^ a) ((inBasis (xMatrix (2 ^ a) n) B).map (↑)) g).vecMul.Surjective := by
  set e := h.index hn hB
  have reduction : g.mat.map (Int.cast : ℤ → ZMod p) =
      (rowOrbit (2 ^ a) ((inBasis (xMatrix (2 ^ a) n) B).map (↑)) g).submatrix e.symm id := by
    rw [g.mat_eq hn hB h, ← submatrix_map]
    simpa using congrArg (·.submatrix e.symm id) (rowOrbit_map (Int.castRingHom (ZMod p)) _ fun i j => (g i j).val)
  rw [Frame.Good, isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime, Int.cast_det, ← isUnit_iff_isUnit_det,
    ← generates_iff, reduction]
  refine forall_congr' fun v => ⟨fun ⟨c, hc⟩ => ⟨c ∘ e, ?_⟩, fun ⟨c, hc⟩ => ⟨c ∘ e.symm, ?_⟩⟩
  · exact (submatrix_vecMul_equiv _ c e.symm id).symm.trans hc
  · exact (submatrix_vecMul_equiv _ (c ∘ e.symm) e.symm id).trans (by simpa [Function.comp_def] using hc)

omit hn hB h

/-- PAPER. P02 Lemma 10.8, first claim; `N = 2^a` divides `n = N d`. -/
theorem Frame.lt_pr_good (hn : 2 ^ a ∣ n) (hB : Indep B) (h : IsMod (xMatrix (2 ^ a) n) (latL B))
    [Fact p.Prime] : 1 / 4 < (uniformLaw (Frame (2 ^ a) p B)).prob {g | g.Good} := by
  simp only [Frame.good_iff hn hB h]
  obtain ⟨hY, e, free⟩ := h.exists_free_mod (p := p) hn hB
  exact quarter_lt_pr_orbit hY free

/-- PAPER. P02 Lemma 10.8, second claim. -/
theorem Frame.Good.isIso (hn : 2 ^ a ∣ n) (hB : Indep B) (h : IsMod (xMatrix (2 ^ a) n) (latL B))
    [NeZero q] {g : Frame (2 ^ a) p B} (hg : g.Good) (hp : p.Prime) {e : ℕ} (hq : q = p ^ e) :
    g.IsIso q := by
  have generates : Generates (g.mat.map (Int.cast : ℤ → ZMod q)) := fun v => by
    obtain ⟨w, c, hc⟩ := exists_sub_nsmul_mem (hq ▸ hg.index_coprime hp e) fun l => (v l).cast
    refine ⟨fun l => c l, (castVec_vecMul (Int.castRingHom (ZMod q)) c _).symm.trans (funext fun l => ?_)⟩
    simp [show c ᵥ* g.mat = _ from hc]
  have cast (c) : (fun l => ((c ᵥ* g.mat) l : ZMod q)) = (fun l => (c l : ZMod q)) ᵥ* g.mat.map (↑) :=
    castVec_vecMul (Int.castRingHom (ZMod q)) c _
  refine ⟨generates_iff.1 generates, fun c => ?_, fun y hy => ?_, fun r c c' => ?_⟩
  · rw [g.sum_actMat hn hB h, hB.smul_vecMul_mem, cast, ← zero_vecMul (g.mat.map _),
      (vecMul_injective_of_isUnit (generates_iff.1 generates)).eq_iff, funext_iff,
      ← (h.index hn hB).forall_congr_right]
    simp [inRow_eq hn hB h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · choose w hw using (hB.coords_int (spanZ_le_spanQ hy)).1 hy
    obtain ⟨v, hv⟩ := generates fun l => w l
    let c (i j) : ℤ := (v (h.index hn hB (i, j))).cast
    have y_eq : y = (fun l => (w l : ℚ)) ᵥ* rowsOf B := by rw [← funext hw, hB.coords_vecMul (spanZ_le_spanQ hy)]
    have inRow_cast : (fun r => (inRow c r : ZMod q)) = v := by
      ext r
      simp [inRow_eq hn hB h, c]
    have congruent : (fun l => ((w - inRow c ᵥ* g.mat) l : ZMod q)) = 0 := by
      ext l
      rw [Pi.sub_apply, Int.cast_sub, congrFun (cast _) l, inRow_cast, ← congrFun hv l, Pi.zero_apply,
        sub_self]
    refine ⟨c, ?_⟩
    rw [g.sum_actMat hn hB h, y_eq, ← smul_sub, ← sub_vecMul]
    convert (hB.smul_vecMul_mem _).2 congruent using 3
    ext
    simp
  · simp only [actMat_coef hn]
    simp only [map_add, map_mul, add_mulVec, Finset.sum_add_distrib, smul_add, mulVec_smul, mulVec_sum,
      mulVec_mulVec]

end QL.P02
