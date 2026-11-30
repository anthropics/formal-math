/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Round.Rounding
public import QL.Algo.Lattice.Routines
import QL.P01.Lemmas.LatticeOver
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Form.Integer
import QL.Num.Logs.Basic
import QL.LinAlg.Positive.Sup
import QL.Lattice.Hermitian.Degree.Duality
import QL.Lattice.Hermitian.Product.Two

/-! # An integral form on a lattice of rank one (Proposition 19.7) -/

public section

namespace QL

open Matrix NumberField Module Alg
open scoped MatrixOrder ENNReal

/-! ## Tensor powers and the three steps -/

section Steps

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι]

section Entry

omit [Fintype ι] [DecidableEq ι]

/-- The order of `1 × 1` matrices is the order of their entries. -/
theorem le_unique {F G : Matrix ι ι ℝ} : F ≤ G ↔ F default default ≤ G default default := by
  rw [le_iff, eq_diagonal_unique (G - F), posSemidef_diagonal_iff]
  simp

end Entry

namespace LatData

variable (L : LatData E ι)

omit [NumberField E] [IsTotallyReal E] [Fintype ι] [DecidableEq ι] in
theorem entry_pos (v : Place E) : 0 < v (L.T default default) := posDef_unique.1 (L.pos v)

omit [IsTotallyReal E] [Fintype ι] [DecidableEq ι] in
@[simp] theorem tpow_one : L.tpow 1 = L := by
  simp [tpow]

omit [IsTotallyReal E] in
/-- Proposition 19.7, Step 2: `L^{⊗ (m + n)} = L^{⊗ m} ⊗ L^{⊗ n}`; so `L^(i+1) ⊗ L^(i+1) = L^(i)`. -/
theorem tpow_add (m n : ℕ) :
    (L.tpow (m + n)).lat = ((L.tpow m).lat.tensor (L.tpow n).lat).reindex (Equiv.prodUnique ι ι) := by
  refine HermitianLattice.ext (Submodule.ext fun x => ?_) (Metric.ext (funext fun v => Matrix.ext fun i j => ?_))
  · have := ((L.tpow m).isPseudoBasis.tensor (L.tpow n).isPseudoBasis).sum_smul_mem_iff
      (c := x ∘ Equiv.prodUnique ι ι)
    rw [show ∑ p, _ = x ∘ Equiv.prodUnique ι ι from funext fun q => by
      simp [tensorOfTwo_apply, Fintype.sum_prod_type, Subsingleton.elim q (default, default)]] at this
    exact Iff.symm <| (HermitianLattice.mem_reindex _).trans <| this.trans <| by
      simp [mem_directSumOfIdeals, tpow, pow_add, Unique.forall_iff]
  · simp [lat, HermitianLattice.ofIdeals, HermitianLattice.reindex, HermitianLattice.tensor, h, Metric.ofE,
      Metric.ofReal, Metric.kron, Metric.reindex, tpow, pow_add, Subsingleton.elim i default,
      Subsingleton.elim j default]

theorem deg_tpow (n : ℕ) : (L.tpow n).lat.deg = n * L.lat.deg := by
  rw [lat, lat, HermitianLattice.deg_ofIdeals _ (L.tpow n).ne, HermitianLattice.deg_ofIdeals _ L.ne]
  simp [tpow, h, Metric.ofE, Metric.ofReal, mean_mul_left]
  ring

omit [IsTotallyReal E] [DecidableEq ι] [Unique ι] in
theorem square_lift (M) (a : Unit) (u : ι → E) : (L.square M).lift a u = of fun i _ => u i := rfl

omit [IsTotallyReal E] [DecidableEq ι] [Unique ι] in
theorem square_theta (M) (a : Unit) (u : ι → E) : (L.square M).theta a u = (2 : E) • (L.square M).lift a u := rfl

omit [IsTotallyReal E] [DecidableEq ι] [Unique ι] in
private theorem square_total (M) (u) : (L.square M).total u = (L.square M).lift () (u ()) := by
  simp [Filtered.total_apply]

omit [IsTotallyReal E] [DecidableEq ι] in
/-- Proposition 19.7, Step 2: the forms on `L^(i+1)` and the lattice `L^(i)` constitute a filtered space of forms. -/
theorem valid_square (n : ℕ) : ((L.tpow n).square (L.tpow (2 * n))).Valid (L.tpow n).lat where
  nonempty _ := inferInstance
  comp_total u _ := funext fun i => by
    rw [square_total, Filtered.comp_apply, Subsingleton.elim i default]
    simp [square_lift, vecMul, dotProduct, Function.uncurry, Fintype.sum_prod_type,
      show ((L.tpow n).square (L.tpow (2 * n))).compMat _ = of fun _ _ => 1 from rfl]
  range_total := by
    refine le_antisymm (fun _ _ h => nomatch h) fun F _ => ⟨fun _ i => F i i, ?_⟩
    ext i j
    simp [square_total, square_lift, Subsingleton.elim j i]
  theta_inj _ u w e := funext fun i =>
    congrFun₂ (smul_right_injective (Matrix ι ι E) (two_ne_zero (α := E)) e) i i
  ε_pos _ := one_pos
  theta_val _ χ hχ x hx y hy := by
    classical
    have product : x * y ∈ (L.tpow (2 * n)).lat.carrierModule := by
      have tensor : (x * y) ∘ Equiv.prodUnique ι ι = tensorOfTwo x y := funext fun p => by
        simp [tensorOfTwo_apply, Subsingleton.elim p (default, default)]
      rw [two_mul, L.tpow_add, HermitianLattice.mem_reindex, tensor]
      exact mem_tensorBy hx hy
    have integral := hχ (x * y) product
    convert integral.add integral using 1
    simp [square_theta, square_lift, dotProduct, mulVec]
    ring
  theta_sub _ u := by simp [square_theta]
  Z_sub _ v := by
    have pos : 0 < v (L.T default default) := L.entry_pos v
    refine Finset.coe_singleton _ ▸ Set.singleton_subset_iff.2 ⟨fun i => (v ((L.tpow n).T i i))⁻¹, ?_, rfl⟩
    simp [tpow, dotProduct, mulVec]
    field_simp
    ring
  normLe _ v u x y := by
    have pos : 0 < v (L.T default default) := L.entry_pos v
    have root (z : ℝ) : √(z * (v (L.T default default) ^ n * z)) = √(v (L.T default default) ^ n) * |z| := by
      rw [mul_left_comm, Real.sqrt_mul (by positivity), Real.sqrt_mul_self_eq_abs]
    have entry : liftAt (((L.tpow n).square (L.tpow (2 * n))).lift ()) v u default default = u default := by
      simp [liftAt, square_lift]
    simp only [bilin_apply, quad_apply, dotProduct, mulVec, Fintype.sum_unique, entry]
    simp only [square, supFun, complexValue_apply, tpow, lat_h, h, Metric.ofE, Metric.ofReal, dotProduct,
      Fintype.sum_unique, map_apply, map_pow, root]
    simp [abs_of_pos pos]
    field_simp
    rw [Real.sq_sqrt (by positivity)]

/-- Proposition 19.7: in rank one, `φ ≤ s h` yields the majorized form `(φ, s h, s)` for all norming sets. -/
theorem _root_.QL.NLat.isMajorized_of_rank_one (S : NLat E ι) {φ : Matrix ι ι E} {s : ℚ} (hφ : S.IsIntegralForm φ)
    (hs : TotLe φ ((s : E) • S.T)) : S.IsMajorized (.ofForm φ S.T s) := by
  obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
  have entry_pos : (0 : ℝ) < s * S.T.map v default default :=
    (posDef_unique.1 (hφ.totPos v)).trans_le (le_unique.1 (totLe_smul_iff.1 hs v))
  exact .ofForm hφ (totLe_smul_iff.1 hs) (by simp) <|
    Rat.cast_pos.1 (pos_of_mul_pos_left entry_pos (posDef_unique.1 (S.totPos v)).le)

variable {L}

/-- Proposition 19.7, Step 1: the form `φ₀ = ψ²` is integral, and `φ₀ ≤ s h` as `‖ψ‖_v² ≤ N ‖ψ‖²`. -/
theorem rankOne_seed {ψ : ι → E} (hψ : ψ ∈ dualModule L.lat.carrierModule) (h0 : ψ ≠ 0) {b : ℝ}
    (hb : L.h.dualMetric.inner ψ ψ ≤ b) {s : ℚ} (hs : finrank ℚ E * b ≤ s) :
    L.lat.IsIntegralForm (vecMulVec ψ ψ) ∧ TotLe (vecMulVec ψ ψ) ((s : E) • L.T) := by
  refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨fun v => posDef_unique.2 ?_, fun x hx y hy => ?_⟩,
    totLe_smul_iff.2 fun v => le_unique.2 ?_⟩
  · simpa [vecMulVec_apply] using fun e => h0 (funext fun i => Subsingleton.elim i default ▸ e)
  · simpa [vecMulVec_mulVec, dotProduct_comm x] using (hψ y hy).mul (hψ x hx)
  · have sqAt_le : L.h.dualMetric.squaredNormAt v ψ ≤ s :=
      calc _ ≤ finrank ℚ E * L.h.dualMetric.inner ψ ψ :=
            le_mul_mean (fun v => L.h.dualMetric.squaredNormAt_nonneg v ψ) v
        _ ≤ finrank ℚ E * b := by gcongr
        _ ≤ s := hs
    simpa [Metric.squaredNormAt_real, Metric.dualMetric, h, Metric.ofE, Metric.ofReal, inv_subsingleton, dotProduct,
      mulVec, vecMulVec_apply, ← div_le_iff₀ (L.entry_pos v), inv_mul_eq_div, mul_div_assoc] using sqAt_le

end LatData

/-- Proposition 19.7, Step 3: the bound for `s_J`, where `N = 2^J` and `d = deg L`. -/
theorem rankOne_bound {J : ℕ} {d : ℝ} {s ρ : ℕ → ℝ}
    (h0 : Near (s 0) (2 ^ J * 2 ^ (2 ^ J + 1) * Real.exp (2 * (2 ^ J * d))))
    (hρ : ∀ i < J, Near (ρ i) (Theta0 (2 ^ J) (2 ^ J) * √(s i))) (hs : ∀ i < J, s (i + 1) = 20 * ρ i) :
    Real.log (s J) ≤ 2 * d + cphi (2 ^ J) := by
  have hN : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
  set Θ := Theta0 (2 ^ J) (2 ^ J) with hΘ
  have one_le : 1 ≤ 80 * Θ := by linarith [le_Theta0 hN hN]
  have root_step (i) (hi : i < J) : 0 < s (i + 1) ∧ s (i + 1) ≤ 80 * Θ * √(s i) := by
    rw [hs i hi]
    exact ⟨mul_pos (by norm_num) (hρ i hi).pos, by linarith [(hρ i hi).le_four]⟩
  have induction (i) (hi : i ≤ J) : 0 < s i ∧ Real.log (s i) ≤ Real.log (s 0) / 2 ^ i + 2 * Real.log (80 * Θ) := by
    induction i with
    | zero => exact ⟨h0.pos, by simpa using Real.log_nonneg one_le⟩
    | succ i ih =>
      obtain ⟨pos, log_le⟩ := ih (by omega)
      obtain ⟨next_pos, next_le⟩ := root_step i hi
      refine ⟨next_pos, ?_⟩
      calc Real.log (s (i + 1)) ≤ Real.log (80 * Θ * √(s i)) := Real.log_le_log next_pos next_le
        _ = Real.log (80 * Θ) + Real.log (s i) / 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt pos.le]
        _ ≤ Real.log (80 * Θ) + (Real.log (s 0) / 2 ^ i + 2 * Real.log (80 * Θ)) / 2 := by gcongr
        _ = _ := by ring
  have seed_le : s 0 ≤ Real.exp (2 ^ J * (2 * d)) * (2 ^ J * 2 ^ (2 ^ J + 3)) :=
    h0.le_four.trans_eq (by rw [mul_left_comm 2]; ring)
  have first_term_le : Real.log (s 0) / 2 ^ J ≤ 2 * d + Real.log (2 ^ J * 2 ^ (2 ^ J + 3)) / 2 ^ J := by
    have log_le := Real.log_le_log h0.pos seed_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at log_le
    exact (div_le_div_of_nonneg_right log_le (by positivity)).trans_eq (by field_simp)
  have error_le : Real.log (2 ^ J * 2 ^ (2 ^ J + 3)) / 2 ^ J ≤ 2.8 := by logs [J.lt_two_pow_self]
  have eighty : 2 * Real.log 80 < 8.8 := by logs
  calc Real.log (s J) ≤ Real.log (s 0) / 2 ^ J + 2 * Real.log (80 * Θ) := (induction J le_rfl).2
    _ ≤ 2 * d + 2.8 + 2 * (Real.log 80 + Real.log Θ) := by
      rw [Real.log_mul (by norm_num) (Theta0_pos hN hN).ne']
      linarith
    _ ≤ 2 * d + (2 * Real.log Θ + 12) := by linarith
    _ = _ := by simp [cphi, theta0, hΘ]

end Steps

/-! ## The algorithm -/

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]

namespace LatData

variable (L : LatData (EN k) ι)

/-- The Gram matrix of the HNF basis of `L^∨`. -/
noncomputable abbrev dualGram :
    Matrix (Fin (zrk (dualModule L.lat.carrierModule))) (Fin (zrk (dualModule L.lat.carrierModule))) ℚ :=
  trGram L.T⁻¹ (zb (dualModule L.lat.carrierModule))

/-- The first of the vectors whose coordinates in that basis are the rows of `B`. -/
noncomputable
    abbrev firstDual
      (B : Matrix (Fin (zrk (dualModule L.lat.carrierModule))) (Fin (zrk (dualModule L.lat.carrierModule))) ℤ) :
    ι → EN k := (List.ofFn fun i => ∑ j, B i j • zb (dualModule L.lat.carrierModule) j).headD 0

theorem posDef_dualGram : L.dualGram.PosDef :=
  posDef_trGram L.over.dualMetric.totPos (isZBasis_zb L.lat.dual.finitelyGenerated).indep

/-- The element `ψ` in Step 1 of the proof of Proposition 19.7: the first vector of the LLL-reduced basis. -/
@[expose] noncomputable def shortDual : ι → EN k := L.firstDual (lllRat L.dualGram)

variable [Unique ι] [Enc ι]

/-- A bound for the rounds of the LLL algorithm in Step 1. -/
@[expose] noncomputable def seedRounds : ℕ := lllRounds (L.tpow (2 ^ k)).dualGram

omit [Enumeration ι] [Enc ι] in
/-- Proposition 19.7, Step 1: `L^∨` has rank `N` and determinant `2^((N - 1)/2) exp(N deg L)`; hence the first vector
`ψ` of an LLL-reduced basis has `‖ψ‖² ≤ 2^(N + 1) exp(2 deg L)`, by [LLL82, (1.9)]. -/
private theorem lll_spec {D : ℕ} (b : Basis (Fin D) ℤ (dualModule L.lat.carrierModule)) {e : Fin D → ι → EN k}
    (he : ∀ i, (b i : ι → EN k) = e i) (hp : (trGram L.T⁻¹ e).PosDef) {ψ : ι → EN k}
    (hψ : ψ = (List.ofFn fun i => ∑ j, lllRat (trGram L.T⁻¹ e) i j • e j).headD 0) :
    ψ ∈ dualModule L.lat.carrierModule ∧ ψ ≠ 0 ∧ L.h.dualMetric.inner ψ ψ ≤
      2 ^ (2 ^ k + 1) * Real.exp (2 * L.lat.deg) := by
  have rank : moduleRank (dualModule L.lat.carrierModule) = 1 := L.lat.dual.rk_eq_card.trans Fintype.card_unique
  have dim : D = 2 ^ k := by
    simpa [-lat_mod, rank] using (finrank_eq_card_basis b).symm.trans (zrk_eq L.lat.fg_dualModule)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (dim.trans_ne (Nat.two_pow_pos k).ne')
  obtain ⟨ne, first⟩ := lllRat_first hp
  have inner_eq := Metric.Over.inner_eq (h := L.h.dualMetric) L.over.dualMetric
  have value : L.h.dualMetric.inner ψ ψ = (quadZ (trGram L.T⁻¹ e) (lllRat (trGram L.T⁻¹ e) 0) :) := by
    simp only [inner_eq, hψ, quad_apply, dotProduct_trGram, List.ofFn_succ, List.headD_cons, castVec_apply,
      eq_intCast, Int.cast_smul_eq_zsmul]
  have pos : 0 < quadZ (trGram L.T⁻¹ e) (lllRat (trGram L.T⁻¹ e) 0) := quadZ_pos hp ne
  have det : L.h.dualMetric.covol (dualModule L.lat.carrierModule) ^ 2 = ((trGram L.T⁻¹ e).det :) := by
    simp only [L.h.dualMetric.covol_sq b, inner_eq, he]
    exact ((Rat.castHom ℝ).map_det _).symm
  have covol_dual :
      L.h.dualMetric.covol (dualModule L.lat.carrierModule) =
        2 ^ (((2 : ℝ) ^ k - 1) / 2) * Real.exp (2 ^ k * L.lat.deg) := by
    rw [L.h.dualMetric.covol_eq_exp L.lat.fg_dualModule,
      show L.h.dualMetric.degree (dualModule L.lat.carrierModule) = -L.lat.deg from L.lat.deg_dual,
      rank, Nat.cast_one, one_mul, mul_neg, neg_neg]
  refine ⟨?_, fun zero => pos.ne' (Rat.cast_eq_zero.1 (value.symm.trans ?_)), value.trans_le ?_⟩
  · simpa only [hψ, List.ofFn_succ, List.headD_cons] using sum_mem fun j _ => zsmul_mem (he j ▸ (b j).2) _
  · simp [zero, inner_eq]
  · rw [covol_dual, show (2 : ℝ) ^ k = n + 1 from mod_cast dim.symm] at det
    rw [← dim]
    generalize quadZ (trGram L.T⁻¹ e) _ = x, (trGram L.T⁻¹ e).det = y, L.lat.deg = d at pos det first ⊢
    have exponent_le : (n + 1) * n / 2 + n ≤ (n + 1 + 1) * (n + 1) := by nlinarith [Nat.div_le_self ((n + 1) * n) 2]
    refine le_of_pow_le_pow_left₀ n.succ_ne_zero (by positivity) ?_
    calc (x : ℝ) ^ (n + 1) ≤ 2 ^ ((n + 1) * n / 2) * y := mod_cast first
      _ = 2 ^ ((n + 1) * n / 2) * (2 ^ (((n : ℝ) + 1 - 1) / 2) * Real.exp ((n + 1) * d)) ^ 2 := by rw [det]
      _ = 2 ^ ((n + 1) * n / 2 + n) * Real.exp (2 * d) ^ (n + 1) := by
        rw [mul_pow, ← Real.rpow_natCast (2 ^ _) 2, ← Real.rpow_mul zero_le_two, add_sub_cancel_right, Nat.cast_two,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul, pow_add]
        push_cast
        ring_nf
      _ ≤ 2 ^ ((n + 1 + 1) * (n + 1)) * Real.exp (2 * d) ^ (n + 1) := by gcongr; exact one_le_two
      _ = _ := by rw [mul_pow, pow_mul]

omit [Enc ι] in
/-- Step 1 in the proof of Proposition 19.7: `ψ ≠ 0` lies in `L^∨` and `‖ψ‖² ≤ 2^(N + 1) exp(2 deg L)`. -/
theorem shortDual_spec : L.shortDual ∈ dualModule L.lat.carrierModule ∧ L.shortDual ≠ 0 ∧
    L.h.dualMetric.inner L.shortDual L.shortDual ≤ 2 ^ (2 ^ k + 1) * Real.exp (2 * L.lat.deg) :=
  have basis := isBasis_zgen (fg_restrictScalars L.lat.dual.finitelyGenerated)
  L.lll_spec basis.toBasis basis.coe_toBasis L.posDef_dualGram rfl

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The number `s₀`. -/
noncomputable abbrev seedBound : ℚ := seedOf (2 ^ k) (normDet L.T L.ideal fun i => Pi.single i 1)

/-- The numbers `s_i`. -/
@[expose] noncomputable def rankOneBound : ℕ → ℚ
  | 0 => L.seedBound
  | i + 1 => 20 * rootErr (2 ^ k) (rankOneBound i)

/-- The state is `(L^(i), φ_i, s_i)`, and `φ_i` is an integral form on `L^(i)` with `φ_i ≤ s_i h_i`. -/
structure RankOneInv (i : ℕ) (p : LatData (EN k) ι × Matrix ι ι (EN k) × ℚ) : Prop where
  power : p.1 = L.tpow (2 ^ (k - i))
  integral : p.1.lat.IsIntegralForm p.2.1
  le : TotLe p.2.1 ((p.2.2 : EN k) • p.1.T)
  eq : p.2.2 = L.rankOneBound i

omit [Unique ι] [Enumeration ι] [Enc ι] in
/-- `s₀ ≃ N 2^(N + 1) exp(2 deg L^(0))`, where `deg L^(0) = N deg L`. -/
theorem near_seedBound :
    Near L.seedBound (2 ^ k * 2 ^ (2 ^ k + 1) * Real.exp (2 * (2 ^ k * L.lat.deg))) := by
  have number : (normDet L.T L.ideal fun i => Pi.single i 1 : ℝ) = (Real.exp (2 * (2 ^ k * L.lat.deg)))⁻¹ := by
    rw [← L.over.exp_deg_eq L.isPseudoBasis, ← Real.exp_neg, finrank_EN, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have bound : ((2 ^ k : ℕ) * 2 ^ (2 ^ k + 1) / normDet L.T L.ideal fun i => Pi.single i 1 : ℚ) =
      2 ^ k * 2 ^ (2 ^ k + 1) * Real.exp (2 * (2 ^ k * L.lat.deg)) := by
    push_cast
    rw [number, div_inv_eq_mul]
  exact bound ▸ simeq_spec (bound ▸ by positivity)

omit [Pow2Rule.Sound] in
theorem _root_.QL.rootErr_pos (N : ℕ) (s : ℚ) : 0 < rootErr N s := simeq_pos _

theorem _root_.QL.near_rootErr {s : ℚ} (hs : 0 < s) : Near (rootErr (2 ^ k) s) (Theta0 (2 ^ k) (2 ^ k) * √s) := by
  simpa [rootErr] using near_nearRho (N := 2 ^ k) (m := 2 ^ k) Nat.one_le_two_pow Nat.one_le_two_pow one_pos hs

omit [Unique ι] [Enumeration ι] [Enc ι] [Pow2Rule.Sound] in
theorem rankOneBound_pos : ∀ i, 0 < L.rankOneBound i
  | 0 => zpow_pos two_pos _
  | _ + 1 => mul_pos (by norm_num) (rootErr_pos ..)

omit [Unique ι] [Enumeration ι] [Enc ι] in
/-- Step 3 in the proof of Proposition 19.7. -/
theorem log_rankOneBound_le : Real.log (L.rankOneBound k) ≤ 2 * L.lat.deg + cphi (2 ^ k) :=
  rankOne_bound (s := fun i => L.rankOneBound i) (ρ := fun i => rootErr (2 ^ k) (L.rankOneBound i)) L.near_seedBound
    (fun i _ => near_rootErr (L.rankOneBound_pos i)) fun i _ => by simp [rankOneBound]

omit [Enc ι] in
/-- Step 1 in the proof of Proposition 19.7: `φ₀ ≤ s₀ h₀`. -/
theorem rankOneInv_zero :
    L.RankOneInv 0 (L.tpow (2 ^ k), vecMulVec (L.tpow (2 ^ k)).shortDual (L.tpow (2 ^ k)).shortDual, L.seedBound) := by
  obtain ⟨mem, ne, short⟩ := (L.tpow (2 ^ k)).shortDual_spec
  obtain ⟨integral, le⟩ :=
    rankOne_seed mem ne short (s := L.seedBound) (by simpa [deg_tpow, mul_assoc] using L.near_seedBound.le)
  exact ⟨rfl, integral, le, rfl⟩

variable {L} {i : ℕ} {p : LatData (EN k) ι × Matrix ι ι (EN k) × ℚ}

omit [Enumeration ι] [Enc ι] [Pow2Rule.Sound] in
/-- `L^(i) = L^(i+1) ⊗ L^(i+1)`. -/
theorem RankOneInv.double (h : L.RankOneInv i p) (hi : i < k) : p.1 = L.tpow (2 * 2 ^ (k - (i + 1))) := by
  rw [h.power, ← pow_succ']
  congr 2
  omega

omit [Enumeration ι] [Enc ι] [Pow2Rule.Sound] in
theorem RankOneInv.valid (h : L.RankOneInv i p) (hi : i < k) :
    ((L.tpow (2 ^ (k - (i + 1)))).square p.1).Valid (L.tpow (2 ^ (k - (i + 1)))).lat :=
  h.double hi ▸ L.valid_square _

omit [Enumeration ι] [Enc ι] in
theorem RankOneInv.given (h : L.RankOneInv i p) (L' : LatData (EN k) ι) :
    (L'.square p.1).Given (fun _ => .ofForm p.2.1 p.1.T p.2.2) (fun _ => rootErr (2 ^ k) p.2.2) Finset.univ
      (2 ^ k) := by
  have hN : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine ⟨hN, fun _ _ _ => by simpa [square] using hN, fun _ _ => ?_, fun _ _ => ?_⟩
  · exact (NLat.sphere p.1).isMajorized_of_rank_one h.integral h.le
  · simpa [square, MForm.ofForm] using (near_rootErr (h.eq ▸ L.rankOneBound_pos i)).le

/-- Step 2 in the proof of Proposition 19.7: Corollary 19.6 for `X = 16 ϱ` yields `φ_(i+1) ≤ 5/4 X h_(i+1)`. -/
theorem RankOneInv.step (h : L.RankOneInv i p) (hi : i < k) :
    Abides ⊤ (OnInstance (2 ^ k)) (L.rankOneStep i p) (L.RankOneInv (i + 1)) := by
  have twenty (ρ : ℚ) : 5 / 4 * (16 * ρ) = 20 * ρ := by ring
  refine .step_bind (.step_bind (.bind ⟨(h.valid hi).sqrtStep_sure (L.tpow _).over (h.given _) (by simp), ?calls⟩ ?_))
  case calls =>
    exact Filtered.sqrtStep_onInstance (L.tpow _).pos.isSymm (fun _ => (h.given _).maj _ (Finset.mem_univ _))
      (by simp) _
  rintro F ⟨integral, -, le⟩
  exact .step_bind (.pure ⟨rfl, integral, twenty _ ▸ le, by rw [rankOneBound, ← h.eq]⟩)

variable (L)

theorem rankOne_abides :
    Abides ⊤ (OnInstance (2 ^ k)) L.rankOne fun c => ∃ p, L.RankOneInv k p ∧ c = .ofForm p.2.1 L.T p.2.2 := by
  have roots := Abides.forRange L.RankOneInv L.rankOneInv_zero fun _ hi _ h => h.step hi
  refine .step_bind (.step_bind (.bind (sure_lllText (posDef_dualGram _)).abides ?_))
  rintro _ rfl
  exact .step_bind (.step_bind (.step_bind (roots.map fun p h => ⟨p, h, rfl⟩)))

/-- Proposition 19.7: the output, for every sampling oracle. -/
theorem rankOne_sure : Sure ⊤ L.rankOne fun c => c = .ofForm c.φ L.T c.s ∧ L.lat.IsIntegralForm c.φ ∧
    TotLe c.φ ((c.s : EN k) • L.T) ∧ c.logBound ≤ 2 * L.lat.deg + cphi (2 ^ k) := by
  refine L.rankOne_abides.sure.mono ?_
  rintro _ ⟨p, h, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simpa [MForm.ofForm, h.power] using h.integral
  · simpa [MForm.ofForm, h.power] using h.le
  · simpa [MForm.logBound, MForm.ofForm, h.eq] using L.log_rankOneBound_le

/-- Proposition 19.7, last assertion: the output is a majorized form for every choice of norming sets. -/
theorem rankOne_isMajorized {S : NLat (EN k) ι} (hS : S.toHermitianLattice = L.lat) :
    Sure ⊤ L.rankOne fun c => S.IsMajorized c ∧ c.logBound ≤ 2 * L.lat.deg + cphi (2 ^ k) := by
  have metric : S.T = L.T := S.over.unique (hS ▸ L.over)
  refine L.rankOne_sure.mono fun c ⟨shape, integral, le, bound⟩ => ⟨?_, bound⟩
  rw [shape, ← metric]
  exact S.isMajorized_of_rank_one (hS ▸ integral) (metric ▸ le)

/-- The LLL algorithm and `lg N` randomized roundings, for a Gaussian oracle; `x` bounds the price of a call. -/
theorem rankOne_wp {p : SamplingAndCoins.Query → ℝ≥0∞} {τ x : ℝ≥0∞} (hp : ∀ q, p q ≤ x) :
    L.rankOne.wp (gauss.fn p) τ 0 ≤ L.seedRounds * τ + (τ + k * (5 * τ + 2 * x)) := by
  have reduce : (lllText (L.tpow (2 ^ k)).dualGram).wp (gauss.fn p) τ 0 ≤ L.seedRounds * τ :=
    ((meets_lllText (ans := ⊤) (ok := ⊥) (posDef_dualGram _)).wp_le (x := 0) nofun τ).trans_eq (by simp [seedRounds])
  rw [add_comm]
  refine (wp_le_add (t := lllText (L.tpow (2 ^ k)).dualGram) (g := 0) (gauss.good_top p) fun B o => ?_).trans
    (add_le_add_right reduce _)
  rw [Pi.zero_apply, add_zero]
  obtain rfl := sure_lllText (posDef_dualGram _) B o
  refine (Spends.forRange (r := 4 * τ + 2 * x) (L := gauss) (p := p) (τ := τ) L.RankOneInv L.rankOneInv_zero
    fun i hi s h => .of_wp (h.step hi) ?_).cost.trans_eq (by simp; ring)
  exact ((h.valid hi).sqrtStep_wp (L.tpow _).over (h.given _) fun q _ => hp q).trans_eq (by simp; ring)

theorem rankOne_onInstance : Asks ⊤ L.rankOne (OnInstance (2 ^ k)) := L.rankOne_abides.asks

theorem rankOne_events : L.rankOne.events gauss ≤ L.seedRounds + (1 + 7 * k) :=
  (L.rankOne_wp fun _ => le_rfl).trans_eq (by norm_num [mul_comm])

end LatData

end QL
