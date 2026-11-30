/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Lattices.Examples
public import QL.P01.Exact.Count
import QL.P01.Maps.Hom
import QL.P01.Square.Cauchy
import QL.Lattice.Module.Ideals
import QL.P01.Rank2.Basic
import QL.P01.Weyl.Dim
import QL.P01.Exact.Prime
import QL.P01.Weyl.Product
import QL.P01.Shape.Alpha
import QL.P01.Weyl.Standard
public import QLStatement.P01.Lemmas.Three.Dictionary
public import QLStatement.P01.Lemmas.Three.Tower
import QL.NumberField.RealSubfield.PrimeTwo

/-! # The text of Remark 23.9, Section 24 and Appendix D -/

public section

namespace QL.Text

/-! ## The variety of complete flags

The dimension of a projective variety is the degree of its Hilbert polynomial. -/

section Flags

open Finset Module

variable {F : Type} [Field F] {δ : ℕ}

/-- The shape with one column of each length `1, …, δ - 1`. -/
private def staircase (δ : ℕ) : Shape δ := ⟨fun a => δ - 1 - a, fun _ _ h => Nat.sub_le_sub_left h _⟩

private theorem card_eq_mult (m g : ℕ) (hg : g ≠ 0) : #{p : Fin m × Fin δ | p.2.1 = g} = (m • staircase δ).mult g := by
  have row (a : ℕ) : (staircase δ).row a = δ - 1 - a := by
    obtain ha | ha := lt_or_ge a δ
    · exact Shape.row_of_lt _ ha
    · rw [Shape.row_of_le _ ha]; omega
  rw [Shape.mult_smul, Shape.mult, row, row, ← univ_product_univ, filter_product_right fun a : Fin δ => a.1 = g,
    card_product, card_univ, Fintype.card_fin]
  congr 1
  obtain h | h := lt_or_ge g δ
  · rw [show δ - 1 - (g - 1) - (δ - 1 - g) = 1 by omega, card_eq_one]
    exact ⟨⟨g, h⟩, by ext; simp [Fin.ext_iff]⟩
  · rw [show δ - 1 - (g - 1) - (δ - 1 - g) = 0 by omega, card_eq_zero, filter_eq_empty_iff]
    exact fun a _ => (a.2.trans_le h).ne

/-- Weyl's formula: every pair `a < b` contributes the factor `m + 1`. -/
private theorem dimV_smul_staircase (m : ℕ) : dimV (m • staircase δ) = (m + 1) ^ (δ * (δ - 1) / 2) := by
  have factor (a : Fin δ) (b) (hb : b ∈ Ioi a) : ((m • staircase δ).dd a b : ℚ) / ((b : ℚ) - a) = m + 1 := by
    have lt : a.1 < b.1 := Fin.lt_def.1 (mem_Ioi.1 hb)
    have part : δ - 1 - a.1 + a = δ - 1 - b.1 + b := by omega
    have cast := congrArg (fun n : ℕ => (m : ℚ) * n) part
    rw [div_eq_iff (sub_ne_zero.2 (mod_cast lt.ne')), Shape.dd]
    change ((((m * (δ - 1 - a.1) : ℕ) : ℤ) - (m * (δ - 1 - b.1) : ℕ) + b - a : ℤ) : ℚ) = _
    push_cast at cast ⊢
    linarith
  rw [← Nat.cast_inj (R := ℚ), dimV_eq_prod, prod_congr rfl fun a _ => prod_congr rfl (factor a)]
  simp only [prod_const]
  rw [prod_pow_eq_pow_sum, sum_card_Ioi]
  norm_cast

/-- The `m`-th tensor powers of the points of the cone span the space `V_ν` with `m` columns of each length. -/
private theorem hilbert_eq_finrank (m : ℕ) :
    hilbert (flagCone F δ) m = finrank F (VW δ (fun p : Fin m × Fin δ => p.2.1) F) := by
  let w : Word δ (fun p : Fin m × Fin δ => p.2.1) ≃ (Fin m → Word δ Fin.val) :=
    ⟨fun B i a => B (i, a), fun A p => A p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  have power (z : F) (x) : LinearEquiv.funCongrLeft F F w (fun A => ∏ i, (z • wordVal Fin.val x) (A i)) =
      z ^ m • wordVal _ x := by
    ext B
    simp [w, wordVal, prod_mul_distrib, Fintype.prod_prod_type]
  rw [hilbert, ← (LinearEquiv.funCongrLeft F F w).finrank_map_eq, Submodule.map_span, VW]
  refine congrArg (fun W : Submodule F _ => finrank F W) (le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨_, ⟨_, ⟨z, x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, x, hx, power z x⟩
  · rintro _ ⟨z, x, hx, rfl⟩
    refine Submodule.smul_mem _ z (Submodule.subset_span ⟨_, ⟨_, ⟨1, x, hx, rfl⟩, rfl⟩, ?_⟩)
    exact (power 1 x).trans (by rw [one_pow, one_smul])

/-- PAPER. Remark 23.9, first sentence: the exponent `δ(δ-1)/2` is the dimension of the variety of complete flags, the
degree of its Hilbert polynomial `(m + 1)^(δ(δ-1)/2)`. -/
theorem hilbert_flagCone [CharZero F] (m : ℕ) : hilbert (flagCone F δ) m = (m + 1) ^ (δ * (δ - 1) / 2) := by
  rw [hilbert_eq_finrank, ← extQ_VW, finrank_extQ, ((m • staircase δ).matching _ (card_eq_mult m)).finrank_VW]
  exact dimV_smul_staircase m

end Flags

section Exact

open Euclid Matrix NumberField

/-! ## Section 24.2 -/

section Gap

variable (b : ℕ)

/-- The Gram matrix of the orthogonal basis `(2^b, 0)`, `(0, 2^b + 1)`, with `ζ = -1`. -/
private def gapData : Given 2 := ⟨diagonal ![(2 ^ b) ^ 2, (2 ^ b + 1) ^ 2], -1⟩
private theorem leafCount_gapData : leafCount (gapData b) ≤ 16 * b + 174 := by
  have matrix {A : Matrix (Fin 2) (Fin 2) ℚ} {k : ℕ} (h : ∀ i j, (A i j).den ≤ 2 ^ 0 ∧ |A i j| ≤ 2 ^ k) :
      leafCount A ≤ 3 * (2 * 2) + 1 + 2 * (3 * (2 * 2) + 1 + 2 * (4 * 0 + 2 * k + 8)) :=
    leafCount_vector_le (f := A.row) fun i => leafCount_vector_le fun j => leafCount_rat_le_of_le (h i j).1 (h i j).2
  have one_le : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have gram := matrix (A := (gapData b).G) (k := 2 * b + 2) fun i j => by
    have entry {n : ℕ} (hn : (n : ℚ) ≤ 2 * 2 ^ b) : ((n : ℚ) ^ 2).den ≤ 2 ^ 0 ∧ |(n : ℚ) ^ 2| ≤ 2 ^ (2 * b + 2) :=
      ⟨by simp, (abs_of_nonneg (sq_nonneg _)).trans_le ((pow_le_pow_left₀ n.cast_nonneg hn 2).trans_eq (by ring))⟩
    fin_cases i <;> fin_cases j
    · simpa [gapData] using entry (n := 2 ^ b) (by push_cast; linarith)
    · simp [gapData]
    · simp [gapData]
    · simpa [gapData] using entry (n := 2 ^ b + 1) (by push_cast; linarith)
  have zeta := matrix (A := (gapData b).Z) (k := 2) fun i j => by fin_cases i <;> fin_cases j <;> norm_num [gapData]
  exact (Nat.add_le_add gram zeta).trans_eq (by ring)

/-- PAPER. Section 24.2, first sentence: two successive slopes `-log nd(Y_(i+1) / Y_i)` of a lattice that is given by
`O(b)` bits may differ by at most `2^{-b}`. -/
theorem exists_small_gap : ∃ (q : Given 2) (e : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Λ : Submodule ℤ _) (Y : ℕ → _),
    q.Realizes e Λ (.neg ℝ) ∧ leafCount q ≤ 16 * b + 174 ∧ IsStableChain Λ Y 2 ∧
      -Real.log (normalizedDet (quotientLattice (Y 0) (Y 1))) -
        -Real.log (normalizedDet (quotientLattice (Y 1) (Y 2))) ∈ Set.Ioc 0 (1 / 2 ^ b) := by
  have pos : (0 : ℚ) < 2 ^ b := by positivity
  have levels := levels_axes (a := (2 ^ b : ℚ)) (c := (2 ^ b + 1 : ℚ)) (mod_cast pos) (mod_cast lt_add_one _)
  refine ⟨gapData b, _, _, _, realizes_axes pos (lt_add_one _), leafCount_gapData b, levels.isStableChain, ?_⟩
  have quotient : (2 ^ b + 1 : ℝ) / 2 ^ b = 1 + 1 / 2 ^ b := by field_simp
  have first := (congrArg normalizedDet (levels.along_eq (i := 0))).trans (levels.semistable two_pos).2
  have second := (congrArg normalizedDet (levels.along_eq (i := 1))).trans (levels.semistable one_lt_two).2
  rw [first, second, neg_sub_neg]
  change Real.log (2 ^ b + 1 : ℚ) - Real.log (2 ^ b : ℚ) ∈ _
  push_cast
  rw [← Real.log_div (by positivity) (by positivity), quotient]
  exact ⟨Real.log_pos (lt_add_of_pos_right _ (by positivity)),
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left ..)⟩

end Gap

/-- PAPER. Section 24.2, third sentence: the lattice `W + 𝔭U` is determined by the image of `W` in the finite vector
space `U/𝔭U`; hence it is one of finitely many lattices. -/
theorem finite_sup_smul {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] (U : HermitianLattice E ι 𝕜)
    (p : Ideal (𝓞 E)) [p.IsMaximal] : Finite (U.Residue p) ∧
      (∀ W W' : U.Saturated, U.image p W = U.image p W' → W.1 ⊔ p • U.carrierModule = W'.1 ⊔ p • U.carrierModule) ∧
      (Set.range fun W : U.Saturated => W.1 ⊔ p • U.carrierModule).Finite := by
  let := Ideal.Quotient.field p
  have := Ideal.finiteQuotientOfFreeOfNeBot p ne_bot_of_isMaximal
  have : Module.Finite (𝓞 E ⧸ p) (U.Residue p) := Residue.finite U.finitelyGenerated
  have := Module.finite_of_finite (𝓞 E ⧸ p) (M := U.Residue p)
  refine ⟨Module.finite_of_finite (𝓞 E ⧸ p), fun W W' e => ?_,
    (Set.finite_range fun S => (U.modif p S).carrierModule).subset ?_⟩
  · rw [← (HermitianLattice.finrank_image W).2, ← (HermitianLattice.finrank_image W').2, e]
  · rintro _ ⟨W, rfl⟩
    exact ⟨_, (HermitianLattice.finrank_image W).2⟩

/-- PAPER. The text after Theorem 24.5, second sentence: the rings `𝓞_N` have a prime ideal with `q = 2`, the least
possible value. -/
theorem isLeast_card_residue (k : ℕ) :
    IsLeast {q | ∃ p : Ideal (ON k), p.IsMaximal ∧ q = Nat.card (ON k ⧸ p)} 2 := by
  refine ⟨⟨prime2 k, inferInstance, card_quotient_prime2.symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have := Ideal.finiteQuotientOfFreeOfNeBot p ne_bot_of_isMaximal
  exact Finite.one_lt_card

/-! ## Section 24.3 -/

/-- PAPER. Text after Construction 24.6: in general `ζ` does not preserve `U_S`; stated for `Λ = ℤ[i]`, `𝔭 = (2)` and
some `S`. The proof takes `U_S = ℤ + 2Λ`, which contains `1` and not `i`. -/
theorem exists_not_preserved : IsModLat 2 1 (integerLattice (Fin 2)) (zetaIso 2) ∧
    ∀ (U : HermitianLattice (EN 0) (Fin 2)) φ, IsLatticeOver 2 (integerLattice (Fin 2)) (zetaIso 2) U φ →
      ∃ S, ∃ x ∈ (U.modif (prime2 0) S).carrierModule, ∀ y ∈ (U.modif (prime2 0) S).carrierModule,
        φ y ≠ zetaIso 2 (φ x) := by
  refine ⟨idealLat_top (n := 2) ▸ isModLat_idealLat (a := 1) top_ne_bot, fun U φ h => ?_⟩
  have mem {y} (hy : y ∈ U.carrierModule) : φ y ∈ integerLattice (Fin 2) := h.map_eq.le ⟨y, hy, rfl⟩
  obtain ⟨x, hx, one⟩ := h.map_eq.ge (show !₂[(1 : ℝ), 0] ∈ integerLattice (Fin 2) from
    Fin.forall_fin_two.2 ⟨⟨1, by simp⟩, 0, by simp⟩)
  have theta_zero (y) : φ (theta 0 1 • y) = 0 := by
    rw [h.theta_smul le_rfl, ← (zetaIso 2).map_eq_zero_iff, map_add, LinearIsometryEquiv.apply_symm_apply,
      add_eq_zero_iff_eq_neg]
    exact zetaIso_pow_card _
  have integer (a : ON 0) (y) : ∃ z : ℤ, φ (a • y) = z • φ y := by
    obtain ⟨z, hz⟩ := Rank2.isIntegral_iff.1 a.2
    exact ⟨z, by rw [← map_zsmul, ← Int.cast_smul_eq_zsmul (EN 0), ← hz]; rfl⟩
  have even {y} (hy : y ∈ Submodule.span (ON 0) {x} ⊔ prime2 0 • U.carrierModule) : ∃ z : ℤ, φ y 1 = 2 * z := by
    obtain ⟨_, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [prime2, Submodule.ideal_span_singleton_smul] at hw'
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hw'
    obtain ⟨z, hz⟩ := integer a x
    obtain ⟨c, hc⟩ := mem hu 1
    refine ⟨c, ?_⟩
    rw [map_add, hz, one, sub_smul, two_smul, map_sub, map_add, show φ (thetaO 0 1 • u) = 0 from theta_zero u]
    simp [hc, two_mul]
  have modif : (U.modif (prime2 0) (Residue.image _ _ (.span _ {x}))).carrierModule =
      .span _ {x} ⊔ prime2 0 • U.carrierModule :=
    Residue.preimage_image ((Submodule.span_singleton_le_iff_mem ..).2 hx)
  refine ⟨_, x, modif.ge (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)), fun y hy e => ?_⟩
  obtain ⟨z, hz⟩ := even (modif.le hy)
  rw [e, one, zetaIso_apply] at hz
  have : (1 : ℤ) = 2 * z := by exact_mod_cast (by simpa using hz : (1 : ℝ) = 2 * z)
  omega

end Exact

/-! ## Appendix D -/

open Finset Square Maps in
/-- PAPER. Proof of Lemma D.1, second sentence: all matrices have at most `𝗋³` rows and columns. Their rows and columns
are numbered by the bases of `U`, `∧^c U`, `V_ν`, `V_λ`, `V_ν ⊗ V_ν`, by the entries of the maps `V_ν ⊗ V_ν → V_λ` and
the equations for them, or by the bases of `⨁_α V_λ(α)` for `𝒜(ν,ν)` and for `𝒜_m`. -/
theorem card_index_le {δ : ℕ} {ν lam : Shape δ} (hl : 1 ≤ ν.cols) (h : lam.cols ≤ 2 * ν.cols) (c : ℕ) :
    (∀ n ∈ [δ, Fintype.card (IndexSubset δ c), Fintype.card (SST ν), Fintype.card (SST lam),
      Fintype.card (SST ν × SST ν), Fintype.card (SST lam × SST ν × SST ν),
      Fintype.card ((Fin δ × Fin δ) × SST lam × SST ν × SST ν), Fintype.card (Σ α : Path ν ν, SST α.shape)],
        n ≤ ((1 + ν.cols) ^ δ ^ 2) ^ 3) ∧
    ∀ {g} (hg : g ∈ Set.Ioo 0 δ) (m : ℕ), Fintype.card (Σ α : Alpha hg m, SST α.nu) ≤ ((1 + m) ^ δ ^ 2) ^ 3 := by
  have le_cube {l e : ℕ} (he : e ≤ 3) : ((1 + l) ^ δ ^ 2) ^ e ≤ ((1 + l) ^ δ ^ 2) ^ 3 :=
    Nat.pow_le_pow_right (by positivity) he
  have of_le {n l : ℕ} (hn : n ≤ (1 + l) ^ δ ^ 2) : n ≤ ((1 + l) ^ δ ^ 2) ^ 3 :=
    hn.trans (Nat.le_self_pow three_ne_zero _)
  have sum {𝒜 : Type} [Fintype 𝒜] {μ : 𝒜 → Shape δ} {l : ℕ} (card : Fintype.card 𝒜 ≤ (1 + l) ^ δ ^ 2)
      (cols : ∀ α, (μ α).cols ≤ 2 * l) : Fintype.card (Σ α, SST (μ α)) ≤ ((1 + l) ^ δ ^ 2) ^ 3 := by
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun α _ => (dimV_eq_card _).ge.trans (Weyl.dimV_le_pow (cols α))).trans ?_
    exact (Nat.mul_le_mul_right _ card).trans ((sq _).ge.trans (le_cube (by omega)))
  have dim : dimV ν ≤ (1 + ν.cols) ^ δ ^ 2 := Weyl.dimV_le_pow (by omega)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨of_le ((Nat.le_self_pow two_ne_zero δ).trans (Weyl.sq_le_pow hl)),
    of_le ((Weyl.card_col_le c).trans (Weyl.two_pow_le_pow hl)), of_le ((dimV_eq_card ν).ge.trans dim),
    of_le ((dimV_eq_card lam).ge.trans (Weyl.dimV_le_pow h)), of_le ?_,
    (card_homEq_le hl h).2.trans (le_cube (by omega)), (card_homEq_le hl h).1,
    sum ((Path.card_le ν ν).trans dim) fun α => two_mul ν.cols ▸ α.cols_shape_le⟩,
    fun hg m => sum ((card_alpha_le hg).trans pow_delta0_le) fun α => cols_nuOf_le hg.1 hg.2 α.mem⟩
  rw [Fintype.card_prod, ← dimV_eq_card, ← sq]
  exact Weyl.dimV_sq_le_pow ν

end QL.Text
