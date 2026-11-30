/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Square.Filtered
import QL.P01.Square.Theorem
import QL.P01.Square.Sigma
public import QL.P01.Shape.Alpha
import QL.LinAlg.Positive.NormLe
import QL.P01.Weyl.Full
public import QL.P01.WeylLattice.Products
import QL.P01.Square.Alpha
import QL.P01.Square.Cauchy
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Sup

/-! # Symmetric forms on `L_(m,g)` (Convention 21.12, Proposition 21.13); Theorem 21.2 (c) -/

public section

namespace QL.Square

open Matrix Shape
open scoped Kronecker MatrixOrder

section FormNorm

private theorem exists_abs_le {ι : Type} [Fintype ι] {T X : Matrix ι ι ℝ} (hT : T.PosDef) (hX : X.IsSymm) :
    ∃ x : ℝ, X ≤ x • T ∧ -X ≤ x • T := by
  classical
  have square {Y : Matrix ι ι ℝ} (hY : Y.IsSymm) : Y ≤ Yᴴ * Y + 1 := by
    have sum : Yᴴ * Y + 1 - Y = (1 / 2 : ℝ) • ((Y - 1)ᴴ * (Y - 1) + (Yᴴ * Y + 1)) := by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, hY.eq, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
      module
    exact le_iff.2 (sum ▸ ((posSemidef_conjTranspose_mul_self _).add
      ((posSemidef_conjTranspose_mul_self _).add .one)).smul (by norm_num))
  obtain ⟨ε, pos, small⟩ := Matrix.exists_smul_le hT ((posSemidef_conjTranspose_mul_self X).add .one)
  have bound : Xᴴ * X + 1 ≤ ε⁻¹ • T := by
    simpa [smul_smul, pos.ne'] using smul_le_smul_of_nonneg_left small (inv_pos.2 pos).le
  exact ⟨ε⁻¹, (square hX).trans bound, (square hX.neg).trans (by simpa using bound)⟩

/-- PAPER. Convention 21.12: the minimum `‖X‖_v` exists. -/
theorem isLeast_formNorm {ι : Type} [Fintype ι] [Nonempty ι] {T X : Matrix ι ι ℝ} (hT : T.PosDef) (hX : X.IsSymm) :
    IsLeast {x : ℝ | X ≤ x • T ∧ -X ≤ x • T} (formNorm T X) := by
  classical
  have closed : IsClosed {x : ℝ | X ≤ x • T ∧ -X ≤ x • T} := by
    simp only [← normLe_iff hT hX, NormLe, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  refine closed.isLeast_csInf (exists_abs_le hT hX) ⟨0, fun x hx => ?_⟩
  have pos := hT.dotProduct_mulVec_pos (x := Pi.single (Classical.arbitrary ι) 1) (by simp)
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (((normLe_iff hT hX).2 hx).abs_le hT.posSemidef _)) pos

/-- PAPER. For a symmetric form, the norm of Convention 21.12 is the operator norm of Definition 19.4. -/
theorem formNorm_le_iff {ι : Type} [Fintype ι] [Nonempty ι] {T X : Matrix ι ι ℝ} (hT : T.PosDef) (hX : X.IsSymm)
    {ρ : ℝ} : formNorm T X ≤ ρ ↔ NormLe T X ρ :=
  ⟨((normLe_iff hT hX).2 (isLeast_formNorm hT hX).1).mono,
    fun h => (isLeast_formNorm hT hX).2 ((normLe_iff hT hX).1 h)⟩

end FormNorm

variable {δ g m j : ℕ} {F : Type} [Field F] {E : Type} [Field E] [NumberField E]

/-- PAPER. Proposition 21.13: `log n_Z = O(δ² log (δ m))`. -/
theorem log_nZ (δ m : ℕ) : Real.log (nZ δ m) = 8 * δ ^ 2 * Real.log (δ * m) := by simp [nZ]

/-- Step 5 of the proof of Proposition 21.13, for the sets `𝒩`. -/
theorem four_mul_sq_le_nZ (hδ : 2 ≤ δ) (hm : 0 < m) {ν μ : Shape δ} (hν : ν.cols ≤ 2 * m) (hμ : μ.cols ≤ 2 * m) :
    4 * max (dimV ν) (dimV μ) ^ 2 ≤ nZ δ m :=
  (four_mul_sq_le hδ hm hν hμ).trans (Nat.pow_le_pow_right (by positivity) (by omega))

variable (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)

variable {ϖ : Alpha hg m → Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) E}
  {ε : Shape δ → ℝ}

include hg in
private theorem two_le : 2 ≤ δ := Nat.le_trans (Nat.succ_le_succ hg.1) hg.2

include hg in
private theorem cols_le : (m • ω δ g).cols ≤ 2 * m := by
  simp [cols_ω hg.1 hg.2.le]
  omega

private theorem dimV_div_le (α : Alpha hg m) {x : ℝ} (hx : 0 ≤ x) :
    x * dimV α.nu / dimV (m • ω δ g) ≤ x * (2 ^ tg δ g * bE (tg δ g) α.size) := by
  rw [div_le_iff₀ (mod_cast dimV_pos _), mul_assoc]
  gcongr
  exact_mod_cast α.dimV_nu_le_bE

private theorem ssR_tensorOfTwo_eq_zero_iff [CharZero F] (α : Alpha hg m) (y : SST (m • ω δ g) → F) :
    ssR F α.R *ᵥ tensorOfTwo y y = 0 ↔ α.R.map Rat.cast *ᵥ tensorOfTwo (yM _ F *ᵥ y) (yM _ F *ᵥ y) = 0 := by
  rw [ssMap_mulVec_eq_zero_iff α.R_mem, kronecker_mulVec_tensorOfTwo]

theorem ssR_tensorOfTwo_of_odd [CharZero F] {α : Alpha hg m} (h : Odd α.size) (y : SST (m • ω δ g) → F) :
    ssR F α.R *ᵥ tensorOfTwo y y = 0 := (ssR_tensorOfTwo_eq_zero_iff hg α y).2 (α.R_mulVec_of_odd h _)

/-- Proof of 21.13, Step 1: the numbers `ε_α` of Definition 21.10 satisfy the hypothesis of Lemma 21.9. -/
theorem nucNorm_le_eps (hm : 0 < m) (hε : IsEps δ g m ε) (α : Alpha hg m) :
    nucNorm (sigmaOf ℂ α.R) * dimV α.nu / dimV (m • ω δ g) ≤ ε α.sh := by
  refine (dimV_div_le hg α (nucNorm_nonneg _)).trans (le_trans ?_ (hε _ α.mem).le)
  exact (mul_le_mul_of_nonneg_right (sigma_norms hm α).2.2 (by positivity)).trans_eq
    (by rw [epsBound, Alpha.size]; ring)

/-- PAPER. Proposition 21.13 (Filtration). -/
theorem calculus_filtration (hg : g ∈ Set.Ioo 0 δ) (hm : 1 ≤ m) {ϖ ε} (hϖ : IsProj U Alpha.R ϖ) (hε : IsEps δ g m ε) :
    (pieces U hg m ϖ ε).Valid (U.weyl (m • ω δ g)).lat ∧ ∀ α v, ((pieces U hg m ϖ ε).Z α v).card ≤ nZ δ m := by
  have hyp := (square_filtration (F := ℚ) hg m).1
  have plus (α : Alpha hg m) : Even α.size ↔ α.R.submatrix id Prod.swap = α.R :=
    ⟨α.R_swap_even, fun e => by_contra fun odd => hyp.ne_zero α <| Matrix.ext fun i j =>
      self_eq_neg.1 (congrFun₂ (e.symm.trans (α.R_swap_odd odd)) i j)⟩
  obtain ⟨valid, card⟩ := ((filtered_spaces U hyp).2 _ ϖ (nucNorm_le_eps hg hm hε) hϖ).2
    (fun α => (em _).imp α.R_swap_even α.R_swap_odd) _ plus
  exact ⟨valid, fun α v => (card α v).trans
    (four_mul_sq_le_nZ (two_le hg) hm (cols_le hg) (cols_nuOf_le hg.1 hg.2 α.1.mem))⟩

/-- Condition (iii) of Definition 19.4 in (Filtration) of Proposition 21.13, written with `R_α` at the place. -/
theorem normLe_pieces (hg : g ∈ Set.Ioo 0 δ)
    {ϖ : Alpha hg m → Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) E} (hm : 0 < m)
    (hε : IsEps δ g m ε) (α : AlphaEven hg m) (v : Place E) (u : SST α.1.nu → ℝ) :
    NormLe (ssForm (m • ω δ g) (U.T.map v)) (formOf (ssR ℝ α.1.R) u)
      (ε α.1.sh * supFun ((pieces U hg m ϖ ε).Z α v) u) :=
  ((net_spec U (decompHyp hg m) α.1 v).2.2 u).mono
    (mul_le_mul_of_nonneg_right (nucNorm_le_eps hg hm hε α.1) (supFun_nonneg ..))

/-- The components of Convention 21.12 are those of Theorem 21.2. -/
theorem comp_pieces (α : AlphaEven hg m) (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E) :
    (pieces U hg m ϖ ε).comp α X = ssComp α.1.R X := comp_filteredSym U α X

/-- Proof of 21.13, Step 2: the component at `∅` vanishes if and only if the form vanishes at the `𝗉 ⊗ 𝗉`. -/
theorem ssComp_bot_eq_zero_iff [CharZero F] (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) F) :
    ssComp (⊥ : Alpha hg m).R X = 0 ↔ ∀ y, IsFlagSS (m • ω δ g) y → y ⬝ᵥ X *ᵥ y = 0 := by
  let L := dotProductBilin F F (fun p : SST (m • ω δ g) × SST (m • ω δ g) => X p.1 p.2) ∘ₗ
    LinearMap.funLeft F F fun p => (p.1.1, p.2.1)
  have e (u) : ssComp (⊥ : Alpha hg m).R X ⬝ᵥ u = L ((⊥ : Alpha hg m).Rᵀ.map Rat.cast *ᵥ yM _ F *ᵥ u) := by
    have cast : yM (⊥ : Alpha hg m).nu F = (yM _ ℚ).map (Rat.castHom F) := by ext; simp [yM]
    rw [mulVec_mulVec, cast, ← Rat.coe_castHom, ← Matrix.map_mul]
    change (((pieceNorm Alpha.R (⊥ : Alpha hg m) : F)⁻¹ • _ ᵥ* _) ⬝ᵥ u) = _
    rw [pieceNorm_bot, Rat.cast_one, inv_one, one_smul, ← dotProduct_mulVec]
    rfl
  have h : ssComp (⊥ : Alpha hg m).R X = 0 ↔ piece F Alpha.R (⊥ : Alpha hg m) ≤ LinearMap.ker L := by
    rw [piece, ← range_yMat, ← dotProduct_eq_zero_iff]
    exact ⟨by rintro h _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact (e u).symm.trans (h u),
      fun h u => (e u).trans (h ⟨_, ⟨u, rfl⟩, rfl⟩)⟩
  have e' (y) : L (tensorOfTwo y y) = (fun Q => y Q.1) ⬝ᵥ X *ᵥ fun Q => y Q.1 := by
    refine (dotProduct_comm ..).trans ?_
    exact tensorOfTwo_dotProduct_eq (fun Q : SST _ => y Q.1) (fun Q : SST _ => y Q.1) _
  rw [h, (square_symmetry hg m).2.1, Vsq_eq_span, Submodule.span_le]
  constructor
  · rintro h _ ⟨z, γ, hγ, rfl⟩
    exact (e' _).symm.trans (h ⟨_, ⟨z, γ, hγ, rfl⟩, rfl⟩)
  · rintro h _ ⟨_, ⟨z, γ, hγ, rfl⟩, rfl⟩
    exact (e' _).trans (h _ ⟨z, γ, hγ, rfl⟩)

/-- Proof of 21.13, Step 2, over `E`. -/
private theorem mem_on_two_iff {X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E} (hX : X.IsSymm) :
    X ∈ (pieces U hg m ϖ ε).on {α | 2 ≤ α.1.size} ↔ ∀ y, IsFlagSS (m • ω δ g) y → y ⬝ᵥ X *ᵥ y = 0 := by
  rw [← ssComp_bot_eq_zero_iff hg, Filtered.mem_on, and_iff_right (Filtered.mem_space.2 fun _ => hX)]
  simp only [comp_pieces U hg]
  refine ⟨fun h => h ⊥ (by simp [show (⊥ : AlphaEven hg m).1 = ⊥ from rfl]), fun h ⟨α, k, hk⟩ hα => ?_⟩
  obtain rfl := Alpha.size_eq_zero.1 (show α.size = 0 by simp only [Set.mem_ofPred_eq] at hα; omega)
  exact h

/-- Proof of 21.13, Step 2, the last assertion. -/
private theorem isFlagSS_of_pure [CharZero F] (hm : 0 < m) {y : SST (m • ω δ g) → F} (h0 : y ≠ 0)
    (h : ∀ α : AlphaEven hg m, α ≠ ⊥ → ssR F α.1.R *ᵥ tensorOfTwo y y = 0) : IsFlagSS (m • ω δ g) y := by
  obtain ⟨z, x, hx, e⟩ := exists_eq_pow_of_mem_Vsq hg hm (fun e => h0 (yMat_injective (e.trans (mulVec_zero _).symm)))
    (tensorOfTwo_self_mem_Vsq (yMat_mulVec_mem y) fun α hα he =>
      (ssR_tensorOfTwo_eq_zero_iff hg α y).1 (h ⟨α, he⟩ fun e => hα (congrArg Subtype.val e)))
  obtain ⟨γ, hγ, -, e'⟩ := exists_eq_smul_wordVal hg hx e
  exact isFlagSS_iff.2 ⟨z, γ, hγ, e'⟩

/-- A nonzero complex flag vector is a multiple of a unit flag vector. -/
private theorem exists_smul_mem_unitFlags {ν : Shape δ} {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.PosDef) {y : SST ν → ℂ}
    (h0 : y ≠ 0) (hy : IsFlagSS ν y) : ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ unitFlags ν H := by
  have hp := hermitianProduct_pos (posDef_ssForm (ν := ν) hH) h0
  obtain ⟨z, γ, hγ, e⟩ := hy
  refine ⟨(√(hermitianProduct (ssForm ν H) y))⁻¹, by simpa [Real.sqrt_ne_zero'],
    mem_unitFlags.2 ⟨⟨_, γ, hγ, e ▸ smul_smul ..⟩, ?_⟩⟩
  simp [hermitianProduct_smul_right, Real.sq_sqrt hp.le, hp.ne']

/-- Proof of 21.13, Step 2, at a place over `ℂ`. -/
private theorem mem_on_two_iff_place {X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E} (hX : X.IsSymm)
    (v : Place E) : X ∈ (pieces U hg m ϖ ε).on {α | 2 ≤ α.1.size} ↔
      ∀ p ∈ (U.weylN (m • ω δ g)).P v, complexBilin (X.map v) p p = 0 := by
  have e : ssComp (⊥ : Alpha hg m).R X = 0 ↔ ssComp (⊥ : Alpha hg m).R (X.map (Complex.ofRealHom.comp v)) = 0 := by
    simp [ssComp_map, funext_iff, -RingHom.coe_comp]
  rw [mem_on_two_iff U hg hX, ← ssComp_bot_eq_zero_iff hg, e, ssComp_bot_eq_zero_iff hg]
  refine ⟨fun h p hp => h p (mem_unitFlags.1 hp).1, fun h y hy => ?_⟩
  obtain rfl | h0 := eq_or_ne y 0
  · simp
  obtain ⟨c, hc, hu⟩ := exists_smul_mem_unitFlags (U.pos v) h0 hy
  simpa [complexBilin_smul_smul, hc] using! h _ hu

/-- PAPER. Proposition 21.13 (Flag vectors); `𝒮²` is `C.on {α | 2 ≤ |α|}`. -/
theorem calculus_flags (hg : g ∈ Set.Ioo 0 δ) (hm : 1 ≤ m) (ϖ ε) :
    let C := pieces U hg m ϖ ε
    (∀ X ∈ C.space, (X ∈ C.on {α | 2 ≤ α.1.size} ↔ ∀ y, IsFlagSS (m • ω δ g) y → y ⬝ᵥ X *ᵥ y = 0) ∧ ∀ v : Place E,
      (X ∈ C.on {α | 2 ≤ α.1.size} ↔ ∀ p ∈ (U.weylN (m • ω δ g)).P v, complexBilin (X.map v) p p = 0)) ∧
    ∀ y : SST (m • ω δ g) → E, y ≠ 0 → (∀ α : AlphaEven hg m, α ≠ ⊥ → ssR E α.1.R *ᵥ tensorOfTwo y y = 0) →
      IsFlagSS (m • ω δ g) y :=
  ⟨fun _ hX => ⟨mem_on_two_iff U hg (hX rfl), mem_on_two_iff_place U hg (hX rfl)⟩, fun _ => isFlagSS_of_pure hg hm⟩

open Finset in
/-- Proof of 21.13, Steps 3 and 5, at a place with the metric `H`; `b` bounds the values at the pairs. -/
private theorem exists_pairs_projLow (hm : 0 < m) {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.PosDef) :
    ∃ Z : Finset ((SST (m • ω δ g) → ℂ) × (SST (m • ω δ g) → ℂ)), Z.card ≤ nZ δ m ∧
      (∀ z ∈ Z, hermitianProduct (ssForm _ H) z.1 = 1 ∧ hermitianProduct (ssForm _ H) z.2 = 1) ∧
      ∀ (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) ℝ) (b : ℝ), 0 ≤ b → (∀ z ∈ Z, ‖complexBilin X z.1 z.2‖ ≤ b) →
        NormLe (ssForm _ H) (projLow ℝ hg m X) (cLow δ * b) := by
  choose Z card unit bound using fun α : AlphaEven hg m =>
    exists_pairs α.1.R_mem hH (dotProduct_mat_sigma (square_filtration (F := ℚ) hg m).1 α.1)
  let S : Finset (AlphaEven hg m) := {α | α.1.size < eStar (tg δ g)}
  have hS : S.map (.subtype _) ⊆ univ.filter fun α : Alpha hg m => α.size < eStar (tg δ g) := fun α hα => by
    obtain ⟨β, hβ, rfl⟩ := mem_map.1 hα
    simpa [S] using hβ
  have factor_le (α : Alpha hg m) : ((Matrix.ofPairs (α.sigma ℂ)).rank * dimV α.nu / dimV (m • ω δ g) : ℝ) ≤
      (2 ^ tg δ g * bE (tg δ g) α.size ^ 2 : ℕ) := by
    rw [div_le_iff₀ (mod_cast dimV_pos _)]
    exact_mod_cast (Nat.mul_le_mul (sigma_norms hm α).1 α.dimV_nu_le_bE).trans_eq (by ring)
  refine ⟨S.biUnion Z, le_trans ?_ (card_pairs_le hg hm), fun z hz => ?_, fun X b hb h => ?_⟩
  · rw [mul_assoc, mul_comm (dimV _)]
    exact (card_biUnion_le_card_mul _ _ _ fun α _ => (card α).trans (Nat.mul_le_mul_right _
      (four_mul_sq_le (two_le hg) hm (cols_le hg) (cols_nuOf_le hg.1 hg.2 α.1.mem)))).trans
      (Nat.mul_le_mul_right _ (((card_map _).ge.trans (card_le_card hS)).trans (card_size_lt _)))
  · obtain ⟨α, -, hz⟩ := mem_biUnion.1 hz
    exact unit α z hz
  · rw [projLow, LinearMap.sum_apply]
    refine (NormLe.sum S fun α hα => bound α X b hb fun z hz => h z (mem_biUnion.2 ⟨α, hα, hz⟩)).mono ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((sum_le_sum fun α _ => factor_le α.1).trans ?_) hb
    exact_mod_cast ((sum_map S (.subtype _) fun α => 2 ^ tg δ g * bE (tg δ g) α.size ^ 2).ge.trans
      (sum_le_sum_of_subset hS)).trans sum_low_le

theorem isSymm_projLow (hg : g ∈ Set.Ioo 0 δ) (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) ℝ) :
    (projLow ℝ hg m X).IsSymm := by
  rw [projLow, LinearMap.sum_apply]
  exact Finset.sum_induction _ IsSymm (fun _ _ => .add) isSymm_zero fun α _ => isSymm_formOf Alpha.R_swap_even α.2 _

/-- PAPER. Proposition 21.13 (Projection), with the factor `cLow δ = 2^(10 δ²)`. -/
theorem calculus_projection (hg : g ∈ Set.Ioo 0 δ) (hm : 1 ≤ m) (v : Place E) :
    let T := (U.weylN (m • ω δ g)).T.map v
    ∃ Z : Finset ((SST (m • ω δ g) → ℂ) × (SST (m • ω δ g) → ℂ)), Z.card ≤ nZ δ m ∧
      (∀ z ∈ Z, hermitianProduct T z.1 = 1 ∧ hermitianProduct T z.2 = 1) ∧
      ∀ X : Matrix _ _ ℝ, X.IsSymm → formNorm T (projLow ℝ hg m X) ≤
        cLow δ * ⨆ z : Z, ‖complexBilin X z.1.1 z.1.2‖ := by
  obtain ⟨Z, card, unit, bound⟩ := exists_pairs_projLow hg hm (U.pos v)
  rw [← U.weylN_T_map] at unit bound
  refine ⟨Z, card, unit, fun X _ => (formNorm_le_iff ((U.weylN _).totPos v) (isSymm_projLow hg X)).2 (bound X _ ?_ ?_)⟩
  · exact Real.iSup_nonneg fun _ => norm_nonneg _
  · exact fun z hz => le_ciSup (f := fun z : Z => ‖complexBilin X z.1.1 z.1.2‖) (Finite.bddAbove_range _) ⟨z, hz⟩

/-- (20.3) with Theorem 21.2 (b), as Section 22 uses it. -/
theorem smul_ssR_mem (α : AlphaEven hg m) {y : SST (m • ω δ g) → E} {a a' : E}
    (ha : a • y ∈ (U.weyl (m • ω δ g)).lat.carrierModule) (ha' : a' • y ∈ (U.weyl (m • ω δ g)).lat.carrierModule)
    (h : ∀ β : AlphaEven hg m, α < β → ssR E β.1.R *ᵥ tensorOfTwo y y = 0) :
    (a * a') • ssR E α.1.R *ᵥ tensorOfTwo y y ∈ (U.weyl α.1.nu).lat.carrierModule := by
  have e : tensorOfTwo (a • y) (a' • y) = (a * a') • tensorOfTwo y y := funext fun _ => mul_mul_mul_comm ..
  rw [← mulVec_smul]
  exact ssR_mulVec_mem U (decompHyp hg m) α.1 ⟨e ▸ mem_tensorBy ha ha',
    Submodule.smul_mem _ _ (mem_ssFil.2
    fun β hβ => (Nat.even_or_odd β.size).elim (fun he => h ⟨β, he⟩ hβ) (ssR_tensorOfTwo_of_odd hg · y))⟩

/-- PAPER. Theorem 21.2 (c). The hypothesis `y ∈ V_m(E)` follows from `y ⊗ y ∈ V_(2m)(E)`. -/
theorem exists_line_eq (hg : g ∈ Set.Ioo 0 δ) (hm : 0 < m) (U : HermitianLattice E (Fin δ)) [U.Full]
    {y : Tab (m • ω δ g) → E} (h0 : y ≠ 0) (h : tensorOfTwo y y ∈ Vsq (m • ω δ g) E) :
    ∃ (W : U.Saturated) (z : E) (w : IndexSubset δ g → E), moduleRank W.1 = g ∧ w ≠ 0 ∧
      w ∈ Submodule.span E (exteriorPowerModule g W.1 : Set (IndexSubset δ g → E)) ∧
        (∀ A, y (powEquiv hg m A) = z * ∏ i, w (A i)) ∧
      (weylLattice (m • ω δ g) U).intersection (.span E {y}) = wordMod (m • ω δ g).len fun _ => W.1 := by
  obtain ⟨z, x, hx, e⟩ := exists_eq_pow_of_mem_Vsq hg hm h0 h
  obtain ⟨γ, hγ, hc, hy⟩ := exists_eq_smul_wordVal hg hx e
  have hW := U.span_saturatedCut (Submodule.span E (Set.range x))
  refine ⟨U.saturatedCut (Submodule.span E (Set.range x)), z, wedge x, ?_, fun hw => h0 ?_,
    (span_exteriorPowerModule _).ge (Submodule.subset_span ⟨x, fun i => hW.ge (Submodule.subset_span ⟨i, rfl⟩), rfl⟩),
    e, ?_⟩
  · exact (HermitianLattice.rk_saturatedCut _).trans ((finrank_span_eq_card hx).trans (Fintype.card_fin g))
  · exact funext ((powEquiv hg m).forall_congr_right.1 fun A => by simp [e, hw, hm.ne'])
  · change ((weylLattice (m • ω δ g) U).line y).1 = flagLine _ fun _ => U.saturatedCut (.span E (Set.range x))
    rw [flagLine_const_eq_line hg.2.le m hγ (by simpa only [hc] using hW), hy, HermitianLattice.line,
      HermitianLattice.line, Submodule.span_singleton_smul_eq (IsUnit.mk0 z (by rintro rfl; simp [hy] at h0))]

/-! ## Proposition 21.13 (Even number of columns)

The assertions on `Σ ⊆ Σ' ⊗ Σ'` hold for any shapes `μ = 2ν`. -/

section Even

variable [CharZero F] {H : Matrix (Fin δ) (Fin δ) ℝ} {ν μ : Shape δ} (h : μ = ν + ν)

private theorem ssForm_eq_mul {R : Type} [CommRing R] (G : Matrix (Fin δ) (Fin δ) R) :
    ssForm ν G = ssForm ν 1 * ssMat ν G := by
  simpa [ssMat_one] using ssForm_conj (ν := ν) 1 1 G

private theorem ssForm_one_cast : ssForm ν (1 : Matrix (Fin δ) (Fin δ) F) = (ssForm ν 1).map (Rat.castHom F) := by
  rw [← ssForm_map, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem isUnit_ssForm_one : IsUnit (ssForm ν (1 : Matrix (Fin δ) (Fin δ) F)) :=
  ssForm_one_cast (F := F) ▸ ((isUnit_iff_isUnit_det _).2 isUnit_det_ssForm_one).map (Rat.castHom F).mapMatrix

private theorem inc_transpose_mul_one :
    ((sqIncl h).map Int.cast)ᵀ * (ssForm ν 1 ⊗ₖ ssForm ν 1) = ssForm μ 1 * ssMap (sqProj h) := by
  have e := yM_mul_ssMap (sqProj_mem h)
  subst h
  have e' : pr (ν + ν) * yM (ν + ν) ℚ = yM (ν + ν) ℚ := projOf_mul_eq_iff.2 yMat_mulVec_mem
  simp only [ssForm, wordMat_one, Matrix.mul_one]
  rw [Matrix.mul_assoc, e, sqProj_eq, mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kroneckerMap_transpose,
    ← transpose_mul, ← pr_transpose, ← transpose_submatrix, ← transpose_mul]
  exact congrArg (·ᵀ * _) (kronecker_mul_ssAdd.trans (congrArg (submatrix · _ id) e'.symm))

/-- PAPER. Convention 21.12: `R'_∅` is orthogonal for the metric that any form `G` on `F^δ` induces: `T' ⊗ T'` pairs `Σ`
with `x` and with `R'_∅ x` alike. -/
theorem incl_transpose_mul (h : μ = ν + ν) (G : Matrix (Fin δ) (Fin δ) F) :
    ((sqIncl h).map Int.cast)ᵀ * (ssForm ν G ⊗ₖ ssForm ν G) = ssForm μ G * ssR F (sqProj h) := by
  have e := congrArg (·.map (Rat.castHom F)) (inc_transpose_mul_one h)
  simp only [Matrix.map_mul, ← ssForm_one_cast] at e
  rw [ssForm_eq_mul G, ssForm_eq_mul G, mul_kronecker_mul, Matrix.mul_assoc, ← ssMap_mul_ssMat (sqProj_mem h),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine congrArg (· * _) (.trans ?_ e)
  rw [ssForm_one_cast]
  congr 1 <;> ext <;> simp

/-- Proof of 21.13, Step 4: the metric of `Σ` is the induced one. -/
theorem ssForm_eq_incl {R : Type} [CommRing R] (G : Matrix (Fin δ) (Fin δ) R) :
    ssForm μ G = ((sqIncl h).map Int.cast)ᵀ * (ssForm ν G ⊗ₖ ssForm ν G) * (sqIncl h).map Int.cast := by
  subst h
  exact ssForm_add G

theorem incl_mulVec_ssVal {R : Type} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) :
    (sqIncl h).map Int.cast *ᵥ ssVal μ γ = tensorOfTwo (ssVal ν γ) (ssVal ν γ) := by
  subst h
  exact ssAdd_mulVec_ssVal γ

/-- Proof of 21.13, Step 4: the map `Σ → Σ' ⊗ Σ'` of Convention 21.12 is an inclusion. -/
theorem incl_injective {F : Type} [Field F] : Function.Injective ((sqIncl h).map (Int.cast : ℤ → F)).mulVec := by
  subst h
  exact ssAdd_injective

/-- Proof of 21.13, Step 4: `Σ = (Σ' ⊗ Σ') ∩ Σ_E`, a saturated submodule. -/
theorem mem_weyl_iff_incl {x : SST μ → E} : x ∈ (U.weyl μ).lat.carrierModule ↔
    (sqIncl h).map Int.cast *ᵥ x ∈ tensorSpan (U.weyl ν).lat.carrierModule (U.weyl ν).lat.carrierModule := by
  subst h
  exact iff_of_eq (congrArg (x ∈ ·) (U.comapMat_ssAdd ν ν).symm)

/-- Proof of 21.13, Step 4: `Σ` consists of symmetric tensors. -/
theorem incl_swap : (sqIncl h).submatrix Prod.swap id = sqIncl h := by
  refine ratM_injective (toLin'.injective (LinearMap.ext_on_range span_ssVal fun γ => ?_))
  have e := incl_mulVec_ssVal h γ
  generalize sqIncl h = B at e ⊢
  exact funext fun p => (congrFun e p.swap).trans ((mul_comm ..).trans (congrFun e p).symm)

private theorem incl_mulVec_swap {R : Type} [CommRing R] (x : SST μ → R) :
    ((sqIncl h).map Int.cast *ᵥ x) ∘ Prod.swap = (sqIncl h).map Int.cast *ᵥ x := by
  have symmetric := incl_swap h
  generalize sqIncl h = B at symmetric ⊢
  exact congrArg (fun B => map B Int.cast *ᵥ x) symmetric

/-- Proof of 21.13, Step 4: `P_v = {𝗉' ⊗ 𝗉' : 𝗉' ∈ P'_v}`; every `𝗉' ⊗ 𝗉'` lies in `Σ` by
`IsFlagSS.exists_incl`. -/
theorem mem_unitFlags_iff_incl (hH : H.PosDef) {p : SST μ → ℂ} :
    p ∈ unitFlags μ H ↔ ∃ p' ∈ unitFlags ν H, (sqIncl h).map Int.cast *ᵥ p = tensorOfTwo p' p' := by
  subst h
  exact mem_unitFlags_add_self_iff hH

/-- Proof of 21.13, Step 4: the square of a flag vector of `Σ'` is a flag vector of `Σ`. -/
theorem IsFlagSS.exists_incl {F : Type} [Field F] {y' : SST ν → F} (hy : IsFlagSS ν y') :
    ∃ y, IsFlagSS μ y ∧ (sqIncl h).map Int.cast *ᵥ y = tensorOfTwo y' y' := by
  obtain ⟨z, γ, hγ, rfl⟩ := hy
  refine ⟨_, ⟨z * z, γ, hγ, rfl⟩, ?_⟩
  rw [mulVec_smul, incl_mulVec_ssVal]
  exact funext fun _ => mul_mul_mul_comm ..

/-- PAPER. Convention 21.12: `R'_∅` is the identity on `Σ_E`. -/
theorem ssR_projSq_mul_incl (h : μ = ν + ν) : ssR F (sqProj h) * (sqIncl h).map (Int.cast : ℤ → F) = 1 :=
  isUnit_ssForm_one.mul_left_cancel <| by
    rw [← Matrix.mul_assoc, ← incl_transpose_mul, ← ssForm_eq_incl, mul_one]

private theorem sigmaOf_prj {μ' : Shape δ} (h' : μ' = ν + ν) :
    sigmaOf ℂ (sqProj h) = sigmaOf ℂ (sqProj h') := by
  subst h h'
  rfl

include hg in
/-- Proof of 21.13, Step 4: `‖σ_∅‖₁ ≤ 𝖻_0 = 1`, by Proposition 21.7; `R'_∅` is `R_∅` with `j` in place of `m`. -/
private theorem nucNorm_prj_le (hj : 0 < j) :
    nucNorm (sigmaOf ℂ (sqProj (two_mul_smul j (ω δ g)))) ≤ 1 := by
  rw [sigmaOf_prj _ (Alpha.nu_bot_eq_add (hg := hg)), ← R_bot]
  exact (sigma_norms hj (⊥ : Alpha hg j)).2.2.trans_eq (by simp [bE])

include hg in
/-- Proof of 21.13, Step 4: `dim V_(2j) ≤ 2^t dim V_j` by Lemma 21.6 (c) for `α = ∅`, as `dim 𝖷_∅ = 1`. -/
private theorem dimV_two_mul_le : dimV ((2 * j) • ω δ g) ≤ 2 ^ tg δ g * dimV (j • ω δ g) := by
  have one (n) : Module.finrank ℚ (VW n (0 : Shape δ).len ℚ) = 1 :=
    (finrank_VW_len (by simp)).trans ((congrArg dimV (Shape.ext fun _ => by simp)).trans
      ((dimV_eq_card 0).trans Fintype.card_unique))
  have empty : Module.finrank ℂ (Xsp g (δ - g) (⊥ : Alpha hg j).sh) = 1 := by
    rw [Alpha.sh_bot, finrank_Xsp, one, one]
  have bound := (chart_dim (⊥ : Alpha hg j)).1
  rwa [empty, mul_one, Alpha.nu_bot] at bound

/-- Proof of 21.13, Step 4: `ι_0(u)(𝗉', 𝗉') = u(𝗉' ⊗ 𝗉')`. -/
theorem iota0_apply (u y : SST ((2 * j) • ω δ g) → F) {y' : SST (j • ω δ g) → F}
    (h : (incl δ g j).map Int.cast *ᵥ y = tensorOfTwo y' y') : y' ⬝ᵥ iota0 F δ g j u *ᵥ y' = u ⬝ᵥ y := by
  rw [iota0, formOf_apply, ← h, mulVec_mulVec, ssR_projSq_mul_incl, one_mulVec]

/-- Proof of 21.13, Step 4: `ι_0` is injective, as `R'_∅` is the identity on `V_(2j)`. -/
theorem iota0_injective : Function.Injective (iota0 F δ g j) := fun u w h => by
  have e : u ᵥ* ssR F (projSq δ g j) = w ᵥ* ssR F (projSq δ g j) := funext fun p => congrFun₂ h p.1 p.2
  simpa [ssR_projSq_mul_incl] using congrArg (· ᵥ* (incl δ g j).map Int.cast) e

theorem isSymm_iota0 (u : SST ((2 * j) • ω δ g) → F) : (iota0 F δ g j u).IsSymm := by
  have e : (ssR F (projSq δ g j)).submatrix id Prod.swap = ssR F (projSq δ g j) := by
    have := (isUnit_ssForm_one (ν := (2 * j) • ω δ g) (F := F)).invertible
    refine mul_right_injective_of_invertible (ssForm _ 1) ?_
    change (ssForm _ 1 * ssR F (projSq δ g j)).submatrix id Prod.swap = ssForm _ 1 * ssR F (projSq δ g j)
    rw [← incl_transpose_mul, ← submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _)]
    exact congrArg₂ _ (congrArg (fun A => (Matrix.map A Int.cast)ᵀ) (incl_swap (two_mul_smul j _)))
      (Matrix.ext fun _ _ => mul_comm ..)
  exact .ext fun a b => (congrArg (fun A => (u ᵥ* A) (a, b)) e :)

/-- Proof of 21.13, Step 4: the first inequality of (21.3). -/
private theorem supFun_le_of_normLe (hH : H.PosDef) (u : SST ((2 * j) • ω δ g) → ℝ) {ρ : ℝ}
    (h : NormLe (ssForm (j • ω δ g) H) (iota0 ℝ δ g j u) ρ) : supFun (unitFlags ((2 * j) • ω δ g) H) u ≤ ρ := by
  have hT := posDef_ssForm (ν := j • ω δ g) hH
  have complex_bound (p') :
      ‖complexBilin (iota0 ℝ δ g j u) p' p'‖ ≤ ρ * hermitianProduct (ssForm (j • ω δ g) H) p' := by
    obtain ⟨h₁, h₂⟩ := (normLe_iff hT (isSymm_iota0 u)).1 h
    exact (norm_complexBilin_le p' h₁ h₂).trans_eq (hermitianProduct_smul ..)
  have hρ : 0 ≤ ρ := by
    have := hT.dotProduct_mulVec_pos (x := Pi.single (ssTop _) 1) (by simp)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.abs_le hT.posSemidef _)) this
  refine supFun_le hρ fun p hp => ?_
  obtain ⟨p', hp', e⟩ := (mem_unitFlags_iff_incl _ hH).1 hp
  have e' := iota0_apply (Complex.ofRealHom ∘ u) p e
  rw [iota0, show ssR ℂ (projSq δ g j) = (ssR ℝ (projSq δ g j)).map Complex.ofRealHom by ext; simp, ← formOf_map] at e'
  exact (congrArg norm e').ge.trans ((complex_bound p').trans_eq (by rw [(mem_unitFlags.1 hp').2, mul_one]))

include hg in
/-- Proof of 21.13, Step 4: the second inequality of (21.3). -/
private theorem exists_net_iota0 (hj : 0 < j) (hH : H.PosDef) :
    ∃ Z : Finset (SST ((2 * j) • ω δ g) → ℂ), ↑Z ⊆ unitFlags ((2 * j) • ω δ g) H ∧ Z.card ≤ nZ δ (2 * j) ∧
      ∀ u, NormLe (ssForm (j • ω δ g) H) (iota0 ℝ δ g j u) (2 ^ tg δ g * supFun Z u) := by
  obtain ⟨Z, hZ, hc, hn⟩ := exists_net (sqProj_mem (two_mul_smul j (ω δ g))) hH
  refine ⟨Z, hZ, hc.trans ?_, fun u => (hn u).mono (mul_le_mul_of_nonneg_right ?_ (supFun_nonneg _ _))⟩
  · refine four_mul_sq_le_nZ (by have := hg.1; have := hg.2; omega) (by omega) ?_ ?_ <;>
      simp only [cols_smul, cols_ω hg.1 hg.2.le] <;> omega
  · rw [div_le_iff₀ (Nat.cast_pos.2 (dimV_pos _))]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (nucNorm_prj_le hg hj)).trans (mod_cast dimV_two_mul_le hg)

/-- PAPER. Proposition 21.13 (Even number of columns), with (21.3). The matrix `A` is the inclusion `Σ ⊆ Σ' ⊗ Σ'`, for
the induced metric; `y` is `𝗉' ⊗ 𝗉'` as an element of `Σ_E`. -/
theorem calculus_squares (hg : g ∈ Set.Ioo 0 δ) (hj : 1 ≤ j) :
    let L := U.weylN ((2 * j) • ω δ g)
    let L' := U.weylN (j • ω δ g)
    let A := (incl δ g j).map (Int.cast : ℤ → E)
    (Function.Injective A.mulVec ∧ L.T = Aᵀ * (L'.T ⊗ₖ L'.T) * A ∧
      (∀ x, x ∈ L.carrierModule ↔ A *ᵥ x ∈ tensorSpan L'.carrierModule L'.carrierModule) ∧ ∀ x,
        (A *ᵥ x) ∘ Prod.swap = A *ᵥ x) ∧
    (∀ v, ((incl δ g j).map Int.cast).mulVec '' L.P v = (fun p' => tensorOfTwo p' p') '' L'.P v) ∧
    (∀ y', IsFlagSS (j • ω δ g) y' → ∃ y, A *ᵥ y = tensorOfTwo y' y' ∧ ∀ u, y' ⬝ᵥ iota0 E δ g j u *ᵥ y' = u ⬝ᵥ y) ∧
    ∀ v : Place E, ∃ Z : Finset (SST ((2 * j) • ω δ g) → ℂ), ↑Z ⊆ L.P v ∧ Z.card ≤ nZ δ (2 * j) ∧ ∀ u,
      supFun (L.P v) u ≤ formNorm (L'.T.map v) (iota0 ℝ δ g j u) ∧
        formNorm (L'.T.map v) (iota0 ℝ δ g j u) ≤ 2 ^ tg δ g * supFun Z u := by
  have two := two_mul_smul j (ω δ g)
  refine ⟨⟨incl_injective _, ssForm_eq_incl _ _, fun _ => mem_weyl_iff_incl U two, fun x => ?_⟩, fun v => ?_,
    fun _ flag => (IsFlagSS.exists_incl two flag).imp fun y h => ⟨h.2, fun u => iota0_apply u y h.2⟩, fun v => ?_⟩
  · exact incl_mulVec_swap two x
  · have square {p} := mem_unitFlags_iff_incl two (U.pos v) (p := p)
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (square.1 hp).imp fun _ h => ⟨h.1, h.2.symm⟩
    · rintro ⟨p', hp', rfl⟩
      obtain ⟨p, -, e⟩ := IsFlagSS.exists_incl two (mem_unitFlags.1 hp').1
      exact ⟨p, square.2 ⟨p', hp', e⟩, e⟩
  · obtain ⟨Z, sub, card, bound⟩ := exists_net_iota0 hg hj (U.pos v)
    have norm (u) {ρ} := formNorm_le_iff (posDef_ssForm (U.pos v)) (isSymm_iota0 (δ := δ) (g := g) (j := j) u) (ρ := ρ)
    rw [U.weylN_T_map]
    exact ⟨Z, sub, card, fun u => ⟨supFun_le_of_normLe (U.pos v) u ((norm u).1 le_rfl), (norm u).2 (bound u)⟩⟩

end Even

end QL.Square
