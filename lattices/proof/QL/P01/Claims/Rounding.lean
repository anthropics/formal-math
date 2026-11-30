/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Round.Rounding
public import QL.P01.Data.Input.Bits
import QL.Lattice.Smoothing.Smooth
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Positive.Sup

/-! # The text of Sections 17.2, 17.3 and 19: majorized forms, Gaussian masses, randomized rounding -/

public section

namespace QL.Text

open Matrix Real Alg
open scoped MatrixOrder

variable {k : ℕ}

/-! ## Section 17 -/

/-- The lattice `𝓞^r` with the metric `∑ x_i²`. -/
private noncomputable def unitData (k r : ℕ) : LatData (EN k) (Fin r) := .free 1 fun v => by simpa using PosDef.one

private theorem mem_unitData {r : ℕ} {x : Fin r → EN k} :
    x ∈ (unitData k r).lat.carrierModule ↔ ∀ i, IsIntegral ℤ (x i) :=
  HermitianLattice.mem_free

private theorem exists_isMajorized_le_bits (n : ℕ) :
    ∃ G, (NLat.sphere (unitData k 1)).IsMajorized ⟨1, G, 2⟩ ∧ n ≤ bits G := by
  let t : ℚ := 1 + ((2 ^ n : ℕ) : ℚ)⁻¹
  have inv_le : ((2 ^ n : ℕ) : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (mod_cast Nat.one_le_two_pow)
  have integral : (NLat.sphere (unitData k 1)).IsIntegralForm 1 :=
    HermitianLattice.isIntegralForm_iff.2 ⟨(unitData k 1).pos, fun x hx y hy => by
      simpa [dotProduct] using (mem_unitData.1 hx 0).mul (mem_unitData.1 hy 0)⟩
  have majorized := NLat.IsMajorized.ofForm integral (x := 1) (s := t) (fun v => (one_smul ..).ge)
    (by simp [t]) (by positivity)
  refine ⟨(t : EN k) • 1, ⟨majorized.toTraceCond.mono (fun _ => le_rfl) (by simp only [MForm.ofForm, t]; linarith),
    integral⟩, ?_⟩
  have entry : coord (((t : EN k) • (1 : Matrix (Fin 1) (Fin 1) (EN k))) 0 0) ⟨0, by positivity⟩ = t := by
    simp [coord_eq_tr, thetaSq, ← Rat.smul_one_eq_cast, tr_one]
  have den : t.den = 2 ^ n := by
    rw [show t = (1 : ℤ) + ((2 ^ n : ℕ) : ℚ)⁻¹ by simp [t], Rat.intCast_add_den,
      Rat.inv_natCast_den_of_pos (by positivity)]
  refine le_trans ?_ (bits_entry_le _ 0 0)
  refine le_trans ?_ (bits_apply_le (coord _) ⟨0, by positivity⟩)
  rw [entry, bits_rat, den, Nat.size_pow]
  omega

/-- PAPER. Section 17.2, first sentence: the bit length of `G` is not bounded in terms of the logarithm of the bound,
not even on a fixed lattice. -/
theorem bits_unbounded : ∃ (S : NLat (EN k) (Fin 1)) (s : ℚ), ∀ n : ℕ, ∃ c, S.IsMajorized c ∧ c.s = s ∧ n ≤ bits c.G :=
  ⟨_, 2, fun n => have ⟨_, majorized, long⟩ := exists_isMajorized_le_bits n; ⟨_, majorized, rfl, long⟩⟩

/-- PAPER. After Definition 17.7: `2 deg ℓ ≤ log |𝔥|_𝔤` for every line `ℓ` and every integral form `𝔥`. -/
theorem two_mul_deg_le_log_opNorm {r : ℚ} (hr : 0 < r) (t : EN k) {F : Matrix (Fin 2) (Fin 2) (EN k)}
    (hF : (RankTwo.plane hr t).IsIntegralForm F) (l : (RankTwo.plane hr t).Saturated) (line : moduleRank l.1 = 1) :
    2 * (RankTwo.plane hr t).metric.degree l.1 ≤ log ((RankTwo.plane hr t).formOperatorNorm F) := by
  have slope := (HermitianLattice.mu_le_muMax _ l.2.le
    (moduleRank_eq_zero_iff.not.1 (line ▸ one_ne_zero))).trans hF.muMax_le
  rw [EReal.coe_le_coe_iff, Metric.submoduleSlope, line, Nat.cast_one, div_one] at slope
  linarith

/-! ## Section 19.1: the lattice `(L^∨, S⁻¹)`, as the lattice `X` with a basis `b` whose Gram matrix is `S⁻¹` -/

section Dual

open Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {r : ℕ} {b : Fin r → F}
  {X : Submodule ℤ F} {S : Matrix (Fin r) (Fin r) ℝ}

/-- PAPER. Section 19.1: `(L^∨, S⁻¹)` has the dual `(L, S)` and the determinant `(det S)^(-1/2)`. -/
theorem dual_inv (hS : S.PosDef) (hb : IsBasis b X) (gram_eq : gram ℝ b = S⁻¹) :
    IsBasis (dualFamily b) (dual X) ∧ gram ℝ (dualFamily b) = S ∧ covolume X = S.det ^ (-1 / 2 : ℝ) := by
  refine ⟨hb.dual, by rw [gram_dualFamily hb.indep, gram_eq, nonsing_inv_nonsing_inv _ hS.isUnit_det], ?_⟩
  have square : covolume X ^ 2 = S.det⁻¹ := by
    rw [← hb.spannedLattice_eq, spannedLattice, covol_sq_span hb.indep, gram_eq, det_nonsing_inv, Ring.inverse_eq_inv']
  rw [neg_div, rpow_neg hS.det_pos.le, ← sqrt_eq_rpow, ← sqrt_inv, ← square, sqrt_sq hb.isLat.covol_pos.le]

/-- PAPER. Section 19.1: `ρ_S(L ∖ 0) ≤ ε` means that the smoothing parameter `η_ε` of `(L^∨, S⁻¹)` is at most `1`. -/
theorem formMass_sub_one_le_iff (hS : S.PosDef) (hb : IsBasis b X) (gram_eq : gram ℝ b = S⁻¹) {ε : ℝ} (hε : 0 < ε) :
    formMass S 0 - 1 ≤ ε ↔ smoothingParameter ε X ≤ 1 := by
  rw [← flatness_le_iff hb.isLat one_pos hε, flatness_eq, gaussianMass_diff_zero hb.isLat.isLat_dual (by norm_num),
    IsBasis.gaussianMass_dual_eq_formMass hb one_pos]
  simp [gramWidth, gram_eq, nonsing_inv_nonsing_inv _ hS.isUnit_det]

end Dual

/-! ## Sections 19.2 and 19.3 -/

/-- PAPER. (19.2), the inequality. -/
theorem le_Theta0_sq {N mZ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) : 2 ^ 6 * N ^ 2 * log (20 * N * mZ) ≤ Theta0 N mZ ^ 2 :=
  Theta0_sq_ge hN hm

section Rounding

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] {S : NLat (EN k) ι}
  {lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k)} {A : Matrix κ κ (EN k)} {ε m : ℝ}

omit [Nonempty ι] in
/-- PAPER. Section 14.2, randomized rounding, and Section 17.1, first paragraph: with probability at least `3/4` the
error of a sample is at most `Θ₀(N, m) exp(Ω/2)` at `m` given points of each norming set. -/
theorem le_pr_points [Enumeration ι] {a : MForm (EN k) ι} (h : S.IsMajorized a) {Z : Place (EN k) → Finset (ι → ℂ)}
    (hZ : ∀ v, ↑(Z v) ⊆ S.P v) (hm : 1 ≤ m) (card : ∀ v, ((Z v).card : ℝ) ≤ m) (c : ι → EN k) :
    3 / 4 ≤ (S.roundInst a c).law.prob {y | ∀ v, ∀ z ∈ Z v,
      ‖complexValue (atPlace v (S.ofCoords y - c)) z‖ ≤ Theta0 (2 ^ k) m * exp (a.logBound / 2)} := by
  rw [exp_half, h.exp_logBound]
  have complement {small} (large : (S.roundInst a c).law.prob smallᶜ ≤ 1 / 4) :
      3 / 4 ≤ (S.roundInst a c).law.prob small := by
    linarith [(S.roundInst a c).law.pr_add_pr_compl small]
  exact complement (h.pr_law_points hZ hm card c)

/-- A large multiple of a nonzero `𝓞`-valued functional does not pass the test of Proposition 19.3. -/
private theorem exists_not_rounded (h : S.RoundingData lift A ε m) (ρ : ℚ) (c : ι → EN k) :
    ∃ χ ∈ dualModule S.carrierModule, ¬S.Rounded lift A ρ c χ := by
  have := S.full
  obtain ⟨u, hu, u_ne⟩ := (Submodule.ne_bot_iff _).1
    (moduleRank_eq_zero_iff.not.1 (S.toHermitianLattice.dual.rk_eq_card.trans_ne Fintype.card_ne_zero))
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  obtain ⟨x, hx⟩ : ∃ x, quad ((lift u).map v) x ≠ 0 := by
    by_contra! zero
    have symm := (h.symm u).map v
    have vanish := (le_of_quad symm isSymm_zero fun x => (zero x).trans_le (by simp [quad_apply])).antisymm
      (le_of_quad isSymm_zero symm fun x => (zero x).ge.trans' (by simp [quad_apply]))
    exact u_ne (h.inj ((Matrix.map_injective v.injective (vanish.trans (Matrix.map_zero _ (map_zero v)).symm)).trans
      (map_zero lift).symm))
  by_contra! all
  have bound (n : ℕ) : |n * quad ((lift u).map v) x - quad ((lift c).map v) x| ≤ quad (((ρ : EN k) • A).map v) x := by
    obtain ⟨upper, lower⟩ := (all _ (nsmul_mem hu n)).le
    have value : quad ((lift (n • u - c)).map v) x = n * quad ((lift u).map v) x - quad ((lift c).map v) x := by
      simp [quad_apply, Matrix.map_sub, ← Nat.cast_smul_eq_nsmul (EN k), Matrix.map_smul_ringHom, sub_mulVec,
        smul_mulVec]
    have opposite := quad_mono (lower v) x
    rw [Matrix.map_neg _ (map_neg v), map_neg, Pi.neg_apply] at opposite
    exact value ▸ abs_le.2 ⟨by linarith, quad_mono (upper v) x⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((quad (((ρ : EN k) • A).map v) x + |quad ((lift c).map v) x|) /
    |quad ((lift u).map v) x|)
  rw [div_lt_iff₀ (abs_pos.2 hx), ← Nat.abs_cast n, ← abs_mul] at hn
  linarith [bound n, abs_sub_abs_le_abs_sub (n * quad ((lift u).map v) x) (quad ((lift c).map v) x)]

omit [Nonempty ι] in
/-- PAPER. The text after Proposition 19.3: the distribution of the output need not be a discrete Gaussian. It never is,
as some `χ ∈ Σ^∨` is never returned and has positive probability under every discrete Gaussian on `Σ^∨`. -/
theorem exists_not_out_rounding [Nonempty ι] [Enumeration ι] [Enc ι] [DecidableEq κ] [Enumeration κ] [Enc κ]
    (h : S.RoundingData lift A ε m) (a : MForm (EN k) ι) (ρ : ℚ) (c : ι → EN k) :
    ∃ χ : dualModule S.carrierModule, ¬(S.rounding a lift A ρ c).Out ⊤ χ ∧
      ∀ (G : Metric (EN k) ι) (center : Place (EN k) → ι → ℝ), 0 < (dualModLaw S.carrierModule G center).real χ := by
  obtain ⟨χ, mem, fails⟩ := exists_not_rounded h ρ c
  have := S.full
  refine ⟨⟨χ, mem⟩, mt (S.rounding_sure a lift A ρ c h.symm h.pos.isSymm χ) fails, fun G center => ?_⟩
  have summable := gaussSummable_dualSq S.toHermitianLattice G center
  rw [dualModLaw, gaussianLaw_real summable]
  exact div_pos (exp_pos _) (gaussianSum_pos summable)

end Rounding

/-- All forms on `𝓞²`, filtered by the rows of their matrices: `ι_0(u)` has the rows `u / 2, 0` and `ϑ_0(u)` the rows
`u, u`; `ι_1(u)` has the rows `0, u`. -/
private noncomputable def byRows (k : ℕ) : Filtered (EN k) (Fin 2) (Fin 2) fun _ => Fin 2 where
  symm := false
  L _ := .sphere (unitData k 2)
  lift α := vecMulVecBilin (EN k) (EN k) (![![2⁻¹, 0], ![0, 1]] α)
  theta α := vecMulVecBilin (EN k) (EN k) (![![1, 1], ![0, 2]] α)
  compMat α := of fun p j => if p = (α, j) then ![2, 1] α else 0
  ε _ := 2
  Z _ _ := {Pi.single 0 1, Pi.single 1 1}

private theorem comp_byRows (α : Fin 2) (F : Matrix (Fin 2) (Fin 2) (EN k)) (j) :
    (byRows k).comp α F j = ![2, 1] α * F α j := by
  simp [Filtered.comp, byRows, vecMul, dotProduct, mul_comm, Function.uncurry]

private theorem lift_byRows (α u i j) : (byRows k).lift α u i j = ![![2⁻¹, 0], ![0, 1]] α i * u j := rfl

private theorem theta_byRows (α u i j) : (byRows k).theta α u i j = ![![1, 1], ![0, 2]] α i * u j := rfl

/-- Condition (iii) of Definition 19.4 for the form `(a ⬝ x) (u ⬝ y)`, where `|a ⬝ x| ≤ ‖x‖`. -/
private theorem normLe_vecMulVec {a u : Fin 2 → ℝ} (ha : a ⬝ᵥ a ≤ 1) :
    NormLe 1 (vecMulVec a u) (2 * supFun (({Pi.single 0 1, Pi.single 1 1} : Finset (Fin 2 → ℂ)) : Set _) u) := by
  intro x y
  set s := supFun _ u
  have coordinate (i) : |u i| ≤ s := by
    have mem : Pi.single i 1 ∈ ({Pi.single 0 1, Pi.single 1 1} : Finset (Fin 2 → ℂ)) := by fin_cases i <;> simp
    simpa [complexValue_apply, s] using le_supFun (Finset.finite_toSet _).isCompact u (Finset.mem_coe.2 mem)
  have s_nonneg := (abs_nonneg _).trans (coordinate 0)
  have left : |x ⬝ᵥ a| ≤ √(x ⬝ᵥ x) := abs_le_sqrt (by
    simp only [dotProduct, Fin.sum_univ_two] at ha ⊢
    nlinarith [sq_nonneg (x 0 * a 1 - x 1 * a 0), mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
  have entry (i) : |y i| ≤ √(y ⬝ᵥ y) := abs_le_sqrt (by
    fin_cases i <;> simp [dotProduct, sq, mul_self_nonneg])
  have right : |u ⬝ᵥ y| ≤ 2 * s * √(y ⬝ᵥ y) :=
    calc |u ⬝ᵥ y| ≤ ∑ i, |u i| * |y i| := by simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => u i * y i) .univ
      _ ≤ ∑ _ : Fin 2, s * √(y ⬝ᵥ y) := by gcongr with i; exacts [coordinate i, entry i]
      _ = _ := by simp [mul_assoc]
  rw [bilin_apply, vecMulVec_mulVec, quad_one, quad_one, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, abs_mul,
    mul_right_comm]
  gcongr

private theorem valid_byRows : (byRows k).Valid (unitData k 2).lat where
  nonempty _ := inferInstance
  comp_total u α := by
    ext j
    rw [comp_byRows]
    fin_cases α <;> simp [Filtered.total, lift_byRows]
  range_total := by
    refine eq_top_iff.2 (fun F _ => ⟨fun α => (byRows k).comp α F, ?_⟩) |>.trans (eq_top_iff.2 fun _ _ => nofun).symm
    ext i j
    fin_cases i <;> simp [Filtered.total, lift_byRows, comp_byRows]
  theta_inj α u w e := by
    ext j
    have row := congrFun₂ e 1 j
    fin_cases α <;> simpa [theta_byRows] using row
  ε_pos _ := two_pos
  theta_val α χ hχ x hx y hy := by
    have coordinate := mem_unitData.1 hx
    rw [byRows, vecMulVecBilin_apply_apply, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul]
    refine (hχ y hy).mul ?_
    fin_cases α
    · simpa [dotProduct] using (coordinate 0).add (coordinate 1)
    · simpa [dotProduct] using (coordinate 1).mul (isIntegral_natCast 2)
  theta_sub α u := by
    refine ⟨nofun, ?_⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, funext_iff, comp_byRows]
    fin_cases α <;> simp [lift_byRows, theta_byRows]
  Z_sub α v := by
    have unit (i) : Pi.single i 1 ∈ (NLat.sphere (unitData k 2)).P v :=
      ⟨Pi.single i 1, by fin_cases i <;> simp [unitData, LatData.free], by ext j; simp [Pi.single_apply, apply_ite]⟩
    simp [byRows, Set.insert_subset_iff, unit]
  normLe α v u := by
    have metric : (unitData k 2).lat.metric.gram v = 1 :=
      ((unitData k 2).over v).trans (by simp [unitData, LatData.free])
    have form (a w : Fin 2 → EN k) : (vecMulVec a w).map v = vecMulVec (atPlace v a) (atPlace v w) := by
      ext
      simp [vecMulVec_apply]
    rw [metric, byRows, liftAt_eq (L := vecMulVecBilin ℝ ℝ _) (form _)]
    refine normLe_vecMulVec ?_
    fin_cases α <;> norm_num [dotProduct, map_ofNat]

/-- PAPER. The text after Definition 19.4: `ι_α(χ)` has component zero at every `α' ≠ α`, whereas `ϑ_α(χ)` is `𝓞`-valued
and has the component `2 χ` at `α`. -/
theorem components {E ι 𝒜 : Type} [Field E] [CharZero E] [Fintype ι] [Fintype 𝒜] [LinearOrder 𝒜] {κ : 𝒜 → Type}
    [∀ α, Fintype (κ α)] {C : Filtered E ι 𝒜 κ} {M : HermitianLattice E ι} (h : C.Valid M) {α : 𝒜} {χ : κ α → E}
    (hχ : χ ∈ dualModule (C.L α).carrierModule) :
    (∀ α' ≠ α, C.comp α' (C.lift α χ) = 0) ∧ M.HasIntegralValues (C.theta α χ) ∧ C.comp α (C.theta α χ) = (2 : E) • χ :=
  ⟨(Filtered.mem_on.1 (h.lift_mem α χ)).2, h.theta_val α χ hχ, h.comp_theta α χ⟩

/-- PAPER. The text after Definition 19.4: `ι_α(χ)` need not be `𝓞`-valued, and `ϑ_α(χ)` may have nonzero components at
`α' > α`. -/
theorem exists_not_oValued (k : ℕ) :
    ∃ (C : Filtered (EN k) (Fin 2) (Fin 2) fun _ => Fin 2) (M : HermitianLattice (EN k) (Fin 2)),
    M.Full ∧ C.Valid M ∧ ∃ χ ∈ dualModule (C.L 0).carrierModule, ¬M.HasIntegralValues (C.lift 0 χ) ∧
      C.comp 1 (C.theta 0 χ) ≠ 0 := by
  have mem : Pi.single 0 1 ∈ (unitData k 2).lat.carrierModule := mem_unitData.2 fun j => by
    fin_cases j
    exacts [isIntegral_one, isIntegral_zero]
  refine ⟨byRows k, _, inferInstance, valid_byRows, Pi.single 0 1, fun x hx => by simpa using mem_unitData.1 hx 0,
    fun valued => ?_, fun zero => ?_⟩
  · have half : IsIntegral ℤ (algebraMap ℚ (EN k) 2⁻¹) := by simpa [lift_byRows] using valued _ mem _ mem
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (half.tower_bot (algebraMap ℚ (EN k)).injective)
    have : 2 * z = 1 := by exact_mod_cast (by rw [show (z : ℚ) = 2⁻¹ from hz]; norm_num : 2 * (z : ℚ) = 1)
    omega
  · simpa [theta_byRows] using (comp_byRows ..).symm.trans (congrFun zero 0)

/-- PAPER. The text after Corollary 19.6: if the `ϱ_α` and `X` exceed their lower bounds by at most the factor `a`, the
output gives a majorized form `(F, s T, s)` with `log s ≤ max Ω_α / 2 + log (20 a² rk Σ #𝒜 Θ₀(N, m_Z) max ε_α)`. -/
theorem sqrtStep_majorized {ι 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Enumeration ι] [Enc ι]
    [Fintype 𝒜] [Nonempty 𝒜] [LinearOrder 𝒜] [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)]
    [∀ α, Enc (κ α)] {S : NLat (EN k) ι} {C : Filtered (EN k) ι 𝒜 κ} (h : C.Valid S.toHermitianLattice)
    {c : ∀ α, MForm (EN k) (κ α)} {ρ : 𝒜 → ℚ} {m a Ω ε : ℝ} (given : C.Given c ρ Finset.univ m) {X : ℚ}
    (le_X : 16 * ∑ α, ρ α ≤ X) (ρ_le : ∀ α, ρ α ≤ a * (Theta0 (2 ^ k) m * C.ε α * √(c α).s))
    (X_le : X ≤ a * (16 * ∑ α, (ρ α : ℝ))) (le_Ω : ∀ α, (c α).logBound ≤ Ω) (le_ε : ∀ α, C.ε α ≤ ε) :
    Sure ⊤ (C.sqrtStep S.T c ρ X) fun F => ∃ s, S.IsMajorized (.ofForm F S.T s) ∧
      log s ≤ Ω / 2 + log (20 * a ^ 2 * Fintype.card ι * Fintype.card 𝒜 * Theta0 (2 ^ k) m * ε) := by
  have := S.full
  have Θ_pos := Theta0_pos (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k) given.one_le
  have sum_pos : 0 < ∑ α, ρ α := Finset.sum_pos (fun α hα => given.pos h hα) Finset.univ_nonempty
  have X_pos : 0 < X := le_X.trans_lt' (by positivity)
  have a_pos : 0 < a := pos_of_mul_pos_left (X_le.trans_lt' (mod_cast X_pos))
    (by exact_mod_cast (mul_pos (by norm_num) sum_pos).le)
  have each (α) : (ρ α : ℝ) ≤ a * (Theta0 (2 ^ k) m * ε * exp (Ω / 2)) := (ρ_le α).trans (by
    have := h.ε_pos α
    gcongr
    exacts [mul_nonneg Θ_pos.le (this.le.trans (le_ε α)), le_ε α,
      exp_half Ω ▸ sqrt_le_sqrt (le_exp_of_log_le (le_Ω α))])
  have sum_le := (Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => each α).trans_eq (nsmul_eq_mul ..)
  have s_le : (5 / 4 * X * Fintype.card ι : ℝ) ≤
      exp (Ω / 2) * (20 * a ^ 2 * Fintype.card ι * Fintype.card 𝒜 * Theta0 (2 ^ k) m * ε) :=
    calc _ ≤ 5 / 4 * (a * (16 * (Fintype.card 𝒜 * (a * (Theta0 (2 ^ k) m * ε * exp (Ω / 2)))))) *
          (Fintype.card ι : ℝ) := by gcongr; exact X_le.trans (by gcongr; exact sum_le)
      _ = _ := by ring
  refine (h.sqrtStep_sure S.over given le_X).mono fun F ⟨integral, _, upper⟩ => ⟨5 / 4 * X * Fintype.card ι,
    .ofForm integral (totLe_smul_iff.1 upper) (by simp) (by positivity), ?_⟩
  have s_pos : (0 : ℝ) < 5 / 4 * X * Fintype.card ι := by positivity
  push_cast
  refine (log_le_log s_pos s_le).trans_eq ?_
  rw [log_mul (exp_pos _).ne' (right_ne_zero_of_mul (s_pos.trans_le s_le).ne'), log_exp]

end QL.Text
