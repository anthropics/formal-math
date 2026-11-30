/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Loop
public import QL.P01.Sampler.Width
import QL.Gauss.Form.Tail
import QL.Num.Logs.Basic
import QL.Gauss.Form.Hyperplane
import QL.LinAlg.Field.Perp
import QL.Num.Rat.Root
import Mathlib.Data.Int.Star
public import QL.LinAlg.Matrix.Inverse
public import QLStatement.Base.Math.Roots

/-! # The estimates in the proofs of Propositions 7.4 and 7.5 -/

public section

namespace QL.Sampler

open Real Matrix

/-- `widthSq m` is the least `n` with `157 n - 100 (m + 17) ≥ √(200² · 17 m)`. -/
theorem widthSq_eq (m : ℕ) :
    widthSq m = (100 * (m + 17) + ceilSqrt (200 ^ 2 * 17 * m) + 156) / 157 := by
  have hK (t : ℕ) : ceilSqrt (200 ^ 2 * 17 * m) ≤ t ↔ 200 * (√m * √17) ≤ t := by
    rw [ceilSqrt_le_iff, ← Rat.cast_le (K := ℝ),
      ← sq_le_sq₀ (a := 200 * _) (by positivity) t.cast_nonneg, mul_pow, mul_pow, sq_sqrt m.cast_nonneg,
      sq_sqrt (by norm_num)]
    push_cast
    constructor <;> intro <;> linarith
  refine eq_of_forall_ge_iff fun n => ?_
  rw [widthSq, Nat.ceil_le, add_sq, sq_sqrt m.cast_nonneg, sq_sqrt (by norm_num)]
  have h0 : 0 ≤ √m * √17 := by positivity
  symm
  constructor
  · intro h
    have h1 : 100 * (m + 17) ≤ 157 * n := by omega
    have := (hK (157 * n - 100 * (m + 17))).1 (by omega)
    push_cast [h1] at this
    linarith
  · intro h
    have h1 : 100 * (m + 17) ≤ 157 * n := by exact_mod_cast (by linarith : (100 * (m + 17) : ℝ) ≤ 157 * n)
    have := (hK (157 * n - 100 * (m + 17))).2 (by push_cast [h1]; linarith)
    omega

/-- PAPER. Proposition 7.4, proof, Step 1, and proof of Theorem 26.3(b): `s² ≥ (2/π) (√m + √17)²`. -/
theorem le_widthSq (m : ℕ) : 2 / π * (√m + √17) ^ 2 ≤ widthSq m := by
  have numbers : 2 / π ≤ 100 / 157 := by interval
  exact le_trans (by gcongr) (Nat.le_ceil _)

/-- Proof of 7.4, Step 1: `2 m s² ≤ (200 m/157) (√m + √17)² + 2 m`. -/
private theorem two_mul_widthSq_le_add (m : ℕ) :
    (2 * m * widthSq m : ℝ) ≤ 200 * m / 157 * (√m + √17) ^ 2 + 2 * m := by
  grw [widthSq, Nat.ceil_lt_add_one (by positivity)]
  exact le_of_eq (by ring)

/-- Proof of 7.4, Step 1: `(200 m/157) (√m + √17)² + 2 m ≤ 36 m²`. -/
private theorem add_le_sq {m : ℕ} (hm : 1 ≤ m) : (200 * m / 157 * (√m + √17) ^ 2 + 2 * m : ℝ) ≤ 36 * m ^ 2 := by
  have one_le : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have root_le : √m ≤ m := by rw [sqrt_le_left (by positivity)]; nlinarith
  have seventeen : √17 ≤ 4.124 := by rw [sqrt_le_left (by positivity)]; norm_num
  have product_le : √m * √17 ≤ m * 4.124 := by gcongr
  have square_le : (√m + √17) ^ 2 ≤ 26.248 * m := by
    rw [add_sq, sq_sqrt m.cast_nonneg, sq_sqrt (by norm_num)]
    linarith
  grw [square_le]
  nlinarith

/-- PAPER. Proposition 7.4, proof, Step 1, and proof of Theorem 26.3(b): `2 m s² ≤ 36 m²`. -/
theorem two_mul_widthSq_le {m : ℕ} (hm : 1 ≤ m) : 2 * m * widthSq m ≤ (6 * m) ^ 2 := by
  have := (two_mul_widthSq_le_add m).trans (add_le_sq hm)
  rw [mul_pow]
  exact_mod_cast this

/-- PAPER. Proposition 7.4, proof, Step 1: a block has `3 ⌈lg(m/ε)⌉` samples. -/
theorem blockLen_eq {m : ℕ} (hm : 1 ≤ m) {ε : ℚ} (h0 : 0 < ε) : blockLen m ε = 3 * ⌈logb 2 (m / ε)⌉₊ := by
  rw [blockLen, ← ceilLog_eq, ← ceilLog_ratCast (K := ℝ), ceilLog_eq_ceil_logb (by positivity)]
  push_cast
  rfl

/-- Proposition 7.4, Step 1: `3 ⌈lg(m/ε)⌉ ≥ 3 log(m/ε)`. -/
theorem le_blockLen {m : ℕ} (hm : 1 ≤ m) {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 3 * log (m / ε) ≤ blockLen m ε := by
  have one_le : (1 : ℝ) ≤ m / ε := mod_cast (one_le_div h0).2 (by linarith [Nat.one_le_cast (α := ℚ).2 hm])
  have log_le : log (m / ε) ≤ logb 2 (m / ε) := by logs
  rw [blockLen_eq hm h0]
  push_cast
  linarith [Nat.le_ceil (logb 2 (m / ε))]

/-- Proof of 7.4, Step 2: `(7/10)^(3 log x) ≤ x^(-1.07)`. -/
private theorem rpow_log_le {x : ℝ} (hx : 1 ≤ x) : (7 / 10 : ℝ) ^ (3 * log x) ≤ x ^ (-1.07 : ℝ) := by
  have exponent : log (7 / 10) * 3 ≤ -1.07 := by interval
  rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by positivity), ← mul_assoc, mul_comm (log x)]
  gcongr
  exact log_nonneg hx

/-- Proposition 7.4, Step 2, the last estimate. -/
theorem mul_pow_le {m n : ℕ} (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (h : 3 * log (m / ε) ≤ n) :
    m * (7 / 10 : ℝ) ^ n ≤ ε := by
  have hx : 1 ≤ m / ε := (one_le_div h0).2 (by linarith [Nat.one_le_cast (α := ℝ).2 hm])
  calc m * (7 / 10 : ℝ) ^ n ≤ m * (7 / 10 : ℝ) ^ (3 * log (m / ε)) := by logs
    _ ≤ m * (m / ε) ^ (-1.07 : ℝ) := by gcongr; exact rpow_log_le hx
    _ ≤ ε := by logs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G X X' : Matrix ι ι ℤ} {s₂ : ℝ}

private theorem le_half_width {a : ℝ} (hs : 2 / π * a ^ 2 ≤ s₂) : a ≤ √(2 * π) * (√s₂ / 2) := by logs

theorem cast_dualSq (G : Matrix ι ι ℤ) (y : ι → ℤ) : (dualSq G y : ℝ) = quad (realM G)⁻¹ fun i => (y i : ℝ) := by
  refine (quad_map (Rat.castHom ℝ) ..).symm.trans ?_
  rw [← Matrix.inv_map_ringHom, castVec_castVec, Matrix.map_map]
  rfl

/-- Proposition 7.4, Step 1: condition (7.1) holds for `⟨·,·⟩ = b`, this `s` and `ε = 1/8`. -/
theorem width_shape (hG : Matrix.PosDef G) (hs : 2 / π * (√(Fintype.card ι) + √17) ^ 2 ≤ s₂) :
    Width (realM G) (realM G) √s₂ (2 * log (8 / (1 / 8))) := by
  refine width_self (posDef_realM hG) (le_trans ?_ ((le_half_width hs).trans ?_))
  · have numbers : 4 * log 64 ≤ 17 := by interval
    gcongr
    exact le_of_eq_of_le (by norm_num; ring) numbers
  · gcongr
    exact half_le_self (sqrt_nonneg _)

/-- Proof of 7.4, Step 2: `(√m + √6)² ≤ (1 + √6)² m ≤ 4π m`. -/
theorem sq_le_four_pi {m : ℝ} (hm : 1 ≤ m) : (√m + √6) ^ 2 ≤ 4 * π * m := by
  calc (√m + √6) ^ 2 ≤ ((1 + √6) * √m) ^ 2 := by
        gcongr
        rw [add_mul, one_mul]
        exact add_le_add_right (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.2 hm)) _
    _ = (1 + √6) ^ 2 * m := by rw [mul_pow, sq_sqrt (by linarith)]
    _ ≤ 4 * π * m := by gcongr; interval

/-- Proofs of 7.4, Step 2, and of 30.1: `2 e^(-17/2) < 0.001`. -/
private theorem two_mul_exp_lt : 2 * exp (-(17 / 2)) < 0.001 := by interval

/-- Proofs of 7.4, Step 2, and of 30.1: `1 - 1/2 - 0.001 - e⁻³ - 1/8 ≥ 3/10`. -/
private theorem three_tenths_le : 3 / 10 ≤ 1 - 1 / 2 - 0.001 - exp (-3) - 1 / 8 := by interval

/-- (A.6(b)) for a proper rational subspace. -/
private theorem pr_mem_le {S : Matrix ι ι ℝ} (hS : S.PosDef) {V : Submodule ℚ (ι → ℚ)} (hV : V ≠ ⊤) :
    (formLaw S 0).prob {y | ratV y ∈ V} ≤ 1 / 2 * formMass ((4 : ℝ)⁻¹ • S⁻¹) 0 := by
  obtain ⟨w, hVw, hw⟩ := Submodule.exists_mem_perp_ne_zero hV
  refine (PMF.pr_mono _ fun y hy => ?_).trans (formLaw_subspace_le hS
    (V := LinearMap.ker (dotProductEquiv ℝ ι fun i => (w i : ℝ))) fun h => hw (funext fun i => ?_))
  · have := (dotProduct_comm ..).trans (hVw _ hy)
    change (fun i => (w i : ℝ)) ⬝ᵥ _ = 0
    simp only [dotProduct] at this ⊢
    exact_mod_cast this
  · exact Rat.cast_eq_zero.1 (congrFun ((dotProductEquiv ℝ ι).map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 h)) i)

/-- Proofs of 7.4, Step 2, and of 30.1: `‖y‖ > s √(2m)` with probability at most `e⁻³`; `S` is the Gram matrix of
`‖·‖²/s²`. -/
theorem pr_long_le [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (formLaw S 0).prob {y | (quad S fun i => (y i : ℝ)) ≤ 2 * Fintype.card ι}ᶜ ≤ exp (-3) := by
  have tail := formLaw_norm_tail hS (x := 3) (by norm_num) 0
  rw [div_self (formMass_pos hS 0).ne', one_mul] at tail
  refine (PMF.pr_mono _ fun y hy => ?_).trans tail
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero]
  refine le_trans ?_ (le_of_not_ge hy)
  rw [div_le_iff₀ (by positivity), show (2 * 3 : ℝ) = 6 by norm_num]
  exact (sq_le_four_pi (Nat.one_le_cast.2 Fintype.card_pos)).trans_eq (by ring)

/-- Proofs of 7.4, Step 2, and of 30.1; `S` is the Gram matrix of `‖·‖²/s²` on `Λ*`. -/
theorem le_pr_short [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hρ : formMass ((4 : ℝ)⁻¹ • S⁻¹) 0 - 1 ≤ 2 * exp (-(17 / 2))) {μ : PMF (ι → ℤ)}
    (hμ : μ.totalVariation (formLaw S 0) ≤ 1 / 8) {V : Submodule ℚ (ι → ℚ)} (hV : V ≠ ⊤) :
    3 / 10 ≤ μ.prob {y | (quad S fun i => (y i : ℝ)) ≤ 2 * Fintype.card ι ∧ ratV y ∉ V} := by
  have long := pr_long_le hS
  set Short := {y : ι → ℤ | (quad S fun i => (y i : ℝ)) ≤ 2 * Fintype.card ι}
  have inside : (formLaw S 0).prob {y | ratV y ∈ V} ≤ 1 / 2 + 0.001 := by linarith [pr_mem_le hS hV, two_mul_exp_lt]
  set Selected := {y : ι → ℤ | _ ∧ _}
  have ideal : (formLaw S 0).prob Selectedᶜ ≤ exp (-3) + (1 / 2 + 0.001) :=
    (PMF.pr_mono _ fun y hy => (not_and_or.1 hy).imp_right not_not.1).trans
      ((PMF.pr_union_le _ Shortᶜ {y | ratV y ∈ V}).trans (add_le_add long inside))
  calc 3 / 10 ≤ 1 - 1 / 2 - 0.001 - exp (-3) - 1 / 8 := three_tenths_le
    _ ≤ 1 - μ.prob Selectedᶜ := by linarith [μ.pr_le_add_tv (formLaw S 0) Selectedᶜ]
    _ = μ.prob Selected := by rw [PMF.pr_compl, sub_sub_cancel]

/-- Proposition 7.4, Step 2: a sample is short and outside a given proper subspace with probability at least `3/10`. -/
theorem le_pr_select [Nonempty ι] (hG : Matrix.PosDef G) (hs : 2 / π * (√(Fintype.card ι) + √17) ^ 2 ≤ s₂)
    {μ : PMF (ι → ℤ)}
    (hμ : μ.totalVariation (dualLaw (s₂ • realM G) 0) ≤ 1 / 8) {V : Submodule ℚ (ι → ℚ)} (hV : V ≠ ⊤) :
    3 / 10 ≤ μ.prob {y | (dualSq G y : ℝ) ≤ 2 * Fintype.card ι * s₂ ∧ ratV y ∉ V} := by
  have h0 : 0 < s₂ := lt_of_lt_of_le (by positivity) hs
  have hS := (posDef_realM hG).smul h0
  have half : √(Fintype.card ι) + √(2 * (17 / 2)) ≤ √(2 * π) * (√s₂ / 2) := by convert le_half_width hs; norm_num
  have mass : formMass ((√s₂ / 2) ^ 2 • realM G) 0 - 1 ≤ 2 * exp (-(17 / 2)) :=
    (width_self (posDef_realM hG) half).mass hG (posDef_realM hG) (by positivity) (by norm_num)
  rw [div_pow, sq_sqrt h0.le, show s₂ / 2 ^ 2 = 4⁻¹ * s₂ by ring, ← smul_smul,
    ← nonsing_inv_nonsing_inv _ hS.isUnit_det] at mass
  refine (le_pr_short hS.inv mass hμ hV).trans_eq ?_
  simp only [Matrix.inv_smul_of_ne h0.ne', map_smul, Pi.smul_apply, smul_eq_mul, ← cast_dualSq, inv_mul_le_iff₀' h0]

/-! ## The rounds of Proposition 7.5 -/

/-- The integer by which the round that starts from `X` multiplies the form. -/
@[expose] noncomputable def factorBy (even : Bool) (G X : Matrix ι ι ℤ) : ℕ :=
  factorOf even (Fintype.card ι) (normSq G X)

/-- The bound `k = ⌈2 lg ℓ₀⌉` for the number of rounds; `X₀` is the dual basis, the unit matrix. -/
@[expose] noncomputable def rounds (G : Matrix ι ι ℤ) : ℕ := Nat.clog 2 ⌈normSq G 1⌉₊

/-- PAPER. Section 1.1: the norm of a family is the largest norm of its members. -/
theorem normSq_le_iff {R : ℚ} (hR : 0 ≤ R) : normSq G X ≤ R ↔ ∀ i, dualSq G (X i) ≤ R := by
  simp [normSq, normBy, dualSq, Finset.fold_max_le, hR]

theorem dualSq_le_normSq (i : ι) : dualSq G (X i) ≤ normSq G X :=
  (normSq_le_iff ((Finset.le_fold_max _).2 (.inl le_rfl))).1 le_rfl i

/-- The integer `a` of a round. -/
noncomputable abbrev factor (G X : Matrix ι ι ℤ) : ℕ := factorBy false G X

omit [Fintype ι] [DecidableEq ι] in
/-- Proposition 7.5, Step 1: the form `a b` is integral. -/
theorem isForm_smul (hG : Matrix.PosDef G) {a : ℕ} (ha : 0 < a) : Matrix.PosDef ((a : ℤ) • G) :=
  hG.smul (by positivity)

/-- PAPER. Section 1.1: the rows of `X` are the products with the basis of linearly independent vectors `χ_i` of `Λ♯`
with `‖χ_i‖² ≤ R`. -/
theorem isShortDual_iff (hG : Matrix.PosDef G) {R : ℚ} : IsShortDual G X R ↔ ∃ χ : ι → ι → ℚ,
    (∀ i j, (ratM G).bilin (χ i) (Pi.single j 1) = X i j) ∧ LinearIndependent ℚ χ ∧ ∀ i, quad (ratM G) (χ i) ≤ R := by
  have products {y : ι → ℚ} {n : ι → ℤ} :
      (∀ j, (ratM G).bilin y (Pi.single j 1) = n j) ↔ y = Pair.ofDual G n := by
    have entry (j) : (ratM G).bilin y (Pi.single j 1) = (ratM G *ᵥ y) j := by
      rw [hG.map_intCast.isSymm.bilin_comm, bilin_apply, single_one_dotProduct]
    simp only [entry]
    refine funext_iff.symm.trans ⟨fun e => ?_, fun e => ?_⟩
    · rw [Pair.ofDual, show ratV n = ratM G *ᵥ y from e.symm, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]
    · rw [e, Pair.ofDual, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]
      rfl
  have norm (n) : quad (ratM G) (Pair.ofDual G n) = dualSq G n := hG.bilin_ofDual n n
  simp only [products]
  simp only [← funext_iff, exists_eq_left, hG.linearIndependent_ofDual, norm]
  exact ⟨fun h => ⟨h.det_ne, h.short⟩, fun h => ⟨h.1, h.2⟩⟩

/-- PAPER. Proposition 7.5, proof, Step 1: the dual of `Λ` with respect to `a b` is `Λ♯/a`; the vector `y/a` has, with
respect to `a b`, the same integers as `y` with respect to `b`, and the norm `‖y‖/√a`. -/
theorem sharp_smul_form {a : ℕ} (ha : 0 < a) :
    (sharp (realM ((a : ℤ) • G)) : Set (ι → ℝ)) = ((a : ℝ)⁻¹ • ·) '' sharp (realM G) ∧
      (∀ y, realM ((a : ℤ) • G) *ᵥ (a : ℝ)⁻¹ • y = realM G *ᵥ y) ∧
      ∀ n, dualSq ((a : ℤ) • G) n = dualSq G n / a := by
  have ne : (a : ℝ) ≠ 0 := by positivity
  have form : realM ((a : ℤ) • G) = (a : ℝ) • realM G := by
    ext
    simp [-nsmul_eq_mul, -zsmul_eq_mul, realM]
  rw [form]
  refine ⟨Set.ext fun y => ⟨fun hy => ?_, ?_⟩, fun y => ?_, fun n => ?_⟩
  · exact ⟨_, ((shrink ne).symm ⟨y, hy⟩).2, inv_smul_smul₀ ne y⟩
  · rintro ⟨y, hy, rfl⟩
    exact (shrink ne ⟨y, hy⟩).2
  · rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ ne]
  · simp only [dualSq, Matrix.map_smul_ringHom, map_natCast]
    rw [Matrix.inv_smul_of_ne (by positivity), map_smul, div_eq_inv_mul]
    rfl

theorem dualSq_smul {a : ℕ} (ha : 0 < a) (y : ι → ℤ) : dualSq ((a : ℤ) • G) y = dualSq G y / a :=
  (sharp_smul_form ha).2.2 y

variable {even : Bool}

/-- The integer `a` of a round in the proof of Proposition 38.2(b). -/
@[expose] noncomputable def halfFactor (G X : Matrix ι ι ℤ) : ℕ := ⌈normSq G X / (12 * Fintype.card ι) ^ 2 / 2⌉₊

/-- Proof of Proposition 38.2(b): `a` is the least integer with `2 a ≥ ℓ²/(12 m)²`. -/
theorem isLeast_halfFactor : IsLeast {a : ℕ | normSq G X / (12 * Fintype.card ι) ^ 2 ≤ 2 * a} (halfFactor G X) :=
  ⟨(div_le_iff₀' (c := (2 : ℚ)) two_pos).1 (Nat.le_ceil _), fun _ h => Nat.ceil_le.2 ((div_le_iff₀' two_pos).2 h)⟩

theorem factorBy_true : factorBy true G X = 2 * halfFactor G X := by simp [factorBy, factorOf, halfFactor]

theorem le_factor : normSq G X / (12 * Fintype.card ι) ^ 2 ≤ factorBy even G X := by
  cases even
  · exact Nat.le_ceil _
  · exact isLeast_halfFactor.1.trans_eq (mod_cast factorBy_true.symm)

/-- Proposition 7.5, Step 1: `ℓ_{i+1} ≤ 6 m √a`, `a` the factor. -/
theorem normSq_next_le_factor (h0 : 0 < factorBy even G X)
    (h' : IsShortDual ((factorBy even G X : ℤ) • G) X' ((6 * Fintype.card ι) ^ 2)) :
    normSq G X' ≤ (6 * Fintype.card ι) ^ 2 * factorBy even G X :=
  (normSq_le_iff (by positivity)).2 fun i => (div_le_iff₀ (by positivity)).1 ((dualSq_smul h0 _).ge.trans (h'.short i))

theorem factor_pos [Nonempty ι] (h : (12 * Fintype.card ι) ^ 2 < normSq G X) : 0 < factorBy even G X :=
  Nat.cast_pos.1 ((div_pos (lt_trans (by positivity) h) (by positivity)).trans_le le_factor)

/-- Proposition 38.2, proof of (b): if `ℓ² ≥ 2 (12 m)²`, then `2 a ≤ 2 ℓ²/(12 m)²` … -/
theorem even_factor_le [Nonempty ι] (h : 2 * (12 * Fintype.card ι) ^ 2 ≤ normSq G X) :
    factorBy true G X ≤ 2 * (normSq G X / (12 * Fintype.card ι) ^ 2) := by
  have two : 2 ≤ normSq G X / (12 * Fintype.card ι) ^ 2 := (le_div_iff₀ (by positivity)).2 h
  have least := (isLeast_halfFactor (G := G) (X := X)).2
  rw [factorBy_true]
  generalize halfFactor G X = a at least
  obtain _ | a := a
  · positivity
  have fails : 2 * a < normSq G X / (12 * Fintype.card ι) ^ 2 := not_le.1 fun le => (least le).not_gt a.lt_succ_self
  push_cast
  linarith

/-- … and otherwise `a = 1`. -/
theorem even_factor_eq [Nonempty ι] (h : (12 * Fintype.card ι) ^ 2 < normSq G X)
    (h' : normSq G X < 2 * (12 * Fintype.card ι) ^ 2) : factorBy true G X = 2 := by
  have lower : 1 < normSq G X / (12 * Fintype.card ι) ^ 2 := (one_lt_div (by positivity)).2 h
  have upper : normSq G X / (12 * Fintype.card ι) ^ 2 < 2 := (div_lt_iff₀ (by positivity)).2 h'
  have one : IsLeast {a : ℕ | normSq G X / (12 * Fintype.card ι) ^ 2 ≤ 2 * a} 1 := ⟨by simpa using upper.le,
    fun a ha => Nat.cast_pos.1 (by linarith [Set.mem_ofPred_eq ▸ ha] : (0 : ℚ) < a)⟩
  rw [factorBy_true, isLeast_halfFactor.unique one]

/-- Proposition 7.5, Step 1: `a ≤ 2 ℓ²/(12 m)²`, as `ℓ²/(12 m)² > 1`. It holds for the even factor too. -/
theorem factor_le [Nonempty ι] (h : (12 * Fintype.card ι) ^ 2 < normSq G X) :
    factorBy even G X ≤ 2 * (normSq G X / (12 * Fintype.card ι) ^ 2) := by
  have lower : 1 < normSq G X / (12 * Fintype.card ι) ^ 2 := (one_lt_div (by positivity)).2 h
  cases even
  · exact (Nat.ceil_lt_add_one (zero_le_one.trans lower.le)).le.trans (by linarith)
  refine (le_or_gt _ _).elim even_factor_le fun small => ?_
  rw [even_factor_eq h small, Nat.cast_ofNat]
  linarith

/-- Proposition 7.5, Step 1: `X_i/a` has norm at most `12 m` with respect to `a b`. -/
theorem isShortDual_factor [Nonempty ι] (hX : X.det ≠ 0) (h : (12 * Fintype.card ι) ^ 2 < normSq G X) :
    IsShortDual ((factorBy even G X : ℤ) • G) X ((12 * Fintype.card ι) ^ 2) := by
  refine ⟨hX, fun i => ?_⟩
  have h0 := factor_pos (even := even) h
  rw [dualSq_smul h0, div_le_iff₀' (by positivity)]
  exact (dualSq_le_normSq i).trans ((div_le_iff₀ (by positivity)).1 le_factor)

/-- Proposition 7.5, Step 1: `ℓ_{i+1} ≤ ℓ_i/√2`. -/
theorem normSq_next_le [Nonempty ι] (h : (12 * Fintype.card ι) ^ 2 < normSq G X)
    (h' : IsShortDual ((factorBy even G X : ℤ) • G) X' ((6 * Fintype.card ι) ^ 2)) : normSq G X' ≤ normSq G X / 2 := by
  grw [normSq_next_le_factor (factor_pos h) h', factor_le h]
  exact le_of_eq (by field_simp; ring)

/-- PAPER. Proposition 7.5, proof, Step 2: the number that `dualBy` records is `k = ⌈2 lg ℓ₀⌉`. -/
theorem rounds_eq_ceil (h : 1 ≤ normSq G 1) : Nat.clog 2 ⌈normSq G 1⌉₊ = ⌈2 * logb 2 √(normSq G 1)⌉₊ := by
  have pos := one_pos.trans_le h
  rw [← ceilLog_eq, ← ceilLog_ratCast (K := ℝ), ceilLog_eq_ceil_logb (mod_cast pos), ← Nat.cast_ofNat (n := 2),
    ← logb_pow, sq_sqrt (by positivity)]

/-- Proposition 7.5, Step 2: `ℓ₀² ≤ 2^k`. -/
theorem normSq_one_le (h : 1 ≤ normSq G 1) : normSq G 1 ≤ 2 ^ rounds G := by
  have le_rounds : 2 * logb 2 √(normSq G 1) ≤ rounds G := (Nat.le_ceil _).trans_eq (congrArg _ (rounds_eq_ceil h).symm)
  logs

/-- Proposition 7.5, Step 2: `|b(y, e_i)| ≤ ‖y‖ ‖e_i‖`. -/
theorem sq_le_dualSq_mul (hG : Matrix.PosDef G) (y : ι → ℤ) (i : ι) : ((y i : ℚ)) ^ 2 ≤ dualSq G y * G i i := by
  have := dotProduct_sq_le hG.map_intCast (ratV y) (Pi.single i 1)
  rwa [dotProduct_single_one, quad_apply _ (Pi.single i 1), mulVec_single_one, single_one_dotProduct] at this

end QL.Sampler
