/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Sivp
public import QL.P02.PartTwo.Texts
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
import QL.Algo.Lattice.Basis.Poly

/-! # Paper 3, Corollary 4.4 (P02 Corollary 16.6), and its use with an algorithm in the place of the oracle -/

public section

namespace QL.P03

open P02 QL.Common
open scoped ENNReal

variable {n : ℕ} {S : Interface} [HasCoins S]

export P02.Rand (haarText)

/-- The constant in the approximation factor. -/
@[expose] def cHaar : ℕ := 600

/-- The constant in the number of queries. -/
@[expose] def cQuery : ℕ := 1000

/-- The hypotheses of Corollary 4.4 on the numbers and the input. -/
structure HaarOk (g δ : ℚ) (B : RatMatrix n n) : Prop where
  large : Rand.nZero ≤ n
  pos : 0 < g
  low : 8 * 2⁻¹ ^ n ≤ δ
  le_one : δ ≤ 1
  basis : Common.HasIndependentColumns B

/-- The matrices that are queried. -/
abbrev HaarQuery (Θ : RatMatrix n n) : Prop := Common.HasIndependentColumns Θ ∧ leafCount Θ ≤ (n + 2) ^ 8

variable {g δ : ℚ} {B : RatMatrix n n} {𝒜 : RatMatrix n n → Alg S (Option (RatVector n × Bool))}
  {𝒪 : RandomFunction (RatMatrix n n) fun _ => RatVector n × Bool}

theorem HaarOk.of_half_le (large : Rand.nZero ≤ n) (pos : 0 < g) (hδ : 1 / 2 ≤ δ ∧ δ ≤ 1)
    (basis : Common.HasIndependentColumns B) :
    HaarOk g δ B := by
  refine ⟨large, pos, le_trans ?_ hδ.1, hδ.2, basis⟩
  grw [pow_le_pow_of_le_one (m := 4) (by norm_num) (by norm_num) (le_trans (by decide) large)]
  norm_num

variable (h : HaarOk g δ B)
include h

theorem haarText_prob (wins : ∀ ν, End.Perturbed ν → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν) :
    (haarText g δ B).prob (Laws.fair.add (.one (S := askSig _ _) 𝒪))
      (fun o => ¬∃ v ∈ o, (SIVP n (cHaar * √n * g)).IsSolution B v) ≤ 2⁻¹ ^ n :=
  ((Rand.haar_claims.wins h.large h.basis h.pos h.low h.le_one).prob wins).trans_eq
    (by simp [ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow])

theorem haarText_asks {ans} : (haarText g δ B).Asks ans (Sum.elim ⊤ HaarQuery) :=
  Rand.haar_claims.calls h.large h.basis h.pos

theorem haarText_count {ans} : (haarText g δ B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ ⌊cQuery * n ^ 2 / δ⌋₊ :=
  Rand.haar_claims.count h.large h.basis h.pos h.low h.le_one

/-- Answers that are too long to be solutions are not read. -/
theorem haarText_prob_clip
    (wins : ∀ ν, End.Perturbed ν → (∀ Θ ∈ ν.support, Common.HasIndependentColumns Θ) →
      δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν) :
    (haarText g δ B).prob (askLaws (haarBd g) 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (SIVP n (cHaar * √n * g)).IsSolution B v) ≤ 2⁻¹ ^ n := by
  have fits : (HermiteSVPOrDual n g).Fits (haarBd g) :=
    Rand.fits_hermiteSVPOrDual ((Rat.cast_le_natCeil g).trans (Nat.cast_le_two_pow_size _))
  rw [askLaws_spec_eq_add]
  refine haarText_prob h fun ν hν => ?_
  have basis := Rand.isBasis_of_perturbed hν
  exact (wins ν hν basis).trans_eq (fits.success_clip 𝒪 basis).symm

theorem viaHaar_prob {L : Laws S} (fair : Fair L) (dist : ∀ Θ, HaarQuery Θ → (𝒜 Θ).Dist L (𝒪 Θ))
    (wins : ∀ ν, End.Perturbed ν → (∀ Θ ∈ ν.support, Common.HasIndependentColumns Θ) →
      δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν) :
    (viaHaar g δ B 𝒜).prob L (fun o => ¬∃ v ∈ o, (SIVP n (cHaar * √n * g)).IsSolution B v) ≤ 2⁻¹ ^ n :=
  have plugs : Plugs (haarBd g) (haarText g δ B) 𝒜 L 𝒪.spec :=
    .of_asks fair (haarText_asks h) fun Θ q => .of_dist (dist Θ q) rfl
  (plugs.prob_le _).trans (haarText_prob_clip h wins)

theorem viaHaar_asks {ans ok} (hc : ∀ m, (tosses m).Asks ans ok) (h𝒜 : ∀ Θ, HaarQuery Θ → (𝒜 Θ).Asks ans ok) :
    (viaHaar g δ B 𝒜).Asks ans ok := .via hc fun Θ o => h𝒜 Θ (haarText_asks h _ o)

theorem viaHaar_wp {ans} {p : S.Query → ℝ≥0∞} {x : ℝ≥0∞} (hc : ∀ m, (tosses m).wp ((Laws.on ans).fn p) 0 0 ≤ 0)
    (h𝒜 : ∀ Θ, HaarQuery Θ → (𝒜 Θ).wp ((Laws.on ans).fn p) 0 0 ≤ x) :
    (viaHaar g δ B 𝒜).wp ((Laws.on ans).fn p) 0 0 ≤ x * ⌊cQuery * n ^ 2 / δ⌋₊ := by
  refine (wp_via_on (t := haarText g δ B) (c := x • queryPrice) (fun m => (hc m).trans zero_le) (fun Θ o => ?_) 0).trans
    ?_
  · simpa [queryPrice] using h𝒜 Θ (haarText_asks h _ o)
  · simpa using (Alg.wp_smul_le (c := x) (τ := 0) (f := 0)).trans (mul_le_mul_right (haarText_count h) x)

omit h

theorem fast_haarText {Γ : Ctx} {n : Γ.ι → ℕ} {g : Γ.ι → ℚ} {B : ∀ i, RatMatrix (n i) (n i)} (hn : PolyU Γ n)
    (hg : Poly Γ g) (hB : Poly Γ B) (δ : ℚ) (h : ∀ i, HaarOk (g i) δ (B i)) :
    Fast Γ (fun i => haarBd (g i)) fun i => haarText (g i) δ (B i) := by
  have hb {P} : PolyU (Γ.ext (fun i => RatMatrix (n i) (n i)) P) fun p => haarBd (g p.1) p.2.1 := by
    unfold haarBd Rand.ansBd
    poly
  exact .of_brisk (P := fun _ _ => True) (Rand.haar_claims.time hn hB (fun i => (h i).large) (fun i => (h i).basis) hg
    (.const δ) (.const _) (fun i => (h i).pos)
    (small_askAns (Γ := .ext Γ _ _) (O := fun p _ => RatVector (n p.1) × Bool) hb.bd))
    ⟨hb, .prod (polyDec_vec (.fin hn.weaken)) .bool⟩

end QL.P03
