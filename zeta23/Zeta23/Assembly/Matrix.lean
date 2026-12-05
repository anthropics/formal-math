/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.LinAlg
import Zeta23.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §4 "The counting inequalities" and §6 (Parts A–D): matrix, `H`/`F`, fixed-`T`, and unit-conversion lemmas

Reference: the paper, labels `prop:zeroside-rank`, `eq:zeroside-rank`,
`prop:zeroside`, `eq:zeroside`, `eq:zeroside2`, `eq:Fdef`, `eq:hatunits`, and `sec:proofs`.

* Part A (`MatrixLevel`, `Frob`, `MatrixLevel2`): Hermitian matrix counting inequalities and
  Frobenius-norm perturbation bounds (`RCLike`-generic).
* Part B (`HF`): the functions `H`, `F` and the `λ₁` vs `λ` estimates.
* Part C (`FixedT`): fixed-`T` explicit inequalities for Theorem A.
* Part D (`Units`, `TraceInputs`): unit conversion `Ĝ ↔ G̃` and explicit trace/Frobenius bounds.
-/

noncomputable section

open Matrix Finset RHLinalg
open scoped ComplexOrder

namespace Zeta23
namespace Assembly

/-! ## Part A.  Matrix-level counting inequalities (paper §4, "The counting inequalities") -/

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any Hermitian matrix, `n₊(A) ≤ rank A` (positive eigenvalues are nonzero eigenvalues).
Used in prop:zeroside: "`n₊^θ(G̃) ≤ n₊(Ã) ≤ rank Ã ≤ #𝒵(I′)`". -/
lemma posIndex_le_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) : posIndex hA ≤ A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  unfold posIndex
  apply card_le_card
  intro i
  simp only [mem_filter, mem_univ, true_and]
  exact ne_of_gt

/-- **prop:zeroside-rank, first assertion** (the paper, `prop:zeroside-rank`):
"`s₁ + s₂ ≥ 4 tr Â − 2 N(I′) − ‖Â‖_F²`".

Stated over the abstract output of prop:block(ii) — `Â = P + Q`, `P ⪰ 0`, `rank P ≤ r`
(paper: `r = s₁+s₂`), `tr P ≤ N_on(I′)`, `Q` Hermitian with `n₊(Q) ≤ b` (paper: `b = p`) — together
with the counting fact `N_on(I′) + 2p ≤ N(I′)` ([eq:Ncount] and the line after it).  Proof exactly as
in the paper: lem:ranktrace at `c = 2` (`RHLinalg.rank_trace_ineq_two`) gives
`r ≥ 2 tr P + 4 tr Q − 4b − ‖P+Q‖_F² = 4 tr Â − 2(tr P + 2b) − ‖Â‖_F²`, and `tr P + 2b ≤ N(I′)`.

UNITS: hat units `Â = A/(aL²)` only [eq:hatunits]. -/
theorem zeroside_rank_core {Ahat P Q : Matrix n n 𝕜}
    (hPQ : Ahat = P + Q) (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {r b : ℕ} (hrank : P.rank ≤ r) (hpos : posIndex hQ ≤ b)
    {Non NI' : ℝ} (htrP : rtrace P ≤ Non) (hNcount : Non + 2 * b ≤ NI') :
    4 * rtrace Ahat - 2 * NI' - frobSq Ahat ≤ r := by
  have h := rank_trace_ineq_two hP hQ hrank hpos
  subst hPQ
  rw [rtrace_add]
  linarith

end MatrixLevel

/-! ### Frobenius-norm bookkeeping

`RHLinalg.frobSq A = Re tr(Aᴴ A)`.  We identify it with the square of Mathlib's (scoped) Frobenius
norm, to get the triangle inequality `‖Ĝ − Ê‖_F ≤ ‖Ĝ‖_F + ‖Ê‖_F` used in prop:zeroside-rank. -/

section Frob
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n]

lemma frobSq_eq_sum_norm_sq (A : Matrix n n 𝕜) : frobSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold frobSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, map_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- `RHLinalg.frobSq A = ‖A‖_F ²` (Mathlib's Frobenius norm, scoped instance). -/
lemma frobSq_eq_norm_sq (A : Matrix n n 𝕜) : frobSq A = ‖A‖ ^ 2 := by
  rw [frobSq_eq_sum_norm_sq, frobenius_norm_def]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

lemma frobSq_nonneg (A : Matrix n n 𝕜) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_norm_sq]; positivity

/-- `‖A‖_F = √(frobSq A)`. -/
lemma norm_eq_sqrt_frobSq (A : Matrix n n 𝕜) : ‖A‖ = Real.sqrt (frobSq A) := by
  rw [frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality in the form used by prop:zeroside-rank:
`‖G − E‖_F² ≤ (‖G‖_F + ‖E‖_F)²`, written with `frobSq` and `√`. -/
lemma frobSq_sub_le (G E : Matrix n n 𝕜) :
    frobSq (G - E) ≤ (Real.sqrt (frobSq G) + Real.sqrt (frobSq E)) ^ 2 := by
  rw [frobSq_eq_norm_sq, ← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le G E) 2

/-- **prop:zeroside-rank, perturbation step** (proof of `prop:zeroside-rank` in the paper),
parameterized by `c ≥ 0` (`c = 4` for `N₀*`/`N₀ˢ`, `c = 6` for `2·N_d`):
with `Â = Ĝ − Ê` and `B ≥ 0` bounding `|tr Ê|` and `‖Ê‖_F`,
`c tr Â − ‖Â‖_F² ≥ c tr Ĝ − ‖Ĝ‖_F² − B (c + 2‖Ĝ‖_F + B)`.
UNITS: hat units. -/
theorem ctr_sub_frobSq_perturb {Ghat Ahat Ehat : Matrix n n 𝕜} (c : ℝ) (hc : 0 ≤ c)
    (hGAE : Ghat = Ahat + Ehat) {B : ℝ} (hB : 0 ≤ B)
    (htrE : |rtrace Ehat| ≤ B) (hfrE : frobSq Ehat ≤ B ^ 2) :
    c * rtrace Ghat - frobSq Ghat - B * (c + 2 * Real.sqrt (frobSq Ghat) + B)
      ≤ c * rtrace Ahat - frobSq Ahat := by
  have hA : Ahat = Ghat - Ehat := by rw [hGAE]; abel
  have htr : rtrace Ahat = rtrace Ghat - rtrace Ehat := by rw [hA, rtrace_sub]
  have hsqE : Real.sqrt (frobSq Ehat) ≤ B := Real.sqrt_le_iff.mpr ⟨hB, hfrE⟩
  have hsqG : 0 ≤ Real.sqrt (frobSq Ghat) := Real.sqrt_nonneg _
  have hfrA : frobSq Ahat ≤ (Real.sqrt (frobSq Ghat) + B) ^ 2 := by
    rw [hA]
    refine (frobSq_sub_le Ghat Ehat).trans ?_
    gcongr
  have hGG : Real.sqrt (frobSq Ghat) ^ 2 = frobSq Ghat := Real.sq_sqrt (frobSq_nonneg _)
  have htrE' : rtrace Ehat ≤ B := (le_abs_self _).trans htrE
  nlinarith [hfrA, hGG, mul_le_mul_of_nonneg_left htrE' hc, htr]

end Frob

section MatrixLevel2

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **prop:zeroside, [eq:zeroside]** (the paper's `prop:zeroside`): "For every `θ ≥ θ₀`,
`s₁ ≥ 2 n₊^θ(G̃) − N(I′)` and `#𝒵(I′) ≥ n₊^θ(G̃)`."

Inputs, as in the paper's proof: lem:weyl (`RHLinalg.weyl_posIndexAbove_le`, needs
`|λᵢ(Ẽ)| ≤ θ` for all `i`, which is `‖Ẽ‖ ≤ θ₀ ≤ θ`), prop:block(i) (`n₊(Ã) ≤ s₁+s₂+p`,
`rank Ã ≤ #𝒵(I′)`), and [eq:Ncount] (`N(I′) ≥ s₁ + 2s₂ + 2p`).
UNITS: tilde units `G̃ = Ã + Ẽ`. -/
theorem zeroside_core {At Et : Matrix n n 𝕜}
    (hAt : At.IsHermitian) (hEt : Et.IsHermitian)
    {θ : ℝ} (hθ : ∀ i, |hEt.eigenvalues i| ≤ θ)
    {s₁ s₂ p cardZ : ℕ} (hblock_pos : posIndex hAt ≤ s₁ + s₂ + p) (hblock_rank : At.rank ≤ cardZ)
    {NI' : ℝ} (hNcount : (s₁ : ℝ) + 2 * s₂ + 2 * p ≤ NI') :
    2 * (posIndexAbove (hAt.add hEt) θ : ℝ) - NI' ≤ s₁ ∧
      posIndexAbove (hAt.add hEt) θ ≤ cardZ := by
  have hweyl : posIndexAbove (hAt.add hEt) θ ≤ posIndex hAt := weyl_posIndexAbove_le hAt hEt hθ
  refine ⟨?_, ?_⟩
  · have h1 : (posIndexAbove (hAt.add hEt) θ : ℝ) ≤ s₁ + s₂ + p := by
      exact_mod_cast hweyl.trans hblock_pos
    linarith
  · exact hweyl.trans ((posIndex_le_rank hAt).trans hblock_rank)

/-- `posIndexAbove` depends only on the matrix, not on the particular Hermitian-ness proof
(convenience for rewriting `G̃ = Ã + Ẽ`). -/
lemma posIndexAbove_congr {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A = B) (θ : ℝ) : posIndexAbove hA θ = posIndexAbove hB θ := by
  subst h; rfl

/-- **[eq:nplus-lower]** (proof of `thm:B` in the paper): lem:CS (`RHLinalg.cauchySchwarz_count`)
applied to `R = G̃`, `θ = θ₀`: if `tr G̃ > θ₀ d` then
`n₊^{θ₀}(G̃) ≥ (tr G̃ − θ₀ d)² / tr G̃²`.  (`d = Fintype.card n`; `tr G̃² = ‖G̃‖_F² = frobSq G̃` for
Hermitian `G̃`.  This is `cauchySchwarz_count` verbatim, re-exported under the paper's equation
name.)  UNITS: tilde units. -/
theorem nplus_lower {Gt : Matrix n n 𝕜} (hGt : Gt.IsHermitian) {θ : ℝ} (hθ : 0 ≤ θ)
    (htr : θ * Fintype.card n < rtrace Gt) :
    (rtrace Gt - θ * Fintype.card n) ^ 2 / frobSq Gt ≤ (posIndexAbove hGt θ : ℝ) :=
  cauchySchwarz_count hGt hθ htr

end MatrixLevel2

/-! ## Part B.  The functions `H`, `F` and the `λ₁` versus `λ` step (paper [eq:Fdef], §6)

Vocabulary from `Zeta23/Defs.lean`: `l T = log(T/2π)`, `ell1 T = l T + 2 log 2 − 1`, `Hfun`, `Ffun`,
`P.L T = P.lam * l T`, `P.lam1 T = P.L T / ell1 T`. -/

section HF
open Real

/-- The constant `c₀ := 2 log 2 − 1 = ℓ₁ − l` (paper §1 Notation / [eq:RvM]); `0 < c₀ < 1`. -/
def c₀ : ℝ := 2 * Real.log 2 - 1

lemma c₀_pos : 0 < c₀ := by
  have := Real.log_two_gt_d9; unfold c₀; linarith

lemma c₀_lt_one : c₀ < 1 := by
  have := Real.log_two_lt_d9; unfold c₀; linarith

lemma ell1_eq (T : ℝ) : ell1 T = l T + c₀ := by simp only [ell1, c₀]; ring

lemma ell1_pos {T : ℝ} (hl : 0 < l T) : 0 < ell1 T := by
  rw [ell1_eq]; have := c₀_pos; linarith

/-- `λ₁ = λ l / (l + c₀)` — unfolded form of `Params.lam1` [eq:ratio]. -/
lemma lam1_eq (P : Params) (T : ℝ) : P.lam1 T = P.lam * l T / (l T + c₀) := by
  simp only [Params.lam1, Params.L, ell1_eq]

/-- `0 ≤ λ − λ₁`, i.e. `λ₁ ≤ λ` (paper §6: "`0 ≤ λ − λ₁ ≤ λ/l`"), for `l > 0`, `λ ≥ 0`. -/
lemma lam1_le (P : Params) (T : ℝ) (hlam : 0 ≤ P.lam) (hl : 0 < l T) : P.lam1 T ≤ P.lam := by
  rw [lam1_eq]
  have hc := c₀_pos
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `λ − λ₁ ≤ λ / l` (paper §6); indeed `λ − λ₁ = λ c₀/(l + c₀)` with `c₀ < 1`. -/
lemma sub_lam1_le (P : Params) (T : ℝ) (hlam : 0 ≤ P.lam) (hl : 0 < l T) :
    P.lam - P.lam1 T ≤ P.lam / l T := by
  rw [lam1_eq]
  have hc := c₀_pos; have hc1 := c₀_lt_one
  have h1 : P.lam - P.lam * l T / (l T + c₀) = P.lam * c₀ / (l T + c₀) := by
    field_simp; ring
  rw [h1, div_le_div_iff₀ (by linarith) hl]
  have h2 : c₀ * l T ≤ l T + c₀ := by nlinarith
  calc P.lam * c₀ * l T = P.lam * (c₀ * l T) := by ring
    _ ≤ P.lam * (l T + c₀) := mul_le_mul_of_nonneg_left h2 hlam

lemma lam1_pos (P : Params) (T : ℝ) (hlam : 0 < P.lam) (hl : 0 < l T) : 0 < P.lam1 T := by
  rw [lam1_eq]; have hc := c₀_pos; positivity

/-- **`H(λ₁) ≥ H(λ) − 1/(λ l)`** (the paper §6, proof of Thm A: "Since `H′(x) = x⁻² − 1/3 ∈ (0,∞)`
is decreasing on `(0,1]` and `0 ≤ λ − λ₁ ≤ λ/l`, we have `H(λ₁) ≥ H(λ) − 1/(λl)`").
We prove it via the exact identity `H(λ) − H(λ₁) = c₀/(λ l) − (λ − λ₁)/3` and `c₀ = 2 log 2 − 1 < 1`.
(Note `λ₁ = L/ℓ₁ ≠ λ`.) -/
theorem Hfun_lam1_ge (P : Params) (T : ℝ) (hlam : 0 < P.lam) (hl : 0 < l T) :
    Hfun P.lam - 1 / (P.lam * l T) ≤ Hfun (P.lam1 T) := by
  have hc := c₀_pos; have hc1 := c₀_lt_one
  have hl1 : 0 < l T + c₀ := by linarith
  have hle := lam1_le P T hlam.le hl
  have key : Hfun P.lam - Hfun (P.lam1 T) = c₀ / (P.lam * l T) - (P.lam - P.lam1 T) / 3 := by
    rw [lam1_eq]
    simp only [Hfun]
    field_simp
    ring
  have : c₀ / (P.lam * l T) ≤ 1 / (P.lam * l T) :=
    div_le_div_of_nonneg_right hc1.le (by positivity)
  linarith

/-- Lipschitz bound for `F` on `[0,1]`: `F(y) − F(x) ≤ y − x` for `0 ≤ x ≤ y ≤ 1`
(paper: "`F′(x) = (1−x²/3)/(1+x²/3)² ∈ (0,1]` on `[0,1]`"), proved by algebra. -/
lemma Ffun_sub_le (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) : Ffun y - Ffun x ≤ y - x := by
  simp only [Ffun]
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sub_nonneg.2 hxy), mul_nonneg (mul_nonneg hx hx) (sub_nonneg.2 hxy),
    sq_nonneg x, sq_nonneg y, mul_nonneg hx (hx.trans hxy), mul_le_mul hxy hxy hx (hx.trans hxy)]

/-- **`F(λ₁) ≥ F(λ) − 1/l`** (the paper §6, proof of Thm B: "`F′(x) = (1−x²/3)/(1+x²/3)² ∈ (0,1]`
on `[0,1]` and `0 ≤ λ − λ₁ ≤ 1/l`, so `F(λ₁) ≥ F(λ) − 1/l`"). -/
theorem Ffun_lam1_ge (P : Params) (T : ℝ) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hl : 0 < l T) :
    Ffun P.lam - 1 / l T ≤ Ffun (P.lam1 T) := by
  have hle := lam1_le P T hlam.le hl
  have hpos := lam1_pos P T hlam hl
  have hsub := sub_lam1_le P T hlam.le hl
  have h1 := Ffun_sub_le (P.lam1 T) P.lam hpos.le hle hlam1
  have h2 : P.lam / l T ≤ 1 / l T := div_le_div_of_nonneg_right hlam1 hl.le
  linarith

/-- `sup_{λ<1} H(λ) = 2/3`, in the quantitative form used for the `λ → 1⁻` step:
for `λ ∈ [1/2, 1]`, `H(λ) ≥ 2/3 − (5/3)(1 − λ)`. -/
lemma Hfun_ge_near_one (lam : ℝ) (h1 : 1 / 2 ≤ lam) (h2 : lam ≤ 1) :
    2 / 3 - 5 / 3 * (1 - lam) ≤ Hfun lam := by
  simp only [Hfun]
  have hlam : 0 < lam := by linarith
  have : 1 / lam ≤ 1 + 2 * (1 - lam) := by
    rw [div_le_iff₀ hlam]; nlinarith
  linarith

/-- For `λ ∈ [0, 1]`, `F(λ) ≥ 3/4 − (1 − λ)` (for the `λ → 1⁻` step of Thm B/C). -/
lemma Ffun_ge_near_one (lam : ℝ) (h1 : 0 ≤ lam) (h2 : lam ≤ 1) :
    3 / 4 - (1 - lam) ≤ Ffun lam := by
  have := Ffun_sub_le lam 1 h1 h2 le_rfl
  rw [Ffun_one] at this; linarith

end HF

/-! ## Part C.  §6 at fixed `T`: the explicit inequality for Theorem A

All quantities are real numbers attached to one fixed `T` (and fixed `λ`, `ϱ`); every error term is
explicit.  Dictionary (paper ↔ arguments): `N = N(T,2T)`, `NII = N(I′∖I) := N(T−D₀,T) + N(2T,2T+D₀)`,
`N0star = N₀*(T,2T)`, `s12 = s₁ + s₂`, `trGh = tr Ĝ`, `frGh = ‖Ĝ‖_F²`, `trAh = tr Â`,
`frAh = ‖Â‖_F²`, `B` = the prop:tail bound for `|tr Ê|` and `‖Ê‖_F` (`≤ 2θ₀/L`). -/

section FixedT

/-- **[eq:zeroside-rank] made explicit** (the paper `prop:zeroside-rank`, second assertion):
"`N₀*(T,2T) ≥ 4 tr Ĝ − ‖Ĝ‖_F² − 2N(T,2T) − O(θ₀L⁻¹(1+‖Ĝ‖_F) + D₀ l)`", here with the `O(·)`
replaced by the explicit `3 N(I′∖I) + B(4 + 2‖Ĝ‖_F + B)`.
Inputs: `hcount` = "`s₁+s₂ ≤ N₀*(T,2T) + N(I′∖I)`"; `hcore` = `zeroside_rank_core` with
`N(I′) = N(T,2T) + N(I′∖I)`; `hpert` = `four_tr_sub_frobSq_perturb`. -/
theorem N0star_lower_explicit
    {N0star s12 : ℕ} {N NII trGh frGh trAh frAh B : ℝ}
    (hcount : (s12 : ℝ) ≤ N0star + NII)
    (hcore : 4 * trAh - 2 * (N + NII) - frAh ≤ s12)
    (hpert : 4 * trGh - frGh - B * (4 + 2 * Real.sqrt frGh + B) ≤ 4 * trAh - frAh) :
    4 * trGh - frGh - 2 * N - 3 * NII - B * (4 + 2 * Real.sqrt frGh + B) ≤ N0star := by
  linarith

/-- Generic fixed-`T` moment lower bound (covers `c = 2` (`4, 2, 3, 4, 1`), `c = 3` (`6, 3, 5, 6, 2`),
and window-general `κ` such as `1/λ₁ + λ₁/3` or `cRatio⁻¹`). -/
theorem count_lower_moment_gen
    {a_tr a_N a_NII a_B scale lower N NII trGh frGh B κ R₁ R₂ : ℝ}
    (ha_tr : 0 ≤ a_tr) (hB : 0 ≤ B)
    (h0 : a_tr * trGh - frGh - a_N * N - a_NII * NII - B * (a_B + 2 * Real.sqrt frGh + B) ≤ scale * lower)
    (htr : N - R₁ ≤ trGh) (hfr : frGh ≤ κ * N + R₂) :
    (a_tr - a_N - κ) * N - (a_tr * R₁ + R₂ + a_NII * NII
        + B * (a_B + 2 * Real.sqrt (κ * N + R₂) + B)) ≤ scale * lower := by
  have htr' : a_tr * (N - R₁) ≤ a_tr * trGh := mul_le_mul_of_nonneg_left htr ha_tr
  have h2 : Real.sqrt frGh ≤ Real.sqrt (κ * N + R₂) := Real.sqrt_le_sqrt hfr
  nlinarith [h0, htr', h2, hB, mul_le_mul_of_nonneg_left h2 hB]

/-- **§6 proof of Thm A, the "`(H(λ₁) − O(𝓔′_T)) N`" line made explicit.**
With `cλ := 1/λ₁ + λ₁/3` (so `4 − cλ − 2 = H(λ₁)`), if `|tr Ĝ − N| ≤ R₁`
("`tr Ĝ = N + O(√X/a)`") and `‖Ĝ‖_F² ≤ cλ N + R₂` ("`‖Ĝ‖_F² ≤ (1/λ₁+λ₁/3)N(1+O(𝓔′_T))`"), then
`N₀*(T,2T) ≥ H(λ₁) N − [4R₁ + R₂ + 3N(I′∖I) + B(4 + 2√(cλ N + R₂) + B)]`. -/
theorem N0star_lower_H
    {N0star N NII trGh frGh B lam₁ R₁ R₂ : ℝ} (hB : 0 ≤ B)
    (h0 : 4 * trGh - frGh - 2 * N - 3 * NII - B * (4 + 2 * Real.sqrt frGh + B) ≤ N0star)
    (htr : |trGh - N| ≤ R₁) (hfr : frGh ≤ (1 / lam₁ + lam₁ / 3) * N + R₂) :
    Hfun lam₁ * N - (4 * R₁ + R₂ + 3 * NII
        + B * (4 + 2 * Real.sqrt ((1 / lam₁ + lam₁ / 3) * N + R₂) + B)) ≤ N0star := by
  have h := count_lower_moment_gen (a_tr := 4) (a_N := 2) (a_NII := 3) (a_B := 4) (scale := 1)
    (R₁ := R₁) (by norm_num) hB (by simpa only [one_mul] using h0) (by linarith [(abs_le.mp htr).1]) hfr
  have hH : Hfun lam₁ = 4 - 2 - (1 / lam₁ + lam₁ / 3) := by simp only [Hfun]; ring
  rw [hH]; linarith

end FixedT

/-! ## Part D.  Unit conversion `Ĝ ↔ G̃` and the trace inputs
(paper §6, proof of Thm A, first lines: "In the units (eq:hatunits), `tr Ĝ = tr G̃/(aL)` and
`‖Ĝ‖_F² = tr G̃²/(aL)²`. By Proposition prop:trace, `tr Ĝ = N + O(√X/a)` … (note that the taper
constant `a` cancels). By (eq:tr2) … `‖Ĝ‖_F² ≤ … = (1/λ₁ + λ₁/3) N (1 + O(𝓔′_T))`") -/

section Units
open Complex

variable {m : Type*} [Fintype m]

lemma rtrace_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) : rtrace ((c : ℂ) • M) = c * rtrace M := by
  unfold rtrace
  rw [Matrix.trace_smul, smul_eq_mul]
  simp

lemma frobSq_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) :
    frobSq ((c : ℂ) • M) = c ^ 2 * frobSq M := by
  rw [frobSq_eq_sum_norm_sq, frobSq_eq_sum_norm_sq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply, mul_pow, sq_abs]

variable (P : Params) (T : ℝ)

omit [Fintype m] in
/-- `G̃ = L⁻¹ • G` with the scalar written as a real cast. -/
lemma tilde_eq (M : Matrix m m ℂ) : P.tilde T M = (((P.L T)⁻¹ : ℝ) : ℂ) • M := by
  simp [Params.tilde]

omit [Fintype m] in
/-- `Ĝ = (aL²)⁻¹ • G` with the scalar written as a real cast [eq:hatunits]. -/
lemma hat_eq (M : Matrix m m ℂ) : P.hat T M = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • M := by
  simp [Params.hat]

omit [Fintype m] in
/-- `Ĝ = (aL)⁻¹ • G̃`: hat units are tilde units divided by `aL` ([eq:hatunits] vs [eq:Gdef]). -/
lemma hat_eq_smul_tilde (M : Matrix m m ℂ) :
    P.hat T M = (((P.a T * P.L T)⁻¹ : ℝ) : ℂ) • P.tilde T M := by
  rw [hat_eq, tilde_eq, smul_smul, ← ofReal_mul]
  congr 1
  push_cast
  ring

/-- "`tr Ĝ = tr G̃ /(aL)`" (paper §6). -/
lemma rtrace_hat (M : Matrix m m ℂ) :
    rtrace (P.hat T M) = (P.a T * P.L T)⁻¹ * rtrace (P.tilde T M) := by
  rw [hat_eq_smul_tilde, rtrace_smul_ofReal]

/-- "`‖Ĝ‖_F² = tr G̃² /(aL)²`" (paper §6), with `tr G̃² = ‖G̃‖_F²`. -/
lemma frobSq_hat (M : Matrix m m ℂ) :
    frobSq (P.hat T M) = ((P.a T * P.L T)⁻¹) ^ 2 * frobSq (P.tilde T M) := by
  rw [hat_eq_smul_tilde, frobSq_smul_ofReal]

/-- The prime-side trace computed entrywise: `rtrace (G̃ᵖʳⁱᵐᵉ) = P.trGtilde T`
(Defs: `trGtilde := L⁻¹ Σ_k G_{kk}`). -/
lemma rtrace_tilde_Gp : rtrace (P.tilde T (P.Gp T)) = P.trGtilde T := by
  rw [tilde_eq, rtrace_smul_ofReal]
  simp [Params.trGtilde, rtrace, Matrix.trace, Params.Gp]

/-- The prime-side Frobenius norm computed entrywise: `frobSq (G̃ᵖʳⁱᵐᵉ) = P.trGtildeSq T`
(Defs: `trGtildeSq := (L⁻¹)² Σ_{k,l} G_{kl}²`). -/
lemma frobSq_tilde_Gp : frobSq (P.tilde T (P.Gp T)) = P.trGtildeSq T := by
  rw [tilde_eq, frobSq_smul_ofReal, frobSq_eq_sum_norm_sq]
  simp [Params.trGtildeSq, Params.Gp, sq_abs]

end Units

section TraceInputs

/-- **"`tr Ĝ = N + O(√X/a)` (note that the taper constant `a` cancels)"** (paper §6 / prop:trace).
From [eq:tr1] first form `|tr G̃ − a L N| ≤ C·L·√X`:
`|tr G̃/(aL) − N| ≤ C √X / a` — the main term is exactly `N`, independent of `a`. -/
theorem trGhat_sub_N_le {a L N trGt C sqX : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : |trGt - a * L * N| ≤ C * (L * sqX)) :
    |(a * L)⁻¹ * trGt - N| ≤ C * sqX / a := by
  have haL : 0 < a * L := mul_pos ha hL
  have e : (a * L)⁻¹ * trGt - N = (a * L)⁻¹ * (trGt - a * L * N) := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 haL), ← div_eq_inv_mul, div_le_iff₀ haL]
  calc |trGt - a * L * N| ≤ C * (L * sqX) := h
    _ = C * sqX / a * (a * L) := by field_simp

/-- The algebra behind "`‖Ĝ‖_F² ≤ (T/(2πLa²))(ℓ₁² + L²/3)(1+O(𝓔′)) = … = (1/λ₁ + λ₁/3) N (1+O(𝓔′))`":
`(aL)⁻² · (TL/2π)(ℓ₁² + L²/3) = a⁻² · (1/λ₁ + λ₁/3) · (Tℓ₁/2π)` exactly, where `λ₁ = L/ℓ₁`. -/
lemma mainTr2_hat_identity {a L T ℓ₁ : ℝ} (ha : a ≠ 0) (hL : L ≠ 0) (hℓ₁ : ℓ₁ ≠ 0) :
    ((a * L)⁻¹) ^ 2 * (T * L / (2 * Real.pi) * (ℓ₁ ^ 2 + L ^ 2 / 3))
      = (a ^ 2)⁻¹ * (1 / (L / ℓ₁) + (L / ℓ₁) / 3) * (T * ℓ₁ / (2 * Real.pi)) := by
  field_simp

/-- **"`‖Ĝ‖_F² ≤ (1/λ₁ + λ₁/3) N (1 + O(𝓔′_T))`" made explicit.**  From [eq:tr2] (second form,
upper half) `tr G̃² ≤ (1 + C𝓔)(TL/2π)(ℓ₁² + L²/3)` and Riemann–von Mangoldt in the form
`Tℓ₁/2π ≤ N + R_N` [eq:RvM], with `K := (1 + C𝓔)/a²` and `cλ := 1/λ₁ + λ₁/3`:
`‖Ĝ‖_F² = tr G̃²/(aL)² ≤ cλ N + cλ((K − 1) N + K R_N)`.  (The second summand is the explicit `R₂`.) -/
theorem frobGhat_le {a L T ℓ₁ trG2 C calE N RN : ℝ} (ha : 0 < a) (hL : 0 < L) (hℓ₁ : 0 < ℓ₁)
    (hK : 0 ≤ 1 + C * calE)
    (htr2 : trG2 - T * L / (2 * Real.pi) * (ℓ₁ ^ 2 + L ^ 2 / 3)
              ≤ C * calE * (T * L / (2 * Real.pi) * (ℓ₁ ^ 2 + L ^ 2 / 3)))
    (hRvM : T * ℓ₁ / (2 * Real.pi) ≤ N + RN) :
    ((a * L)⁻¹) ^ 2 * trG2
      ≤ (1 / (L / ℓ₁) + (L / ℓ₁) / 3) * N
        + (1 / (L / ℓ₁) + (L / ℓ₁) / 3) * (((1 + C * calE) / a ^ 2 - 1) * N
            + (1 + C * calE) / a ^ 2 * RN) := by
  set M := T * L / (2 * Real.pi) * (ℓ₁ ^ 2 + L ^ 2 / 3) with hM
  set cl := 1 / (L / ℓ₁) + (L / ℓ₁) / 3 with hcl
  have hcl0 : 0 ≤ cl := by rw [hcl]; positivity
  have h1 : trG2 ≤ (1 + C * calE) * M := by linarith
  have h2 : ((a * L)⁻¹) ^ 2 * trG2 ≤ ((a * L)⁻¹) ^ 2 * ((1 + C * calE) * M) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h3 : ((a * L)⁻¹) ^ 2 * ((1 + C * calE) * M)
      = (1 + C * calE) / a ^ 2 * cl * (T * ℓ₁ / (2 * Real.pi)) := by
    have := mainTr2_hat_identity (T := T) ha.ne' hL.ne' hℓ₁.ne'
    rw [← hM, ← hcl] at this
    calc ((a * L)⁻¹) ^ 2 * ((1 + C * calE) * M) = (1 + C * calE) * (((a * L)⁻¹) ^ 2 * M) := by ring
      _ = (1 + C * calE) * ((a ^ 2)⁻¹ * cl * (T * ℓ₁ / (2 * Real.pi))) := by rw [this]
      _ = _ := by ring
  have hKa : 0 ≤ (1 + C * calE) / a ^ 2 := by positivity
  have h4 : (1 + C * calE) / a ^ 2 * cl * (T * ℓ₁ / (2 * Real.pi))
      ≤ (1 + C * calE) / a ^ 2 * cl * (N + RN) :=
    mul_le_mul_of_nonneg_left hRvM (mul_nonneg hKa hcl0)
  calc ((a * L)⁻¹) ^ 2 * trG2 ≤ (1 + C * calE) / a ^ 2 * cl * (N + RN) := by linarith
    _ = cl * N + cl * (((1 + C * calE) / a ^ 2 - 1) * N + (1 + C * calE) / a ^ 2 * RN) := by ring

end TraceInputs

end Assembly
end Zeta23

end
