/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Square.Root
import QL.P01.Maps.Text
import QL.P01.Weyl.Dim
import QL.P01.Weyl.Product
import QL.P01.Maps.Proj
public import QL.Text.Alg.Cost.Events

/-! # The square-root step on the lattices `L_ν` as an algorithm (Proposition 21.14) -/

public section

namespace QL.Square

open Real Alg Maps
open scoped ENNReal

variable {δ : ℕ} {ν : Shape δ}

theorem sqrt_epsRootSq (α : Path ν ν) : √(epsRootSq α) = epsRoot α := by
  rw [epsRootSq, epsRoot]
  push_cast
  rw [sqrt_mul (by positivity), sqrt_div (by positivity), sqrt_sq (by positivity), div_eq_mul_inv]

theorem epsRootSq_pos (α : Path ν ν) : 0 < epsRootSq α :=
  mod_cast sqrt_pos.1 (sqrt_epsRootSq α ▸ epsRoot_pos α)

instance : Nonempty (Path ν ν) := not_isEmpty_iff.1 fun _ => by
  simpa [(dimV_pos ν).ne'] using (decompHyp_path ν ν).sum_dimV

variable {k : ℕ} {U : LatData (EN k) (Fin δ)} {c : ∀ α : Path ν ν, MForm (EN k) (SST α.shape)}

private theorem valid : (rootFiltered U (varpi (Path.R (ν := ν) (ν' := ν)) (EN k))).Valid (U.weyl ν).lat :=
  valid_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U)

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

variable (c) in
/-- The numbers `ϱ_α` of the proof of Proposition 21.14. -/
@[expose] noncomputable def rootRho (α : Path ν ν) : ℚ := nearRho (2 ^ k) (mRoot δ ν.cols) (epsRootSq α) (c α).s

variable (hc : ∀ α, (U.weylN α.shape).IsMajorized (c α))
include hc

theorem near_rootRho (α : Path ν ν) :
    Near (rootRho c α) (Theta0 (2 ^ k : ℕ) (mRoot δ ν.cols) * epsRoot α * √(c α).s) := by
  rw [← sqrt_epsRootSq]
  exact near_nearRho Nat.one_le_two_pow (one_le_mRoot ..) (epsRootSq_pos α) (hc α).s_pos

theorem given_root : (rootFiltered U (varpi Path.R (EN k))).Given c (rootRho c) Finset.univ (mRoot δ ν.cols) where
  one_le := by exact_mod_cast one_le_mRoot δ ν.cols
  card_le α _ v := by exact_mod_cast card_Z_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U) α v
  maj α _ := hc α
  le α _ := by simpa [rootFiltered, filteredAll] using (near_rootRho hc α).le

/-- Proof of 21.14, Step 1: for every sampling oracle the output is `(F, s T, s)` with `X ≃ 16 ∑ ϱ_α`, an integral form
`F` with `3/4 X T ≤ F ≤ 5/4 X T`, by Corollary 19.6, and `s = 5/4 X rk L_ν`. -/
theorem root_form : Sure ⊤ (root U ν c) fun r => ∃ (X : ℚ) (F : Matrix (SST ν) (SST ν) (EN k)),
    Near X (16 * ∑ α, (rootRho c α : ℝ)) ∧ (U.weyl ν).lat.IsIntegralForm F ∧
      TotLe (((3 / 4 * X : ℚ) : EN k) • ssForm ν U.T) F ∧ TotLe F (((5 / 4 * X : ℚ) : EN k) • ssForm ν U.T) ∧
      r = .ofForm F (ssForm ν U.T) (5 / 4 * X * dimV ν) := by
  have hX : Near (nearX (∑ α, rootRho c α)) (16 * ∑ α, (rootRho c α : ℝ)) := by
    have : Near (nearX (∑ α, rootRho c α)) (16 * (∑ α, rootRho c α : ℚ)) := simeq_spec (by
      push_cast
      exact mul_pos (by norm_num) (Finset.sum_pos (fun α _ => (near_rootRho hc α).pos) Finset.univ_nonempty))
    simpa using this
  refine (plain_rootText U).sure_bind (.step_bind (.step_bind (.step_bind
    (.bind (valid.sqrtStep_sure (U.weyl ν).over (given_root hc) (by exact_mod_cast hX.le)) fun F hF => ?_))))
  exact .step ⟨_, F, hX, hF.1, hF.2.1, hF.2.2, by rw [← dimV_eq_card]; rfl⟩

/-- Proof of Proposition 21.14 (trusted form: `computes_root`): (Square root) of Proposition 17.9 holds with the
constant `Const.Cz`, for every sampling oracle; for the shapes `λ(α)` see `shape_le_two_smul` and `cols_shape_le`. -/
theorem root_sure (hδ : 2 ≤ δ) (h0 : ν ≠ 0) :
    Sure ⊤ (root U ν c) fun r => ∀ Ω, (∀ α, (c α).logBound ≤ Ω) → IsRoot U (2 ^ k) Ω r :=
  (root_form hc).mono fun _ ⟨_, _, hX, hF, lo, hi, e⟩ _ hΩ =>
    e ▸ isRoot_ofForm U hδ h0 Nat.one_le_two_pow hΩ (near_rootRho hc) hX hF lo hi

omit [Pow2Rule.Sound] in
/-- The calls are made on sampling instances of dimension at most `N (1 + 2 l)^(δ (δ - 1) / 2)`. -/
theorem root_asks : Asks ⊤ (root U ν c) (OnInstance (2 ^ k * (1 + 2 * ν.cols) ^ (δ * (δ - 1) / 2))) := by
  refine (plain_rootText U).asks_bind (.step_bind (.step_bind (.step_bind (.bind
    (Filtered.sqrtStep_onInstance (U.weyl ν).pos.isSymm hc
      (fun α => ⟨(dimV_pos _).trans_eq (dimV_eq_card _), Nat.mul_le_mul_left _ ?_⟩) _) fun _ _ => .step))))
  rw [← dimV_eq_card]
  exact (dimV_le _).trans (by gcongr; exact cols_shape_le α)

/-- For a Gaussian oracle: `#𝒜(ν,ν) ≤ dim V_ν` randomized roundings; `x` bounds the price of a call. -/
theorem root_wp {p : SamplingAndCoins.Query → ℝ≥0∞} {τ x : ℝ≥0∞} (hp : ∀ q, p q ≤ x) :
    (root U ν c).wp (gauss.fn p) τ 0 ≤ τ + dimV ν * (τ + 2 * (τ + x)) :=
  ((plain_rootText U).wp ..).trans_le <| (valid.sqrtStep_wp (U.weyl ν).over (given_root hc) fun q _ => hp q).trans <| by
    gcongr
    exact_mod_cast Path.card_le ν ν

theorem root_events : (root U ν c).events gauss ≤ 1 + dimV ν * 5 :=
  (root_wp hc (x := 1) fun _ => le_rfl).trans_eq (by norm_num)

end QL.Square
