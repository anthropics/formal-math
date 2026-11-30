/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Major.Weyl
public import QL.P01.Weyl.Full
public import QL.P01.WeylLattice.Duality
public import QL.P01.Round.RankOne
import QL.P01.Major.SpecialShapes
import QL.P01.Major.Normal

/-! # (Weak duality), (Product) and (Rank one) of Proposition 17.9

(Square root) is Section 21 and (Improvement) is Section 22. -/

public section

namespace QL

open NumberField Shape Alg

variable {δ : ℕ}

namespace LatData

section

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] (U : LatData E (Fin δ)) {ν ν' : Shape δ}

/-- If `b h` is `𝒪`-valued on `U` for an integer `b ≥ 1`, it is an integral form (Remark 17.10, Theorem 17.16). -/
theorem isIntegralForm_smul {b : ℕ} (pos : 0 < b) (valued : U.lat.HasIntegralValues ((b : E) • U.T)) :
    U.lat.IsIntegralForm ((b : E) • U.T) := by
  refine HermitianLattice.isIntegralForm_iff.2 ⟨fun v => ?_, valued⟩
  rw [Matrix.map_smul_ringHom]
  exact (U.pos v).smul (by simpa using pos)

/-- `(1, 1, 1)` is a majorized form on `L_0 = 𝒪`. -/
theorem isMajorized_unit : (U.weylN 0).IsMajorized ⟨1, 1, 1⟩ := by
  simpa [MForm.ofForm, ssForm_zero] using
    (U.weylN 0).isMajorized_of_rank_one (s := 1) U.isIntegralForm_one (by simp [ssForm_zero, TotLe.refl])

theorem spannedByReal_flagLineFull {W : ℕ → U.lat.Saturated} (hW : IsFlagFor ν W) :
    (U.weylN ν).SpannedByReal (flagLineFull ν W) := fun v =>
  let ⟨x, hx, e⟩ := hW.exists_spanAt v
  ⟨x, ⟨_, hx, funext fun Q => congrArg Complex.ofReal (yMat_mulVec_apply x Q)⟩, e⟩

variable {U}

/-- Weak duality for majorized forms on `L_ν`. -/
theorem two_mul_eval_le {c : MForm E (SST ν)} (h : (U.weylN ν).IsMajorized c) {W : ℕ → U.lat.Saturated}
    (hW : IsFlagFor ν W) : 2 * ν.eval (fun g => U.lat.metric.degree (W g).1) ≤ c.logBound := by
  have := h.two_mul_deg_le (U.lat_weyl ν ▸ hW.flagLineFull_le :) hW.rk_flagLineFull (U.spannedByReal_flagLineFull hW)
  rwa [weylN_toLat, lat_weyl, hW.deg_flagLineFull] at this

variable {m g : ℕ} {c : MForm E (SST (m • ω δ g))}

/-- Proposition 17.9 (Weak duality), first assertion. -/
theorem rule_weak (h0 : 0 < g) (hg : g < δ) (h : (U.weylN (m • ω δ g)).IsMajorized c) {W : U.lat.Saturated}
    (hW : moduleRank W.1 = g) : 2 * m * U.lat.metric.degree W.1 ≤ c.logBound := by
  simpa [eval_ω_of_pos h0 hg.le, mul_assoc] using two_mul_eval_le h (isFlagFor_const m hW)

/-- Proposition 17.9 (Weak duality), last assertion. -/
theorem rule_weak_dmax (h0 : 0 < g) (hg : g < δ) (h : (U.weylN (m • ω δ g)).IsMajorized c) :
    2 * m * U.lat.degree.dmax g ≤ c.logBound := by
  obtain ⟨W, hW, e⟩ := U.lat.degree.exists_deg_eq_dmax (hg.le.trans U.lat.rk_fin.ge)
  exact e ▸ rule_weak h0 hg h hW

/-- PAPER. Proposition 17.9 (Product). -/
theorem rule_product {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {U : LatData E (Fin δ)}
    {c : MForm E (SST ν)} {c' : MForm E (SST ν')} (h : (U.weylN ν).IsMajorized c) (h' : (U.weylN ν').IsMajorized c') :
    (U.weylN (ν + ν')).IsMajorized (c.prod c' ((ssAdd ν ν').map Int.cast)) ∧
      (c.prod c' ((ssAdd ν ν').map Int.cast)).logBound = c.logBound + c'.logBound :=
  ⟨h.satProd h' (U.isSatProd_weylN ν ν'), h.logBound_prod h' _⟩

end

/-- PAPER. Proposition 17.9 (Weak duality). The supremum is `d_U(g)`. -/
theorem weak_duality {k m g : ℕ} {U : LatData (EN k) (Fin δ)} {c : MForm (EN k) (SST (m • ω δ g))} (h0 : 0 < g)
    (hg : g < δ) (h : (U.weylN (m • ω δ g)).IsMajorized c) :
    (∀ W : U.lat.Saturated, moduleRank W.1 = g → 2 * m * U.lat.metric.degree W.1 ≤ c.logBound) ∧
      2 * m * sSup ((fun W : U.lat.Saturated => U.lat.metric.degree W.1) '' {W | moduleRank W.1 = g}) ≤ c.logBound :=
  ⟨fun _ => rule_weak h0 hg h, rule_weak_dmax h0 hg h⟩

/-- Proposition 17.9 (Rank one): the output, for every sampling oracle. The calls and their expected number are
`rankOne_abides` and `rankOne_wp`. -/
theorem rule_one [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {k : ℕ} (U : LatData (EN k) (Fin δ)) (l : ℕ)
    [Enumeration (SST (l • ω δ δ))] : Sure ⊤ (U.weyl (l • ω δ δ)).rankOne fun c =>
    (U.weylN (l • ω δ δ)).IsMajorized c ∧ c.logBound ≤ 2 * l * U.lat.deg + cphi (2 ^ k) := by
  simpa only [deg_weyl_top, mul_assoc] using (U.weyl (l • ω δ δ)).rankOne_isMajorized (S := U.weylN _) rfl

end LatData

end QL
