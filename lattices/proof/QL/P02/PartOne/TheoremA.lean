/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.CoinsTime.Sis
import QL.Algo.Lattice.Basis.Solve
public import QL.P02.CoinsTime.Solve
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Theorem A: the algorithms and their success probability -/

public section

namespace QL.P02

open Real Common Alg End

variable {n m k : ℕ}

/-! ## Theorems 6.6 and 8.3 with the trials from a combining procedure -/

section
variable {q : Fin m → ℕ} {r : Fin m → ℚ} {h ε : ℝ} {δ b η rs : ℚ}

/-- Theorem 6.6 for the parameters of the trials of Proposition A.4. -/
theorem CombNumbers.minima {diff} (hn : CombNumbers n q r h ε δ b (3 / 2) η rs) {B : RatMatrix n n}
    (hB : Common.HasIndependentColumns B) :
    let K : ℚ := 2 * trialK 1 n m δ b η rs
    FromTrials ε b (3 / 2) (0.4 * δ) K η (fun q => TrialPair b q.1 q.2) diff (trialJ n (0.4 * δ) K)
      ((fromTrials b (3 / 2) (0.4 * δ) K η (cols B)).bind fun l => .pure (some (toFn l)))
      (fun o => ∀ v ∈ o, ∀ i, toSpace (v i) ∈ Common.latticeOf B)
      fun o => ∃ v ∈ o, ApproxSmooth ε (latL (cols B)) (12 * b) fun i => toSpace (v i) := by
  rw [show (12 * b : ℝ) = 8 * b * (3 / 2 : ℚ) by push_cast; ring]
  exact (fromTrials_spec hn.trialParams hn.le_eta (indep_cols.2 hB)).toFn hB

/-- Theorem 8.3 for the parameters of the trials of Proposition A.4. -/
theorem CombNumbers.closest (hn : CombNumbers (k + 1) q r h ε δ b (3 / 2) η rs) {x : RatMatrix k k × QVec k}
    (hx : Common.HasIndependentColumns x.1) :
    let K : ℚ := 2 * trialK 1 (k + 1) m δ b η rs
    FromTrials ε b (3 / 2) (0.4 * δ) K η (fun q => TrialPair b q.1 q.2) True (closestJ (k + 1) b (3 / 2) (0.4 * δ) K η)
      ((closest b (3 / 2) (0.4 * δ) K η (cols x.1) x.2).bind fun v => .pure (some v))
      (fun o => ∀ v ∈ o, toSpace v ∈ Common.latticeOf x.1) fun o => ∃ v ∈ o,
        (CVP k (30 * b * integerSmoothing ε)).IsSolution x v := by
  rw [show (30 * b : ℝ) = 20 * b * (3 / 2 : ℚ) by push_cast; ring]
  exact cvp_spec hn.le_eta hn.trialParams hx

end

/-! ## Theorem A -/

variable {q bsq : ℕ} {δ : ℚ} {𝒪 : SisOrc n m q} [NeZero q]

/-- The hypotheses of Theorem A on the numbers. -/
abbrev SisNumbers (n m q bsq : ℕ) (δ : ℚ) : Prop := RootNumbers cA n m q bsq δ

namespace SisNumbers

section
variable {q : ℕ} (h : SisNumbers n m q bsq δ)
include h

private theorem comb {e : ℕ} {δ' : ℚ} (pos : 0 < δ') (le : δ' ≤ 1) (he : 20 ≤ e) :
    CombNumbers n (fun _ : Fin m => q) 1 √bsq (epsPow n m δ' e) δ' (rootApx (bsq * n)) (3 / 2)
      (etaApx (epsPow n m δ' e)) 1 :=
  ⟨h.params pos le he, one_pos, fun _ => le_rfl, fun _ => le_rfl, fun _ => by simpa using h.klein (by decide)⟩

/-- The numbers in the proof of (a). -/
theorem comb_minima : CombNumbers n (fun _ : Fin m => q) 1 √bsq (epsPow n m δ cA) δ (rootApx (bsq * n)) (3 / 2)
    (etaApx (epsPow n m δ cA)) 1 := h.comb h.pos h.le_one (by decide)

private theorem unitDelta_mem : 0 < unitDelta m bsq δ ∧ unitDelta m bsq δ ≤ 1 := by
  logs [unitDelta, Nat.sqrt_pos.2 h.one_le_bsq, h.one_le, h.pos, h.le_one]

/-- The numbers in the proof of (b). -/
theorem comb_closest : CombNumbers n (fun _ : Fin m => q) 1 √bsq (epsPow n m (unitDelta m bsq δ) cClosest)
    (unitDelta m bsq δ) (rootApx (bsq * n)) (3 / 2) (etaApx (epsPow n m (unitDelta m bsq δ) cClosest)) 1 :=
  h.comb h.unitDelta_mem.1 h.unitDelta_mem.2 le_rfl

/-- The end of the proof of (a). -/
theorem minima_of_approxSmooth {B : RatMatrix n n} {v : Fin n → QVec n}
    (hv : ApproxSmooth (epsPow n m δ cA) (latL (cols B)) (12 * rootApx (bsq * n)) fun i => toSpace (v i)) :
    (MinimaFiltration n (cA * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v ∧
      Covers B (cA * √bsq * √n) ((δ / (n * m)) ^ cA) v :=
  h.minima_covers le_rfl hv

/-- The approximation factor `20 b P η_ε(ℤ) = O(β √(n lg(n m β / δ)))` in the proof of (b). -/
theorem cvp_factor_le : 30 * rootApx (bsq * n) * integerSmoothing (epsPow n m (unitDelta m bsq δ) cClosest) ≤
    cA * √bsq * √(n * logb 2 (n * m * √bsq / δ)) := by
  have hp := h.comb_closest.toParams
  have inv_le : (epsPow n m (unitDelta m bsq δ) cClosest : ℝ)⁻¹ ≤ (n * m * √bsq / δ) ^ (2 * 20) := by
    logs [epsPow, cClosest, unitDelta, nat_sqrt_le_real_sqrt (a := bsq), Nat.sqrt_pos.2 h.one_le_bsq, h.le_one, h.pos,
      h.one_le_bsq]
  have eta_le : integerSmoothing (epsPow n m (unitDelta m bsq δ) cClosest) ≤ 3.1 * √(logb 2 (n * m * √bsq / δ)) :=
    etaZ_le_sqrt_logb hp.eps_pos hp.eps_small (by logs [h.le_one, h.pos, h.one_le_bsq]) inv_le (by norm_num)
      (by norm_num)
  calc _ ≤ 30 * (1.01 * √bsq * √n) * (3.1 * √(logb 2 (n * m * √bsq / δ))) := by
        gcongr
        exact h.root_le
    _ = 93.93 * √bsq * √(n * logb 2 (n * m * √bsq / δ)) := by rw [sqrt_mul n.cast_nonneg]; ring
    _ ≤ _ := by gcongr; norm_num [cA]

end

variable (h : SisNumbers n m q bsq δ) (h𝒪 : δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _))
include h h𝒪

/-- The trials in the proof of (a). -/
theorem trials_sis (x : (trialSig n).Query) (pair : TrialPair (rootApx (bsq * n)) x.1 x.2) :
    let (ε, b) := (epsPow n m δ cA, rootApx (bsq * n))
    ∃ ν ∈ trialLaws n ε b (3 / 2) (0.4 * δ) (2 * trialK 1 n m δ b (etaApx ε) 1) False x,
      (combTrial 1 (sisText bsq) δ b (etaApx ε) 1 0 x).Dist (askLaws (fun _ => sisBd m bsq) 𝒪.spec) ν :=
  (coinTrial_sisText h.comb_minima h𝒪 pair).exists_law (h.comb_minima.le_trialK pair)

/-- The trials in the proof of (b). -/
theorem trials_unit [NeZero m] (x : (trialSig n).Query) (pair : TrialPair (rootApx (bsq * n)) x.1 x.2) :
    let (δ₀, b) := (unitDelta m bsq δ, rootApx (bsq * n))
    let ε := epsPow n m δ₀ cClosest
    ∃ ν ∈ trialLaws n ε b (3 / 2) (0.4 * δ₀) (2 * trialK 1 n m δ₀ b (etaApx ε) 1) True x,
      (combTrial 1 (unitText bsq) δ₀ b (etaApx ε) 1 (n + 2) x).Dist (askLaws (fun _ => sisBd m bsq) 𝒪.spec) ν :=
  (coinTrial_unitText rfl h.comb_closest h𝒪 pair).exists_law (h.comb_closest.le_trialK pair)

end SisNumbers

section
variable (h : SisNumbers n m q bsq δ) (h𝒪 : δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _)) {B : RatMatrix n n}
  (hB : Common.HasIndependentColumns B)
include h hB

theorem sure_thmA₁ : (thmA₁ n m q bsq δ B).Sure ⊤ fun o => ∀ v ∈ o, ∀ i, toSpace (v i) ∈ Common.latticeOf B :=
  .step_bind <| .step_bind <| .step_bind (h.comb_minima.minima (diff := False) hB).sure_subst

include h𝒪

/-- P02 Theorem A (a); P03 Theorem 4.5: the success probability. -/
theorem prob_thmA₁ : (thmA₁ n m q bsq δ B).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
    (fun o => ¬∃ v ∈ o, (MinimaFiltration n (cA * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v ∧
      Covers B (cA * √bsq * √n) ((δ / (n * m)) ^ cA) v) ≤ .ofReal (2⁻¹ ^ (n + 2)) :=
  (prob_mono fun _ _ bad ⟨v, e, hv⟩ => bad ⟨v, e, h.minima_of_approxSmooth hv⟩).trans
    ((h.comb_minima.minima hB).prob_subst h.comb_minima.eta_le (h.trials_sis h𝒪))

/-- The vectors of Theorem A (a) approximate the smoothing filtration. -/
theorem prob_thmA₁_filtered : (thmA₁ n m q bsq δ B).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
    (SmoothingFiltration n ((δ / (n * m)) ^ cA) (cA * √bsq * √n)).IsSolution B v) ≤ .ofReal (2⁻¹ ^ (n + 2)) := by
  have factor_le : 12 * rootApx (bsq * n) ≤ cA * √bsq * √n := h.factor_le.trans (by gcongr; norm_num [cA])
  refine (prob_mono fun _ _ bad ⟨v, e, hv⟩ => bad ⟨v, e, ?_⟩).trans
    ((h.comb_minima.minima hB).prob_subst h.comb_minima.eta_le (h.trials_sis h𝒪))
  simpa [epsPow] using (hv.mono factor_le).filtered

end

variable [NeZero m] (h : SisNumbers (k + 1) m q bsq δ) {x : RatMatrix k k × QVec k}
include h

theorem sure_thmA₂ (hx : Common.HasIndependentColumns x.1) :
    (thmA₂ k m q bsq δ x).Sure ⊤ fun o => ∀ v ∈ o, toSpace v ∈ Common.latticeOf x.1 :=
  .step_bind <| .step_bind <| .step_bind (h.comb_closest.closest hx).sure_subst

/-- P02 Theorem A (b); P03 Theorem 4.5: the success probability. -/
theorem prob_thmA₂ {𝒪 : SisOrc (k + 1) m q} (h𝒪 : δ ≤ 𝒪.success (SIS (k + 1) m q √bsq) (uniformLaw _))
    (hx : Common.HasIndependentColumns x.1) :
    (thmA₂ k m q bsq δ x).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (CVP k (cA * √bsq * √((k + 1 : ℕ) * logb 2 ((k + 1 : ℕ) * m * √bsq / δ)))).IsSolution x v) ≤
        .ofReal (2⁻¹ ^ (k + 3)) :=
  (prob_mono fun _ _ bad ⟨v, e, hv⟩ => bad ⟨v, e, (sub_CVP h.cvp_factor_le x hx).2 v hv⟩).trans
    ((h.comb_closest.closest hx).prob_subst h.comb_closest.eta_le (h.trials_unit h𝒪))

end QL.P02
