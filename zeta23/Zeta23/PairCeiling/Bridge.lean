/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/PairCeiling/Bridge.lean — from the GRID certificate (NumericCert: bounds on Dleft/Dright/Egrid/D1/E1 for the form factor S) to the
INTERVAL hypotheses of the stability lemma (Stability/Grid: Dfun/Efun of the atom masses s j := S j / N on [0,1]).
 §1 dictionary: Csum s m = T S m / N; Dfun s N (m/N) = Dright S N m; on the open cell (m/N,(m+1)/N), Dfun = Csum s m − t²/2 lies between
    Dleft S N (m+1) and Dright S N m (D decreases between atoms); Efun s N (m/N) = Egrid S N m.
 §2 sup bridges: grid one-sided bounds ⇒ |Dfun| ≤ B₁ on [0,1]; and |Egrid j| + |D^±_i|/N ≤ B₂ (all i, j) ⇒ |Efun| ≤ B₂ on [0,1]
    (Efun x − Efun(m/N) = ∫_{m/N}^x Dfun, |x − m/N| ≤ 1/N).
 §3 the package for a certificate: EnclOK ⇒ the four hypotheses the ceiling-stability theorem consumes.
-/
import Zeta23.PairCeiling.Grid
import Zeta23.PairCeiling.NumericCert

open scoped BigOperators
open MeasureTheory Set Finset

noncomputable section

namespace Zeta23
namespace PairCeiling

variable {S : ℕ → ℝ} {N : ℕ}

/-! ## §1. Dictionary between the atom masses s = S/N and the form factor S -/

/-- the atom masses of a configuration with form factor S. -/
def massOf (S : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := fun j => S j / N

lemma Csum_massOf (m : ℕ) : Csum (massOf S N) m = T S m / N := by
  induction m with
  | zero => simp [T_zero]
  | succ m ih => rw [Csum_succ, ih, T_succ]; simp [massOf, add_div]

/-! ## §2. The sup bridges -/

/-- E at a grid point is Egrid. -/
lemma Efun_grid_eq_Egrid (hN : 0 < N) {m : ℕ} (hm : m ≤ N) : Efun (massOf S N) N ((m : ℝ) / N) = Egrid S N m := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Efun_grid hN hm]
  clear hm
  induction m with
  | zero => simp [Egrid, U_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Csum_massOf]
    unfold Egrid
    rw [U_succ]
    push_cast
    field_simp
    ring

/-! ## §3. The package consumed by the ceiling-stability theorem -/

end PairCeiling
end Zeta23

end
