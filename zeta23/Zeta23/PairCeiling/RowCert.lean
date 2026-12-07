/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/PairCeiling/RowCert.lean — an integer certificate format for NEAR-CUE grid laws (NearCUE.lean): from kernel-checkable enclosures
lo_j ≤ K·S(j) ≤ hi_j (j = 1..N, scale K) the checker verifies |N·S(j) − j| ≤ τ for 0 < j < N and |D(1)| = |T_N/N − 1/2| ≤ d₁ with
rational τ = tn/td, d₁ = dn/dd, by pure integer arithmetic; the soundness theorem turns an accepted certificate plus the displayed
hypothesis EnclOK (that the true S lies in the enclosures) into the hypotheses of ceiling_nearCUE.
-/
import Zeta23.PairCeiling.NearCUE

open scoped BigOperators
open MeasureTheory Set Finset

noncomputable section

namespace Zeta23
namespace PairCeiling

/-- certificate data: N, scale K, enclosures for j = 1..N, τ = tn/td, d₁ = dn/dd. -/
structure RowCertData where
  N : ℕ
  K : ℕ
  encl : List (ℤ × ℤ)
  tn : ℕ
  td : ℕ
  dn : ℕ
  dd : ℕ

/-- the row checks: the enclosure of row j+1 lies within τ of j+1 whenever j+1 < N. -/
def rowsOK (N K tn td : ℕ) : ℕ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | j, e :: l =>
      (decide (N ≤ j + 1) ||
        (decide (|(N : ℤ) * e.1 - ((j : ℤ) + 1) * K| * td ≤ tn * K) &&
         decide (|(N : ℤ) * e.2 - ((j : ℤ) + 1) * K| * td ≤ tn * K)))
      && rowsOK N K tn td (j + 1) l

/-- sums of the lower / upper enclosure ends. -/
def sumLo : List (ℤ × ℤ) → ℤ
  | [] => 0
  | e :: l => e.1 + sumLo l

def sumHi : List (ℤ × ℤ) → ℤ
  | [] => 0
  | e :: l => e.2 + sumHi l

/-- **the checker** (pure integer arithmetic). -/
def checkRows (d : RowCertData) : Bool :=
  decide (0 < d.N) && decide (0 < d.K) && decide (0 < d.td) && decide (0 < d.dd) && decide (d.encl.length = d.N)
    && rowsOK d.N d.K d.tn d.td 0 d.encl
    && decide (|2 * sumLo d.encl - (d.K : ℤ) * d.N| * d.dd ≤ d.dn * (2 * (d.K : ℤ) * d.N))
    && decide (|2 * sumHi d.encl - (d.K : ℤ) * d.N| * d.dd ≤ d.dn * (2 * (d.K : ℤ) * d.N))

/-! ## Soundness -/

section Sound

variable {S : ℕ → ℝ}

/-- the row checks give the near-CUE hypothesis on the covered range. -/
lemma rows_sound {N K tn td : ℕ} (hK : 0 < K) (htd : 0 < td) :
    ∀ (l : List (ℤ × ℤ)) (j : ℕ), rowsOK N K tn td j l = true → EnclOK K S j l →
      ∀ j' : ℕ, j < j' → j' ≤ j + l.length → j' < N → |(N : ℝ) * S j' - j'| ≤ (tn : ℝ) / td := by
  intro l; induction l with
  | nil => intro j _ _ j' h1 h2 _; simp at h2; omega
  | cons e l ih =>
    intro j hok hE j' h1 h2 h3
    simp only [rowsOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hhead, htail⟩ := hok
    obtain ⟨⟨he1, he2⟩, hE'⟩ := hE
    rcases Nat.lt_or_ge (j + 1) j' with hlt | hge
    · exact ih (j + 1) htail hE' j' hlt (by simp at h2 ⊢; omega) h3
    · obtain rfl : j' = j + 1 := by omega
      rcases hhead with hbad | ⟨hlo, hhi⟩
      · omega
      · have hKr : (0 : ℝ) < K := by exact_mod_cast hK
        have htdr : (0 : ℝ) < td := by exact_mod_cast htd
        have hlo' : |(N : ℝ) * (e.1 : ℝ) - ((j : ℝ) + 1) * K| * td ≤ tn * K := by exact_mod_cast hlo
        have hhi' : |(N : ℝ) * (e.2 : ℝ) - ((j : ℝ) + 1) * K| * td ≤ tn * K := by exact_mod_cast hhi
        rw [← le_div_iff₀ htdr, abs_le] at hlo' hhi'
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have h1' : (N : ℝ) * (e.1 : ℝ) ≤ (N : ℝ) * (K * S (j + 1)) := mul_le_mul_of_nonneg_left he1 hN0
        have h2' : (N : ℝ) * (K * S (j + 1)) ≤ (N : ℝ) * (e.2 : ℝ) := mul_le_mul_of_nonneg_left he2 hN0
        rw [abs_le]; push_cast
        have hdiv : (tn : ℝ) * K / td = (tn : ℝ) / td * K := by ring
        constructor <;> nlinarith [hlo'.1, hhi'.2]

/-- the enclosure sums enclose K·(S(j+1) + … + S(j+|l|)). -/
lemma sums_sound {K : ℕ} :
    ∀ (l : List (ℤ × ℤ)) (j : ℕ), EnclOK K S j l →
      (sumLo l : ℝ) ≤ K * ∑ i ∈ Finset.range l.length, S (j + i + 1) ∧
      (K : ℝ) * ∑ i ∈ Finset.range l.length, S (j + i + 1) ≤ (sumHi l : ℝ) := by
  intro l; induction l with
  | nil => intro j _; simp [sumLo, sumHi]
  | cons e l ih =>
    intro j ⟨⟨he1, he2⟩, hE'⟩
    obtain ⟨ih1, ih2⟩ := ih (j + 1) hE'
    simp only [sumLo, sumHi, List.length_cons, Int.cast_add]
    rw [Finset.sum_range_succ', add_zero, mul_add]
    simp only [show ∀ i, j + (i + 1) + 1 = j + 1 + i + 1 from fun i => by ring]
    exact ⟨by linarith, by linarith⟩

/-- **soundness of the row checker.** -/
theorem cert_of_checkRows (d : RowCertData) (hc : checkRows d = true) (S : ℕ → ℝ) (hS : EnclOK d.K S 0 d.encl) :
    0 < d.N ∧ NearCUE S d.N ((d.tn : ℝ) / d.td) ∧ |Dfun (massOf S d.N) d.N 1| ≤ (d.dn : ℝ) / d.dd := by
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hN, hK⟩, htd⟩, hdd⟩, hlen⟩, hrows⟩, hD1lo⟩, hD1hi⟩ := hc
  refine ⟨hN, fun j hj1 hjN => rows_sound hK htd d.encl 0 hrows hS j (by omega) (by rw [hlen]; omega) hjN, ?_⟩
  have hNr : (0 : ℝ) < d.N := by exact_mod_cast hN
  have hKr : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hddr : (0 : ℝ) < d.dd := by exact_mod_cast hdd
  obtain ⟨hlo, hhi⟩ := sums_sound d.encl 0 hS
  rw [hlen, show ∑ i ∈ Finset.range d.N, S (0 + i + 1) = T S d.N by simp [T]] at hlo hhi
  have hD1lo' : |2 * (sumLo d.encl : ℝ) - (d.K : ℝ) * d.N| * d.dd ≤ d.dn * (2 * (d.K : ℝ) * d.N) := by exact_mod_cast hD1lo
  have hD1hi' : |2 * (sumHi d.encl : ℝ) - (d.K : ℝ) * d.N| * d.dd ≤ d.dn * (2 * (d.K : ℝ) * d.N) := by exact_mod_cast hD1hi
  rw [Dfun_one hN, Csum_massOf,
    show T S d.N / d.N - 1 / 2 = (2 * (d.K : ℝ) * T S d.N - d.K * d.N) / (2 * (d.K : ℝ) * d.N) by field_simp,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (d.K : ℝ) * d.N), div_le_div_iff₀ (by positivity) hddr]
  have hm := abs_le_max_abs_abs (a := 2 * (sumLo d.encl : ℝ) - (d.K : ℝ) * d.N)
    (b := 2 * (d.K : ℝ) * T S d.N - d.K * d.N) (c := 2 * (sumHi d.encl : ℝ) - (d.K : ℝ) * d.N)
    (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_right hm hddr.le).trans ?_
  rw [max_mul_of_nonneg _ _ hddr.le]; exact max_le hD1lo' hD1hi'

end Sound

end PairCeiling
end Zeta23

end
