/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Draw
public import QL.Algo.Num.Bisect
import QL.Algo.Draw.Gaussian.Cont
public import QL.Prob.Sampling.Inversion
public import QL.Prob.Laws.Tails

/-! # Inversion of a distribution function with random bits -/

public section

namespace QL.Draw

open Alg Real Set

/-- The place of `v` among the thresholds `A 1, …, A (N - 1)`. -/
@[expose] def place (A : ℕ → ℚ) (N : ℕ) (v : ℚ) : ℕ := (bisect (fun i => A i.toNat ≤ v) 0 N).toNat

/-- The distribution of the output of `invert`. -/
@[expose] noncomputable def invertLaw (A : ℕ → ℚ) (N j : ℕ) : PMF ℕ :=
  (uniformBelow (2 ^ j)).map fun u : ℕ => place A N (u / 2 ^ j)

variable {A : ℕ → ℚ} {N j : ℕ} {G : ℕ → ℝ}

theorem always_place (v : ℚ) :
    Always ((locate (S := coinSig) (A ·.toNat) N v).bind fun i => .pure i.toNat) (place A N v) :=
  (yields_locate (ok := ⊥) (w := 0)).always.map rfl

theorem dist_invert : (invert A N j).Dist .fair (invertLaw A N j) :=
  (dist_bits j).bind fun _ _ => (always_place _).dist _

/-- The result `m` lies below `N`, and the number `v` lies between the thresholds `m` and `m + 1`. -/
theorem located (hN : 0 < N) (v : ℚ) {m : ℕ} (hm : place A N v = m) :
    m < N ∧ (m = 0 ∨ (A m : ℝ) ≤ v) ∧ (m + 1 = N ∨ (v : ℝ) < A (m + 1)) := by
  obtain ⟨lo, hi, left, right⟩ := bisect_spec (low := fun i => A i.toNat ≤ v) (lo := 0) (hi := N) (mod_cast hN)
  rw [show bisect _ 0 N = m from hm ▸ (Int.toNat_of_nonneg lo).symm] at hi left right
  exact ⟨mod_cast hi, left.imp (by omega) (by simp), right.imp (by omega) (by simp)⟩

theorem sure_invert {ans} (hN : 0 < N) : (invert A N j).Sure ans (· < N) :=
  .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => ((always_place _).sure _).mono fun _ e => (located hN _ e.symm).1

@[poly] theorem swift_invert {Γ : Ctx} {A : Γ.ι → ℕ → ℚ} {N j : Γ.ι → ℕ}
    (hA : Poly (Γ.all fun _ => ℕ) fun p => A p.1 p.2.1) (hN : Poly Γ N) (hj : PolyU Γ j) :
    Brisk Γ (fun _ => ⊤) fun i => invert (A i) (N i) (j i) := by
  refine (swift_bits hj).bind (.bind (brisk_locate ?_ (by poly) (by poly)) (.pure (by poly)))
  exact hA.le (Ctx.Le.refl.ext.ext.cut Poly.var.int_toNat fun _ => trivial)

/-- Inversion with approximations of `1 - G m / G 0` to `j` binary places. -/
theorem _root_.QL.Decays.tv_invertLaw (h : Decays G) (hN : 0 < N) (near : ∀ m < N, |A m - (1 - G m / G 0)| ≤ 2⁻¹ ^ j) :
    (invertLaw A N j).totalVariation (ofTails G) ≤ N * (3 * 2⁻¹ ^ j) + G N / G 0 := by
  have found (u : ℕ) := located (A := A) hN (u / 2 ^ j) rfl
  have pos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  refine (tv_located (hi := N - 1) (δ := 3 * 2⁻¹ ^ j) Nat.one_le_two_pow (by positivity)
    (fun u => ⟨zero_le, Nat.le_sub_one_of_lt (found u).1⟩) (fun u ne => ?_) fun u ne => ?_).trans_eq ?_
  · have above := (found u).2.1.resolve_left ne
    push_cast at above ⊢
    linarith [h.pr_Iio (place A N (u / 2 ^ j)), neg_le_of_abs_le (near _ (found u).1)]
  · have below := (found u).2.2.resolve_left (by omega)
    have close := le_of_abs_le (near (place A N (u / 2 ^ j) + 1) (by have := (found u).1; omega))
    push_cast at below ⊢
    rw [h.pr_Iio, add_div, one_div, ← inv_pow]
    linarith
  · rw [show Icc 0 (N - 1) = Iio N by ext; simp; omega, PMF.pr_compl, h.pr_Iio, Nat.card_Icc, Nat.sub_add_cancel hN]
    simp

end QL.Draw
