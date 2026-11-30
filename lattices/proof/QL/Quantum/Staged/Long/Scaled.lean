/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Trial
public import QLStatement.Base.Tie.Circuit.Computed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import QL.Quantum.Staged.Long.Held

/-! # Circuits whose amplitudes differ by a factor -/

public section

namespace QL

open Matrix

namespace Staged

variable {A B C : Type} {z : ℂ}

theorem mat_smul_seq {D D' : Staged A B} (h : D'.mat = z • D.mat) (E : Staged B C) :
    (D' ⨾ E).mat = z • (D ⨾ E).mat := by
  ext c a
  simp only [mat, h, of_apply, Matrix.smul_apply, smul_eq_mul, mul_finsum, mul_left_comm]

theorem mat_seq_smul (D : Staged A B) {E E' : Staged B C} (h : E'.mat = z • E.mat) :
    (D ⨾ E').mat = z • (D ⨾ E).mat := by
  ext c a
  simp only [mat, h, of_apply, Matrix.smul_apply, smul_eq_mul, mul_finsum, mul_assoc]

end Staged

namespace Trial

variable {K Y Z : Type} {z z' : ℂ} {R R' : Trial Y}

/-- The basis states correspond, with the same outputs, and the amplitudes of `R'` are `z` times those of `R`. -/
@[expose] def Scaled (z : ℂ) (R R' : Trial Y) : Prop :=
  ∃ e : R.T ≃ R'.T, ∀ t, R'.out (e t) = R.out t ∧ R'.amp (e t) = z * R.amp t

namespace Scaled

theorem refl (R : Trial Y) : Scaled 1 R R := ⟨.refl _, fun _ => ⟨rfl, (one_mul _).symm⟩⟩

theorem born {T : Type} {C C' : Staged Unit T} (h : C'.mat = z • C.mat) (out : T → Y) :
    Scaled z (born C out) (born C' out) := ⟨.refl _, fun t => ⟨rfl, congrFun₂ h t ()⟩⟩

theorem map (h : Scaled z R R') (f : Y → Z) : Scaled z (R.map f) (R'.map f) :=
  h.imp fun _ same t => (same t).imp_left (congrArg f)

theorem leaving (h : Scaled z R R') (c c') : Scaled z (R.leaving c) (R'.leaving c') := h

theorem shown (h : Scaled z R R') (v : Y → BinaryTree) : Scaled z (R.shown v) (R'.shown v) :=
  h.imp fun _ same t => (same t).imp_right fun amp => (amp_shown ..).trans
    (amp.trans (congrArg _ (amp_shown (R := R) v t).symm))

theorem measured (h : Scaled z R R') (v : Y → BinaryTree) : Scaled z (R.measured v) (R'.measured v) :=
  h.imp fun _ same t => (same t).imp_right fun amp => (amp_measured ..).trans
    (amp.trans (congrArg _ (amp_measured (R := R) v t).symm))

theorem bind {L L' : Y → Trial Z} (h : Scaled z R R') (h' : ∀ y, Scaled z' (L y) (L' y)) :
    Scaled (z * z') (R.bind L) (R'.bind L') := by
  obtain ⟨e, same⟩ := h
  have next t : Scaled z' (L (R.out t)) (L' (R'.out (e t))) := (same t).1 ▸ h' _
  choose e' same' using next
  refine ⟨e.sigmaCongr e', fun x => ⟨(same' x.1 x.2).1, ?_⟩⟩
  have factors := amp_bind (R := R') (L := L') ⟨e x.1, e' x.1 x.2⟩
  rw [(same _).2, (same' ..).2, mul_mul_mul_comm] at factors
  exact factors.trans (congrArg _ (amp_bind x).symm)

theorem each [Enc Y] {n : ℕ} {R R' : Fin n → Trial Y} (h : ∀ i, Scaled z (R i) (R' i)) :
    Scaled (z ^ n) (each n R) (each n R') := by
  induction n with
  | zero => exact pow_zero z ▸ refl _
  | succ n ih => exact pow_succ z n ▸ (ih fun i => h i.castSucc).bind fun _ => ((h (.last n)).map _).leaving ..

theorem knowing [Enc K] {L L' : K → Trial Y} {v : K} (h : Scaled z (L v) (L' v)) :
    Scaled z (knowing v L) (knowing v L') := by
  rw [Scaled, amp_knowing, amp_knowing]
  exact h

theorem rounds {σ : Type} {O A : ℕ → Type} [Enc σ] [∀ l, Enc (A l)] {M M' : ∀ l, σ → Trial (O l)} {a : ∀ l, O l → A l}
    {f : ∀ l, σ → A l → σ} {w : ℕ → ℂ} (h : ∀ l s, Scaled (w l) (M l s) (M' l s)) (n l : ℕ) (s : σ) :
    Scaled (∏ i ∈ Finset.range n, w (l + i)) (rounds M a f n l s) (rounds M' a f n l s) := by
  induction n generalizing l s with
  | zero => exact refl _
  | succ n ih =>
    simp only [Finset.prod_range_succ', mul_comm (∏ _ ∈ _, _), ← add_assoc, add_right_comm l _ 1]
    exact knowing ((h l s).bind fun _ => knowing (ih ..))

end Scaled

end Trial

/-- Finitely many numbers do not fill a circle. -/
theorem eq_of_phases {A : Set ℂ} (few : A.Finite) {u : ℂ} (hu : u ≠ 0) {n m : ℕ}
    (h : ∀ c : ℂ, ‖c‖ = 1 → ∃ a ∈ A, c ^ n * u = c ^ m * a) : n = m := by
  have circle : (Metric.sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial (isPreconnected_sphere (by simp) (0 : ℂ) 1)
      ⟨1, by simp, -1, by simp, by norm_num⟩
  have root {d : ℕ} (pos : 0 < d) {w : ℂ} (hw : w ∈ Metric.sphere 0 1) : ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 0 ∧ c ^ d = w := by
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w pos
    have unit : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg c) pos.ne').1 (by simpa using hw)
    exact ⟨c, unit, norm_ne_zero_iff.1 (unit.trans_ne one_ne_zero), rfl⟩
  by_contra ne
  obtain lt | lt := Nat.lt_or_gt_of_ne ne <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  · refine circle ((few.image (u / ·)).subset fun w hw => ?_)
    obtain ⟨c, unit, nonzero, rfl⟩ := root d.succ_pos hw
    obtain ⟨a, mem, same⟩ := h c unit
    rw [add_assoc, pow_add, mul_assoc, mul_right_inj' (pow_ne_zero _ nonzero)] at same
    exact ⟨a, mem, div_eq_of_eq_mul (right_ne_zero_of_mul (same ▸ hu)) same⟩
  · refine circle ((few.image (· / u)).subset fun w hw => ?_)
    obtain ⟨c, unit, nonzero, rfl⟩ := root d.succ_pos hw
    obtain ⟨a, mem, same⟩ := h c unit
    rw [add_assoc, pow_add, mul_assoc, mul_right_inj' (pow_ne_zero _ nonzero)] at same
    exact ⟨a, mem, div_eq_of_eq_mul hu same.symm⟩

end QL
