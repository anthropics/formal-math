/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import QL.Tactic.Small

/-! # Families of amplitudes whose squares have a finite sum

Bounds for the norm in `ℓ²`, stated for functions; products in which a factor depends on the other coordinates. -/

public section

variable {α β E 𝕜 : Type*} [NormedAddCommGroup E] [NormedField 𝕜] {f g : α → E} {a δ δ' : ℝ}

theorem lp.hasSum_norm_sq (f : lp (fun _ : α => E) 2) : HasSum (fun x => ‖f x‖ ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) f

theorem memℓp_two_iff : Memℓp f 2 ↔ Summable fun x => ‖f x‖ ^ 2 := by
  simpa using memℓp_gen_iff (p := 2) (f := f) (by norm_num)

namespace QL

theorem summable_norm_sub_sq (hf : Summable fun x => ‖f x‖ ^ 2) (hg : Summable fun x => ‖g x‖ ^ 2) :
    Summable fun x => ‖f x - g x‖ ^ 2 := memℓp_two_iff.1 ((memℓp_two_iff.2 hf).sub (memℓp_two_iff.2 hg))

/-- The vector `f` has norm at most `δ`. -/
def L2Le (f : α → E) (δ : ℝ) : Prop := ∃ h : Memℓp f 2, ‖(⟨f, h⟩ : lp (fun _ : α => E) 2)‖ ≤ δ

/-- The vector `f` has norm one. -/
abbrev UnitVec (f : α → E) : Prop := HasSum (fun x => ‖f x‖ ^ 2) 1

namespace L2Le

theorem nonneg (h : L2Le f δ) : 0 ≤ δ := (norm_nonneg _).trans h.2

theorem mono (h : L2Le f δ) (le : δ ≤ δ') : L2Le f δ' := ⟨h.1, h.2.trans le⟩

theorem sum_le (h : L2Le f δ) (s : Finset α) : ∑ x ∈ s, ‖f x‖ ^ 2 ≤ δ ^ 2 :=
  (sum_le_hasSum s (fun _ _ => sq_nonneg _) (lp.hasSum_norm_sq ⟨f, h.1⟩)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h.2 2)

theorem of_sum_le (hδ : 0 ≤ δ) (h : ∀ s : Finset α, ∑ x ∈ s, ‖f x‖ ^ 2 ≤ δ ^ 2) : L2Le f δ :=
  ⟨memℓp_gen' (by simpa using h), lp.norm_le_of_forall_sum_le (by norm_num) hδ (by simpa using h)⟩

theorem of_le {g : α → ℝ} (hδ : 0 ≤ δ) (le : ∀ x, ‖f x‖ ^ 2 ≤ g x) (h : HasSum g a) (ha : a ≤ δ ^ 2) : L2Le f δ :=
  of_sum_le hδ fun s => (Finset.sum_le_sum fun x _ => le x).trans
    ((sum_le_hasSum s (fun x _ => (sq_nonneg _).trans (le x)) h).trans ha)

theorem of_hasSum (h : HasSum (fun x => ‖f x‖ ^ 2) a) : L2Le f √a :=
  of_le (Real.sqrt_nonneg a) (fun _ => le_rfl) h (Real.sq_sqrt (h.nonneg fun _ => sq_nonneg _)).ge

theorem sqrt_tsum_le (h : L2Le f δ) : √(∑' x, ‖f x‖ ^ 2) ≤ δ :=
  Real.sqrt_le_iff.2 ⟨h.nonneg, Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) h.sum_le⟩

/-- Minkowski's inequality. -/
theorem add (hf : L2Le f δ) (hg : L2Le g δ') : L2Le (fun x => f x + g x) (δ + δ') :=
  ⟨hf.1.add hg.1, (norm_add_le (⟨f, hf.1⟩ : lp (fun _ : α => E) 2) ⟨g, hg.1⟩).trans (add_le_add hf.2 hg.2)⟩

theorem of_equiv (e : α ≃ β) {f : β → E} (h : L2Le (fun x => f (e x)) δ) : L2Le f δ :=
  of_sum_le h.nonneg fun s => by simpa using h.sum_le (s.map e.symm.toEmbedding)

theorem mul {A : α → 𝕜} {B : α → β → 𝕜} (hA : L2Le A δ) (hB : ∀ x, L2Le (B x) δ') (hδ' : 0 ≤ δ') :
    L2Le (fun x : α × β => A x.1 * B x.1 x.2) (δ * δ') := of_sum_le (mul_nonneg hA.nonneg hδ') fun s => by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun _ _ _ => sq_nonneg _).trans ?_
  simp only [Finset.sum_product, norm_mul, mul_pow, ← Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((hB x).sum_le _) (sq_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA.sum_le _) (sq_nonneg _)

end L2Le

theorem UnitVec.l2Le (h : UnitVec f) : L2Le f 1 := Real.sqrt_one ▸ .of_hasSum h

theorem UnitVec.mul {A : α → 𝕜} {B : α → β → 𝕜} (hA : UnitVec A) (hB : ∀ x, UnitVec (B x)) :
    UnitVec fun x : α × β => A x.1 * B x.1 x.2 := by
  have hs := memℓp_two_iff.1 (hA.l2Le.mul (fun x => (hB x).l2Le) zero_le_one).1
  have h := hs.hasSum.prod_fiberwise fun x => by
    simpa only [norm_mul, mul_pow, mul_one] using (hB x).mul_left (‖A x‖ ^ 2)
  exact hs.hasSum_iff.2 (h.unique hA)

/-- "The errors add up": products of unit vectors, the `i`-th depending on the later coordinates through `C z i`. -/
theorem l2Le_prod [Zero β] {γ : Type*} (hδ : 0 ≤ δ) : ∀ {m : ℕ} {f g : Fin m → γ → β → 𝕜}
    {C : (Fin m → β) → Fin m → γ}, (∀ z z' i, (∀ j, i < j → z j = z' j) → C z i = C z' i) →
    (∀ i c, UnitVec (f i c)) → (∀ i c, UnitVec (g i c)) → (∀ i c, L2Le (fun y => f i c y - g i c y) δ) →
    UnitVec (fun z => ∏ i, g i (C z i) (z i)) ∧
      L2Le (fun z => ∏ i, f i (C z i) (z i) - ∏ i, g i (C z i) (z i)) (m * δ)
  | 0, _, _, _, _, _, _, _ => ⟨by simp [UnitVec], .of_sum_le (by simp) (by simp)⟩
  | m + 1, f, g, C, hC, hf, hg, h => by
    obtain ⟨h1, h2⟩ := l2Le_prod hδ (f := fun i => f i.succ) (g := fun i => g i.succ)
      (C := fun z i => C (Fin.cons 0 z) i.succ)
      (fun z z' i l => hC _ _ _ fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
        exact l j (Fin.succ_lt_succ_iff.1 hj))
      (fun _ => hf _) (fun _ => hg _) fun _ => h _
    let e := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (m + 1) => β)
    have he (f : Fin (m + 1) → γ → β → 𝕜) (x : (Fin m → β) × β) : ∏ i, f i (C (e x) i) (e x i) =
        (∏ i : Fin m, f i.succ (C (Fin.cons 0 x.1) i.succ) (x.1 i)) * f 0 (C (Fin.cons 0 x.1) 0) x.2 := by
      have (i : Fin (m + 1)) : C (e x) i = C (Fin.cons 0 x.1) i := hC _ _ _ fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
        rfl
      simp only [this, Fin.prod_univ_succ, mul_comm]
      rfl
    refine ⟨e.hasSum_iff.1 ?_, .of_equiv e ?_⟩
    · simpa only [Function.comp_def, he] using h1.mul fun z => hg 0 (C (Fin.cons 0 z) 0)
    · convert (h2.mul (fun z => (hf 0 (C (Fin.cons 0 z) 0)).l2Le) zero_le_one).add
        (h1.l2Le.mul (fun z => h 0 (C (Fin.cons 0 z) 0)) hδ) using 1
      · funext x
        rw [he, he]
        ring
      · push_cast
        ring

end QL
