/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps
public import QL.Prob.Pmf.Monad

/-! # Independent samples: the product of finitely many distributions -/

public section

namespace PMF

variable {ι : Type*} [Fintype ι]

section

variable {α β : ι → Type*} (μ : ∀ i, PMF (α i))

theorem pi_apply (x : ∀ i, α i) : pi μ x = ∏ i, μ i (x i) := rfl

theorem real_pi (x : ∀ i, α i) : (pi μ).real x = ∏ i, (μ i).real (x i) := ENNReal.toReal_prod ..

/-- Independence. -/
theorem pr_pi_univ_pi (A : ∀ i, Set (α i)) : (pi μ).prob (Set.univ.pi A) = ∏ i, (μ i).prob (A i) := by
  simp only [prob, toOuterMeasure_apply, ← ENNReal.toReal_prod, ← tsum_prod]
  refine congrArg _ (tsum_congr fun x => ?_)
  by_cases h : ∀ i, x i ∈ A i
  · simp [h, pi_apply]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Set.indicator_of_notMem (by simpa using ⟨i, hi⟩),
      Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]

theorem pr_pi_forall (A : ∀ i, Set (α i)) : (pi μ).prob {x | ∀ i, x i ∈ A i} = ∏ i, (μ i).prob (A i) := by
  rw [← pr_pi_univ_pi]
  exact congrArg _ (by ext; simp)

/-- The marginal laws. -/
theorem pr_pi_eval (i : ι) (A : Set (α i)) : (pi μ).prob {x | x i ∈ A} = (μ i).prob A := by
  classical
  rw [show {x : ∀ i, α i | x i ∈ A} = Set.univ.pi (Function.update (fun _ => Set.univ) i A) by
    ext x; simp [Function.forall_update_iff _ fun j (B : Set (α j)) => x j ∈ B], pr_pi_univ_pi,
    Finset.prod_eq_single i (by simp +contextual) (by simp)]
  simp

/-- The union bound for independent samples. -/
theorem pr_pi_exists_le (A : ∀ i, Set (α i)) : (pi μ).prob {x | ∃ i, x i ∈ A i} ≤ ∑ i, (μ i).prob (A i) := by
  simpa only [pr_pi_eval] using
    (pi μ).pr_le_sum_of_subset (A := {x | ∃ i, x i ∈ A i}) (E := fun i => {x | x i ∈ A i}) fun _ => id

theorem pr_pi_exists_le_card_mul {μ : ∀ i, PMF (α i)} {A : ∀ i, Set (α i)} {δ : ℝ} (h : ∀ i, (μ i).prob (A i) ≤ δ) :
    (pi μ).prob {x | ∃ i, x i ∈ A i} ≤ Fintype.card ι * δ :=
  (pr_pi_exists_le μ A).trans ((Finset.sum_le_card_nsmul _ _ δ fun i _ => h i).trans_eq (nsmul_eq_mul ..))

theorem le_pr_pi_forall {A : ∀ i, Set (α i)} {δ : ι → ℝ} (h : ∀ i, 1 - δ i ≤ (μ i).prob (A i)) :
    1 - ∑ i, δ i ≤ (pi μ).prob {x | ∀ i, x i ∈ A i} := by
  have := pr_pi_exists_le μ fun i => (A i)ᶜ
  rw [show {x : ∀ i, α i | ∃ i, x i ∈ (A i)ᶜ} = {x | ∀ i, x i ∈ A i}ᶜ by ext; simp] at this
  simp only [pr_compl] at this
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => sub_le_comm.1 (h i)]

/-- A function of each sample. -/
theorem map_pi (f : ∀ i, α i → β i) : (pi μ).map (fun x i => f i (x i)) = pi fun i => (μ i).map (f i) := by
  refine ext_real fun y => ?_
  rw [real_pi]
  simp only [← pr_singleton, pr_map, ← pr_pi_univ_pi]
  exact congrArg _ (by ext; simp [funext_iff])

theorem mem_support_pi {μ : ∀ i, PMF (α i)} {x : ∀ i, α i} : x ∈ (pi μ).support ↔ ∀ i, x i ∈ (μ i).support := by
  simp [pi_apply, Finset.prod_eq_zero_iff]

/-- Independent two-step experiments: first all first steps, then all second steps. -/
theorem pi_bind (f : ∀ i, α i → PMF (β i)) :
    (pi fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := by
  ext y
  simp only [pi_apply, bind_apply, ← tsum_prod, Finset.prod_mul_distrib]

theorem pi_pure (x : ∀ i, α i) : (pi fun i => pure (x i)) = pure x := by
  classical
  ext y
  simp [pi_apply, Finset.prod_ite_zero, funext_iff]

theorem pi_of_isEmpty [IsEmpty ι] (x : ∀ i, α i) : pi μ = pure x :=
  (congrArg pi (Subsingleton.elim ..)).trans (pi_pure x)

theorem map_pi_apply (i : ι) : ((pi μ).map fun x => x i) = μ i :=
  ext_real fun a => by rw [← pr_singleton, pr_map, ← pr_singleton, ← pr_pi_eval μ i]; rfl

end

variable {α : Type*} (μ : ι → PMF α)

/-- The first sample, then the others. -/
theorem pi_succ {n : ℕ} (μ : Fin (n + 1) → PMF α) :
    pi μ = (μ 0).bind fun a => (pi (Fin.tail μ)).map (Fin.cons a) := by
  ext z
  rw [bind_map_apply (a₀ := z 0) (b₀ := Fin.tail z) (h := by simp [funext_iff, Fin.forall_fin_succ, Fin.tail])]
  exact Fin.prod_univ_succ _

variable {κ : Type*} [Fintype κ]

theorem pi_unique [Unique ι] : pi μ = (μ default).map fun a _ => a :=
  (map_eq_of_bijective (Equiv.funUnique ι α).symm.bijective (by simp [pi_apply])).symm

/-- Some of the samples are dropped. -/
theorem map_pi_injective {f : κ → ι} (hf : f.Injective) :
    ((pi μ).map fun x k => x (f k)) = pi fun k => μ (f k) := by
  refine ext_real fun y => ?_
  have fiber : (fun x k => x (f k)) ⁻¹' {y} = Set.univ.pi fun i => {a | ∀ k, f k = i → a = y k} := by
    ext x
    simp [funext_iff]
    grind
  have unused (i) (hi : i ∉ Set.range f) : {a | ∀ k, f k = i → a = y k} = Set.univ :=
    Set.eq_univ_of_forall fun _ k hk => (hi ⟨k, hk⟩).elim
  rw [← pr_singleton, pr_map, fiber, pr_pi_univ_pi, real_pi]
  refine (Fintype.prod_of_injective f hf _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [unused i hi, pr_univ]
  · simp [hf.eq_iff]

/-- The last sample after the others. -/
theorem pi_snoc {n : ℕ} (μ : Fin (n + 1) → PMF α) :
    pi μ = (pi (Fin.init μ)).bind fun x => (μ (.last n)).map (Fin.snoc (α := fun _ => α) x) := by
  ext z
  rw [bind_map_apply (a₀ := Fin.init z) (b₀ := z (.last n))
    (h := by simp [funext_iff, Fin.forall_fin_succ', Fin.init])]
  exact Fin.prod_univ_castSucc _

end PMF
