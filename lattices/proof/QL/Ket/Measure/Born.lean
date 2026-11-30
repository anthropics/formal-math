/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Control
public import QL.Ket.State.Weight
public import QL.Ket.Measure.L2

/-! # The distribution of the outcome when all qubits are measured (P01 Definition A.8, Fact A.10(c)) -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {S A B Y : Type} [Fintype S] [Fintype A] [Fintype B]

/-- The distribution of the outcome when all qubits of the unit vector `ψ` are measured; a point mass if `ψ` is no
unit vector. -/
@[expose] noncomputable def born [Nonempty S] (ψ : S → ℂ) : PMF S :=
  if h : nsq ψ = 1 then
    PMF.ofFintype (fun s => ENNReal.ofReal (‖ψ s‖ ^ 2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]; exact (congrArg _ h).trans ENNReal.ofReal_one)
  else PMF.pure (Classical.arbitrary S)

variable [Nonempty S] {ψ ψ' : S → ℂ}

theorem born_real (h : nsq ψ = 1) (s : S) : (born ψ).real s = ‖ψ s‖ ^ 2 := by
  simp [born, h, PMF.real]

/-- It is the measurement of all registers in `ℓ²(S)`. -/
theorem born_eq_law (h : nsq ψ = 1) : born ψ = L2.law (.ofFintype ψ) (L2.norm_ofFintype_eq_one h) :=
  PMF.ext_real fun s => (born_real h s).trans (L2.law_real (.ofFintype ψ) _ s).symm

theorem pr_born (h : nsq ψ = 1) (A : Set S) : (born ψ).prob A = weight ψ A := by
  classical simp [PMF.pr_eq_tsum, weight, Finset.sum_filter, Set.indicator_apply, born_real h]

theorem born_ket [DecidableEq S] (s : S) : born (ket s) = .pure s :=
  PMF.ext_real fun x => by
    rw [born_real (nsq_ket _)]
    by_cases h : x = s <;> simp [PMF.real, h]

/-- A global phase does not change the distribution of the outcome. -/
theorem born_smul (h : nsq ψ = 1) {c : ℂ} (hc : ‖c‖ = 1) : born (c • ψ) = born ψ :=
  PMF.ext_real fun s => by
    rw [born_real h, born_real (by rw [nsq_smul, hc, h]; simp)]
    simp [hc]

/-- The case of `Measurement.tv_le_norm`, which is P01 Fact A.10(c) and (Close states) of P02, P03, for the
measurement of all qubits. -/
theorem tv_born_le (h : nsq ψ = 1) (h' : nsq ψ' = 1) : (born ψ).totalVariation (born ψ') ≤ knorm (ψ - ψ') := by
  rw [born_eq_law h, born_eq_law h']
  exact (L2.measure S).tv_le_norm _ _ (L2.norm_ofFintype (ψ - ψ')).le

/-! ## Several registers -/

/-- The first register is measured. -/
theorem real_map_born_fst [Nonempty (A × B)] {ψ : A × B → ℂ} (h : nsq ψ = 1)
    {f : A → Y} (hf : f.Injective) (a : A) : ((born ψ).map fun p => f p.1).real (f a) = nsq fun b => ψ (a, b) := by
  rw [← PMF.pr_singleton, PMF.pr_map, pr_born h, ← weight_fst]
  exact congrArg _ (Set.ext fun _ => hf.eq_iff)

/-- The outcomes for a product state are independent. -/
theorem born_tensorOfFamily {J : Type} [Fintype J] [DecidableEq J] {φ : J → S → ℂ} (h : ∀ j, nsq (φ j) = 1) :
    born (tensorOfFamily φ) = PMF.pi fun j => born (φ j) :=
  PMF.ext_real fun x => by simp [born_real, PMF.real_pi, h, tensorOfFamily_apply, Finset.prod_pow]

/-- The second register is prepared in a state that depends on the content of the first. -/
theorem born_dep [Nonempty A] [Nonempty B] {ψ : A → ℂ} {φ : A → B → ℂ} (h : nsq ψ = 1) (h' : ∀ s, nsq (φ s) = 1) :
    born (fun p : A × B => ψ p.1 * φ p.1 p.2) = (born ψ).bind fun s => (born (φ s)).map (s, ·) := by
  refine PMF.ext_real fun ⟨a, b⟩ => ?_
  rw [born_real (nsq_dep h h'), PMF.real_bind_map_prod, born_real h, born_real (h' a), norm_mul, mul_pow]

theorem born_tensorOfTwo_fst [Nonempty A] [Nonempty B] {ψ : A → ℂ} {φ : B → ℂ} (h : nsq ψ = 1) (h' : nsq φ = 1) :
    (born (tensorOfTwo ψ φ)).map Prod.fst = born ψ := by
  refine (congrArg _ (born_dep h fun _ => h')).trans ?_
  simp only [PMF.map_bind, PMF.map_comp]
  exact (congrArg _ (funext fun _ => PMF.map_const ..)).trans (PMF.bind_pure _)

theorem born_tensorOfTwo_ket [Fintype Y] [Nonempty Y] [DecidableEq S] (s : S) {φ : Y → ℂ} (h : nsq φ = 1) :
    born (tensorOfTwo (ket s) φ) = (born φ).map (s, ·) :=
  (born_dep (nsq_ket s) fun _ => h).trans (by rw [born_ket, PMF.pure_bind])

/-! ## Along an injection of basis states -/

theorem born_funMatrix [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] {f : A → B} (hf : f.Injective)
    {ψ : A → ℂ} (h : nsq ψ = 1) : born (funMatrix f *ᵥ ψ) = (born ψ).map f :=
  PMF.ext_real fun b => by
    rw [← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map, pr_born h, ← weight_funMatrix hf,
      pr_born ((nsq_mulVec_of_isometry _ (funMatrix_isometry hf) _).trans h)]

theorem born_eq_map [Nonempty A] [Nonempty B] {E : A → B} (hE : E.Injective) {v : B → ℂ} {u : A → ℂ}
    (e : v ∘ E = u) (hv : nsq v = 1) (hu : nsq u = 1) : born v = (born u).map E := by
  classical
  subst e
  rw [← born_funMatrix hE hu, ← eq_funMatrix_of_nsq hE (hu.trans hv.symm)]

/-- The basis states get other names. -/
theorem map_born_comp_equiv [Nonempty A] (e : A ≃ S) (h : nsq ψ = 1) (f : S → Y) :
    (born (ψ ∘ e)).map (fun r => f (e r)) = (born ψ).map f := by
  classical
  rw [born_eq_map e.injective rfl h ((nsq_comp_equiv e ψ).trans h), PMF.map_comp]
  rfl

end QL.Ket
