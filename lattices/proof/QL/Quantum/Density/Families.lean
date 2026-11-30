/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Poly
public import QL.Ket.Distance.Operator

/-! # Unknown states and the outcomes of measurements (circuits with quantum advice)

A state is a finite family of vectors: a purification, the index being the content of the qubits that are not
touched. -/

public section

namespace QL

open Crypto Quantum Matrix Ket

/-- A state of the register `A`: the vectors `ψ h` are the components of a unit vector of `A × H`. -/
structure Advice : Type 1 where
  (A H : Type)
  [fin : Fintype A]
  [dec : DecidableEq A]
  [code : Enc A]
  [inj : Enc.Injective A]
  [finH : Fintype H]
  ψ : H → A → ℂ
  unit : ∑ h, nsq (ψ h) = 1

attribute [instance] Advice.fin Advice.dec Advice.code Advice.inj Advice.finH

/-- When the register is measured, `out` of the outcome has the law `μ`. -/
@[expose] def Yields {H W Y : Type} [Fintype H] [Fintype W] (φ : H → W → ℂ) (out : W → Y) (μ : PMF Y) : Prop :=
  ∀ S, ∑ h, weight (φ h) (out ⁻¹' S) = μ.prob S

namespace Yields

variable {H W W' Y Z : Type} [Fintype H] [Fintype W] [Fintype W'] {φ : H → W → ℂ} {out : W → Y}
  {μ ν : PMF Y}

theorem mass (h : Yields φ out μ) : ∑ h, nsq (φ h) = 1 := by simpa using h .univ

theorem of_eq {φ' : H → W → ℂ} (h : Yields φ out μ) (e : ∀ k, φ' k = φ k) : Yields φ' out μ := funext e ▸ h

theorem unique (h : Yields φ out μ) (h' : Yields φ out ν) : μ = ν :=
  PMF.ext_real fun y => by rw [← PMF.pr_singleton, ← PMF.pr_singleton, ← h, h']

theorem map (h : Yields φ out μ) (f : Y → Z) : Yields φ (fun w => f (out w)) (μ.map f) := fun S => by
  rw [PMF.pr_map]; exact h (f ⁻¹' S)

private theorem weight_joint (φ : H → W → ℂ) (S : Set W) :
    weight (fun p : W × H => φ p.2 p.1) (Prod.fst ⁻¹' S) = ∑ h, weight (φ h) S := by
  classical simp only [weight, Finset.sum_filter, Fintype.sum_prod_type_right, Set.mem_preimage]

/-- The vector on both registers. -/
theorem iff_born [Nonempty (W × H)] (h : ∑ h, nsq (φ h) = 1) :
    Yields φ out μ ↔ μ = (born fun p : W × H => φ p.2 p.1).map fun p => out p.1 := by
  have e : Yields φ out ((born fun p : W × H => φ p.2 p.1).map fun p => out p.1) := fun S => by
    rw [PMF.pr_map, pr_born (by simpa [h] using weight_joint φ .univ), ← weight_joint]; rfl
  exact ⟨fun h => h.unique e, fun h => h ▸ e⟩

theorem exists_law (h : ∑ h, nsq (φ h) = 1) (out : W → Y) : ∃ μ, Yields φ out μ := by
  have : Nonempty (W × H) := by
    by_contra! e
    rcases isEmpty_prod.1 e with e | e <;> simp [nsq] at h
  exact ⟨_, (iff_born h).2 rfl⟩

theorem exists_ne_zero (h : Yields φ out μ) {y} (hy : y ∈ μ.support) : ∃ w h, φ h w ≠ 0 ∧ out w = y := by
  by_contra! e
  have := h {y}
  have z (k) : weight (φ k) (out ⁻¹' {y}) = 0 := Finset.sum_eq_zero fun w hw => by
    rw [not_not.1 (mt (e w k) (not_not.2 (by simpa using hw)))]; simp
  simp only [PMF.pr_singleton, z, Finset.sum_const_zero] at this
  exact (ENNReal.toReal_pos hy (μ.apply_ne_top y)).ne this

/-- Only the values at the outcomes that occur matter. -/
theorem congr (h : Yields φ out μ) {out' : W → Y} (e : ∀ k w, φ k w ≠ 0 → out w = out' w) :
    Yields φ out' μ := fun S => by
  classical
  rw [← h S]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [weight, Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ => by by_cases hw : φ k w = 0 <;> simp [hw, e k w]

theorem funMatrix [DecidableEq W'] {f : W → W'} (hf : f.Injective) {out : W' → Y} :
    Yields (fun h => funMatrix f *ᵥ φ h) out μ ↔ Yields φ (fun w => out (f w)) μ :=
  forall_congr' fun S => by simp only [weight_funMatrix hf]; rfl

open scoped Kronecker in
/-- Close operators lead to close laws. -/
theorem tv_le {A : Type} [Fintype A] [DecidableEq A] {U V : Matrix W A ℂ} {ε : ℝ} (near : NearUpToPhase ε U V)
    {φ : H → A → ℂ} (unit : ∑ h, nsq (φ h) = 1) (hμ : Yields (fun h => U *ᵥ φ h) out μ)
    (hν : Yields (fun h => V *ᵥ φ h) out ν) : μ.totalVariation ν ≤ ε := by
  classical
  have : Nonempty (W × H) := have ⟨_, hy⟩ := ν.support_nonempty; have ⟨w, h, _⟩ := hν.exists_ne_zero hy; ⟨(w, h)⟩
  have joint (U : Matrix W A ℂ) : (fun p : W × H => (U *ᵥ φ p.2) p.1) = (U ⊗ₖ 1) *ᵥ fun p : A × H => φ p.2 p.1 :=
    funext fun p => (kronecker_one_mulVec_apply U (fun p : A × H => φ p.2 p.1) p).symm
  have length {U : Matrix W A ℂ} {μ} (h : Yields (fun h => U *ᵥ φ h) out μ) :
      nsq ((U ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ fun p : A × H => φ p.2 p.1) = 1 := by
    rw [← joint]
    exact (Fintype.sum_prod_type_right _).trans h.mass
  rw [(iff_born hμ.mass).1 hμ, (iff_born hν.mass).1 hν, joint, joint]
  exact (PMF.tv_map_le ..).trans
    (near.kronecker_one.tv_born_le ((Fintype.sum_prod_type_right _).trans unit) (length hμ) (length hν))

end Yields

end QL
