/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Holes.Op
public import QLStatement.Base.Routines.Universal
import QL.Comb.Fun

/-! # Deferred measurement: further templates act on fresh registers -/

public section

namespace QL

open Crypto Quantum Matrix Ket
open Universal (Junk)

namespace Hole

variable {E : ℕ → Type}

instance Junk.enc [∀ l, Enc (E l)] : ∀ l, Enc (Junk E l)
  | 0 => inferInstanceAs (Enc Unit)
  | l + 1 => have := Junk.enc l; inferInstanceAs (Enc (Junk E l × E l))

instance Junk.inj [∀ l, Enc (E l)] [∀ l, Enc.Injective (E l)] : ∀ l, Enc.Injective (Junk E l)
  | 0 => inferInstanceAs (Enc.Injective Unit)
  | l + 1 => have := Junk.inj l; inferInstanceAs (Enc.Injective (Junk E l × E l))

theorem Junk.leafCount_le [∀ l, Enc (E l)] {n m : ℕ} (h : ∀ l < n, ∀ e : E l, leafCount e ≤ m) :
    ∀ l ≤ n, ∀ z : Junk E l, leafCount z ≤ 1 + l * m
  | 0, _, _ => Nat.le_add_right ..
  | l + 1, hl, z => (Nat.add_le_add (leafCount_le h l (by omega) z.1) (h l hl z.2)).trans_eq
    (by rw [Nat.succ_mul, add_assoc])

theorem onRegs_mulVec {A C W ρ ρ' : Type} [Fintype A] [Fintype W] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
    [DecidableEq ρ'] {e : ρ → ρ'} (he : e.Injective) (U : Matrix (C × (ρ → W)) (A × (ρ → W)) ℂ)
    (Ψ : A × (ρ' → W) → ℂ) (p) :
    (onRegs e U *ᵥ Ψ) p = (U *ᵥ fun q => Ψ (q.1, Function.extend e q.2 p.2)) (p.1, p.2 ∘ e) := by
  refine (Fintype.sum_of_injective (fun q : A × (ρ → W) => (q.1, Function.extend e q.2 p.2))
    (Function.injective_id.prodMap (Function.extend_injective he _)) _ _ (fun q hq => ?_) fun q => ?_).symm
  · exact mul_eq_zero_of_left (ite_eq_right fun h => hq ⟨(q.1, q.2 ∘ e),
      Prod.ext rfl (he.extend_eq (fun _ => rfl) fun j hj => (h j (not_exists.2 hj)).symm)⟩) _
  · simp +contextual [onRegs, Function.extend_comp he, Function.extend_apply']

variable {T B W ρ σ : Type}

/-- The registers in `F` hold `adv`, independently of the others. -/
@[expose] def Fresh (adv : W → ℂ) (F : Finset ρ) (ψ : (ρ → W) → ℂ) : Prop :=
  ∃ χ : (ρ → W) → ℂ, (∀ h h', (∀ k ∉ F, h k = h' k) → χ h = χ h') ∧ ∀ h, ψ h = χ h * ∏ k ∈ F, adv (h k)

theorem val_atReg {a o : ℕ} {β : HBox a o} {W : Type} (U : Matrix (W × β.W) (Unit × β.W) ℂ) (w x) :
    (atReg (0 : Fin 1) U *ᵥ fresh β _) (w, x) = (U *ᵥ fun p => β.adv p.2) (w, x 0) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Fintype.sum_equiv (.funUnique ..) _ _ fun y => ?_
  simp [atReg, fresh, tensorOfFamily_apply]

variable [DecidableEq ρ] {e : σ → ρ} {adv : W → ℂ} {F F' : Finset ρ} {ψ : (ρ → W) → ℂ}

theorem Fresh.mono (h : Fresh adv F ψ) (sub : F' ⊆ F) : Fresh adv F' ψ := by
  obtain ⟨χ, inv, eq⟩ := h
  refine ⟨fun h => χ h * ∏ k ∈ F \ F', adv (h k), fun h h' H => ?_, fun h => ?_⟩
  · exact congrArg₂ _ (inv _ _ fun k hk => H k (mt (@sub k) hk))
      (Finset.prod_congr rfl fun k hk => congrArg _ (H k (Finset.mem_sdiff.1 hk).2))
  · rw [eq, ← Finset.prod_sdiff sub, mul_assoc]

theorem fresh_tensor [Fintype ρ] : Fresh adv F (tensorOfFamily fun _ => adv) :=
  .mono ⟨fun _ => 1, fun _ _ _ => rfl, fun _ => (one_mul _).symm⟩ (Finset.subset_univ _)

variable [Fintype W] [Fintype ρ] [Fintype σ] [DecidableEq σ]

private theorem sum_swap (he : e.Injective) {χ : (ρ → W) → ℝ} (hχ : ∀ h u, χ (Function.extend e u h) = χ h)
    (f g : (σ → W) → ℝ) : (∑ h, χ h * f (h ∘ e)) * ∑ u, g u = (∑ h, χ h * g (h ∘ e)) * ∑ u, f u := by
  simp only [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _ (Lens.along he).exchange_involutive.bijective _ _ fun p => ?_
  simp only [Lens.along, hχ, Function.extend_comp he]; ring

/-- An operator on other registers. -/
theorem Fresh.onRegs [Fintype T] {Ψ : T × (ρ → W) → ℂ} (h : ∀ t, Fresh adv F fun g => Ψ (t, g)) (he : e.Injective)
    (d : ∀ k, e k ∉ F) (U : Matrix (B × (σ → W)) (T × (σ → W)) ℂ) (b) :
    Fresh adv F fun g => (onRegs e U *ᵥ Ψ) (b, g) := by
  choose χ inv eq using h
  refine ⟨fun g => (U *ᵥ fun q => χ q.1 (Function.extend e q.2 g)) (b, g ∘ e), fun g g' H => ?_, fun g => ?_⟩
  · refine congrArg₂ (fun v u => (U *ᵥ v) (b, u)) (funext fun q => inv _ _ _ fun k hk => ?_) (funext fun k => H _ (d k))
    simp only [Function.extend_def, H k hk]
  · have same u : ∏ k ∈ F, adv (Function.extend e u g k) = ∏ k ∈ F, adv (g k) :=
      Finset.prod_congr rfl fun k hk => congrArg adv (Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => d i (hi ▸ hk))
    simp only [onRegs_mulVec he]
    simp only [eq, same, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- A further register is prepared by `U` on fresh hidden registers. -/
theorem Fresh.nsq_onRegs (h : Fresh adv F ψ) (he : e.Injective) (hF : ∀ k, e k ∈ F) (ha : nsq adv = 1)
    (U : Matrix (B × (σ → W)) (Unit × (σ → W)) ℂ) (b) : (nsq fun g => (Hole.onRegs e U *ᵥ fun q => ψ q.2) (b, g)) =
      nsq ψ * nsq fun u => (U *ᵥ fun p => tensorOfFamily (fun _ => adv) p.2) (b, u) := by
  obtain ⟨χ, inv, eq⟩ := h.mono (Finset.image_subset_iff.2 fun k (_ : k ∈ Finset.univ) => hF k)
  replace inv h u : χ (Function.extend e u h) = χ h :=
    inv _ _ fun k hk => Function.extend_apply' _ _ _ (by simpa using hk)
  replace eq h : ψ h = χ h * tensorOfFamily (fun _ => adv) (h ∘ e) := by rw [eq, Finset.prod_image he.injOn]; rfl
  have run g : (Hole.onRegs e U *ᵥ fun q => ψ q.2) (b, g) =
      χ g * (U *ᵥ fun p => tensorOfFamily (fun _ => adv) p.2) (b, g ∘ e) := by
    rw [onRegs_mulVec he]
    simp [eq, inv, Function.extend_comp he, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have one : ∑ u : σ → W, ‖tensorOfFamily (fun _ => adv) u‖ ^ 2 = 1 := (nsq_tensorOfFamily _).trans (by simp [ha])
  have := sum_swap he (χ := fun h => ‖χ h‖ ^ 2) (by simp [inv])
    (fun u => ‖(U *ᵥ fun p => tensorOfFamily (fun _ => adv) p.2) (b, u)‖ ^ 2)
    fun u => ‖tensorOfFamily (fun _ => adv) u‖ ^ 2
  rw [one, mul_one] at this
  rw [funext run]
  simpa only [nsq, eq, norm_mul, mul_pow] using this

end Hole

end QL
