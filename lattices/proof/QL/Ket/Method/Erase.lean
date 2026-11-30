/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born
import QL.Ket.Method.Hybrid

/-! # Compute, use the result, uncompute

`R` is the set of the basis states of the registers of an algorithm, `W` of the qubits of a circuit that it calls. These
start in the state `ω`. -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped Kronecker

variable {P R S W Y : Type} [Fintype R] [Fintype S] [Fintype W]

variable [DecidableEq R] (V : R → Matrix W W ℂ) (u : R → W → R) (g : R → R) (φ χ : R → ℂ) (ω : W → ℂ)

/-- The probability that the update `u` by the result of `V` is not the intended map `g`. -/
@[expose] noncomputable def missed : ℝ := ∑ r, ‖φ r‖ ^ 2 * weight (V r *ᵥ ω) {w | u r w ≠ g r}

variable [DecidableEq W]

/-- `V r` is applied, `r` is replaced by `u r w`, and the inverse of `V r` is applied. -/
@[expose] noncomputable def erase : Matrix (R × W) (R × W) ℂ := (ctl V)ᴴ * funMatrix (fun p => (u p.1 p.2, p.2)) * ctl V

variable {V u g}

omit [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq W] in
private theorem inj_update (hu : ∀ w, (u · w).Injective) : (fun p : R × W => (u p.1 p.2, p.2)).Injective :=
  fun ⟨_, w⟩ ⟨_, _⟩ e => by obtain rfl : w = _ := congrArg Prod.snd e; exact Prod.ext (hu w (congrArg Prod.fst e)) rfl

theorem isUnitary_erase (hV : ∀ r, IsUnitary (V r)) (hu : ∀ w, (u · w).Injective) : IsUnitary (erase V u) :=
  ((isUnitary_ctl hV).adj.mul (funMatrix_isometry (inj_update hu))).mul (isUnitary_ctl hV)

private theorem update_mulVec (u : R → W → R) (Ψ : R × W → ℂ) :
    funMatrix (fun p => (u p.1 p.2, p.2)) *ᵥ Ψ = fun q => ∑ r, Ψ (r, q.2) * ket (u r q.2) q.1 := by
  funext ⟨s, w⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ =>
    (Finset.sum_eq_single w (by simp +contextual [funMatrix_apply, eq_comm]) (by simp)).trans
    (by simp [funMatrix_apply, Pi.single_apply])

private theorem ctl_funMatrix_mulVec (hg : ∀ r, V (g r) = V r) :
    funMatrix (fun p => (g p.1, p.2)) *ᵥ ctl V *ᵥ tensorOfTwo φ ω = ctl V *ᵥ tensorOfTwo (funMatrix g *ᵥ φ) ω := by
  funext ⟨r, w⟩
  simp only [ctl_mulVec_tensorOfTwo, update_mulVec fun r _ => g r]
  simp only [mulVec, dotProduct, funMatrix_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r' _ => by by_cases h : r = g r' <;> simp [h, hg]

omit [DecidableEq R] in
private theorem norm_sum_sq {b : R → ℂ} (h : ∀ x x', b x ≠ 0 → b x' ≠ 0 → x = x') :
    ‖∑ x, b x‖ ^ 2 = ∑ x, ‖b x‖ ^ 2 := by
  by_cases! h0 : ∃ x, b x ≠ 0
  · obtain ⟨x, hx⟩ := h0
    have z (x') (ne : x' ≠ x) : b x' = 0 := by_contra fun h' => ne (h _ _ h' hx)
    rw [Finset.sum_eq_single x (fun x' _ => z x') (by simp),
      Finset.sum_eq_single x (fun x' _ ne => by simp [z x' ne]) (by simp)]
  · simp [h0]

/-- If a part `τ` that is not changed tells the terms of `φ` apart, the wrong results are pairwise orthogonal. -/
theorem knorm_erase_sub_le_of_inj {τ : R → Y} (hV : ∀ r, IsUnitary (V r)) (hu : ∀ r w, τ (u r w) = τ r)
    (hτ : ∀ r, τ (g r) = τ r) (hg : ∀ r, V (g r) = V r) (inj : ∀ r r', φ r ≠ 0 → φ r' ≠ 0 → τ r = τ r' → r = r') :
    knorm (erase V u *ᵥ tensorOfTwo φ ω - tensorOfTwo (funMatrix g *ᵥ φ) ω) ≤ √(2 * missed V u g φ ω) := by
  rw [erase, knorm_conj_sub (isUnitary_ctl hV), ← ctl_funMatrix_mulVec φ ω hg, ctl_mulVec_tensorOfTwo]
  have two (x y : R) : ∑ s, ‖ket x s - ket y s‖ ^ 2 ≤ if x ≠ y then 2 else 0 := by
    obtain rfl | h := eq_or_ne x y
    · simp
    · simpa [h, braket_ket, one_add_one_eq_two] using! (nsq_sub (ket x) (ket y)).le
  refine Real.sqrt_le_sqrt ?_
  calc _ = ∑ s, ∑ w, ‖∑ r, φ r * (V r *ᵥ ω) w * (ket (u r w) s - ket (g r) s)‖ ^ 2 := by
        simp only [nsq, update_mulVec u, update_mulVec fun r _ => g r, Fintype.sum_prod_type, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
    _ = ∑ s, ∑ w, ∑ r, ‖φ r * (V r *ᵥ ω) w * (ket (u r w) s - ket (g r) s)‖ ^ 2 := by
        congr! 2 with s _ w
        refine norm_sum_sq fun r r' h h' => inj r r' (by grind) (by grind) ?_
        grind
    _ = ∑ r, ∑ w, ‖φ r‖ ^ 2 * (‖(V r *ᵥ ω) w‖ ^ 2 * ∑ s, ‖ket (u r w) s - ket (g r) s‖ ^ 2) := by
        simp only [norm_mul, mul_pow, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ ≤ ∑ r, ∑ w, ‖φ r‖ ^ 2 * (‖(V r *ᵥ ω) w‖ ^ 2 * if u r w ≠ g r then 2 else 0) := by gcongr; exact two ..
    _ = _ := by simp [missed, weight, Finset.sum_filter, Finset.mul_sum, mul_comm, mul_assoc]

/-- A circuit `B` on the registers, `erase V u`, and a circuit `A` on the registers. -/
@[expose] noncomputable def around (A : Matrix S R ℂ) (V : R → Matrix W W ℂ) (u : R → W → R) (B : Matrix R P ℂ) :
    Matrix (S × W) (P × W) ℂ := A ⊗ₖ 1 * erase V u * B ⊗ₖ 1

variable {A : Matrix S R ℂ} {B : Matrix R P ℂ} {ω}

theorem isometry_around [DecidableEq P] (hA : Aᴴ * A = 1) (hE : IsUnitary (erase V u)) (hB : Bᴴ * B = 1) :
    (around A V u B)ᴴ * around A V u B = 1 :=
  mul_isometry (mul_isometry (isometry_kronecker_one hA) hE) (isometry_kronecker_one hB)

/-- The errors of `B` and of the middle part add up. -/
theorem knorm_around_sub_le [Fintype P] (hA : Aᴴ * A = 1) (hE : IsUnitary (erase V u)) (hω : nsq ω = 1) (ψ : P → ℂ) :
    knorm (around A V u B *ᵥ tensorOfTwo ψ ω - tensorOfTwo (A *ᵥ χ) ω) ≤
      knorm (B *ᵥ ψ - φ) + knorm (erase V u *ᵥ tensorOfTwo φ ω - tensorOfTwo χ ω) := by
  rw [around, ← one_mulVec ω, ← kronecker_mulVec_tensorOfTwo, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_sub, knorm_mulVec_of_isometry _ (isometry_kronecker_one hA), kronecker_mulVec_tensorOfTwo, one_mulVec]
  refine (knorm_sub_le _ (erase V u *ᵥ tensorOfTwo φ ω) _).trans (add_le_add_left (le_of_eq ?_) _)
  rw [← mulVec_sub, knorm_mulVec_of_isometry _ hE, knorm_tensorOfTwo_sub, knorm_eq_sqrt ω, hω, Real.sqrt_one, mul_one]

/-- … and bound the distance of the laws of what is read off the registers. -/
theorem tv_born_around_le [Fintype P] [DecidableEq P] [Nonempty S] [Nonempty W] (hA : Aᴴ * A = 1)
    (hE : IsUnitary (erase V u)) (hB : Bᴴ * B = 1) (hω : nsq ω = 1) {ψ : P → ℂ} (hψ : nsq ψ = 1) (hχ : nsq χ = 1)
    {Y : Type} (rd : S → Y) :
    ((born (around A V u B *ᵥ tensorOfTwo ψ ω)).map fun p => rd p.1).totalVariation ((born (A *ᵥ χ)).map rd) ≤
      knorm (B *ᵥ ψ - φ) + knorm (erase V u *ᵥ tensorOfTwo φ ω - tensorOfTwo χ ω) := by
  have last := (nsq_mulVec_of_isometry _ hA χ).trans hχ
  rw [← born_tensorOfTwo_fst last hω, PMF.map_comp]
  refine (PMF.tv_map_le ..).trans ((tv_born_le ?_ (by simp [last, hω])).trans (knorm_around_sub_le _ _ hA hE hω ψ))
  simp [nsq_mulVec_of_isometry _ (isometry_around hA hE hB), hψ, hω]

omit [Fintype S] in
/-- If `u` reads only the qubits `W` of the circuit, the others are touched by the circuit and its inverse alone. -/
theorem around_assoc {H : Type} [Fintype H] [DecidableEq H] (V : R → Matrix (W × H) (W × H) ℂ) :
    let D := (ctl V).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (around A V (fun r w => u r w.1) B).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) =
      (A ⊗ₖ 1) ⊗ₖ 1 * (Dᴴ * funMatrix (fun p => (u p.1 p.2, p.2)) ⊗ₖ 1 * D) * (B ⊗ₖ 1) ⊗ₖ 1 := by
  have idle {R S : Type} (A : Matrix S R ℂ) : (A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix H H ℂ) =
      (A ⊗ₖ (1 : Matrix (W × H) (W × H) ℂ)).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
    rw [← one_kronecker_one, ← kronecker_assoc]
    rfl
  have update : funMatrix (fun p : R × W => (u p.1 p.2, p.2)) ⊗ₖ (1 : Matrix H H ℂ) =
      (funMatrix fun p : R × W × H => (u p.1 p.2.1, p.2)).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
    ext ⟨⟨r, w⟩, h⟩ ⟨⟨r', w'⟩, h'⟩
    rw [funMatrix_kronecker_one]
    simp [funMatrix_apply, and_assoc]
  simp only [idle, update, conjTranspose_submatrix, submatrix_mul_equiv, around, erase]

end QL.Ket
