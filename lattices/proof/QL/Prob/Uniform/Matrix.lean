/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Group
public import QL.LinAlg.Matrix.Dot

/-! # Uniform vectors and matrices -/

public section

open Matrix Finset

namespace QL

open Common

variable {α ι ι' κ κ' : Type} [Fintype α] [Nonempty α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ']
  [DecidableEq κ']

instance {ι κ T : Type} [Nonempty T] : Nonempty (Matrix ι κ T) := inferInstanceAs (Nonempty (ι → κ → T))

theorem uniformLaw_map_transpose : (uniformLaw (Matrix ι κ α)).map transpose = uniformLaw _ :=
  PMF.map_uniform_of_bijective ⟨transpose_injective, fun A => ⟨Aᵀ, rfl⟩⟩

/-- The rows of a uniform matrix are independent and uniform. -/
theorem uniformLaw_rows : uniformLaw (Matrix ι κ α) = (PMF.pi fun _ : ι => uniformLaw (κ → α)).map Matrix.of := by
  rw [PMF.pi_uniform, PMF.map_uniform_equiv]

theorem uniformLaw_map_submatrix {f : ι' → ι} {g : κ' → κ} (hf : f.Injective) (hg : g.Injective) :
    (uniformLaw (Matrix ι κ α)).map (·.submatrix f g) = uniformLaw _ := by
  rw [uniformLaw_rows, uniformLaw_rows, ← PMF.map_uniform_injective hg, ← PMF.map_pi,
    ← PMF.map_pi_injective (fun _ => uniformLaw (κ → α)) hf]
  simp only [PMF.map_map]
  rfl

variable {R : Type} [CommRing R] [Fintype R]

/-- A uniform matrix maps a vector with an invertible entry to a uniform vector. -/
theorem uniformLaw_matrix_map_mulVec {v : κ → R} {j : κ} (h : IsUnit (v j)) :
    (uniformLaw (Matrix ι κ R)).map (· *ᵥ v) = uniformLaw _ :=
  PMF.map_uniform_of_surjective (.mk' (· *ᵥ v) fun _ _ => add_mulVec ..) fun y =>
    ⟨vecMulVec y (Pi.single j ↑h.unit⁻¹), by simp [vecMulVec_mulVec]⟩

@[inherit_doc uniformLaw_matrix_map_mulVec]
theorem uniformLaw_matrix_map_vecMul {u : ι → R} {i : ι} (h : IsUnit (u i)) :
    (uniformLaw (Matrix ι κ R)).map (u ᵥ* ·) = uniformLaw _ :=
  PMF.map_uniform_of_surjective (.mk' (u ᵥ* ·) fun _ _ => vecMul_add ..) fun y =>
    ⟨vecMulVec (Pi.single i ↑h.unit⁻¹) y, by simp [vecMul_vecMulVec]⟩

/-- Two vectors with a common entry `1`, whose difference has an invertible entry, have independent uniform images. -/
theorem uniformLaw_matrix_map_mulVec_pair {u v : κ → R} {i j : κ} (hu : u i = 1) (hv : v i = 1)
    (h : IsUnit (u j - v j)) :
    (uniformLaw (Matrix ι κ R)).map (fun A => (A *ᵥ u, A *ᵥ v)) = uniformLaw _ := by
  obtain ⟨c, hc⟩ := h.exists_right_inv
  refine PMF.map_uniform_of_surjective (.mk' (fun A => (A *ᵥ u, A *ᵥ v)) (by simp [add_mulVec])) fun ⟨a, b⟩ => ?_
  refine ⟨vecMulVec (a - (u j * c) • (a - b)) (Pi.single i 1) + vecMulVec (c • (a - b)) (Pi.single j 1), ?_⟩
  ext k <;> simp [add_mulVec, smul_mulVec, vecMulVec_mulVec, hu, hv]
  · ring
  · linear_combination (b k - a k) * hc

/-- The reduction of a uniform matrix modulo a divisor is uniform. -/
theorem uniformLaw_map_cast {d q : ℕ} [NeZero d] [NeZero q] (h : d ∣ q) :
    (uniformLaw (Matrix ι κ (ZMod q))).map (·.map ZMod.cast) = uniformLaw (Matrix ι κ (ZMod d)) :=
  PMF.map_uniform_of_surjective (ZMod.castHom h (ZMod d)).toAddMonoidHom.mapMatrix fun B =>
    have ⟨f, hf⟩ := (ZMod.castHom_surjective h).hasRightInverse
    ⟨B.map f, by ext i j; exact hf _⟩

variable {F : Type} [Field F] [Fintype F]

/-- The union bound over the nonzero `v` with `A v = b`. -/
theorem pr_exists_mulVec_le (b : ι → F) : (uniformLaw (Matrix ι κ F)).prob {A | ∃ v ≠ 0, A *ᵥ v = b} ≤
    Fintype.card F ^ Fintype.card κ / Fintype.card F ^ Fintype.card ι := by
  classical
  have one (v : {v : κ → F // v ≠ 0}) :
      (uniformLaw (Matrix ι κ F)).prob {A | A *ᵥ v.1 = b} = (Fintype.card (ι → F) : ℝ)⁻¹ :=
    have ⟨_, ne⟩ := Function.ne_iff.1 v.2
    PMF.pr_eq_of_map_uniform (uniformLaw_matrix_map_mulVec (Ne.isUnit ne)) b
  refine (PMF.pr_le_sum_of_subset _ (E := fun v : {v : κ → F // v ≠ 0} => {A | A *ᵥ v.1 = b})
    fun A hA => Subtype.exists.2 (by simpa using hA)).trans ?_
  simp only [one, sum_const, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow, div_eq_mul_inv]
  gcongr
  exact_mod_cast (Fintype.card_subtype_le _).trans_eq Fintype.card_fun

/-- The union bound over the nonzero `u` with `u A = b`. -/
theorem pr_exists_vecMul_le (b : κ → F) : (uniformLaw (Matrix ι κ F)).prob {A | ∃ u ≠ 0, u ᵥ* A = b} ≤
    Fintype.card F ^ Fintype.card ι / Fintype.card F ^ Fintype.card κ := by
  rw [← uniformLaw_map_transpose, PMF.pr_map]
  simpa [vecMul_transpose] using pr_exists_mulVec_le b

/-! ## A uniform matrix times a vector -/

open Classical in
/-- Each row is mapped by a homomorphism onto the ideal of `x`, so `A x` is uniform on a power of this ideal. -/
theorem pr_mulVec_eq (x : κ → R) (v : ι → R) : (uniformLaw (Matrix ι κ R)).prob {A | A *ᵥ x = v} =
    if ∀ i, v i ∈ Ideal.span (Set.range x) then ((Nat.card (Ideal.span (Set.range x)) : ℝ) ^ Fintype.card ι)⁻¹
    else 0 := by
  have entry (i) := PMF.pr_uniform_hom_eq (.mk' (· ⬝ᵥ x) (add_dotProduct · · x)) (v i)
  simp only [range_dotProduct] at entry
  calc _ = ∏ i, (uniformLaw (κ → R)).prob {a | a ⬝ᵥ x = v i} := by
        rw [uniformLaw_rows, PMF.pr_map, ← PMF.pr_pi_forall]
        exact congrArg _ (Set.ext fun _ => funext_iff)
    _ = _ := (prod_congr rfl fun i _ => entry i).trans (by simp [prod_ite_zero])

theorem pr_mulVec_eq_le (x : κ → R) (v : ι → R) : (uniformLaw (Matrix ι κ R)).prob {A | A *ᵥ x = v} ≤
    ((Nat.card (Ideal.span (Set.range x)) : ℝ) ^ Fintype.card ι)⁻¹ := by
  rw [pr_mulVec_eq]
  split_ifs
  exacts [le_rfl, by positivity]

end QL
