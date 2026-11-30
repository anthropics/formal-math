/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Matrix
public import QLStatement.Base.Lattice.Problems
import QL.Prob.Distance.Rules
public import PaperDefs.Common.Probability

/-! # LWE: rows, fewer samples -/

public section

open Matrix

namespace QL.Common

variable {R T : Type} [CommRing R] [Fintype R] {k m m' q p : ℕ}

/-! ## Rows -/

/-- The samples with the given rows. -/
@[expose] def ofRows {R T : Type} (z : Fin m → (Fin k → R) × T) : Samples R T m k :=
  (.of fun i => (z i).1, fun i => (z i).2)

/-- One sample `(a, ⟨a, s⟩ + e)`. -/
@[expose] noncomputable def lweSample (χ : PMF R) (s : Fin k → R) : PMF ((Fin k → R) × R) :=
  (uniformLaw (Fin k → R)).bind fun a => χ.map fun e => (a, a ⬝ᵥ s + e)

theorem ofRows_bijective {R T : Type} : (ofRows : (Fin m → (Fin k → R) × T) → _).Bijective :=
  Function.bijective_iff_has_inverse.2 ⟨fun x i => (x.1 i, x.2 i), fun _ => rfl, fun _ => rfl⟩

/-- Independent rows with uniform first components: first the matrix, then the second components. -/
theorem pi_map_ofRows (K : Fin m → (Fin k → R) → PMF T) :
    (PMF.pi fun i => (uniformLaw (Fin k → R)).bind fun a => (K i a).map (a, ·)).map ofRows =
      (uniformLaw (Matrix (Fin m) (Fin k) R)).bind fun A => (PMF.pi fun i => K i (A i)).map (A, ·) := by
  same_draws [PMF.pi_bind, uniformLaw_rows] with A
  same_draws [← PMF.map_pi (fun i => K i (A i)) fun i b => (A i, b)]

theorem lweSamplesAt_pi [NeZero q] (χ : Fin m → PMF (ZMod q)) (s : Fin k → ZMod q) :
    lweSamplesAt (PMF.pi χ) s = (PMF.pi fun i => lweSample (χ i) s).map ofRows := by
  have := pi_map_ofRows fun i a => (χ i).map (a ⬝ᵥ s + ·)
  simp only [PMF.map_comp, ← PMF.map_pi χ] at this
  exact this.symm

theorem lweSamplesAt_errors [NeZero q] (χ : PMF ℤ) (s : Fin k → ZMod q) :
    lweSamplesAt (errors q m χ) s = (iid (lweSample (χ.map (↑)) s) m).map ofRows := lweSamplesAt_pi ..

theorem lweColumns_eq [NeZero q] (χ : PMF ℤ) :
    lweColumns k m q χ =
      (uniformLaw _).bind fun A => (uniformLaw (Fin k → ZMod q)).bind fun s =>
      (iid χ m).map fun e => (A, s ᵥ* A + fun j => (e j : ZMod q)) := by
  rw [PMF.bind_comm, ← uniformLaw_map_transpose]
  simp only [lweColumns, lweSamples, lweSamplesAt, errors, iid, ← PMF.map_pi, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, vecMul_transpose]

theorem uniformLaw_eq_map_ofRows [Fintype T] [Nonempty T] :
    uniformLaw (Samples R T m k) = (iid (uniformLaw ((Fin k → R) × T)) m).map ofRows := by
  rw [iid, PMF.pi_uniform, PMF.map_uniform_of_bijective ofRows_bijective]

theorem uniformLaw_samples [Fintype T] [Nonempty T] :
    uniformLaw (Samples R T m k) = (uniformLaw (Matrix (Fin m) (Fin k) R)).bind fun A =>
      (uniformLaw (Fin m → T)).map (A, ·) :=
  PMF.uniform_prod

theorem lweTorusAt_eq_bind [NeZero q] (α : ℝ) (s : Fin k → ZMod q) :
    lweTorusAt m q p α s = (uniformLaw (Matrix (Fin m) (Fin k) (ZMod q))).bind fun A =>
      (PMF.pi fun i => floorLaw (2 ^ p * α) (2 ^ p * (((A *ᵥ s) i).val / q))).map
        fun b => (A, fun i => (b i : ZMod (2 ^ p))) := by
  refine (pi_map_ofRows fun (_ : Fin m) a =>
    (floorLaw (2 ^ p * α) (2 ^ p * ((a ⬝ᵥ s).val / q))).map (Int.cast : _ → ZMod (2 ^ p))).trans ?_
  same_draws [← PMF.map_pi _ fun _ => Int.cast]

variable (χ : PMF (Fin m → ZMod q)) (σ : PMF (Fin k → ZMod q)) (s : Fin k → ZMod q)

/-! ## Fewer samples -/

/-- The samples with the numbers `f 0, f 1, …`. -/
@[expose] def Samples.take {R T : Type} (f : Fin m' → Fin m) (x : Samples R T m k) : Samples R T m' k :=
  (x.1.submatrix f id, x.2 ∘ f)

section
variable {f : Fin m' → Fin m} (hf : f.Injective)
include hf

theorem iid_map_ofRows_take {R T : Type} (μ : PMF ((Fin k → R) × T)) :
    ((iid μ m).map ofRows).map (Samples.take f) = (iid μ m').map ofRows := by
  same_draws [show iid μ m' = _ from (PMF.map_pi_injective (fun _ => μ) hf).symm]

theorem lweSamplesAt_map_take [NeZero q] :
    (lweSamplesAt χ s).map (Samples.take f) = lweSamplesAt (χ.map (· ∘ f)) s := by
  same_draws [lweSamplesAt, ← uniformLaw_map_submatrix hf Function.injective_id]

theorem lweSamples_map_take [NeZero q] :
    (lweSamples σ χ).map (Samples.take f) = lweSamples σ (χ.map (· ∘ f)) := by
  simp only [lweSamples, PMF.map_bind, lweSamplesAt_map_take _ _ hf]

theorem errors_map_comp (χ : PMF ℤ) : (errors q m χ).map (· ∘ f) = errors q m' χ :=
  PMF.map_pi_injective _ hf

theorem uniformLaw_map_take [Fintype T] [Nonempty T] :
    (uniformLaw (Samples R T m k)).map (Samples.take f) = uniformLaw _ := by
  rw [uniformLaw_eq_map_ofRows, uniformLaw_eq_map_ofRows, iid_map_ofRows_take hf]

variable [NeZero q] (α : ℝ)

theorem lweRounded_map_take : (lweRounded k m q α).map (Samples.take f) = lweRounded k m' q α := by
  rw [lweRounded, lweSamples_map_take _ _ hf, errors_map_comp hf, lweRounded]

theorem lweTorusAt_map_take (s : Fin k → ZMod q) :
    (lweTorusAt m q p α s).map (Samples.take f) = lweTorusAt m' q p α s :=
  iid_map_ofRows_take hf _

end

end QL.Common
