/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Fun
public import QL.Data.Algebra.RealSubfield
import QL.Data.Sets.Build

/-! # Polynomial time: the values of elements of `E_N` at places -/

public section

namespace QL

/-- A place is given by its number. -/
noncomputable instance {k : ℕ} : Enc (Place (EN k)) := ⟨fun v => enc ((placeEquiv k).symm v)⟩

open Real

variable {Γ : Ctx} {k : Γ.ι → ℕ} {v : ∀ i, Place (EN (k i))}

namespace PolyA

@[poly high] theorem theta {j : Γ.ι → ℕ} (hk : Poly Γ fun i => 2 ^ k i) (hv : Poly Γ v) (hj : Poly Γ j) :
    PolyA Γ fun i => app (v i (theta (k i) (j i))) := by
  have number : Poly Γ fun i => ((placeEquiv (k i)).symm (v i)).1 := hv
  have step := (((ofNat 2).mul (natCast number)).add one).mul_pi.div_natCast ((Poly.const 2).nat_mul hk)
  have cosine := ((intCast hj.int_natCast).mul step).cos
  delta HasApp.theta
  simp only [HasApp.app_ofEq]
  exact ite hj.nat_eq_zero one ((ofNat 2).mul_of_le cosine 0 fun _ => abs_cos_le_one _).weakenSub

/-- A product with `θ_j`, which is at most two in absolute value. -/
private theorem mul_theta {x : Γ.ι → ℝ} [∀ i, HasApp (x i)] {j : Γ.ι → ℕ} (hx : PolyA Γ fun i => app (x i))
    (hk : Poly Γ fun i => 2 ^ k i) (hv : Poly Γ v) (hj : Poly Γ j) :
    PolyA Γ fun i => app (x i * v i (QL.theta (k i) (j i))) :=
  hx.mul_of_le (theta hk hv hj) 1 fun _ => (abs_theta_le ..).trans_eq (pow_one _).symm

/-- The value of an element of `E_N` at a place. -/
@[poly] theorem place {x : ∀ i, EN (k i)} (hv : Poly Γ v) (hx : Poly Γ x) : PolyA Γ fun i => app (v i (x i)) := by
  let Δ := Γ.ext (fun i => Fin (2 ^ k i)) fun _ j => j ∈ Finset.univ
  have coefficient : Poly Δ fun p => coord (x p.1) p.2.1 := hx.en_coord.weaken.app .var
  have term : PolyA Δ fun p => app ((coord (x p.1) p.2.1 : ℝ) * v p.1 (QL.theta (k p.1) p.2.1)) :=
    mul_theta (ratCast coefficient) hx.en_degree.toPoly.weaken hv.weaken Poly.var.fin_val
  delta HasApp.place
  simp only [HasApp.app_ofEq]
  exact sum_small (Poly.finset_univ (.fin hx.en_degree)) term (hx.en_degree.congr fun _ => by simp)
    ((Small.fin hx.en_degree.bd).mono fun _ _ _ => trivial)

end PolyA

end QL
