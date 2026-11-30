/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Module.Invariant
public import QL.Lattice.Euclid.Sub.Saturated
import QL.Algebra.Negacyclic.PowerOfTwo
import QL.Lattice.Euclid.Sub.Quot
import QL.Lattice.Euclid.Dual.Basic

/-! # Module lattices over `ℤ[x]/(xⁿ + 1)` (P01, Definition 9.3): submodules, quotients, duals -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ W : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}
  {n k j a : ℕ}

namespace IsModLat

section
variable (h : IsModLat n k Λ ζ)
include h

theorem pos : 0 < n := by obtain ⟨a, rfl⟩ := h.pow_two; positivity

theorem isSubmod_self : IsSubmod ζ Λ Λ := ⟨le_rfl, h.act_eq⟩

theorem apply_mem {x : F} (hx : x ∈ Λ) : ζ x ∈ Λ := h.isSubmod_self.apply_mem hx

theorem symm_apply_mem {x : F} (hx : x ∈ Λ) : ζ.symm x ∈ Λ := by
  obtain ⟨y, hy, rfl⟩ := mem_act.1 (h.act_eq.ge hx)
  rwa [ζ.symm_apply_apply]

/-- A sublattice that `ζ` maps into itself is a submodule. -/
theorem isSubmod_of_le (hW : W ≤ Λ) (hζ : ∀ x ∈ W, ζ x ∈ W) : IsSubmod ζ W Λ :=
  ⟨hW, act_eq_of_pow h.pos hζ fun x hx => h.pow_apply x (hW hx)⟩

end

/-- PAPER. After P01 Definition 9.3: `ζⁿ = -1` on the span of `Λ`, the hypothesis on `t` in 11.9 and 11.10. -/
theorem pow_apply_sp (h : IsModLat n k Λ ζ) {x : F} (hx : x ∈ linearSpan Λ) : (ζ ^ n) x = -x :=
  LinearMap.eqOn_span (f := (ζ ^ n).toLinearEquiv.toLinearMap) (g := -LinearMap.id) (s := Λ) h.pow_apply hx

/-- PAPER. After P01 Definition 9.3: `(Λ, ζ²)` is a module lattice of ring degree `n / 2` and rank `2 k`. -/
theorem sq (h : IsModLat n k Λ ζ) (hn : 2 ≤ n) : IsModLat (n / 2) (2 * k) Λ (ζ ^ 2) := by
  obtain ⟨_ | a, e⟩ := h.pow_two
  · omega
  have e' : n / 2 = 2 ^ a := by omega
  have hp : ∀ x ∈ Λ, ((ζ ^ 2) ^ (n / 2)) x = -x := by
    rw [← pow_mul, show 2 * (n / 2) = n by omega]; exact h.pow_apply
  exact ⟨⟨a, e'⟩, h.isLat, by rw [h.rk_eq, e', e]; ring,
    act_eq_of_pow (n := n / 2) (by omega) (fun x hx => pow_apply_mem (fun _ => h.apply_mem) hx 2) hp, hp⟩

variable [FiniteDimensional ℝ F]

/-- PAPER. P01 Definition 9.3, third item: the rank `(rk W) / n` of a submodule is an integer, as `xⁿ + 1` is
irreducible. -/
theorem dvd_rk (h : IsModLat n k Λ ζ) (hW : IsSubmod ζ W Λ) : n ∣ latticeRank W := by
  have : IsDiscreteLattice W := h.isLat.mono hW.le
  obtain ⟨a, e⟩ := h.pow_two
  let φ : Module.End ℤ W :=
    ((ζ.toLinearEquiv : F →ₗ[ℝ] F).restrictScalars ℤ).restrict (p := W) (q := W) fun _ => hW.apply_mem
  have h₁ : ∀ (m : ℕ) (x : W), ((φ ^ m) x : F) = (ζ ^ m) x := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ']; exact congrArg ζ ih
  have h₂ : φ ^ n = -1 := by ext x; exact (h₁ n x).trans (h.pow_apply _ (hW.le x.2))
  have := Negacyclic.dvd_finrank (a := a) (φ.baseChange ℚ)
    (by rw [← LinearMap.baseChange_pow, ← e, h₂, LinearMap.baseChange_neg, LinearMap.baseChange_one])
  rwa [Module.finrank_baseChange, ← e] at this

/-- PAPER. After P01 Definition 9.3: submodules are module lattices. -/
theorem sub (h : IsModLat n k Λ ζ) (hW : IsSubmod ζ W Λ) : IsModLat n (latticeRank W / n) W ζ :=
  ⟨h.pow_two, h.isLat.mono hW.le, (Nat.div_mul_cancel (h.dvd_rk hW)).symm, hW.act_eq,
    fun x hx => h.pow_apply x (hW.le hx)⟩

/-- PAPER. After P01 Definition 9.3: so are the quotients by saturated submodules. -/
theorem along (h : IsModLat n k Λ ζ) (hW : IsSubmod ζ W Λ) (hs : IsSaturated W Λ) :
    IsModLat n (k - latticeRank W / n) (quotientLattice W Λ) ζ := by
  have hp : ∀ x ∈ Euclid.quotientLattice W Λ, (ζ ^ n) x = -x := fun x hx =>
    h.pow_apply_sp ((sp_along W Λ hW.le).le (Submodule.subset_span hx)).1
  refine ⟨h.pow_two, hs.isLat_along h.isLat, ?_, act_eq_of_pow h.pos (hW.apply_mem_along fun _ => h.apply_mem) hp, hp⟩
  rw [Nat.sub_mul, Nat.div_mul_cancel (h.dvd_rk hW), ← h.rk_eq, ← hs.rk_along_add h.isLat, Nat.add_sub_cancel]

/-- PAPER. After P01 Definition 9.3: so is the dual. -/
theorem dual (h : IsModLat n k Λ ζ) : IsModLat n k (dual Λ) ζ := by
  have hp : ∀ x ∈ Euclid.dual Λ, (ζ ^ n) x = -x := fun x hx => h.pow_apply_sp hx.1
  refine ⟨h.pow_two, h.isLat.isLat_dual, h.isLat.rk_dual.trans h.rk_eq, act_eq_of_pow h.pos (fun x hx => ?_) hp, hp⟩
  refine mem_dual.2 ⟨h.isSubmod_self.apply_mem_linearSpan hx.1, fun y hy => ?_⟩
  rw [ζ.inner_map_eq_flip]
  exact (mem_dual.1 hx).2 _ (h.symm_apply_mem hy)

theorem ne_bot (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) : Λ ≠ ⊥ :=
  h.isLat.rk_eq_zero_iff.not.1 (h.rk_eq ▸ (Nat.mul_pos hk h.pos).ne')

theorem isModLat_of_rk (h : IsModLat n k Λ ζ) (hW : IsSubmod ζ W Λ) (e : latticeRank W = j * n) :
    IsModLat n j W ζ := by
  simpa [e, h.pos.ne'] using h.sub hW

omit [FiniteDimensional ℝ F] in
theorem isSubmod_satOf (h : IsModLat n k Λ ζ) (hW : IsSubmod ζ W Λ) : IsSubmod ζ (satOf Λ W).1 Λ :=
  h.isSubmod_of_le (satOf Λ W).2.le fun _ hx => ⟨h.apply_mem hx.1, hW.apply_mem_linearSpan hx.2⟩

end IsModLat

end QL.Euclid
