/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Modules
public import QL.LinAlg.Integer.Basis

/-! # Sublattices that an isometry `ζ` keeps; the group `R x` that the vectors `ζⁱ x` generate -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ W : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {x y : F}
  {n : ℕ}

theorem mem_act : x ∈ act ζ W ↔ ∃ y ∈ W, ζ y = x := Iff.rfl

theorem pow_add_apply (ζ : F ≃ₗᵢ[ℝ] F) (i j : ℕ) (x : F) : (ζ ^ (i + j)) x = (ζ ^ i) ((ζ ^ j) x) := by
  rw [pow_add]; rfl

theorem pow_apply_mem (hζ : ∀ x ∈ W, ζ x ∈ W) (hx : x ∈ W) (m : ℕ) : (ζ ^ m) x ∈ W := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [pow_succ']; exact hζ _ ih

theorem act_eq_of_pow (hn : 0 < n) (hζ : ∀ x ∈ W, ζ x ∈ W) (hp : ∀ x ∈ W, (ζ ^ n) x = -x) : act ζ W = W := by
  refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hζ x hx) fun x hx => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨-(ζ ^ m) x, neg_mem (pow_apply_mem hζ hx m), ?_⟩
  have := hp x hx
  rw [pow_succ'] at this
  exact (map_neg ζ _).trans (neg_eq_iff_eq_neg.2 this)

theorem IsSubmod.apply_mem (h : IsSubmod ζ W Λ) (hx : x ∈ W) : ζ x ∈ W := h.act_eq ▸ mem_act.2 ⟨x, hx, rfl⟩

theorem IsSubmod.map_linearSpan (h : IsSubmod ζ W Λ) :
    (linearSpan W).map (ζ.toLinearEquiv : F →ₗ[ℝ] F) = linearSpan W := by
  rw [← linearSpan_linearImage]; exact congrArg (linearSpan ·) h.act_eq

theorem IsSubmod.apply_mem_linearSpan (h : IsSubmod ζ W Λ) (hx : x ∈ linearSpan W) : ζ x ∈ linearSpan W :=
  h.map_linearSpan ▸ ⟨x, hx, rfl⟩

/-- The projection along a submodule takes an invariant lattice to an invariant lattice. -/
theorem IsSubmod.apply_mem_along [FiniteDimensional ℝ F] (h : IsSubmod ζ W Λ) {Y : Submodule ℤ F}
    (hY : ∀ y ∈ Y, ζ y ∈ Y) : ∀ x ∈ quotientLattice W Y, ζ x ∈ quotientLattice W Y := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨ζ y, hY y hy, ?_⟩
  simpa only [Submodule.map_orthogonal_equiv, h.map_linearSpan, LinearIsometryEquiv.symm_apply_apply] using!
    Submodule.starProjection_map_apply ζ (linearSpan W)ᗮ (ζ y)

/-! ## The group `R x` -/

theorem pow_apply_mem_cyc (ζ : F ≃ₗᵢ[ℝ] F) (x : F) (i : ℕ) : (ζ ^ i) x ∈ cyc ζ x :=
  Submodule.subset_span ⟨i, rfl⟩

theorem mem_cyc_self (ζ : F ≃ₗᵢ[ℝ] F) (x : F) : x ∈ cyc ζ x := pow_apply_mem_cyc ζ x 0

theorem apply_mem_cyc (hy : y ∈ cyc ζ x) : ζ y ∈ cyc ζ x := by
  refine (Submodule.span_le (p := (cyc ζ x).comap (ζ.toLinearEquiv.toLinearMap.restrictScalars ℤ))).2 ?_ hy
  rintro _ ⟨i, rfl⟩
  simpa [pow_add_apply] using pow_apply_mem_cyc ζ x (1 + i)

/-- Proof of P01 Lemma 11.5 (c): if `ζ^m x = -x`, then `R x` is spanned by the `m` vectors `ζⁱ x`, `i < m`. -/
theorem cyc_eq_span {m : ℕ} (hm : 0 < m) (h : (ζ ^ m) x = -x) :
    cyc ζ x = .span ℤ (Set.range fun i : Fin m => (ζ ^ (i : ℕ)) x) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono fun _ ⟨i, e⟩ => ⟨i, e⟩)
  rintro _ ⟨i, rfl⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i m with hi | hi
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hi
      simp only [pow_add_apply, h, map_neg]
      exact neg_mem (ih l (by omega))

theorem cyc_le (h : ∀ x ∈ W, ζ x ∈ W) (hx : x ∈ W) : cyc ζ x ≤ W :=
  Submodule.span_le.2 fun _ ⟨i, e⟩ => e ▸ pow_apply_mem h hx i

end QL.Euclid
