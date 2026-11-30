/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Saturated
public import QL.Lattice.Euclid.Volume.Determinant
import QL.LinAlg.Saturated.Image

/-! # Quotients of lattices

The projection `projAlong M`, the quotient `L / M` and the preimage `preim M L W` of a sublattice of `L / M`. -/

public section

namespace QL.Euclid

open Submodule InnerProductSpace

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {L M N W W' : Submodule ℤ F} {f : F →ₗ[ℝ] F'} {x y : F}

theorem mem_along : y ∈ quotientLattice M L ↔ ∃ x ∈ L, projAlong M x = y := Iff.rfl

theorem mem_preim : x ∈ preim M L W ↔ x ∈ L ∧ projAlong M x ∈ W := Iff.rfl

theorem projAlong_bot (x : F) : projAlong (⊥ : Submodule ℤ F) x = x := projAlong_of_orth (by simp)

theorem norm_projAlong (M : Submodule ℤ F) (x : F) : ‖projAlong M x‖ = Metric.infDist x (linearSpan M) := by
  change ‖(linearSpan M)ᗮ.starProjection x‖ = _
  rw [starProjection_orthogonal_val, starProjection_minimal, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]
  rfl

/-- `π_N` is `π_M` followed by the projection along `π_M(N)`. -/
theorem projAlong_along (le : M ≤ N) (x : F) : projAlong (quotientLattice M N) (projAlong M x) = projAlong N x := by
  rw [← Set.union_eq_right.2 (show (M : Set F) ⊆ N from le), projAlong_union_eq_image]
  rfl

theorem along_mono (M : Submodule ℤ F) (h : W ≤ W') : quotientLattice M W ≤ quotientLattice M W' := map_mono h

/-- `X / 0 = X`. -/
@[simp] theorem along_bot (L : Submodule ℤ F) : quotientLattice ⊥ L = L := by
  ext; simp only [mem_along, projAlong_bot, exists_eq_right]

@[simp] theorem along_self (L : Submodule ℤ F) : quotientLattice L L = ⊥ := eq_bot_iff.2 fun _ ⟨_, hx, e⟩ =>
  e ▸ Submodule.starProjection_orthogonal_apply_eq_zero (K := linearSpan L) (Submodule.subset_span hx)

/-- PAPER. P04 Lemma 3.4: the span of `pr_(V'')(Λ)` is the orthogonal complement `V''` of the span of `Λ'` in the span
of `Λ`. -/
theorem sp_along (Λ' Λ : Submodule ℤ F) (hle : Λ' ≤ Λ) :
    linearSpan (quotientLattice Λ' Λ) = linearSpan Λ ⊓ (linearSpan Λ')ᗮ := by
  have hK : linearSpan Λ' ≤ linearSpan Λ := Submodule.span_mono hle
  rw [quotientLattice, linearSpan_linearImage]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(projAlong_mem_iff (Submodule.span_le.1 hK)).2 hx, Submodule.starProjection_apply_mem _ _⟩
  · rintro ⟨mem, orth⟩
    exact ⟨y, mem, Submodule.starProjection_eq_self_iff.mpr orth⟩

theorem along_satOf (le : M ≤ L) : quotientLattice (satOf L M).1 L = quotientLattice M L := by
  simp only [quotientLattice, linearSpan_satOf le]

theorem along_sup_left (M N : Submodule ℤ F) : quotientLattice M (M ⊔ N) = quotientLattice M N :=
  (Submodule.map_sup ..).trans (sup_eq_right.2 ((along_self M).le.trans bot_le))

theorem along_sup_line (M : Submodule ℤ F) (b : F) : quotientLattice M (M ⊔ ℤ ∙ b) = ℤ ∙ projAlong M b := by
  rw [along_sup_left, quotientLattice, linearImage, map_span, Set.image_singleton]
  rfl

/-- `(L / M) / (N / M) = L / N` -/
theorem along_along (le : M ≤ N) (L : Submodule ℤ F) :
    quotientLattice (quotientLattice M N) (quotientLattice M L) = quotientLattice N L :=
  le_antisymm (fun _ ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e]; exact (projAlong_along le x).symm⟩)
    fun _ ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, (projAlong_along le x).trans e⟩

theorem _root_.QL.IsSaturated.along_eq_bot_iff (hM : IsSaturated M L) : quotientLattice M L = ⊥ ↔ M = L :=
  ⟨fun e => hM.le.antisymm fun x hx => hM.mem x hx (projAlong_eq_zero_iff.1 (e.le ⟨x, hx, rfl⟩)), fun e =>
    e ▸ along_self M⟩

/-- Vectors whose projections generate `L / M` generate `L` together with `M`. -/
theorem _root_.QL.IsSaturated.eq_sup_span (hM : IsSaturated M L) {D : Set F} (hD : D ⊆ L)
    (e : quotientLattice M L = span ℤ (projAlong M '' D)) :
    L = M ⊔ span ℤ D := by
  refine le_antisymm (fun v hv => ?_) (sup_le hM.le (span_le.2 hD))
  obtain ⟨w, hw, e'⟩ : projAlong M v ∈ quotientLattice M (span ℤ D) := by
    rw [quotientLattice, linearImage, map_span]
    exact e.le ⟨v, hv, rfl⟩
  exact mem_sup.2 ⟨v - w, hM.mem _ (L.sub_mem hv (span_le.2 hD hw)) (projAlong_eq_zero_iff.1 (by
    rw [map_sub, sub_eq_zero]; exact e'.symm)), w, hw, sub_add_cancel ..⟩

/-! ## Rank and determinant -/

/-- If a basis of `L` begins with one of `M`, the rest projects to a basis of `quotientLattice M L`. -/
theorem _root_.QL.IsBasis.along {ι κ : Type} {b : ι ⊕ κ → F} (hb : IsBasis b L) (hb' : IsBasis (b ∘ .inl) M) :
    IsBasis (fun j => (linearSpan M)ᗮ.starProjection (b (.inr j))) (quotientLattice M L) := by
  obtain ⟨-, indep, disjoint⟩ := linearIndependent_sum.mp hb.indep
  constructor
  · refine indep.map (f := ((linearSpan M)ᗮ.starProjection : F →ₗ[ℝ] F)) ?_
    rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal, hb'.linearSpan_eq]
    exact disjoint.symm
  · rw [← hb.spannedLattice_eq, quotientLattice, linearImage_spannedLattice]
    refine le_antisymm (Submodule.span_mono fun _ ⟨j, e⟩ => ⟨.inr j, e⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i | j, rfl⟩
    · exact Set.mem_of_eq_of_mem (projAlong_of_mem (hb'.mem i)) (zero_mem _)
    · exact mem_spannedLattice_self _ j

/-- The projection of a lattice along a primitive sublattice is a lattice. -/
theorem _root_.QL.IsSaturated.isLat_along (hs : IsSaturated M L) (h : IsDiscreteLattice L) :
    IsDiscreteLattice (quotientLattice M L) :=
  have ⟨_, _, _, hb, hb'⟩ := hs.exists_basis h
  (hb.along hb').isLat

theorem _root_.QL.IsSaturated.rk_along_add (hs : IsSaturated M L) (h : IsDiscreteLattice L) :
    latticeRank (quotientLattice M L) + latticeRank M = latticeRank L := by
  obtain ⟨k, l, b, hb, hb'⟩ := hs.exists_basis h
  simp [(hb.along hb').latticeRank_eq, hb'.latticeRank_eq, hb.latticeRank_eq_card, add_comm]

/-- The determinant is multiplicative along a primitive sublattice. -/
theorem _root_.QL.IsSaturated.covol_eq_mul (hs : IsSaturated M L) (h : IsDiscreteLattice L) :
    covolume L = covolume M * covolume (quotientLattice M L) := by
  obtain ⟨k, l, b, hb, hb'⟩ := hs.exists_basis h
  rw [← pow_left_inj₀ h.covol_pos.le (mul_pos hb'.isLat.covol_pos (hb.along hb').isLat.covol_pos).le two_ne_zero,
    mul_pow, hb.covol_sq, hb'.covol_sq, (hb.along hb').covol_sq, det_gram_sum,
    ← projAlong_congr (S := M) hb'.linearSpan_eq]
  rfl

/-- The projection of a lattice along the span of any sublattice is a lattice. -/
theorem IsDiscreteLattice.isLat_along (h : IsDiscreteLattice L) (le : M ≤ L) :
    IsDiscreteLattice (quotientLattice M L) := along_satOf le ▸ (satOf L M).2.isLat_along h

theorem IsDiscreteLattice.rk_along_add (h : IsDiscreteLattice L) (le : M ≤ L) :
    latticeRank (quotientLattice M L) + latticeRank M = latticeRank L := by
  rw [← along_satOf le, ← h.rk_satOf le, (satOf L M).2.rk_along_add h]

theorem _root_.QL.IsSaturated.rk_along (hM : IsSaturated M L) (h : IsDiscreteLattice L) :
    latticeRank (quotientLattice M L) = latticeRank L - latticeRank M :=
  eq_tsub_of_add_eq (hM.rk_along_add h)

theorem _root_.QL.IsSaturated.covol_along (hM : IsSaturated M L) (h : IsDiscreteLattice L) :
    covolume (quotientLattice M L) = covolume L / covolume M :=
  eq_div_of_mul_eq (h.mono hM.le).covol_pos.ne' (by rw [hM.covol_eq_mul h, mul_comm])

/-! ## Sublattices of the quotient -/

/-- A vector of `L` whose projection along `M` lies in the span of `quotientLattice M W` lies in `W`. -/
theorem _root_.QL.IsSaturated.mem_of_along (hs : IsSaturated W L) (hle : M ≤ W) (hx : x ∈ L)
    (hp : (linearSpan M)ᗮ.starProjection x ∈ linearSpan (quotientLattice M W)) : x ∈ W :=
  hs.mem x hx ((projAlong_mem_iff (Submodule.span_le.1 (span_mono hle))).1 ((sp_along M W hle).le hp).1)

theorem _root_.QL.IsSaturated.le_of_along_le {V : Submodule ℤ F} (hs : IsSaturated W L) (hle : M ≤ W) (hV : V ≤ L)
    (h : quotientLattice M V ≤ quotientLattice M W) : V ≤ W := fun x hx =>
  hs.mem_of_along hle (hV hx) (Submodule.subset_span (h ⟨x, hx, rfl⟩))

theorem along_preim (h : W ≤ quotientLattice M L) : quotientLattice M (preim M L W) = W := linearImage_inf_comap h

theorem le_preim (le : M ≤ L) (W : Submodule ℤ F) : M ≤ preim M L W := fun _ hx =>
  mem_preim.2 ⟨le hx, projAlong_of_mem hx ▸ zero_mem _⟩

theorem _root_.QL.IsSaturated.preim (h : IsSaturated W (quotientLattice M L)) : IsSaturated (preim M L W) L :=
    h.inf_comap

/-- If the image of `x` is primitive in `L / M`, then `M + ℤ x` is primitive in `L`. -/
theorem _root_.QL.IsSaturated.sup_line (hM : IsSaturated M L) (hx : x ∈ L)
    (h : IsSaturated (ℤ ∙ projAlong M x) (quotientLattice M L)) :
    IsSaturated (M ⊔ ℤ ∙ x) L := by
  have mem : x ∈ Euclid.preim M L (ℤ ∙ projAlong M x) := ⟨hx, mem_span_singleton_self _⟩
  rw [← (hM.of_le (le_preim hM.le _) inf_le_left).eq_sup_span (Set.singleton_subset_iff.2 mem)
    (by rw [along_preim h.le, Set.image_singleton])]
  exact h.preim

theorem along_preim_left (le : M ≤ L) (h : W ≤ quotientLattice M L) :
    quotientLattice (preim M L W) L = quotientLattice W (quotientLattice M L) := by
  rw [← along_along (le_preim le W), along_preim h]

theorem _root_.QL.IsSaturated.rk_preim (hM : IsSaturated M L) (h : IsDiscreteLattice L) (hW : W ≤ quotientLattice M L) :
    latticeRank (Euclid.preim M L W) = latticeRank M + latticeRank W := by
  rw [← (hM.of_le (le_preim hM.le W) inf_le_left).rk_along_add (h.mono inf_le_left), along_preim hW, add_comm]

theorem _root_.QL.IsSaturated.covol_preim (hM : IsSaturated M L) (h : IsDiscreteLattice L)
    (hW : W ≤ quotientLattice M L) :
    covolume (Euclid.preim M L W) = covolume M * covolume W := by
  rw [(hM.of_le (le_preim hM.le W) inf_le_left).covol_eq_mul (h.mono inf_le_left), along_preim hW]

/-! ## Linear maps -/

/-- The map of the quotients is well defined. -/
theorem projAlong_linearImage_projAlong (f : F →ₗ[ℝ] F') (M : Submodule ℤ F) (x : F) :
    projAlong (linearImage f M) (f (projAlong M x)) = projAlong (linearImage f M) (f x) := by
  have zero : projAlong (linearImage f M) (f ((linearSpan M).starProjection x)) = 0 :=
    starProjection_orthogonal_apply_eq_zero
      ((linearSpan_linearImage f M).ge (mem_map_of_mem (starProjection_apply_mem _ x)))
  rw [show projAlong M x = _ from starProjection_orthogonal_val (K := linearSpan M) x, map_sub, map_sub, zero, sub_zero]

theorem linearImage_along (f : F →ₗ[ℝ] F') (M L : Submodule ℤ F) :
    linearImage (projAlong (linearImage f M) ∘ₗ f) (quotientLattice M L) =
      quotientLattice (linearImage f M) (linearImage f L) := by
  rw [quotientLattice, quotientLattice, ← linearImage_comp, ← linearImage_comp]
  exact congrArg (linearImage · L) (LinearMap.ext (projAlong_linearImage_projAlong f M))

theorem Distorts.along {a b : ℝ} (h : Distorts a b f (linearSpan L)) (le : M ≤ L) :
    Distorts a b (projAlong (linearImage f M) ∘ₗ f) (linearSpan (quotientLattice M L)) := by
  simpa only [sp_along _ _ le, projAlong, projAlong, linearSpan_linearImage] using h.quot (span_mono le)

/-- A map `f` of norm at most `t` takes `L / (L ∩ ker f)` injectively onto `f L`. -/
theorem IsDiscreteLattice.covol_linearImage_le_along (h : IsDiscreteLattice L)
    (h' : IsDiscreteLattice (linearImage f L)) {t : ℝ} (hf : ∀ x ∈ linearSpan L, ‖f x‖ ≤ t * ‖x‖) :
    covolume (linearImage f L) ≤
      t ^ latticeRank (linearImage f L) * covolume (quotientLattice (L ⊓ (LinearMap.ker f).restrictScalars ℤ) L) := by
  have sat := isSaturated_inf L (LinearMap.ker f)
  set Z := L ⊓ (LinearMap.ker f).restrictScalars ℤ
  have quot := sat.isLat_along h
  have same (x : F) : f (projAlong Z x) = f x := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact (Submodule.span_le.2 fun _ hy => hy.2 : linearSpan Z ≤ LinearMap.ker f) (sub_projAlong_mem _ x)
  have image : linearImage f (quotientLattice Z L) = linearImage f L :=
    (linearImage_comp ..).symm.trans (congrArg (linearImage · L) (LinearMap.ext same))
  have injective := quot.disjoint_ker (image ▸ h') fun _ ⟨x, hx, e⟩ zero =>
    e ▸ projAlong_of_mem (show x ∈ Z from ⟨hx, (same x).symm.trans ((congrArg f e).trans zero)⟩)
  rw [← image, quot.rk_linearImage injective]
  exact quot.covol_linearImage_le_pow injective fun x hx => hf x ((sp_along Z L sat.le).le hx).1

/-- The projection along `M` maps `N / (N ∩ M)` injectively onto the image of `N` in `L / M`. -/
theorem _root_.QL.IsSaturated.along_inf (hM : IsSaturated M L) (h : IsDiscreteLattice L) (le : N ≤ L) :
    latticeRank (quotientLattice M N) = latticeRank (quotientLattice (N ⊓ M) N) ∧
      covolume (quotientLattice M N) ≤ covolume (quotientLattice (N ⊓ M) N) := by
  have kernel : N ⊓ (LinearMap.ker (projAlong M)).restrictScalars ℤ = N ⊓ M := Submodule.ext fun x =>
    and_congr_right fun hx => ⟨fun zero => hM.mem x (le hx) (projAlong_eq_zero_iff.1 zero), projAlong_of_mem⟩
  have ranks := kernel ▸ (h.mono le).rk_linearImage_add (projAlong M)
  have det := kernel ▸ (h.mono le).covol_linearImage_le_along ((hM.isLat_along h).mono (along_mono M le)) (t := 1)
    fun x _ => (norm_projAlong_le _ x).trans_eq (one_mul _).symm
  exact ⟨Nat.add_right_cancel (ranks.trans ((hM.inf_left le).rk_along_add (h.mono le)).symm), by simpa using! det⟩

end QL.Euclid
