/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Gram
public import QLStatement.Base.Lattice.Realized
public import QL.Lattice.Module.Basic
import QL.LinAlg.Hermite.Algorithm

/-! # Module lattices as inputs of algorithms (paper 1: the text after Definition 9.3; "Representation" in Section 11.1)

A module lattice is given by the Gram matrix of a `ℤ`-basis and the matrix of `ζ` in this basis. -/

public section

namespace QL

open Matrix Module Euclid

variable {r n k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : Fin r → F}
  {W : Submodule ℤ (Fin r → ℤ)} {q : Given r} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}

/-- The lattice given by `q`, in one fixed Euclidean space. -/
@[expose] noncomputable def Given.lat (q : Given r) : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := latOf (vecsOf q.G) ⊤

open Classical in
/-- The isometry `ζ` of `q.lat`. -/
@[expose] noncomputable def Given.zeta (q : Given r) : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  if h : ∃ ζ, q.Realizes (vecsOf q.G) q.lat ζ then h.choose else .refl _ _

private theorem pt_single (j : Fin r) : rationalPoint b (Pi.single j 1) = b j := by
  simp [pt_apply, Pi.single_apply, apply_ite, ite_smul]

/-- It is enough to compare `Z` and `ζ` on the basis. -/
private theorem pt_mulVec {Z : Matrix (Fin r) (Fin r) ℚ} (h : ∀ j, rationalPoint b (Zᵀ j) = ζ (b j)) (x : Fin r → ℚ) :
    rationalPoint b (Z *ᵥ x) = ζ (rationalPoint b x) := by
  rw [mulVec_eq_sum, map_sum, pt_apply _ x, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul ζ, ← h, ← pt_smul]
    congr 1
    ext
    simp [mul_comm]

namespace Given

theorem Valid.pos (h : q.Valid n k) : 0 < n := have ⟨_, e⟩ := h.pow_two; e ▸ Nat.two_pow_pos _

theorem Valid.div_eq (h : q.Valid n k) : r / n = k := Nat.div_eq_of_eq_mul_left h.pos h.rank_eq

theorem Valid.one_le (h : q.Valid n k) (hk : 1 ≤ k) : 1 ≤ r := h.rank_eq ▸ Nat.mul_pos hk h.pos

/-- The ring degree is the least `n` with `ζ ^ n = -1`. -/
theorem Valid.ringDegree_eq (h : q.Valid n k) (hk : 1 ≤ k) : q.ringDegree = n := by
  obtain ⟨a, rfl⟩ := h.pow_two
  have hr : 2 ^ a ≤ r := h.rank_eq ▸ Nat.le_mul_of_pos_left _ hk
  have ne : (-1 : Matrix (Fin r) (Fin r) ℚ) ≠ 1 := fun e => by
    have i : Fin r := ⟨0, (Nat.two_pow_pos a).trans_le hr⟩
    have := congrFun₂ e i i
    norm_num at this
  have ord : orderOf q.Z = 2 ^ (a + 1) :=
    have := Fact.mk Nat.prime_two
    orderOf_eq_prime_pow (h.pow ▸ ne) (by rw [pow_succ, pow_mul, h.pow, neg_one_sq])
  rw [Given.ringDegree, (List.find?_range_eq_some (i := 2 ^ a)).2
    ⟨decide_eq_true h.pow, List.mem_range.2 (by omega), fun m hm => ?_⟩, Option.getD_some]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  intro e
  have := orderOf_dvd_of_pow_eq_one (x := q.Z) (n := m * 2) (by rw [pow_mul, e, neg_one_sq])
  rw [ord, pow_succ, Nat.mul_dvd_mul_iff_right two_pos] at this
  rw [Nat.eq_zero_of_dvd_of_lt this hm, pow_zero] at e
  exact ne e.symm

theorem Valid.exists_realizes (h : q.Valid n k) {b : Fin r → EuclideanSpace ℝ (Fin r)} (hb : IsGram q.G b) :
    ∃ ζ, q.Realizes b (latOf b ⊤) ζ := by
  let e := basisOfLinearIndependentOfCardEqFinrank' _ hb.linearIndependent (by simp)
  have he : ⇑e = b := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  have hi : (q.Z.map (Rat.castHom ℝ))ᵀ * gram ℝ e * q.Z.map (Rat.castHom ℝ) = gram ℝ e := by
    rw [he, hb.gram_eq, ← transpose_map]
    exact (by simp only [Matrix.map_mul]; rfl : _ = _).trans (congrArg (·.map (Rat.castHom ℝ)) h.iso)
  let f := (toLin e e (q.Z.map (Rat.castHom ℝ))).isometryOfInner fun x y => by
    have form (u v) : inner ℝ (∑ i, u i • e i) (∑ i, v i • e i) = (gram ℝ e).bilin u v :=
      (sesq_gramOn (innerₗ _) e u v).symm
    rw [toLin_apply, toLin_apply, form, sesq_mulVec, RingHom.coe_id, map_id, hi, ← form, e.sum_repr, e.sum_repr]
  exact ⟨f.toLinearIsometryEquiv rfl, hb, rfl,
    pt_mulVec fun j => he ▸ (toLin_self e e (q.Z.map (Rat.castHom ℝ)) j).symm⟩

theorem Valid.realizes (h : q.Valid n k) : q.Realizes (vecsOf q.G) q.lat q.zeta := by
  have hex : ∃ ζ, q.Realizes (vecsOf q.G) q.lat ζ := h.exists_realizes (isGram_vecsOf h.posDef)
  rw [zeta, dite_eq_left hex]
  exact hex.choose_spec

theorem Realizes.pow (h : q.Realizes b Λ ζ) (m : ℕ) : (q.pow m).Realizes b Λ (ζ ^ m) := by
  refine ⟨h.toIsGram, h.lat_eq, fun x => ?_⟩
  induction m with
  | zero => exact congrArg _ (one_mulVec x)
  | succ m ih => rw [Given.pow, pow_succ', pow_succ', ← mulVec_mulVec, h.zeta]; exact congrArg ζ ih

/-- A sublattice whose rational span `ζ` keeps is given by `q.sub W` in its HNF basis. -/
theorem Realizes.sub_of_pt (h : q.Realizes b Λ ζ)
    (hW : ∀ x ∈ latOf b W, ∃ y, rationalPoint (fun i => latticePoint b (hnfOf W i)) y = ζ x) :
    (q.sub W).Realizes (fun i => latticePoint b (hnfOf W i)) (latOf b W) ζ := by
  refine ⟨h.basisOf W, latOf_basisOf_top, pt_mulVec fun j => ?_⟩
  obtain ⟨y, hy⟩ := hW _ ⟨hnfOf W j, (rowSpan_basisOf W).le (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
  have hu := ((isGram_vecsOf PosDef.one).basisOf W).posDef.isUnit_det
  rw [← hy]
  rw [pt_vecMul, ← pt_intCast, ← h.zeta] at hy
  refine congrArg _ ?_
  calc (q.sub W).Zᵀ j = ((gramOf 1 W)⁻¹ * ratM (hnfOf W)) *ᵥ (q.Z *ᵥ ratV (hnfOf W j)) := by
        rw [mulVec_mulVec]; rfl
    _ = ((gramOf 1 W)⁻¹ * gramOf 1 W) *ᵥ y := by
        rw [← h.pt_injective hy, ← mulVec_transpose, mulVec_mulVec, Matrix.mul_assoc]
        simp only [gramOf, rowsGram_eq, Matrix.mul_one, ratM]
    _ = _ := by rw [nonsing_inv_mul _ hu, one_mulVec]

/-- A submodule is given by `q.sub W` in its HNF basis. -/
theorem Realizes.sub (h : q.Realizes b Λ ζ) (hW : ∀ x ∈ latOf b W, ζ x ∈ latOf b W) :
    (q.sub W).Realizes (fun i => latticePoint b (hnfOf W i)) (latOf b W) ζ := h.sub_of_pt fun x hx =>
  have ⟨_, _, hy⟩ := latOf_basisOf_top.ge (hW x hx); ⟨_, (pt_intCast _).trans hy⟩

theorem Realizes.latticePoint_mem (h : q.Realizes b Λ ζ) (x : Fin r → ℤ) : latticePoint b x ∈ Λ :=
    h.lat_eq.le
    ⟨x, trivial, rfl⟩

theorem Realizes.pt_mem (h : q.Realizes b Λ ζ) (x : Fin r → ℚ) : rationalPoint b x ∈ linearSpan Λ :=
    h.lat_eq ▸ pt_mem_sp x

theorem Realizes.rk_eq (h : q.Realizes b Λ ζ) : latticeRank Λ = r := by simp [← h.lat_eq, h.rk_latOf]

theorem Realizes.isModLat [FiniteDimensional ℝ F] (h : q.Realizes b Λ ζ) (hq : q.Valid n k) : IsModLat n k Λ ζ := by
  obtain rfl := h.lat_eq
  choose z hz using hq.int
  have hζ (m : ℕ) : ∀ x ∈ latOf b ⊤, (ζ ^ m) x ∈ latOf b ⊤ := by
    rintro _ ⟨y, -, rfl⟩
    refine ⟨(of z ^ m) *ᵥ y, trivial, ?_⟩
    rw [← pt_intCast, ← pt_intCast, ← (h.pow m).zeta, castVec_mulVec, Given.pow, Matrix.ext hz]
    exact congrArg (fun M => rationalPoint b (M *ᵥ _)) (Matrix.map_pow (of z) (Int.castRingHom ℚ) m)
  have hp : ∀ x ∈ latOf b ⊤, (ζ ^ n) x = -x := by
    rintro _ ⟨y, -, rfl⟩
    rw [← pt_intCast, ← (h.pow n).zeta, Given.pow, hq.pow, neg_mulVec, one_mulVec, map_neg]
  refine ⟨hq.pow_two, h.isLat _, by simp [h.rk_latOf, ← hq.rank_eq], le_antisymm ?_ fun x hx => ?_, hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hζ 1 x hx
  · obtain ⟨a, rfl⟩ := hq.pow_two
    have e := hp x hx
    rw [← Nat.sub_add_cancel Nat.one_le_two_pow, pow_succ'] at e
    exact ⟨_, neg_mem (hζ _ x hx), (map_neg ζ _).trans (neg_eq_iff_eq_neg.2 e)⟩

theorem Realizes.valid (h : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) : q.Valid n k := by
  obtain rfl := h.lat_eq
  refine ⟨hΛ.pow_two, by simpa [h.rk_latOf] using hΛ.rk_eq, h.posDef, fun i j => ?_, Matrix.ext fun i j => ?_,
    ext_of_mulVec_single fun j => h.pt_injective ?_⟩
  · obtain ⟨y, -, hy⟩ := hΛ.apply_mem (latOf_top.ge (Submodule.subset_span ⟨j, rfl⟩))
    rw [← pt_intCast, ← pt_single (b := b) j, ← h.zeta, mulVec_single_one] at hy
    exact ⟨y i, (congrFun (h.pt_injective hy) i).symm⟩
  · have e := ζ.inner_map_map (rationalPoint b (Pi.single i 1)) (rationalPoint b (Pi.single j 1))
    rw [← h.zeta, ← h.zeta, h.inner_pt, h.inner_pt, sesq_mulVec, Rat.cast_inj] at e
    simpa [Matrix.bilin_apply] using e
  · rw [neg_mulVec, one_mulVec, map_neg]
    exact ((h.pow n).zeta _).trans (hΛ.pow_apply_sp (pt_mem_sp _))

/-- Every module lattice with rational inner products is given by data, in each of its bases. -/
theorem exists_realizes [FiniteDimensional ℝ F] (hΛ : IsModLat n k Λ ζ) (hr : IsRational Λ) (e : Basis (Fin r) ℤ Λ) :
    ∃ q : Given r, q.Realizes (fun i => (e i : F)) Λ ζ := by
  choose G hG using fun i j => hr _ (e i).2 _ (e j).2
  refine ⟨⟨of G, of fun i j => e.repr ⟨ζ (e j), hΛ.apply_mem (e j).2⟩ i⟩,
    ⟨Matrix.ext hG, (hΛ.isLat.isBasis e).indep⟩, latOf_top.trans ((isBasis_of_basis e).spannedLattice_eq),
      pt_mulVec fun j => ?_⟩
  refine (pt_intCast _).trans (.trans ?_ (congrArg Subtype.val (e.sum_repr ⟨_, hΛ.apply_mem (e j).2⟩)))
  rw [Submodule.coe_sum]
  rfl

end Given

end QL
