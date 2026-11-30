/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.MV13.Voronoi
public import QL.Cited.GN08.Block
public import QL.LinAlg.Integer.Flag
import QL.Comb.List.Basic
import QL.Comb.List.Fold
public import QL.Lattice.Euclid.Short.Relevant

/-! # Lattices in `(ℤⁿ, Q)`: shortest vectors of cosets and Voronoi-relevant vectors

`Q` is a rational form on `ℤⁿ` and `L` a subgroup of `ℤⁿ`. The vocabulary of [MV13, Sections 2, 3]. -/

public section

namespace QL.Voronoi

open Slide Matrix Pointwise

variable {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ))

/-! ## Norms -/

/-- The squared norm of `t - x`. -/
@[expose] def far (t : Fin n → ℚ) (x : Fin n → ℤ) : ℚ := quad Q (t - ratV x)

/-- The squared norms in `v + 2ℤⁿ` are four times the squared distances from `-v/2`. -/
theorem quadZ_add_two_smul_eq_far (v x : Fin n → ℤ) : quadZ Q (v + 2 • x) = 4 * far Q (-(2 : ℚ)⁻¹ • ratV v) x := by
  have half : ratV (v + 2 • x) = (-2 : ℚ) • (-(2 : ℚ)⁻¹ • ratV v - ratV x) := by
    rw [map_add, map_nsmul]
    module
  rw [quadZ, half, quad_smul_vec, far]
  norm_num

section PosDef

variable {Q} (hQ : Q.PosDef) {x : Fin n → ℤ}
include hQ

theorem discrete_quadZ (L : Submodule ℤ (Fin n → ℤ)) : Discrete (quadZ Q) L :=
  .of_finite (fun _ => quadZ_pos hQ) fun r => (finite_quadZ_le hQ r).subset fun _ hx => hx.2

theorem exists_min_quadZ {p : (Fin n → ℤ) → Prop} (hx : p x) : ∃ w, p w ∧ ∀ y, p y → quadZ Q w ≤ quadZ Q y := by
  simpa using (discrete_quadZ hQ ⊤).exists_min trivial hx

end PosDef

instance : Parallelogram (quadZ Q) :=
  ⟨fun x y => by simpa [quadZ, map_add, map_sub] using quad_add_add_quad_sub Q (ratV x) (ratV y)⟩

/-! ## Parities -/

/-- `x` is a shortest nonzero vector of `ℤⁿ`. -/
@[expose] def IsShortest (x : Fin n → ℤ) : Prop := Slide.Shortest ⟨n, Q⟩ x

/-- The parities of the coordinates. -/
@[expose] def parity (y : Fin n → ℤ) : Fin n → Bool := fun i => y i % 2 = 0

/-- `L` contains the halves of its even vectors. -/
@[expose] def TwoSaturated : Prop := ∀ y, 2 • y ∈ L → y ∈ L

variable {Q L} {u v w x y : Fin n → ℤ} {V : List (Fin n → ℤ)}

theorem parity_eq_iff : parity x = parity y ↔ ∃ z, x = y + 2 • z := by
  refine ⟨fun h => ⟨fun i => (x i - y i) / 2, funext fun i => ?_⟩, ?_⟩
  · have same : x i % 2 = 0 ↔ y i % 2 = 0 := by simpa [parity] using congrFun h i
    simp only [two_smul, Pi.add_apply]
    omega
  · rintro ⟨z, rfl⟩
    funext i
    simp [parity]

theorem parity_eq_of_modEq (h : x ≡ y [SMOD (2 : ℤ) • L]) : parity x = parity y :=
  have ⟨z, _, e⟩ := modEq_two_iff.1 h
  parity_eq_iff.2 ⟨z, e⟩

/-- Within a coset of `L`, the parities tell the coset of `2L`. -/
theorem TwoSaturated.modEq_two (hL : TwoSaturated L) (h : x ≡ y [SMOD L]) (same : parity x = parity y) :
    x ≡ y [SMOD (2 : ℤ) • L] := by
  obtain ⟨z, rfl⟩ := parity_eq_iff.1 same
  exact modEq_two_iff.2 ⟨z, hL z (by simpa using SModEq.sub_mem.1 h), rfl⟩

/-! ## Relevant vectors -/

/-- The list `V` consists of vectors of `L` and contains the relevant ones. -/
structure Covers (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ)) (V : List (Fin n → ℤ)) : Prop where
  mem : ∀ v ∈ V, v ∈ L
  rel : ∀ v, IsRel (quadZ Q) L v → v ∈ V

theorem Covers.of_iff (h : ∀ v, v ∈ V ↔ IsRel (quadZ Q) L v) : Covers Q L V :=
  ⟨fun v hv => ((h v).1 hv).mem, fun v => (h v).2⟩

section PosDef

variable (hQ : Q.PosDef)
include hQ

/-- There are at most `2 · 2ⁿ` relevant vectors. -/
theorem length_le_of_isRel (nodup : V.Nodup) (rel : ∀ v ∈ V, IsRel (quadZ Q) L v) : V.length ≤ 2 * 2 ^ n :=
  calc V.length = (V.toFinset : Set (Fin n → ℤ)).ncard := by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup]
    _ ≤ {v | IsRel (quadZ Q) L v}.ncard := Set.ncard_le_ncard (by simpa using rel) finite_isRel
    _ ≤ 2 ^ (Module.finrank ℤ L + 1) := (ncard_isRel_lt (discrete_quadZ hQ L)).le
    _ ≤ 2 ^ (n + 1) := by grw [L.finrank_le, Module.finrank_fin_fun]
    _ = 2 * 2 ^ n := pow_succ' ..

theorem IsRel.bilin_lt (hv : IsRel (quadZ Q) L v) (hw : w ∈ L) (ne_zero : w ≠ 0) (ne : w ≠ v) :
    Q.bilin (ratV v) (ratV w) < quadZ Q w := by
  have longer := hv.lt_sub (discrete_quadZ hQ L) hw ne_zero ne
  rw [sub_eq_add_neg, ← smul_neg, quadZ_add_two_smul hQ.isSymm, map_neg, map_neg, quadZ_neg] at longer
  linarith

/-- The shortest of the relevant vectors is a shortest vector. -/
theorem isShortest_least (hV : ∀ v, v ∈ V ↔ IsRel (quadZ Q) ⊤ v) (hn : n ≠ 0) : IsShortest Q (least Q V) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, hs⟩ : ∃ s, IsShortest Q s := exists_min_quadZ hQ (p := (· ≠ 0)) one_ne_zero
  have listed : s ∈ V := (hV s).2 (isRel_of_shortest (discrete_quadZ hQ ⊤) trivial hs.1 fun y _ => hs.2 y)
  obtain ⟨w, mem, e, min⟩ := List.exists_argmin (quadZ Q) (List.ne_nil_of_mem listed)
  rw [least, e]
  exact ⟨((hV w).1 mem).ne, fun y hy => (min s listed).trans (hs.2 y hy)⟩

end PosDef

/-! ## Change of coordinates -/

/-- `f` carries the form `G` on `ℤᵈ` to the form `Q` on `ℤⁿ`. -/
@[expose] def Isometric (G : Matrix (Fin d) (Fin d) ℚ) (Q : Matrix (Fin n) (Fin n) ℚ)
    (f : (Fin d → ℤ) →ₗ[ℤ] Fin n → ℤ) : Prop :=
  ∀ x y, Q.bilin (ratV (f x)) (ratV (f y)) = G.bilin (ratV x) (ratV y)

theorem isometric_vecMul (B : Matrix (Fin d) (Fin n) ℤ) : Isometric (rowsGram Q B) Q B.vecMulLinear := fun x y => by
  rw [vecMulLinear_apply, vecMulLinear_apply, castVec_vecMul, castVec_vecMul, ← mulVec_transpose, ← mulVec_transpose,
    rowsGram_eq]
  exact sesq_mulVec (.id ℚ) Q (ratM B)ᵀ (ratV x) (ratV y)

namespace Isometric

variable {G : Matrix (Fin d) (Fin d) ℚ} {f : (Fin d → ℤ) →ₗ[ℤ] Fin n → ℤ} {M : Submodule ℤ (Fin d → ℤ)}
  (h : Isometric G Q f)
include h

theorem quadZ_map (x) : quadZ Q (f x) = quadZ G x := h x x

variable (hG : G.PosDef)
include hG

theorem injective : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => by_contra fun ne => (quadZ_pos hG ne).ne' ?_
  rw [← h.quadZ_map, hx, quadZ_zero]

theorem isRel_map_iff {x} : IsRel (quadZ Q) (M.map f) (f x) ↔ IsRel (quadZ G) M x := by
  have inj := h.injective hG
  have iff := Voronoi.isRel_map_iff (q := quadZ G) (q' := quadZ Q) (L := M) (x := x) inj.injOn (by simp [h.quadZ_map])
  refine ⟨fun hx => (iff ?_).1 hx, fun hx => (iff hx.mem).2 hx⟩
  obtain ⟨y, hy, e⟩ := hx.mem
  exact inj e ▸ hy

/-- The image of the list of the relevant vectors is the list of the relevant vectors of the image. -/
theorem mem_map_iff {U : List (Fin d → ℤ)} (hU : ∀ x, x ∈ U ↔ IsRel (quadZ G) M x) :
    v ∈ U.map f ↔ IsRel (quadZ Q) (M.map f) v := by
  rw [List.mem_map]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ (h.isRel_map_iff hG).2 ((hU x).1 hx), fun hv => ?_⟩
  obtain ⟨x, -, rfl⟩ := hv.mem
  exact ⟨x, (hU x).2 ((h.isRel_map_iff hG).1 hv), rfl⟩

end Isometric

/-- The relevant vectors of `(ℤⁿ, Q)` from their coordinates in a basis `B` of `ℤⁿ`. -/
theorem mem_map_vecMul_iff (hQ : Q.PosDef) {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsUnit B.det)
    (hV : ∀ x, x ∈ V ↔ IsRel (quadZ (rowsGram Q B)) ⊤ x) : v ∈ V.map (· ᵥ* B) ↔ IsRel (quadZ Q) ⊤ v := by
  have onto : (⊤ : Submodule ℤ (Fin n → ℤ)).map B.vecMulLinear = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det B).2 hB)
  exact onto ▸ (isometric_vecMul B).mem_map_iff (posDef_rowsGram hQ hB.ne_zero) hV

/-! ## The flag of sublattices and the Gram-Schmidt coordinates -/

variable {k : ℕ}

theorem twoSaturated_unitFlag : TwoSaturated (unitFlag n k) := fun _ h => by simpa [mem_unitFlag] using h

theorem unitVec_mem_unitFlag : unitVec n k ∈ unitFlag n (k + 1) := mem_unitFlag.2 fun i hi => ite_eq_right (by omega)

/-- A vector of `Λ_(k+1)` lies in the layer `x_k b_k + Λ_k`. -/
theorem modEq_layer {k : Fin n} (hx : x ∈ unitFlag n (k + 1)) : x ≡ x k • unitVec n k [SMOD unitFlag n k] := by
  refine SModEq.sub_mem.2 (mem_unitFlag.2 fun i hi => ?_)
  rcases (show k ≤ i from hi).eq_or_lt with rfl | lt
  · simp [unitVec]
  · simp [unitVec, mem_unitFlag.1 hx i lt, Fin.val_ne_of_ne lt.ne']

theorem unitFlag_succ (k : Fin n) : unitFlag n (k + 1) = unitFlag n k ⊔ ℤ ∙ unitVec n k := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (flag_mono _ (Nat.le_succ _)) ((Submodule.span_singleton_le_iff_mem ..).2 unitVec_mem_unitFlag))
  exact Submodule.mem_sup.2 ⟨_, SModEq.sub_mem.1 (modEq_layer hx), _,
    Submodule.smul_mem _ (x k) (Submodule.mem_span_singleton_self _), sub_add_cancel ..⟩

theorem digits_mem_unitFlag {c : ℕ} (hc : c < 2 ^ k) : digits n c ∈ unitFlag n k := mem_unitFlag.2 fun i hi => by
  simp [digits, Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right two_pos hi))]

/-- The vectors with coordinates `0` and `1` represent the cosets of `2Λ_k` in `Λ_k`. -/
theorem exists_digits_modEq (hv : v ∈ unitFlag n k) : ∃ c < 2 ^ k, digits n c ≡ v [SMOD (2 : ℤ) • unitFlag n k] := by
  let c := Nat.ofBits fun i : Fin k => if h : i.1 < n then decide (v ⟨i, h⟩ % 2 = 1) else false
  have lt : c < 2 ^ k := Nat.ofBits_lt_two_pow _
  refine ⟨c, lt, twoSaturated_unitFlag.modEq_two (SModEq.sub_mem.2 (sub_mem (digits_mem_unitFlag lt) hv)) ?_⟩
  funext i
  rcases lt_or_ge i.1 k with h | h
  · simp only [parity, digits, c, Nat.testBit_ofBits, h, i.2, dite_true, decide_eq_true_eq, Fin.eta, decide_eq_decide]
    split <;> omega
  · simp only [parity, mem_unitFlag.1 (digits_mem_unitFlag lt) i h, mem_unitFlag.1 hv i h]

theorem gsCoord_ortho (x : Fin n → ℤ) (i) : gsCoord (ortho Q) x i = ratV x i - gsCenter Q (ratV x) i :=
  (sub_neg_eq_add ..).symm

theorem gsCoord_congr {i : Fin n} (h : ∀ j, i < j → x j = y j) :
    gsCoord (ortho Q) x i - x i = gsCoord (ortho Q) y i - y i := by
  rw [gsCoord_ortho, gsCoord_ortho, gsCenter_congr (y := ratV y) fun j hj => by simp [h j hj]]
  simp

theorem gsCoord_of_mem_unitFlag {k : Fin n} (hx : x ∈ unitFlag n (k + 1)) : gsCoord (ortho Q) x k = x k := by
  rw [gsCoord_ortho, gsCenter_eq_zero fun j hj => by simp [mem_unitFlag.1 hx j hj], sub_zero]
  rfl

theorem resizeVec_mem_unitFlag (y : Fin k → ℤ) : resizeVec n y ∈ unitFlag n k :=
  mem_unitFlag.2 fun _ hl => dite_eq_right hl.not_gt

/-- Distances in the span of the first `k` basis vectors. -/
theorem far_resizeVec (hk : k ≤ n) {s : Fin n → ℚ} (hs : ∀ i : Fin n, k ≤ i → s i = 0) (y : Fin k → ℤ) :
    far Q s (resizeVec n y) = quad (lead Q hk) ((fun l => s (l.castLE hk)) - ratV y) := by
  have beyond (l : Fin n) (hl : k ≤ l) : (s - ratV (resizeVec n y)) l = 0 := by
    simp [hs l hl, mem_unitFlag.1 (resizeVec_mem_unitFlag y) l hl]
  rw [far, ← bilin_self, ← bilin_lead hk beyond beyond, bilin_self]
  exact congrArg _ (funext fun l => by simp [resizeVec, extendByZero])

variable (hQ : Q.PosDef)
include hQ

theorem quadZ_eq_sum_gsCoord (x : Fin n → ℤ) : quadZ Q x = ∑ i, gsSq Q i * gsCoord (ortho Q) x i ^ 2 := by
  simpa only [gsCoord_ortho, quadZ] using quad_eq_sum_gsSq hQ (ratV x)

theorem sum_gsSq_le_trace : ∑ i : Fin n with i.1 < k, gsSq Q i ≤ Q.trace :=
  calc _ ≤ ∑ i, gsSq Q i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (gsSq_pos hQ i).le
    _ ≤ Q.trace := Finset.sum_le_sum fun i _ => gsSq_le_diag hQ i

/-- The nearest plane algorithm bounds the covering radius: `μ(Λ_k)² ≤ (1/4) ∑_(i<k) ‖bᵢ*‖²`. -/
theorem exists_near {s : Fin n → ℚ} (hs : ∀ i : Fin n, k ≤ i → s i = 0) :
    ∃ x ∈ unitFlag n k, far Q s x ≤ 1 / 4 * ∑ i : Fin n with i.1 < k, gsSq Q i := by
  wlog hk : k ≤ n generalizing k
  · obtain ⟨x, -, near⟩ := this (k := n) (fun i hi => absurd i.2 hi.not_gt) le_rfl
    have all (i : Fin n) : i.1 < k := by omega
    exact ⟨x, mem_unitFlag.2 fun i hi => absurd (all i) hi.not_gt, by simpa [all] using near⟩
  refine ⟨_, resizeVec_mem_unitFlag _, (far_resizeVec hk hs _).trans_le
    ((nearestPlane_spec (posDef_lead hQ hk) _).trans_eq (congrArg _ ?_))⟩
  exact Finset.sum_bij (fun i _ => i.castLE hk) (by simp) (by simp)
    (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, rfl⟩) fun i _ => gsSq_lead ..

/-- A vector of `Λ_k` that is shortest in its class modulo `2Λ_k` has squared norm at most `∑_(i<k) ‖bᵢ*‖²`. -/
theorem ShortestIn.quadZ_le_sum_gsSq (h : ShortestIn (quadZ Q) ((2 : ℤ) • unitFlag n k) v u) (hv : v ∈ unitFlag n k) :
    quadZ Q u ≤ ∑ i : Fin n with i.1 < k, gsSq Q i := by
  obtain ⟨x, hx,
    near⟩ := exists_near hQ (s := -(2 : ℚ)⁻¹ • ratV v) (k := k) fun i hi => by simp [mem_unitFlag.1 hv i hi]
  have le : quadZ Q u ≤ quadZ Q (v + 2 • x) := h.le _ (modEq_two_iff.2 ⟨x, hx, rfl⟩)
  rw [quadZ_add_two_smul_eq_far] at le
  linarith

theorem IsRel.quadZ_le_trace (hv : IsRel (quadZ Q) (unitFlag n k) v) : quadZ Q v ≤ Q.trace :=
  (hv.shortestIn.quadZ_le_sum_gsSq hQ hv.mem).trans (sum_gsSq_le_trace hQ)

end QL.Voronoi
