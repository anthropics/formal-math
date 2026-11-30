/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.Gamma
import QL.LinAlg.Positive.Factor
import QL.P01.Pair.Signs
import QL.LinAlg.Form.Integer

/-! # From generators of `H` to the unimodular summands (Section 5.2, Steps 1 and 2; Corollary 5.3) -/

public section

namespace QL.Sieve

open F2 Matrix Pair

section
variable {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)

/-- A list of pairwise orthogonal nonzero unimodular summands of `J`. -/
structure UnitsOk (l : List (Submodule ℤ (ι → ℤ))) : Prop where
  mem : ∀ P ∈ l, P ≠ ⊥ ∧ IntLat.IsUnimodularSummand G P
  pairwise : l.Pairwise fun P Q => Q ≤ G.bilin.perp P

/-- The members of the list are the indecomposable unimodular summands of `J`. -/
@[expose] def UnitsAll (l : List (Submodule ℤ (ι → ℤ))) : Prop :=
  ∀ P, P ∈ l ↔ IntLat.IsUnimodularSummand G P ∧ G.bilin.IsIndecomposable P

variable {G} {l l' : List (Submodule ℤ (ι → ℤ))}

theorem UnitsOk.perm (hG : Matrix.PosDef G) (h : UnitsOk G l) (e : l.Perm l') : UnitsOk G l' :=
  ⟨fun P hP => h.mem P (e.mem_iff.2 hP),
    h.pairwise.perm e fun le _ hu _ hv => (hG.isSymm.bilin_comm _ _).trans (le hv _ hu)⟩

theorem UnitsAll.perm (h : UnitsAll G l) (e : l.Perm l') : UnitsAll G l' := fun P => e.mem_iff.symm.trans (h P)

/-- The members of the list are the images of pairwise orthogonal projections. -/
theorem UnitsOk.exists_list [DecidableEq ι] (hG : Matrix.PosDef G) (h : UnitsOk G l) : ∃ ps : List (Matrix ι ι ℤ),
    (∀ p ∈ ps, p ∈ BB G ∧ p ≠ 0) ∧ (ps.Pairwise fun p p' => p * p' = 0) ∧ l = ps.map image := by
  choose! f hf e using fun P hP => (bijOn_image hG).surjOn (h.mem P hP).2
  refine ⟨l.map f, List.forall_mem_map.2 fun P hP => ⟨hf P hP, fun e0 => (h.mem P hP).1 ?_⟩,
    List.pairwise_map.2 (h.pairwise.imp_of_mem fun {P Q} hP hQ le => ?_), ?_⟩
  · rw [← e P hP, e0]
    simp [image]
  · rwa [← image_le_perp hG (hf P hP) (hf Q hQ), e P hP, e Q hQ]
  · rw [List.map_map, List.map_congr_left (f := image ∘ f) (g := id) e, List.map_id]

theorem UnitsOk.length_le_card (hG : Matrix.PosDef G) (h : UnitsOk G l) : l.length ≤ Fintype.card ι := by
  classical
  obtain ⟨ps, mem, orth, rfl⟩ := h.exists_list hG
  simpa using Sieve.length_le_card hG mem orth

theorem unitsOk_map_image [DecidableEq ι] (hG : Matrix.PosDef G) {ps : List (Matrix ι ι ℤ)}
    (mem : ∀ p ∈ ps, p ∈ BB G ∧ p ≠ 0) (orth : ps.Pairwise fun p p' => p * p' = 0) : UnitsOk G (ps.map image) := by
  refine ⟨List.forall_mem_map.2 fun p hp => ⟨?_, (bijOn_image hG).mapsTo (mem p hp).1⟩,
    List.pairwise_map.2 (orth.imp_of_mem fun hp hq => (image_le_perp hG (mem _ hp).1 (mem _ hq).1).2)⟩
  exact fun e => (mem p hp).2 ((bijOn_image hG).injOn (mem p hp).1 (signs_boolean hG).zero (by simpa [image] using e))

/-- A list of the images of projections is complete if and only if these are the atoms. -/
theorem unitsAll_iff [DecidableEq ι] (hG : Matrix.PosDef G) {ps : List (Matrix ι ι ℤ)} (hs : ∀ p ∈ ps, p ∈ BB G) :
    UnitsAll G (ps.map image) ↔ {p | p ∈ ps} = atoms G := by
  have inj := (bijOn_image hG).injOn.image_eq_image_iff (s₁ := {p | p ∈ ps}) hs fun _ (h : _ ∈ atoms G) => h.1
  rw [← inj, image_atoms hG, Set.ext_iff]
  simp [UnitsAll]

/-- Corollary 5.3: a list with at least as many members as a complete one is complete. -/
theorem UnitsOk.all_of_length_le (hG : Matrix.PosDef G) (h : UnitsOk G l) (h' : UnitsOk G l') (all : UnitsAll G l')
    (le : l'.length ≤ l.length) : UnitsAll G l := by
  classical
  obtain ⟨s, mem, orth, rfl⟩ := h.exists_list hG
  obtain ⟨t, mem', -, rfl⟩ := h'.exists_list hG
  rw [unitsAll_iff hG fun p hp => (mem' p hp).1] at all
  exact (unitsAll_iff hG fun p hp => (mem p hp).1).2
    ((signs_boolean hG).eq_atoms_of_length_le mem orth all (by simpa using le))

end

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)

variable (W) in
/-- Step 1: the linear map `p` for `x` (`pair_mulVec_candidate`), if it is retained. -/
@[expose]
noncomputable def retained (x : Gamma G k) : Option (Matrix (Fin r) (Fin r) ℤ) :=
  retain G (ratM G)⁻¹ (mapWith G (ratM W)⁻¹ (pairings W x))

variable (W) in
/-- The result of Steps 1 and 2: the sublattices `p J^♯` for the entries `p` of the final list. -/
@[expose] noncomputable def readOut (L : Fin r → Gamma G k) : List (Submodule ℤ (Fin r → ℤ)) :=
  (((List.ofFn L).filterMap (retained W)).foldl splitBy []).map image

/-- PAPER. Proof of Theorem 5.2, Step 1: the map `p` of `J_ℚ` is retained if and only if `p ∈ 𝔅(J)`, that is,
`p² = p = p^†` and `p J^♯ ⊆ J`; its matrix `q` then has integer entries. -/
theorem retain_eq_some_iff (hG : Matrix.PosDef G) {p : Matrix (Fin r) (Fin r) ℚ} {q : Matrix (Fin r) (Fin r) ℤ} :
    retain G (ratM G)⁻¹ p = some q ↔ p ∈ Pair.BB (ratM G) (dualLat G) ℤ^r ∧ ratM q = p := by
  have unit : IsUnit (ratM G).det := hG.map_intCast.isUnit_det
  rw [retain, Option.ite_none_right_eq_some, Option.some_inj]
  constructor
  · rintro ⟨⟨idem, adjoint, integral⟩, rfl⟩
    have cast : ratM ((p * (ratM G)⁻¹).map Rat.num) = p * (ratM G)⁻¹ :=
      Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (integral i j)
    obtain ⟨x, rfl⟩ : ∃ x, p = ratM (x * G) :=
      ⟨(p * (ratM G)⁻¹).map Rat.num, by simp only [Matrix.map_mul, cast, nonsing_inv_mul_cancel_right _ _ unit]⟩
    exact ⟨⟨idem, adjoint, ratM_mem_nn.2 ((Sieve.mem_nn hG).2 ⟨x, rfl⟩)⟩, by rw [Matrix.map_num_intCast]⟩
  · rintro ⟨⟨idem, adjoint, mem⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (Sieve.mem_nn hG).1 (ratM_mem_nn.1 mem)
    exact ⟨⟨idem, adjoint, fun i j => by
      simp only [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ unit]
      exact Rat.den_intCast _⟩, Matrix.map_num_intCast _⟩

include hG

theorem mem_BB_of_retained {x : Gamma G k} {p : Matrix (Fin r) (Fin r) ℤ} (h : retained W x = some p) : p ∈ BB G :=
  have ⟨mem, cast⟩ := (retain_eq_some_iff hG).1 h
  ratM_mem_BB.1 (cast ▸ mem)

theorem mem_BB_of_mem_retained {L : List (Gamma G k)} : ∀ q ∈ L.filterMap (retained W), q ∈ BB G := fun _ hq =>
  (List.mem_filterMap.1 hq).elim fun _ h => mem_BB_of_retained hG h.2

private theorem pair_mulVec_rows (p : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    (ratM G).bilin (p *ᵥ ofDual G (W i)) (ofDual G (W j)) = (ratM W * (p * (ratM G)⁻¹) * (ratM W)ᵀ) j i := by
  rw [bilin_apply, gram_mulVec_ofDual hG, ofDual, mulVec_mulVec, dotProduct_comm]
  simp [mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Proof of Theorem 5.2, Step 1: `b(p χ_i, χ_j) = n_ij`. -/
theorem pair_mulVec_candidate (hW : W.det ≠ 0) (x : Gamma G k) (i j : Fin r) :
    (ratM G).bilin (mapWith G (ratM W)⁻¹ (pairings W x) *ᵥ ofDual G (W i)) (ofDual G (W j)) = pairings W x i j := by
  have W_unit : IsUnit (ratM W).det := ((det_map_ne_zero Int.cast_injective).2 hW).isUnit
  rw [pair_mulVec_rows hG, mapWith]
  simp [mul_assoc, mul_nonsing_inv _ hG.map_intCast.isUnit_det, mul_nonsing_inv_cancel_left _ _ W_unit,
    ← transpose_mul]

/-- A linear map `p` is determined by the numbers `b(p χ_i, χ_j)`. -/
private theorem eq_of_pair_mulVec_eq (hW : W.det ≠ 0) {p q : Matrix (Fin r) (Fin r) ℚ}
    (h : ∀ i j, (ratM G).bilin (p *ᵥ ofDual G (W i)) (ofDual G (W j)) =
      (ratM G).bilin (q *ᵥ ofDual G (W i)) (ofDual G (W j))) : p = q := by
  have W_unit := (isUnit_iff_isUnit_det (ratM W)).2 ((det_map_ne_zero Int.cast_injective).2 hW).isUnit
  have inv_unit := hG.map_intCast.inv.isUnit
  have framed : ratM W * (p * (ratM G)⁻¹) * (ratM W)ᵀ = ratM W * (q * (ratM G)⁻¹) * (ratM W)ᵀ :=
    Matrix.ext fun j i => by rw [← pair_mulVec_rows hG, h, pair_mulVec_rows hG]
  rwa [((isUnit_transpose _).2 W_unit).mul_left_inj, W_unit.mul_right_inj, inv_unit.mul_left_inj] at framed

/-- Step 1: for the map `X` with the matrix `x`, the number `b(X χ, χ')` is an integer, as `X χ ∈ J`. -/
private theorem pair_mulVec_ofDual (x : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r → ℤ) :
    (ratM G).bilin (ratM (x * G) *ᵥ ofDual G v) (ofDual G u) = (u ⬝ᵥ x *ᵥ v : ℤ) := by
  rw [mul_mulVec_ofDual hG, bilin_apply, gram_mulVec_ofDual hG, dotProduct_comm]
  simp [dotProduct]

omit hG in
/-- Step 1: the class of `x` determines this integer modulo `2^(κ-1)`, and `n_ij` is the integer in
`(-2^(κ-2), 2^(κ-2)]` that is congruent to `-b(X χ_i, χ_j)`; here `k = κ - 1`. -/
theorem pairings_eq_iff (x : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) (n : ℤ) :
    pairings W (Gamma.ofInt G k x) i j = n ↔
      (n : ℚ) ∈ Set.Ioc (-2 ^ ((k : ℤ) - 1)) (2 ^ ((k : ℤ) - 1)) ∧ n ≡ -(W j ⬝ᵥ x *ᵥ W i) [ZMOD (2 ^ k : ℕ)] := by
  have determined : ((W j ⬝ᵥ (Gamma.ofInt G k x).lift *ᵥ W i : ℤ) : ZMod (2 ^ k)) = (W j ⬝ᵥ x *ᵥ W i : ℤ) := by
    simp [dotProduct, mulVec, Gamma.lift, Gamma.ofInt]
  have interval : n * 2 ∈ Set.Ioc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ) ↔
      (n : ℚ) ∈ Set.Ioc (-2 ^ ((k : ℤ) - 1)) (2 ^ ((k : ℤ) - 1)) := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one, ← neg_div, Set.mem_Ioc, Set.mem_Ioc, div_lt_iff₀ two_pos,
      le_div_iff₀ two_pos]
    norm_cast
  rw [pairings, of_apply, determined, ZMod.valMinAbs_spec, interval, ← Int.cast_neg, eq_comm,
    ZMod.intCast_eq_intCast_iff, and_comm]

/-- `|b(p₀ χ, χ')| ≤ ‖χ‖ ‖χ'‖ ≤ R`, where `p₀` has the matrix `x`. -/
theorem abs_pair_le {R : ℚ} {x : Matrix (Fin r) (Fin r) ℤ} (hx : x * G ∈ BB G) {u v : Fin r → ℤ}
    (hu : dualSq G u ≤ R) (hv : dualSq G v ≤ R) : |((u ⬝ᵥ x *ᵥ v : ℤ) : ℚ)| ≤ R := by
  have norm (w) : quad (ratM G) (ofDual G w) = dualSq G w := hG.bilin_ofDual w w
  have nonneg := hG.map_intCast.posSemidef.quad_nonneg
  have shrink := (quad_mulVec_le_of_mem_BB hG.map_intCast (ratM_mem_BB.2 hx) (ofDual G v)).trans ((norm v).trans_le hv)
  have hu' := (norm u).trans_le hu
  refine abs_le_of_sq_le_sq ?_ ((nonneg _).trans hu')
  calc _ ≤ quad (ratM G) (ratM (x * G) *ᵥ ofDual G v) * quad (ratM G) (ofDual G u) :=
    pair_mulVec_ofDual hG x u v ▸ bilin_sq_le hG.map_intCast.posSemidef ..
    _ ≤ R * R := mul_le_mul shrink hu' (nonneg _) ((nonneg _).trans hu')
    _ = _ := (sq R).symm

/-- Step 1: for the class of the matrix of `-p₀` one finds `p₀`, as `R < 2^(κ-2)`. -/
theorem retained_ofInt {R : ℚ} (hW : IsShortDual G W R) (hR : R < 2 ^ ((k : ℤ) - 1)) {x : Matrix (Fin r) (Fin r) ℤ}
    (hx : -(x * G) ∈ BB G) : retained W (Gamma.ofInt G k x) = some (-(x * G)) := by
  have n (i j) : pairings W (Gamma.ofInt G k x) i j = W j ⬝ᵥ (-x) *ᵥ W i := by
    have small := abs_lt.1 ((abs_pair_le hG (neg_mul x G ▸ hx) (hW.short j) (hW.short i)).trans_lt hR)
    exact (pairings_eq_iff ..).2 ⟨⟨small.1, small.2.le⟩, by rw [neg_mulVec, dotProduct_neg]⟩
  have same : mapWith G (ratM W)⁻¹ (pairings W (Gamma.ofInt G k x)) = ratM (-(x * G)) :=
    eq_of_pair_mulVec_eq hG hW.det_ne fun i j => by
      rw [pair_mulVec_candidate hG hW.det_ne, n, ← neg_mul, pair_mulVec_ofDual hG]
  exact (retain_eq_some_iff hG).2 ⟨same ▸ ratM_mem_BB.2 hx, same.symm⟩

/-- Theorem 5.2: every output. -/
theorem unitsOk_readOut (L : Fin r → Gamma G k) : UnitsOk G (readOut W L) :=
  have ⟨mem, orth⟩ := (signs_boolean hG).foldl_splitBy (mem_BB_of_mem_retained hG)
  unitsOk_map_image hG mem orth

/-- Theorem 5.2: the output if the list generates `H`. -/
theorem unitsAll_readOut {R : ℚ} (hW : IsShortDual G W R) (hR : R < 2 ^ ((k : ℤ) - 1))
    {L : Fin r → Gamma G k} (hL : Subgroup.closure (Set.range L) = Gamma.hidden k hG) : UnitsAll G (readOut W L) := by
  have hB := signs_boolean hG
  refine (unitsAll_iff hG fun p hp => ((hB.foldl_splitBy (mem_BB_of_mem_retained hG)).1 p hp).1).2
    (hB.foldl_splitBy_eq_atoms (mem_BB_of_mem_retained hG) fun p hp => ?_)
  have obtained_by_symmDiff (g) (hg : g ∈ Subgroup.closure (Set.range L)) :
      ∃ x, -(x * G) ∈ BB G ∧ g = Gamma.ofInt G k x ∧
        ObtainedFrom ((List.ofFn L).filterMap (retained W)) (-(x * G)) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x, hx, e⟩ := hL.le (Subgroup.subset_closure hg)
      exact ⟨x, hx, e, .of (List.mem_filterMap.2 ⟨g, by simpa using hg, e ▸ retained_ofInt hG hW hR hx⟩)⟩
    | one => exact ⟨0, by simpa using hB.zero, by ext; simp [Gamma.ofInt], by simpa using .zero⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨x, hx, rfl, s⟩ := h
      obtain ⟨y, hy, rfl, s'⟩ := h'
      exact ⟨_, neg_star_mul hG x y ▸ hB.symmDiff hx hy, Gamma.ofInt_mul x y, neg_star_mul hG x y ▸ s.symmDiff s'⟩
    | inv g hg h => rwa [inv_eq_of_mul_eq_one_right (Gamma.mul_self_of_mem_hidden hG (hL.le hg))]
  obtain ⟨x, rfl⟩ := (mem_nn hG).1 hp.2.2
  have hx : -(-x * G) ∈ BB G := by simpa
  obtain ⟨y, hy, e, s⟩ := obtained_by_symmDiff _ (hL.ge ⟨-x, hx, rfl⟩)
  have := (retained_ofInt hG hW hR hx).symm.trans (e ▸ retained_ofInt hG hW hR hy)
  simpa [← Option.some.inj this] using s

end QL.Sieve
