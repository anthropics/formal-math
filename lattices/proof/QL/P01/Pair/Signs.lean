/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Basic
public import QLStatement.P01.Lemmas.Five.Classes
import QL.LinAlg.Positive.Factor
public import QL.P01.Pair.Idem

/-! # Isometries that act trivially on `L/2N` (Section 33.1)

For a subgroup `N` of a lattice `L`, the common proof of Proposition 2.3 and Theorem 33.2: Minkowski's lemma, the
bijection `p ↦ 1 - 2p`, the Boolean algebra `𝔅(L, N)`, the orthogonal summands `p L`. Then 33.2 and Example 33.3. -/

public section

namespace QL.Pair

open Matrix LinearMap.BilinForm
open scoped Pointwise

private theorem nsmul_injective {ι : Type} {n : ℕ} (hn : n ≠ 0) : Function.Injective fun p : Matrix ι ι ℚ => n • p :=
  fun _ _ e => Matrix.ext fun i j => nsmul_right_injective hn (congrFun₂ e i j)

private theorem one_sub_two_nsmul_injective {ι : Type} [DecidableEq ι] :
    Function.Injective fun p : Matrix ι ι ℚ => 1 - 2 • p :=
  sub_right_injective.comp (nsmul_injective two_ne_zero)

variable {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} {L M N P Q : Submodule ℤ (ι → ℚ)} {p p' : Matrix ι ι ℚ}
  {x y : ι → ℚ}

/-- `p` is an orthogonal projection for the form `S`. -/
structure IsOrthProj (S p : Matrix ι ι ℚ) : Prop where
  idem : p * p = p
  selfAdjoint : pᵀ * S = S * p

theorem mem_BB : p ∈ BB S L N ↔ IsOrthProj S p ∧ p ∈ nn L N :=
  ⟨fun ⟨idem, selfAdjoint, mem⟩ => ⟨⟨idem, selfAdjoint⟩, mem⟩, fun ⟨proj, mem⟩ => ⟨proj.idem, proj.selfAdjoint, mem⟩⟩

private theorem proj_of_mem (hp : p ∈ BB S L N) : IsOrthProj S p := (mem_BB.1 hp).1

private theorem mem_nn_of_mem (hp : p ∈ BB S L N) : p ∈ nn L N := (mem_BB.1 hp).2

private theorem selfAdjoint_iff : pᵀ * S = S * p ↔ ∀ x y, S.bilin (p *ᵥ x) y = S.bilin x (p *ᵥ y) := by
  classical
  have left (x y) : S.bilin (p *ᵥ x) y = (pᵀ * S).bilin x y := by
    rw [bilin_apply, bilin_apply, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have right (x y) : S.bilin x (p *ᵥ y) = (S * p).bilin x y := by rw [bilin_apply, bilin_apply, mulVec_mulVec]
  simp only [left, right]
  exact ⟨fun h _ _ => by rw [h], fun h => by rw [← gramOn_bilin_single (pᵀ * S), LinearMap.ext₂ h, gramOn_bilin_single]⟩

namespace IsOrthProj

variable (hp : IsOrthProj S p)
include hp

theorem pair_mulVec (x y : ι → ℚ) : S.bilin (p *ᵥ x) y = S.bilin x (p *ᵥ y) :=
  selfAdjoint_iff.1 hp.selfAdjoint x y

theorem mulVec_mulVec_self (x : ι → ℚ) : p *ᵥ p *ᵥ x = p *ᵥ x := by rw [mulVec_mulVec, hp.idem]

theorem mulVec_sub_mulVec (x : ι → ℚ) : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, hp.mulVec_mulVec_self, sub_self]

/-- The product of two commuting orthogonal projections is an orthogonal projection. -/
theorem mul (hp' : IsOrthProj S p') (comm : Commute p p') : IsOrthProj S (p * p') where
  idem := IsIdempotentElem.mul_of_commute comm hp.idem hp'.idem
  selfAdjoint := by
    rw [transpose_mul, Matrix.mul_assoc, hp.selfAdjoint, ← Matrix.mul_assoc, hp'.selfAdjoint, Matrix.mul_assoc, comm.eq]

variable [DecidableEq ι]

theorem one_sub : IsOrthProj S (1 - p) where
  idem := IsIdempotentElem.one_sub hp.idem
  selfAdjoint := by rw [transpose_sub, transpose_one, sub_mul, hp.selfAdjoint, mul_sub, one_mul, mul_one]

/-- `1 - 2p` preserves the form. -/
theorem conj_one_sub_two_smul : (1 - 2 • p)ᵀ * S * (1 - 2 • p) = S :=
  calc (1 - 2 • p)ᵀ * S * (1 - 2 • p) = S * ((1 - 2 • p) * (1 - 2 • p)) := by
        rw [transpose_sub, transpose_one, transpose_smul, sub_mul, smul_mul_assoc, hp.selfAdjoint]
        noncomm_ring
    _ = S := by rw [one_sub_mul_self hp.idem, mul_one]

end IsOrthProj

/-- For `V = W ⊥ W'` there is an orthogonal projection that is `1` on `W` and `0` on `W'`. -/
private theorem exists_isOrthProj (hS : S.PosDef) {W W' : Submodule ℚ (ι → ℚ)} (sup : W ⊔ W' = ⊤)
    (orth : ∀ x ∈ W, ∀ y ∈ W', S.bilin x y = 0) :
    ∃ p, IsOrthProj S p ∧ (∀ x ∈ W, p *ᵥ x = x) ∧ ∀ y ∈ W', p *ᵥ y = 0 := by
  classical
  have compl : IsCompl W W' :=
    ⟨Submodule.disjoint_def.2 fun x hx hx' => hS.eq_zero_of_quad_eq_zero (orth x hx x hx'), codisjoint_iff.2 sup⟩
  let p := LinearMap.toMatrix' (W.projection W' compl)
  have left (x) (hx : x ∈ W) : p *ᵥ x = x :=
    (LinearMap.toMatrix'_mulVec ..).trans (Submodule.projection_apply_of_mem_left compl hx)
  have right (y) (hy : y ∈ W') : p *ᵥ y = 0 :=
    (LinearMap.toMatrix'_mulVec ..).trans (Submodule.projection_apply_of_mem_right compl hy)
  have parts (z) : ∃ x ∈ W, ∃ y ∈ W', z = x + y ∧ p *ᵥ z = x := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (sup.ge (Submodule.mem_top (x := z)))
    exact ⟨x, hx, y, hy, rfl, by rw [mulVec_add, left x hx, right y hy, add_zero]⟩
  refine ⟨p, ⟨ext_of_mulVec_single fun i => ?_, selfAdjoint_iff.2 fun z z' => ?_⟩, left, right⟩
  · obtain ⟨x, hx, -, -, -, image⟩ := parts (Pi.single i 1)
    rw [← mulVec_mulVec, image, left x hx]
  · obtain ⟨x, hx, y, hy, rfl, image⟩ := parts z
    obtain ⟨x', hx', y', hy', rfl, image'⟩ := parts z'
    rw [image, image', map_add, LinearMap.map_add₂, orth x hx y' hy', hS.isSymm.bilin_comm y, orth x' hx' y hy]

/-- Proofs of 5.2 and 36.5: `‖p x‖ ≤ ‖x‖` for `p ∈ 𝔅(L, N)`. -/
theorem quad_mulVec_le_of_mem_BB (hS : S.PosDef) (hp : p ∈ BB S L N) (x : ι → ℚ) :
    quad S (p *ᵥ x) ≤ quad S x := by
  have orth : S.bilin (p *ᵥ x) (x - p *ᵥ x) = 0 := by
    rw [(proj_of_mem hp).pair_mulVec, (proj_of_mem hp).mulVec_sub_mulVec, map_zero]
  calc quad S (p *ᵥ x) ≤ quad S (p *ᵥ x) + quad S (x - p *ᵥ x) := le_add_of_nonneg_right (hS.quad_nonneg _)
    _ = quad S (p *ᵥ x + (x - p *ᵥ x)) := by rw [quad_add hS.isSymm, orth, mul_zero, add_zero]
    _ = quad S x := by rw [add_sub_cancel]

/-! ## The lattices `p L` -/

section
variable (hP : Nested S N L)
include hP

theorem Nested.mul_mem_nn (hp : p ∈ nn L N) (hp' : p' ∈ nn L N) : p * p' ∈ nn L N :=
  Pair.mul_mem_nn hp (nn_mono le_rfl hP.le hp')

private theorem mulVec_mem (hp : p ∈ BB S L N) (hy : y ∈ L) : p *ᵥ y ∈ L := hP.le (mem_nn_of_mem hp y hy)

theorem mem_act_iff (hp : p ∈ BB S L N) {u : ι → ℚ} : u ∈ act p L ↔ u ∈ L ∧ p *ᵥ u = u := by
  refine ⟨?_, fun ⟨mem, fixed⟩ => ⟨u, mem, fixed⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨mulVec_mem hP hp hy, (proj_of_mem hp).mulVec_mulVec_self y⟩

theorem mem_perp_act (hp : p ∈ BB S L N) {y : ι → ℚ} : y ∈ S.bilin.perp (act p L) ↔ p *ᵥ y = 0 := by
  constructor
  · intro hy
    have orth (x) (hx : x ∈ L) : S.bilin x (p *ᵥ y) = 0 :=
      ((proj_of_mem hp).pair_mulVec x y).symm.trans (hy _ (mulVec_mem_act hx))
    exact hP.posDef.eq_zero_of_quad_eq_zero
      (Submodule.mem_orthogonalBilin_span.2 orth _ (hP.latL.span_eq_top.ge trivial))
  · rintro hy _ ⟨x, -, rfl⟩
    exact ((proj_of_mem hp).pair_mulVec x y).trans (by rw [hy, map_zero])

theorem act_eq_bot : act p L = ⊥ ↔ p = 0 := by
  have := hP.latL
  refine ⟨fun h => ext_of_lattice (L := L) fun y hy => ?_, fun h => by simp [act, h]⟩
  rw [zero_mulVec, ← Submodule.mem_bot ℤ, ← h]
  exact mulVec_mem_act hy

/-- `p p' = p'` if and only if `p' L ⊆ p L`. -/
theorem act_le_act (hp : p ∈ BB S L N) (hp' : p' ∈ BB S L N) : act p' L ≤ act p L ↔ p * p' = p' := by
  have := hP.latL
  simp only [act_le_iff, mem_act_iff hP hp, mulVec_mulVec]
  exact ⟨fun h => ext_of_lattice (L := L) fun y hy => (h y hy).2, fun h y hy => ⟨mulVec_mem hP hp' hy, by rw [h]⟩⟩

theorem act_le_perp (hp : p ∈ BB S L N) : act p' L ≤ S.bilin.perp (act p L) ↔ p * p' = 0 := by
  have := hP.latL
  simp only [act_le_iff, mem_perp_act hP hp, mulVec_mulVec]
  exact ⟨fun h => ext_of_lattice (L := L) (by simpa using h), fun h => by simp [h]⟩

/-- `M = p L ⊥ (1 - p) M` for `p L ⊆ M ⊆ L`. -/
private theorem isSummand_act (hp : p ∈ BB S L N) (le_M : act p L ≤ M) (le_L : M ≤ L) :
    S.bilin.IsSummand (act p L) M := by
  refine isSummand_of_le_sup le_M fun y hy => ?_
  have image : p *ᵥ y ∈ act p L := mulVec_mem_act (le_L hy)
  have rest : y - p *ᵥ y ∈ M ⊓ S.bilin.perp (act p L) :=
    ⟨sub_mem hy (le_M image), (mem_perp_act hP hp).2 ((proj_of_mem hp).mulVec_sub_mulVec y)⟩
  simpa using Submodule.add_mem_sup image rest

/-- If `L = P ⊥ P'`, the orthogonal projection onto `P_ℚ` maps `L` onto `P`. -/
private theorem exists_act_eq (h : S.bilin.IsSummand P L) : ∃ p, IsOrthProj S p ∧ act p L = P := by
  have sup : Submodule.span ℚ (P : Set (ι → ℚ)) ⊔ Submodule.span ℚ (S.bilin.perp P : Set (ι → ℚ)) = ⊤ := by
    refine top_unique (hP.latL.span_eq_top.ge.trans (Submodule.span_le.2 fun y hy => ?_))
    obtain ⟨a, ha, b, ⟨-, hb⟩, rfl⟩ := Submodule.mem_sup.1 (h.ge hy)
    exact Submodule.add_mem_sup (Submodule.subset_span ha) (Submodule.subset_span hb)
  obtain ⟨p, proj, left, right⟩ := exists_isOrthProj hP.posDef sup fun _ hx _ => eq_zero_of_le_perp le_rfl hx
  refine ⟨p, proj, le_antisymm (act_le_iff.2 fun y hy => ?_) fun y hy => ?_⟩
  · obtain ⟨a, ha, b, ⟨-, hb⟩, rfl⟩ := Submodule.mem_sup.1 (h.ge hy)
    rwa [mulVec_add, left a (Submodule.subset_span ha), right b (Submodule.subset_span hb), add_zero]
  · exact ⟨y, h.le hy, left y (Submodule.subset_span hy)⟩

end

variable [DecidableEq ι]

/-- The entries of `p`, the coordinates of the `p e_k`, are bounded as `‖p e_k‖ ≤ ‖e_k‖`. -/
theorem entry_sq_le_of_mem_BB (hS : S.PosDef) (hp : p ∈ BB S L N) (j k : ι) : p j k ^ 2 ≤ S⁻¹ j j * S k k :=
  calc p j k ^ 2 ≤ S⁻¹ j j * quad S (p *ᵥ Pi.single k 1) := by simpa using coord_sq_le hS (p *ᵥ Pi.single k 1) j
    _ ≤ S⁻¹ j j * quad S (Pi.single k 1) :=
      mul_le_mul_of_nonneg_left (quad_mulVec_le_of_mem_BB hS hp _) hS.inv.diag_pos.le
    _ = S⁻¹ j j * S k k := by simp [quad_apply]

theorem one_mem_BB (hN : N = L) : 1 ∈ BB S L N := ⟨by simp, by simp, fun y hy => by rwa [one_mulVec, hN]⟩

/-- `O(L; 2𝔫)` -/
private abbrev levelTwo (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) : Set (GL ι ℚ) :=
  OrthQ S L [] ((2 : ℤ) • nn L N)

private theorem mem_levelTwo {h : GL ι ℚ} :
    h ∈ levelTwo S L N ↔ h ∈ Orth S L ∧ ∃ X ∈ nn L N, (h : Matrix ι ι ℚ) = 1 + (2 : ℤ) • X := by
  simp only [mem_OrthQ, OrthE_nil, Submodule.mem_smul_pointwise_iff_exists, eq_sub_iff_add_eq', eq_comm (a := h.1)]

section
variable (hP : Nested S N L)
include hP

/-! ## The changes of sign -/

/-- Minkowski's lemma for `L`, as `4𝔫 L ⊆ 4N ⊆ 4L`. -/
theorem Nested.eq_one_of_four {h X : Matrix ι ι ℚ} (hh : hᵀ * S * h = S) (hX : X ∈ nn L N)
    (e : h - 1 = (4 : ℤ) • X) : h = 1 := by
  have := hP.latL
  refine minkowski (L := L) hP.posDef hh fun y hy => ?_
  rw [e, smul_mulVec]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (hP.le (hX y hy))

/-- Proof of 2.3 (b): `h = 1 - 2p` is an isometry with `h² = 1` and `h L ⊆ L`; so `h L = L`. -/
private theorem isIsometry_one_sub (hp : p ∈ BB S L N) : IsIsometry S L S L (1 - 2 • p) := by
  have maps (y) (hy : y ∈ L) : (1 - 2 • p) *ᵥ y ∈ L := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    exact sub_mem hy (nsmul_mem (mulVec_mem hP hp hy) 2)
  have twice (y : ι → ℚ) : (1 - 2 • p) *ᵥ (1 - 2 • p) *ᵥ y = y := by
    rw [mulVec_mulVec, one_sub_mul_self (proj_of_mem hp).idem, one_mulVec]
  exact ⟨(proj_of_mem hp).conj_one_sub_two_smul,
    le_antisymm (act_le_iff.2 maps) fun y hy => ⟨_, maps y hy, twice y⟩⟩

omit hP in
/-- Proof of 2.3 (b), conversely: if `h = 1 - 2p` has `h² = 1`, then `p² = p`, and `h^† = h` gives `p^† = p`; … -/
theorem isOrthProj_of_involution (form : (1 - 2 • p)ᵀ * S * (1 - 2 • p) = S)
    (involution : (1 - 2 • p) * (1 - 2 • p) = 1) : IsOrthProj S p := by
  have sq_sub_one : (1 - 2 • p) * (1 - 2 • p) - 1 = 4 • (p * p - p) := by noncomm_ring
  have selfAdjoint : (1 - 2 • p)ᵀ * S = S * (1 - 2 • p) :=
    calc (1 - 2 • p)ᵀ * S = (1 - 2 • p)ᵀ * S * ((1 - 2 • p) * (1 - 2 • p)) := by rw [involution, mul_one]
      _ = S * (1 - 2 • p) := by rw [← mul_assoc, form]
  constructor
  · rw [involution, sub_self, ← smul_zero 4] at sq_sub_one
    exact sub_eq_zero.1 (nsmul_injective four_ne_zero sq_sub_one).symm
  · refine nsmul_injective two_ne_zero ?_
    simpa only [transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub, one_mul, mul_one, sub_right_inj,
      smul_mul_assoc, mul_smul_comm] using selfAdjoint

/-- … and `h² - 1 ∈ 4𝔫`, so `h² = 1`. -/
private theorem isOrthProj_of_isIsometry (hp : p ∈ nn L N) (hh : IsIsometry S L S L (1 - 2 • p)) :
    IsOrthProj S p :=
  have sq_sub_one : (1 - 2 • p) * (1 - 2 • p) - 1 = 4 • (p * p - p) := by noncomm_ring
  isOrthProj_of_involution hh.form
    (hP.eq_one_of_four (hh.mul hh).form (sub_mem (hP.mul_mem_nn hp hp) hp) (sq_sub_one.trans (natCast_zsmul _ 4).symm))

/-- For `p ∈ 𝔫`: `p` is an orthogonal projection if and only if `1 - 2p` is an isometry of `L`. -/
theorem Nested.mem_BB_iff (hp : p ∈ nn L N) : p ∈ BB S L N ↔ IsIsometry S L S L (1 - 2 • p) :=
  ⟨isIsometry_one_sub hP, fun hh => mem_BB.2 ⟨isOrthProj_of_isIsometry hP hp hh, hp⟩⟩

/-- The changes of sign are the isometries that act trivially on `L/2N`. -/
theorem bijOn_one_sub :
    Set.BijOn (fun p => 1 - 2 • p) (BB S L N) (Units.val '' OrthQ S L [] ((2 : ℤ) • nn L N)) := by
  have neg (X : Matrix ι ι ℚ) : 1 - 2 • X = 1 + (2 : ℤ) • -X := by noncomm_ring
  refine ⟨fun p hp => ?_, one_sub_two_nsmul_injective.injOn, ?_⟩
  · have involution := one_sub_mul_self (proj_of_mem hp).idem
    exact ⟨⟨_, _, involution, involution⟩,
      mem_levelTwo.2 ⟨isIsometry_one_sub hP hp, -p, neg_mem (mem_nn_of_mem hp), neg p⟩, rfl⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨isometry, X, hX, e⟩ := mem_levelTwo.1 hh
    have eq_h : 1 - 2 • -X = (h : Matrix ι ι ℚ) := by rw [neg, neg_neg, e]
    exact ⟨-X, (hP.mem_BB_iff (neg_mem hX)).2 (eq_h ▸ isometry), eq_h⟩

/-- `1 - 2p` is the change of sign on the summand `p L`. -/
theorem one_sub_mulVec (hp : p ∈ BB S L N) :
    (∀ y ∈ act p L, (1 - 2 • p) *ᵥ y = -y) ∧ ∀ y ∈ S.bilin.perp (act p L), (1 - 2 • p) *ᵥ y = y := by
  simp only [sub_mulVec, one_mulVec, two_smul, add_mulVec]
  constructor
  · intro y hy
    rw [((mem_act_iff hP hp).1 hy).2, sub_add_cancel_left]
  · intro y hy
    rw [(mem_perp_act hP hp).1 hy, add_zero, sub_zero]

/-! ## The Boolean algebra, by the proof of Proposition 2.3 (c) -/

/-- The set of isometries in (b) is finite, … -/
private theorem finite_levelTwo : (levelTwo S L N).Finite :=
  have := hP.latL
  have finite : (Orth S L : Set (GL ι ℚ)).Finite := finite_Orth hP.posDef
  finite.subset fun _ hh => (mem_levelTwo.1 hh).1

/-- … and closed under products because `𝔫` is; so it is a group, … -/
theorem exists_levelTwo_group : ∃ H : Subgroup (GL ι ℚ), ↑H = OrthQ S L [] ((2 : ℤ) • nn L N) := by
  have mul_mem {g g'} (hg : g ∈ levelTwo S L N) (hg' : g' ∈ levelTwo S L N) : g * g' ∈ levelTwo S L N := by
    obtain ⟨isometry, X, hX, e⟩ := mem_levelTwo.1 hg
    obtain ⟨isometry', Y, hY, e'⟩ := mem_levelTwo.1 hg'
    refine mem_levelTwo.2 ⟨mul_mem isometry isometry', X + Y + 2 • (X * Y), ?_, ?_⟩
    · exact add_mem (add_mem hX hY) (nsmul_mem (hP.mul_mem_nn hX hY) 2)
    · rw [Units.val_mul, e, e']
      noncomm_ring
  let monoid : Submonoid (GL ι ℚ) := ⟨⟨levelTwo S L N, mul_mem⟩, mem_levelTwo.2 ⟨one_mem _, 0, zero_mem _, by simp⟩⟩
  have inv_mem {g} (hg : g ∈ monoid) : g⁻¹ ∈ monoid := by
    have powers_le : Submonoid.powers g ≤ monoid := Submonoid.powers_le.2 hg
    have finOrder : IsOfFinOrder g := finite_powers.1 ((finite_levelTwo hP).subset powers_le)
    exact powers_le (finOrder.mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g)))
  exact ⟨⟨monoid, inv_mem⟩, rfl⟩

/-- … of exponent at most two, hence abelian. -/
private theorem commute_of_mem_levelTwo {h h' : GL ι ℚ} (hh : h ∈ levelTwo S L N) (hh' : h' ∈ levelTwo S L N) :
    Commute h h' := by
  obtain ⟨H, carrier⟩ := exists_levelTwo_group hP
  have sq_eq_one (g : H) : g ^ 2 = 1 := by
    obtain ⟨p, hp, e⟩ := (bijOn_one_sub hP).surjOn ⟨g.1, carrier.le g.2, rfl⟩
    refine Subtype.ext (Units.ext ?_)
    simpa [sq, ← e] using one_sub_mul_self (proj_of_mem hp).idem
  exact (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (sq_eq_one g))
    ⟨h, carrier.ge hh⟩ ⟨h', carrier.ge hh'⟩).map H.subtype

/-- Hence the elements of `𝔅(L, N)` commute. -/
private theorem commute_of_mem_BB (hp : p ∈ BB S L N) (hp' : p' ∈ BB S L N) : Commute p p' := by
  obtain ⟨h, hh, e⟩ := (bijOn_one_sub hP).mapsTo hp
  obtain ⟨h', hh', e'⟩ := (bijOn_one_sub hP).mapsTo hp'
  have signs : (1 - 2 • p) * (1 - 2 • p') = (1 - 2 • p') * (1 - 2 • p) := by
    simpa only [Units.val_mul, e, e'] using congrArg Units.val (commute_of_mem_levelTwo hP hh hh').eq
  rw [one_sub_mul_one_sub, one_sub_mul_one_sub, add_comm p'] at signs
  exact nsmul_injective two_ne_zero (sub_right_injective (one_sub_two_nsmul_injective signs))

/-- `p p'`, `p (1 - p')` and `1 - (1 - p) (1 - p')` are orthogonal projections, and they lie in `𝔫`. -/
theorem Nested.idems : Idems (BB S L N) where
  finite := (bijOn_one_sub hP).finite_iff_finite.2 ((finite_levelTwo hP).image _)
  idem hp := (proj_of_mem hp).idem
  comm := commute_of_mem_BB hP
  zero := mem_BB.2 ⟨⟨by simp, by simp⟩, zero_mem _⟩
  mul hp hp' := mem_BB.2 ⟨(proj_of_mem hp).mul (proj_of_mem hp') (commute_of_mem_BB hP hp hp'),
    hP.mul_mem_nn (mem_nn_of_mem hp) (mem_nn_of_mem hp')⟩
  sub {p p'} hp hp' := by
    have comm : Commute p (1 - p') := (Commute.one_right p).sub_right (commute_of_mem_BB hP hp hp')
    have proj : IsOrthProj S (p * (1 - p')) := (proj_of_mem hp).mul (proj_of_mem hp').one_sub comm
    rw [mul_one_sub] at proj
    exact mem_BB.2 ⟨proj, sub_mem (mem_nn_of_mem hp) (hP.mul_mem_nn (mem_nn_of_mem hp) (mem_nn_of_mem hp'))⟩
  join {p p'} hp hp' := by
    have comm : Commute (1 - p) (1 - p') :=
      (Commute.one_left _).sub_left ((Commute.one_right p).sub_right (commute_of_mem_BB hP hp hp'))
    have proj : IsOrthProj S (1 - (1 - p) * (1 - p')) :=
      ((proj_of_mem hp).one_sub.mul (proj_of_mem hp').one_sub comm).one_sub
    have expand : 1 - (1 - p) * (1 - p') = p + p' - p * p' := by noncomm_ring
    exact mem_BB.2 ⟨expand ▸ proj, sub_mem (add_mem (mem_nn_of_mem hp) (mem_nn_of_mem hp'))
      (hP.mul_mem_nn (mem_nn_of_mem hp) (mem_nn_of_mem hp'))⟩

/-- Distinct atoms have product zero, hence orthogonal images; so there are at most `r` atoms. -/
theorem ncard_atoms_le {B} (hB : Idems B) (sub : B ⊆ BB S L N) : (atoms B).ncard ≤ Fintype.card ι := by
  have exists_ne (a : atoms B) : ∃ x, a.1 *ᵥ x ≠ 0 := by
    obtain ⟨a, -, ne_zero, -⟩ := a
    by_contra! zero
    exact ne_zero (ext_of_mulVec_single fun i => (zero _).trans (zero_mulVec _).symm)
  choose x hx using exists_ne
  have orth (a b : atoms B) (ne : a ≠ b) : S.bilin (a.1 *ᵥ x a) (b.1 *ᵥ x b) = 0 := by
    rw [(proj_of_mem (sub a.2.1)).pair_mulVec, mulVec_mulVec,
      hB.mul_eq_zero_of_atoms a.2 b.2 (Subtype.coe_ne_coe.2 ne), zero_mulVec, map_zero]
  have anisotropic (a : atoms B) : S.bilin (a.1 *ᵥ x a) (a.1 *ᵥ x a) ≠ 0 := (hP.posDef.quad_pos (hx a)).ne'
  have indep : LinearIndependent ℚ fun a : atoms B => a.1 *ᵥ x a :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (LinearMap.BilinForm.iIsOrtho_def.2 orth) anisotropic
  have := hB.finite_atoms.fintype
  simpa [← Nat.card_eq_fintype_card] using indep.fintype_card_le_finrank

/-- Nonzero members of `𝔅(L, N)` with products zero are at most as many as the rank. -/
theorem length_le_card {l : List (Matrix ι ι ℚ)} (mem : ∀ p ∈ l, p ∈ BB S L N ∧ p ≠ 0)
    (orth : l.Pairwise fun p p' => p * p' = 0) : l.length ≤ Fintype.card ι :=
  (hP.idems.length_le_ncard_atoms mem orth).1.trans (ncard_atoms_le hP hP.idems le_rfl)

/-! ## The summands -/

/-- The summands of `L` that lie in `N` are the lattices `p L`. -/
theorem bijOn_act : Set.BijOn (act · L) (BB S L N) {P | S.bilin.IsSummand P L ∧ P ≤ N} := by
  refine ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun P ⟨summand, le_N⟩ => ?_⟩
  · have le_N : act p L ≤ N := mem_nn_iff_act.1 (mem_nn_of_mem hp)
    exact ⟨isSummand_act hP hp (le_N.trans hP.le) le_rfl, le_N⟩
  · calc p = p' * p := ((act_le_act hP hp' hp).1 e.le).symm
      _ = p * p' := commute_of_mem_BB hP hp' hp
      _ = p' := (act_le_act hP hp hp').1 e.ge
  · obtain ⟨p, proj, rfl⟩ := exists_act_eq hP summand
    exact ⟨p, mem_BB.2 ⟨proj, mem_nn_iff_act.2 le_N⟩, rfl⟩

/-- The summands of `p L` are the lattices `p' L` with `p' ≤ p`. -/
theorem isSummand_act_iff (hp : p ∈ BB S L N) {Q : Submodule ℤ (ι → ℚ)} :
    S.bilin.IsSummand Q (act p L) ↔ ∃ p' ∈ BB S L N, p * p' = p' ∧ act p' L = Q := by
  obtain ⟨summand, le_N⟩ := (bijOn_act hP).mapsTo hp
  constructor
  · intro hQ
    obtain ⟨q, hq, rfl⟩ := (bijOn_act hP).surjOn ⟨summand.of_summand hQ, hQ.le.trans le_N⟩
    exact ⟨q, hq, (act_le_act hP hp hq).1 hQ.le, rfl⟩
  · rintro ⟨q, hq, below, rfl⟩
    exact isSummand_act hP hq ((act_le_act hP hp hq).2 below) summand.le

/-- The atoms correspond to the indecomposable summands. -/
theorem mem_atoms_iff (hp : p ∈ BB S L N) : p ∈ atoms (BB S L N) ↔ S.bilin.IsIndecomposable (act p L) := by
  constructor
  · rintro ⟨-, ne_zero, minimal⟩
    refine ⟨(act_eq_bot hP).not.2 ne_zero, fun Q hQ => ?_⟩
    obtain ⟨q, hq, below, rfl⟩ := (isSummand_act_iff hP hp).1 hQ
    exact (minimal q hq below).imp (act_eq_bot hP).2 (congrArg (act · L))
  · rintro ⟨ne_bot, minimal⟩
    refine ⟨hp, (act_eq_bot hP).not.1 ne_bot, fun q hq below => ?_⟩
    have summand : S.bilin.IsSummand (act q L) (act p L) := (isSummand_act_iff hP hp).2 ⟨q, hq, below, rfl⟩
    exact (minimal _ summand).imp (act_eq_bot hP).1 ((bijOn_act hP).injOn hq hp)

/-- For `N = L` the members of a decomposition into indecomposable summands are the `p L` for the atoms `p`. -/
theorem decomposition_eq {D : Set (Submodule ℤ (ι → ℚ))} (hN : N = L) (indec : ∀ P ∈ D, S.bilin.IsIndecomposable P)
    (orth : D.Pairwise fun P Q => P ≤ S.bilin.perp Q) (sum : sSup D = L) : D = (act · L) '' atoms (BB S L N) := by
  have subset : D ⊆ (act · L) '' atoms (BB S L N) := fun P mem => by
    have summand := isSummand_of_mem orth sum mem
    obtain ⟨p, hp, rfl⟩ := (bijOn_act hP).surjOn ⟨summand, summand.le.trans hN.ge⟩
    exact ⟨p, (mem_atoms_iff hP hp).2 (indec _ mem), rfl⟩
  refine subset.antisymm ?_
  rintro _ ⟨a, atom, rfl⟩
  by_contra missing
  have le_perp : L ≤ S.bilin.perp (act a L) := by
    refine sum.ge.trans (sSup_le fun P mem => ?_)
    obtain ⟨p, hp, rfl⟩ := subset mem
    exact (act_le_perp hP atom.1).2 (hP.idems.mul_eq_zero_of_atoms atom hp fun e => missing (e ▸ mem))
  obtain ⟨mem, ne_zero, -⟩ := atom
  exact ne_zero (by simpa using (act_le_perp (p' := 1) hP mem).1 (by rwa [act_one]))

end

/-- PAPER. Theorem 33.2, last assertion, for every lattice: the decomposition into indecomposable sublattices is unique
(Eichler). -/
theorem existsUnique_decomposition (hS : S.PosDef) [L.IsLattice ℚ] :
    ∃! D : Set (Submodule ℤ (ι → ℚ)), (∀ P ∈ D, S.bilin.IsIndecomposable P) ∧
      D.Pairwise (fun P Q => P ≤ S.bilin.perp Q) ∧ sSup D = L := by
  have hP : Nested S L L := ⟨hS, ‹_›, le_rfl⟩
  refine ⟨_, ⟨?_, ?_, le_antisymm (sSup_le ?_) fun y hy => ?_⟩,
    fun D ⟨indec, orth, sum⟩ => decomposition_eq hP rfl indec orth sum⟩
  · rintro _ ⟨a, atom, rfl⟩
    exact (mem_atoms_iff hP atom.1).1 atom
  · rintro _ ⟨a, atom, rfl⟩ _ ⟨b, atom', rfl⟩ ne
    exact (act_le_perp hP atom'.1).2 (hP.idems.mul_eq_zero_of_atoms atom' atom fun e => ne (e ▸ rfl))
  · rintro _ ⟨a, atom, rfl⟩
    exact mem_nn_iff_act.1 (mem_nn_of_mem atom.1)
  · obtain ⟨s, hs, sum_eq_one⟩ := hP.idems.exists_sum_atoms (one_mem_BB rfl)
    rw [← one_mulVec y, ← sum_eq_one, sum_mulVec]
    refine sum_mem fun a ha => ?_
    exact le_sSup (α := Submodule ℤ _) (Set.mem_image_of_mem (act · L) (hs ha)) (mulVec_mem_act hy)

/-! ## Theorem 33.2 -/

/-- PAPER. Theorem 33.2: (a), (b), (c), (d). -/
theorem IsPair.levelTwo (hP : IsPair S N L) : LevelTwo S N L :=
  have := hP.latL
  have idems := hP.nested.idems
  have ⟨algebra, order, _, difference⟩ := idems.exists_booleanAlgebra
  { four := fun _ isometry mem =>
      have ⟨_, hX, e⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 mem
      Units.ext (hP.nested.eq_one_of_four isometry.form hX e.symm)
    bijection := bijOn_one_sub hP.nested
    closed := fun _ hp _ hp' => ⟨(idems.comm hp hp').eq, idems.mul hp hp', idems.sub hp hp', idems.join hp hp'⟩
    boolean := ⟨idems.finite, algebra, fun p p' =>
      ⟨order p p', difference p p', difference p p' ▸ one_sub_mul_one_sub p.1 p'.1⟩⟩
    summands := bijOn_act hP.nested
    atoms := fun _ => mem_atoms_iff hP.nested
    unique := existsUnique_decomposition hP.posDef }

/-- PAPER. After Theorem 33.2: the isometry `1 - 2p` is the change of sign on the summand `p L`. -/
theorem IsPair.changeOfSign (hP : IsPair S N L) (hp : p ∈ BB S L N) :
    (∀ y ∈ act p L, (1 - 2 • p) *ᵥ y = -y) ∧ ∀ y ∈ S.bilin.perp (act p L), (1 - 2 • p) *ᵥ y = y :=
  one_sub_mulVec hP.nested hp

/-- Part (c), as it is used. -/
theorem LevelTwo.idems (h : LevelTwo S N L) : Idems (BB S L N) where
  finite := h.boolean.1
  idem hp := (proj_of_mem hp).idem
  comm hp hp' := (h.closed _ hp _ hp').1
  zero := mem_BB.2 ⟨⟨by simp, by simp⟩, zero_mem _⟩
  mul hp hp' := (h.closed _ hp _ hp').2.1
  sub hp hp' := (h.closed _ hp _ hp').2.2.1
  join hp hp' := (h.closed _ hp _ hp').2.2.2

/-! ## Example 33.3 -/

/-- `ℤ e₁` -/
private abbrev firstAxis : Submodule ℤ (Fin 2 → ℚ) := .span ℤ {![1, 0]}

/-- `ℤ e₂` -/
private abbrev secondAxis : Submodule ℤ (Fin 2 → ℚ) := .span ℤ {![0, 1]}

/-- `L = ℤ e₁ ⊥ ℤ e₂` -/
private abbrev plane : Submodule ℤ (Fin 2 → ℚ) := ℤ^2

/-- `N = ℤ e₁ ⊥ 2 ℤ e₂` -/
private abbrev subplane : Submodule ℤ (Fin 2 → ℚ) := firstAxis ⊔ (2 : ℤ) • secondAxis

private theorem act_diagonal (a d : ℚ) : act !![a, 0; 0, d] plane = .span ℤ {![a, 0]} ⊔ .span ℤ {![0, d]} := by
  rw [plane, ← isBasis_integerVectors.spannedLattice_eq, act, Submodule.map_span, ← Set.range_comp,
    ← Submodule.span_union]
  congr 1
  ext y
  simp [Fin.exists_fin_two, eq_comm, funext_iff, Fin.forall_fin_two, or_comm]

private theorem act_firstProj : act !![1, 0; 0, 0] plane = firstAxis := by
  rw [act_diagonal]
  simp [show (![0, 0] : Fin 2 → ℚ) = 0 by simp]

private theorem act_secondProj : act !![0, 0; 0, 1] plane = secondAxis := by
  rw [act_diagonal]
  simp [show (![0, 0] : Fin 2 → ℚ) = 0 by simp]

private theorem act_eq_subplane : act !![1, 0; 0, 2] plane = subplane := by
  simp [act_diagonal, subplane, Submodule.smul_span]

private theorem diagonal_mem_nn (a d : ℤ) : (!![a, 0; 0, d] : Matrix _ _ ℚ) ∈ nn plane plane := by
  intro y hy
  convert map_mulVec_mem_std !![a, 0; 0, d] hy
  simp [← Matrix.ext_iff, Fin.forall_fin_two]

private theorem diagonal_mem_BB (a d : ℤ) (ha : a * a = a) (hd : d * d = d) :
    (!![a, 0; 0, d] : Matrix _ _ ℚ) ∈ BB 1 plane plane := by
  refine mem_BB.2 ⟨⟨?_, ?_⟩, diagonal_mem_nn a d⟩
  · simp [← Int.cast_mul, ha, hd]
  · simp [← Matrix.ext_iff, Fin.forall_fin_two]

private theorem eq_of_sq_add_sq {a b : ℤ} (h : a * a + b * b = a) : b = 0 ∧ (a = 0 ∨ a = 1) := by
  have nonneg : 0 ≤ a := by nlinarith
  have le_one : a ≤ 1 := by nlinarith
  have cases : a = 0 ∨ a = 1 := by omega
  exact ⟨by rcases cases with rfl | rfl <;> nlinarith, cases⟩

/-- The symmetric idempotent integer matrices of size two. -/
private theorem BB_plane : BB 1 plane plane = {0, !![1, 0; 0, 0], !![0, 0; 0, 1], 1} := by
  refine Set.Subset.antisymm (fun p ⟨idem, symm, mem⟩ => ?_) ?_
  · obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std mem
    have corner : Z 1 0 = Z 0 1 := by simpa using congrFun₂ symm 0 1
    have idem_int : Z * Z = Z := Matrix.map_injective (Int.castRingHom ℚ).injective_int (Matrix.map_mul.trans idem)
    have first : Z 0 0 * Z 0 0 + Z 0 1 * Z 0 1 = Z 0 0 := by simpa [mul_apply, corner] using congrFun₂ idem_int 0 0
    have second : Z 1 1 * Z 1 1 + Z 0 1 * Z 0 1 = Z 1 1 := by
      simpa [mul_apply, corner, add_comm] using congrFun₂ idem_int 1 1
    obtain ⟨corner_zero, ha⟩ := eq_of_sq_add_sq first
    obtain ⟨-, hd⟩ := eq_of_sq_add_sq second
    rcases ha with ha | ha <;> rcases hd with hd | hd <;>
      simp [← Matrix.ext_iff, Fin.forall_fin_two, ha, hd, corner, corner_zero]
  · rintro _ (rfl | rfl | rfl | rfl)
    · simp [BB]
    · simpa using diagonal_mem_BB 1 0
    · simpa using diagonal_mem_BB 0 1
    · exact one_mem_BB rfl

private theorem isPair_subplane : IsPair 1 subplane plane where
  posDef := .one
  latN := act_eq_subplane ▸ isLattice_act (g₁ := !![1, 0; 0, 1 / 2]) (by simp [← Matrix.ext_iff, Fin.forall_fin_two])
  latL := inferInstance
  le := act_eq_subplane ▸ mem_nn_iff_act.1 (by simpa using diagonal_mem_nn 1 2)
  pos := inferInstance

/-- The orthogonal summands of `L` are `0`, `ℤ e₁`, `ℤ e₂` and `L`, … -/
private theorem summands_plane :
    {P | (1 : Matrix _ _ ℚ).bilin.IsSummand P plane} = {⊥, firstAxis, secondAxis, plane} := by
  have pair : IsPair 1 plane plane := ⟨.one, inferInstance, inferInstance, le_rfl, inferInstance⟩
  have image := pair.levelTwo.summands.image_eq
  simp only [BB_plane, Set.image_insert_eq, Set.image_singleton, (act_eq_bot pair.nested).2 rfl, act_firstProj,
    act_secondProj, act_one] at image
  rw [image]
  exact Set.ext fun P => (and_iff_left_of_imp IsSummand.le).symm

private theorem notMem_subplane : ![0, 1] ∉ subplane := by
  rw [← act_eq_subplane]
  rintro ⟨y, hy, image⟩
  obtain ⟨n, hn⟩ := hy 1
  have two_mul_eq : (2 * n : ℚ) = 1 := by simpa [mulVec, dotProduct, ← hn] using congrFun image 1
  norm_cast at two_mul_eq
  omega

/-- … and those that lie in `N` are `0` and `ℤ e₁`. -/
private theorem summands_subplane :
    {P | (1 : Matrix _ _ ℚ).bilin.IsSummand P plane ∧ P ≤ subplane} = {⊥, firstAxis} := by
  have mem_axis : ![0, 1] ∈ secondAxis := Submodule.mem_span_singleton_self _
  have mem_plane : ![0, 1] ∈ plane := IsSummand.le (summands_plane.ge (by simp)) mem_axis
  refine Set.Subset.antisymm (fun P ⟨summand, le⟩ => ?_) ?_
  · obtain rfl | rfl | rfl | rfl := summands_plane.le summand
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (le mem_axis) notMem_subplane
    · exact absurd (le mem_plane) notMem_subplane
  · rintro _ (rfl | rfl)
    · exact ⟨summands_plane.ge (by simp), bot_le⟩
    · exact ⟨summands_plane.ge (by simp), le_sup_left⟩

/-- Hence, by 33.2 (d), `𝔅(L, N)` consists of `0` and the projection onto `ℚ e₁`. -/
private theorem BB_subplane : BB 1 plane subplane = {0, !![1, 0; 0, 0]} := by
  have levelTwo := isPair_subplane.levelTwo
  have proj_mem : !![1, 0; 0, 0] ∈ BB 1 plane subplane :=
    mem_BB.2 ⟨proj_of_mem (BB_plane.ge (by simp)), mem_nn_iff_act.2 (act_firstProj.le.trans le_sup_left)⟩
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.pair_subset levelTwo.idems.zero proj_mem)
  obtain zero | axis := summands_subplane.le (levelTwo.summands.mapsTo hp)
  · exact .inl ((act_eq_bot isPair_subplane.nested).1 zero)
  · exact .inr (levelTwo.summands.injOn hp proj_mem (axis.trans act_firstProj.symm))

/-- PAPER. Example 33.3. -/
theorem example_pair :
    let S : Matrix (Fin 2) (Fin 2) ℚ := 1
    let L := ℤ^2
    let P₁ : Submodule ℤ (Fin 2 → ℚ) := .span ℤ {![1, 0]}
    let P₂ : Submodule ℤ (Fin 2 → ℚ) := .span ℤ {![0, 1]}
    let N := P₁ ⊔ (2 : ℤ) • P₂
    IsPair S N L ∧ {P | S.bilin.IsSummand P L} = {⊥, P₁, P₂, L} ∧ {P | S.bilin.IsSummand P L ∧ P ≤ N} = {⊥, P₁} ∧
      atoms (BB S L N) = {!![1, 0; 0, 0]} ∧
      Units.val '' OrthQ S L [] ((2 : ℤ) • nn L N) = {1, !![-1, 0; 0, 1]} := by
  refine ⟨isPair_subplane, summands_plane, summands_subplane, ?_, ?_⟩
  · have ne_zero : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := fun e => by simpa using congrFun₂ e 0 0
    rw [BB_subplane]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨.inr rfl, ne_zero, fun q hq _ => hq⟩, ?_⟩
    exact fun p ⟨mem, ne, _⟩ => mem.resolve_left ne
  · rw [← isPair_subplane.levelTwo.bijection.image_eq, BB_subplane, Set.image_pair]
    congr 1
    · simp
    · norm_num [← Matrix.ext_iff, Fin.forall_fin_two]

end QL.Pair
