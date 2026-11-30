/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Basic
import QL.P01.Adjoint.Chains.Chain
public import QL.P01.Four.Groups.Core
import QL.Lattice.Euclid.Sub.Primitive

/-! # The pair `J ⊆ J^♯` (Lemma 39.4) and the unimodular lattice `Λ^♮` (Proposition 39.5) -/

public section

namespace QL.Eight

open Matrix QL.Pair Module
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N Λ : Submodule ℤ (ι → ℚ)}
  {Q : Matrix (Fin 4) (Fin 4) ℤ}

section Both
variable {X Y : Matrix ι ι ℚ} {q q' q'' : Submodule ℤ (Matrix ι ι ℚ)}

/-- `X ↦ X^†` as a linear map. -/
private noncomputable def adjHom (S : Matrix ι ι ℚ) : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ where
  toFun := adj S
  map_add' X Y := by rw [adj, transpose_add, mul_add, add_mul]; rfl
  map_smul' c X := by rw [adj, transpose_smul, mul_smul_comm, smul_mul_assoc]; rfl

private theorem both_eq : both S q = q ⊓ q.comap ((adjHom S).restrictScalars ℤ) := rfl

private theorem both_le : both S q ≤ q := fun _ hX => hX.1

private theorem both_mono (h : q ≤ q') : both S q ≤ both S q' := fun _ hX => ⟨h hX.1, h hX.2⟩

private theorem natural_mono (h : q ≤ q') : natural S q ≤ natural S q' := Submodule.map_mono (both_mono h)

private theorem both_two : both S ((2 : ℤ) • q) = (2 : ℤ) • both S q := by
  have e (X) : adj S ((2 : ℤ) • X) = (2 : ℤ) • adj S X := map_zsmul (adjHom S) 2 X
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨X, hX, rfl⟩, Y, hY, e'⟩
    obtain rfl : Y = adj S X := smul_right_injective _ (two_ne_zero (α := ℤ)) (e'.trans (e X))
    exact Submodule.smul_mem_pointwise_smul _ _ _ ⟨hX, hY⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨Submodule.smul_mem_pointwise_smul _ _ _ hX.1, (e X).symm ▸ Submodule.smul_mem_pointwise_smul _ _ _ hX.2⟩

private theorem natural_two : natural S ((2 : ℤ) • q) = (2 : ℤ) • natural S q := by
  rw [natural, both_two, Submodule.map_pointwise_smul, natural]

private theorem fg_natural (hq : q.FG) : (natural S q).FG := (hq.of_le both_le).map _

private theorem finrank_natural : finrank ℤ (natural S q) = finrank ℤ (both S q) :=
  (Submodule.equivMapOfInjective (eightHom ι) eight_injective _).finrank_eq.symm

private theorem finrank_natural_le (hq : q.FG) (h : q' ≤ q) : finrank ℤ (natural S q') ≤ finrank ℤ q :=
  have := Module.Finite.of_fg hq
  finrank_natural.trans_le (Submodule.finrank_mono (both_le.trans h))

/-- The map `X ↦ (X, X^†)` embeds `𝔮⁺ / 𝔮'⁺` into `(𝔮 / 𝔮')²`. -/
private theorem dimTwo_natural_le (hq : q.FG) (h : (2 : ℤ) • q ≤ q') {t} (ht : natural S q' ≤ t) :
    dimTwo (natural S q) t ≤ 2 * dimTwo q q' := by
  have e := relIndex_eq_two_pow hq h
  have e0 : q'.toAddSubgroup.relIndex q.toAddSubgroup ≠ 0 := e ▸ by positivity
  have e1 : (natural S q').toAddSubgroup.relIndex (natural S q).toAddSubgroup ≠ 0 := by
    rw [relIndex_eq_two_pow (fg_natural hq) (natural_two.ge.trans (natural_mono h))]; positivity
  rw [← Nat.log_pow one_lt_two (2 * _), two_mul, pow_add, ← e]
  refine Nat.log_mono_right ((AddSubgroup.relIndex_le_of_le_left ht e1).trans ?_)
  rw [natural, natural, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ eight_injective]
  refine (AddSubgroup.relIndex_inf_le (H := q'.toAddSubgroup)
    (K := q'.toAddSubgroup.comap (adjHom S).toAddMonoidHom)).trans (Nat.mul_le_mul ?_ ?_)
  · exact AddSubgroup.relIndex_le_of_le_right (fun _ hX => hX.1) e0
  · rw [AddSubgroup.relIndex_comap]
    exact AddSubgroup.relIndex_le_of_le_right (by rintro _ ⟨X, hX, rfl⟩; exact hX.2) e0

variable (hS : S.PosDef)
include hS

private theorem adj_eq_iff : adj S X = Y ↔ Xᵀ * S = S * Y := by
  rw [← mul_adj hS, hS.isUnit.mul_right_inj]

private theorem adj_mul (X Y : Matrix ι ι ℚ) : adj S (X * Y) = adj S Y * adj S X := by
  rw [adj_eq_iff hS, ← Matrix.mul_assoc, mul_adj hS, Matrix.mul_assoc, mul_adj hS, transpose_mul, Matrix.mul_assoc]

private theorem adj_adj (X : Matrix ι ι ℚ) : adj S (adj S X) = X := by
  have hs : Sᵀ = S := hS.isSymm
  simpa [adj_eq_iff hS, hs] using congrArg transpose (mul_adj hS X)

private theorem adj_sub_one (X : Matrix ι ι ℚ) : adj S (X - 1) = adj S X - 1 :=
  (map_sub (adjHom S) X 1).trans (congrArg (_ - ·) ((adj_eq_iff hS).2 (by simp)))

/-- `X` commutes with `ω^†` if and only if `X^†` commutes with `ω`. -/
private theorem commute_adj : X * adj S Y = adj S Y * X ↔ adj S X * Y = Y * adj S X := by
  have key {X Y} (h : X * adj S Y = adj S Y * X) : adj S X * Y = Y * adj S X := by
    simpa [adj_mul hS, adj_adj hS] using congrArg (adj S) h.symm
  exact ⟨key, fun h => (key h.symm).symm⟩

private theorem both_mul (h : q * q' ≤ q'') (h' : q' * q ≤ q'') : both S q * both S q' ≤ both S q'' :=
  Submodule.mul_le.2 fun _ hX _ hY =>
    ⟨h (Submodule.mul_mem_mul hX.1 hY.1), adj_mul hS _ _ ▸ h' (Submodule.mul_mem_mul hY.2 hX.2)⟩

private theorem natural_mul (h : q * q' ≤ q'') (h' : q' * q ≤ q'') : natural S q * natural S q' ≤ natural S q'' := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  exact ⟨_, both_mul hS h h' (Submodule.mul_mem_mul hX hY), eight_mul X Y⟩

private theorem isLattice_both [q.IsLattice ℚ] : (both S q).IsLattice ℚ := by
  have e : q.comap ((adjHom S).restrictScalars ℤ) = q.map ((adjHom S).restrictScalars ℤ) := by
    ext X
    rw [Submodule.mem_comap]
    exact ⟨fun h => ⟨_, h, adj_adj hS X⟩, fun ⟨Y, h, e⟩ => e ▸ ((adj_adj hS Y).symm ▸ h : adj S (adj S Y) ∈ q)⟩
  have : (q.map ((adjHom S).restrictScalars ℤ)).IsLattice ℚ := isLattice_linearImage (fun X => ⟨_, adj_adj hS X⟩) q
  rw [both_eq, e]
  infer_instance

end Both

omit [DecidableEq ι] in
private theorem bijOn_atoms {B : Set (Matrix ι ι ℚ)} {B'} (h : Set.BijOn eight B B') :
    Set.BijOn eight (atoms B) (atoms B') := by
  have z {p : Matrix ι ι ℚ} : eight p = 0 ↔ p = 0 := map_eq_zero_iff (eightHom ι) eight_injective
  have key {p} (hp : p ∈ B) : eight p ∈ atoms B' ↔ p ∈ atoms B := by
    simp [atoms, hp, ← h.image_eq, z, ← eight_mul, eight_injective.eq_iff]
  refine ⟨fun p hp => (key hp.1).2 hp, eight_injective.injOn, fun P hP => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h.surjOn hP.1
  exact ⟨p, (key hp).1 hP, rfl⟩

variable {W : List (List (Matrix ι ι ℚ))} {q : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ : ℕ}

local notation "Ω" => endStr W
local notation "Ω♮" => endStr (natLists S W)

private theorem forall_natStr {P : Finset _ → Prop} : (∀ A ∈ Ω♮, P A) ↔
    (∀ A ∈ Ω, P (A.image eight)) ∧ (∀ ω, EndStr.IsOp Ω ω → P {eight (adj S ω)}) ∧ ∀ a b, P {unit ι a b} := by
  have image (f : Matrix ι ι ℚ → Matrix (Oct × ι) (Oct × ι) ℚ) (l : List _) :
      (l.map f).toFinset = l.toFinset.image f := by ext; simp
  have split : Ω♮ = _ ++ _ ++ endStr (unitLists ι) := List.map_append.trans (congrArg (· ++ _) List.map_append)
  simp only [split, List.forall_mem_append, mem_unitLists, and_assoc]
  simp only [endStr, List.forall_mem_map, List.mem_filter, ← List.card_toFinset, image]
  refine and_congr_right' (and_congr ⟨fun H ω hω => ?_, fun H l ⟨hl, one⟩ => ?_⟩
    ⟨fun H a b => H _ ⟨a, b, rfl⟩, fun H _ ⟨a, b, e⟩ => e ▸ H a b⟩)
  · obtain ⟨l, hl, e⟩ := List.mem_map.1 hω
    simpa [e] using H l ⟨hl, by simp [e]⟩
  · obtain ⟨ω, e⟩ := Finset.card_eq_one.1 (of_decide_eq_true one)
    simpa [e] using H ω (List.mem_map.2 ⟨l, hl, e⟩)

theorem valid_natStr (h : EndStr.Valid Ω) : EndStr.Valid Ω♮ :=
  forall_natStr.2 ⟨fun A hA => (h A hA).image _, by simp, by simp⟩

theorem forall_isOp_natStr {P : Matrix _ _ ℚ → Prop} : (∀ ω, EndStr.IsOp Ω♮ ω → P ω) ↔
    (∀ ω, EndStr.IsOp Ω ω → P (eight ω)) ∧ (∀ ω, EndStr.IsOp Ω ω → P (eight (adj S ω))) ∧ ∀ a b, P (unit ι a b) := by
  have := forall_natStr (S := S) (W := W) (P := fun A => ∀ ω, A = {ω} → P ω)
  simp only [Finset.singleton_inj, forall_eq'] at this
  refine Iff.trans ⟨fun H A hA ω e => H ω (e.subst (motive := (· ∈ Ω♮)) hA), fun H ω hω => H _ hω ω rfl⟩
    (this.trans (and_congr_left' ⟨fun H ω hω => H _ hω _ (Finset.image_singleton ..), fun H A hA ω e => ?_⟩))
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1
    ((Finset.card_image_of_injective A eight_injective).symm.trans (e ▸ Finset.card_singleton ω))
  rw [Finset.image_singleton, Finset.singleton_inj] at e
  exact e ▸ H x hA

namespace IsHull

variable (h : IsHull S N L Q)
include h

local notation "J" => hull S L N Q
local notation "Ω₀" => endStr (unitLists ι)

/-- Proof of 39.5: `X ↦ X^(8)` maps `𝔢` onto the ring of `Ω^♮`. -/
private theorem rr_natStr : rr (sharp (eight S) J) J Ω♮ = natural S (rr L N Ω) := by
  ext Z
  rw [mem_rr, forall_isOp_natStr, commute_unit_iff, mem_natural]
  constructor
  · rintro ⟨maps, commutes, adj_commutes, X, rfl⟩
    simp only [← eight_mul, eight_injective.eq_iff, commute_adj h.pair.posDef] at commutes adj_commutes
    obtain ⟨maps, adj_maps⟩ := h.endo.1 maps
    exact ⟨X, ⟨⟨maps, commutes⟩, adj_maps, adj_commutes⟩, rfl⟩
  · rintro ⟨X, ⟨⟨maps, commutes⟩, adj_maps, adj_commutes⟩, rfl⟩
    refine ⟨h.endo.2 ⟨maps, adj_maps⟩, ?_, ?_, X, rfl⟩
    · simpa only [← eight_mul, eight_injective.eq_iff] using commutes
    · simpa only [← eight_mul, eight_injective.eq_iff, commute_adj h.pair.posDef] using adj_commutes

theorem rr_eq : rr (sharp (eight S) J) J Ω₀ = natural S (nn L N) := (h.rr_natStr (W := [])).trans (congrArg _ rr_nil)

omit h in
/-- PAPER. Lemma 39.4 (a): the map `X ↦ X^(8)` is an isomorphism of the ring `𝔢 = both S (nn L N)`, of rank `r²`, onto
`𝔯`. -/
theorem ring (h : IsHull S N L Q) :
    Set.BijOn eight (both S (nn L N) : Set (Matrix ι ι ℚ)) (rr (sharp (eight S) J) J Ω₀) ∧
    (∀ X Y : Matrix ι ι ℚ, eight (X + Y) = eight X + eight Y ∧ eight (X * Y) = eight X * eight Y) ∧
    both S (nn L N) * both S (nn L N) ≤ both S (nn L N) ∧ finrank ℤ (both S (nn L N)) = Fintype.card ι ^ 2 := by
  have := h.pair.latL
  have := h.pair.latN
  have := isLattice_both (q := nn L N) h.pair.posDef
  refine ⟨h.rr_eq ▸ eight_injective.injOn.bijOn_image, fun X Y => ⟨map_add (eightHom ι) X Y, eight_mul X Y⟩,
    both_mul h.pair.posDef (nn_mul_nn h.pair.le) (nn_mul_nn h.pair.le), ?_⟩
  rw [← finrank_nn (L := L) (N := N), finrank, finrank, Submodule.IsLattice.rank' ℚ, Submodule.IsLattice.rank' ℚ]

theorem finrank_rr : finrank ℤ (rr (sharp (eight S) J) J Ω₀) = Fintype.card ι ^ 2 := by
  obtain ⟨-, -, -, rank⟩ := h.ring
  rw [h.rr_eq, finrank_natural, rank]

omit h in
/-- PAPER. Lemma 39.4 (b): the map `p ↦ p^(8)` is a bijection of `𝔅(L, N)` onto `𝔅_Ω^♮(J^♯, J)`, under which atoms
correspond to atoms. -/
theorem atoms (h : IsHull S N L Q) : Set.BijOn eight (BB S L N) (BBE (eight S) (sharp (eight S) J) J Ω₀) ∧
    Set.BijOn eight (atoms (BB S L N)) (atoms (BBE (eight S) (sharp (eight S) J) J Ω₀)) := by
  refine (fun H => ⟨H, bijOn_atoms H⟩) ⟨fun p ⟨idem, symm, maps⟩ => ?_, eight_injective.injOn,
    fun P ⟨⟨idem, symm, _⟩, mem⟩ => ?_⟩
  · have self_adj : adj S p = p := (adj_eq_iff h.pair.posDef).2 symm
    have mem : eight p ∈ rr _ _ _ := h.ring.1.mapsTo ⟨maps, self_adj.symm ▸ maps⟩
    exact ⟨⟨by rw [← eight_mul, idem], by rw [← eight_transpose, ← eight_mul, ← eight_mul, symm], mem.1⟩, mem⟩
  · obtain ⟨p, hp, rfl⟩ := h.ring.1.surjOn mem
    refine ⟨p, ⟨eight_injective ?_, eight_injective ?_, hp.1⟩, rfl⟩
    · rw [eight_mul, idem]
    · rw [eight_mul, eight_mul, eight_transpose, symm]

/-- Proof of 39.4 (c): if `X` and `X^†` lie in `𝔠̃_𝔫` and `Z ∈ 𝔢`, then `X Z`, `Z X` and their adjoints lie in `2 𝔫`; so
`X Z` and `Z X` lie in `2 𝔢`. -/
private theorem natural_ctilde_le : natural S (Four.ctilde (nn L N)) ≤ Four.ctilde (natural S (nn L N)) := by
  rintro _ ⟨X, ⟨⟨maps, small⟩, adj_maps, adj_small⟩, rfl⟩
  refine ⟨⟨X, ⟨maps, adj_maps⟩, rfl⟩, ?_⟩
  rintro _ ⟨Z, ⟨hZ, adj_hZ⟩, rfl⟩
  obtain ⟨XZ, ZX⟩ := small Z hZ
  obtain ⟨adj_ZX, adj_XZ⟩ := adj_small _ adj_hZ
  rw [← adj_mul h.pair.posDef] at adj_XZ adj_ZX
  rw [← natural_two]
  exact ⟨⟨_, ⟨XZ, adj_XZ⟩, eight_mul X Z⟩, _, ⟨ZX, adj_ZX⟩, eight_mul Z X⟩

omit h in
/-- PAPER. Lemma 39.4 (c): `dim 𝔯 / 𝔠̃ ≤ 2 k₀ (2 r - k₀)`. -/
theorem border (h : IsHull S N L Q) {r : Submodule ℤ (Matrix (Oct × ι) (Oct × ι) ℚ)} {k₀ : ℕ}
    (hr : r = rr (sharp (eight S) J) J Ω₀) (hk : k₀ = Four.kZero L N) :
    dimTwo r (Four.ctilde r) ≤ 2 * k₀ * (2 * Fintype.card ι - k₀) := by
  have := h.pair.latL
  have := h.pair.latN
  have index := Four.dimTwo_ctilde_nil h.pair
  rw [rr_nil] at index
  rw [hr, hk, h.rr_eq, mul_assoc, ← index]
  exact dimTwo_natural_le Submodule.IsLattice.fg (Four.two_smul_le_ctilde (r := nn L N) (nn_mul_nn h.pair.le))
    h.natural_ctilde_le

end IsHull

private theorem eightGL_injective : Function.Injective (eightGL ι) := fun _ _ e =>
  Units.ext (eight_injective (congrArg Units.val e))

private theorem IsHull.endo_self (h : IsHull S Λ Λ Q) {X : Matrix ι ι ℚ} :
    eight X ∈ nn (hull S Λ Λ Q) (hull S Λ Λ Q) ↔ X ∈ nn Λ Λ ∧ adj S X ∈ nn Λ Λ := by
  rw [← h.endo, h.self]

/-- Proof of 39.5: for an isometry `g` the identity `g ω g⁻¹ = ω` implies `g ω^† g⁻¹ = ω^†`, as `g^† = g⁻¹`. -/
private theorem commute_adj_of_form (hS : S.PosDef) {g ω : Matrix ι ι ℚ} (hg : gᵀ * S * g = S) (h : g * ω = ω * g) :
    g * adj S ω = adj S ω * g := by
  have left := adj_mul_self hS hg
  refine (commute_adj hS).2 ?_
  calc _ = adj S g * (ω * g) * adj S g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 left, Matrix.mul_one]
    _ = _ := by rw [← h, ← Matrix.mul_assoc, left, Matrix.one_mul]

/-- `g^(8)` respects `Ω^♮` if and only if the isometry `g` respects `Ω`. -/
private theorem respects_natStr (hS : S.PosDef) {g : Matrix ι ι ℚ} (hg : gᵀ * S * g = S) :
    Respects (eight g) Ω♮ Ω♮ ↔ Respects g Ω Ω := by
  have images (A : Set (Matrix ι ι ℚ)) : (eight g * ·) '' (eight '' A) = (· * eight g) '' (eight '' A) ↔
      (g * ·) '' A = (· * g) '' A := by
    simp only [← eight_injective.image_injective.eq_iff (a := (g * ·) '' A), Set.image_image, eight_mul]
  simp only [Respects, List.forall₂_same, forall_natStr, Finset.coe_image, images, Finset.coe_singleton,
    Set.image_singleton, Set.singleton_eq_singleton_iff, ← eight_mul, eight_injective.eq_iff]
  refine and_iff_left_of_imp fun H => ⟨fun ω hω => commute_adj_of_form hS hg ?_, commute_unit_iff.2 ⟨g, rfl⟩⟩
  simpa using H _ hω

namespace IsHull

variable (h : IsHull S Λ Λ Q) (hq : IsChain (rr Λ Λ (endStr W)) q j₀)
include h hq

/-- Proof of 39.5: as `(X X')^† = X'^† X^†`, the inclusions that define an admissible chain hold for the `𝔮_j⁺`, and
`𝔮_(j₀)⁺ = 2 𝔢`. -/
private theorem isChain_natural : IsChain (natural S (rr Λ Λ Ω)) (fun j => natural S (q j)) j₀ := by
  have hS := h.pair.posDef
  refine ⟨natural_mono hq.le, fun j hj => natural_mono (hq.anti j hj), by rw [hq.last, natural_two], fun j hj => ?_,
    fun j hj => natural_mul hS (hq.sq j hj) (hq.sq j hj)⟩
  obtain ⟨left, right⟩ := sup_le_iff.1 (hq.ideal j hj)
  exact sup_le (natural_mul hS left right) (natural_mul hS right left)

/-- Proof of 39.5: `𝔮_j⁺ / 𝔮_(j+1)⁺` is a quotient of `𝔮_j⁺ / 2 𝔮_j⁺`, of dimension at most `D`, and embeds into
`(𝔮_j / 𝔮_(j+1))²`. -/
private theorem dimTwo_natural_le_min {j} (hj : j < j₀) : dimTwo (natural S (q j)) (natural S (q (j + 1))) ≤
    min (finrank ℤ (rr Λ Λ Ω)) (2 * dimTwo (q j) (q (j + 1))) := by
  have fg := h.pair.fg_rr («Ω» := Ω)
  have le : q j ≤ rr Λ Λ Ω := (hq.extChain_of_le hj.le ▸ hq.extChain_le j).trans hq.le
  have two : (2 : ℤ) • q j ≤ q (j + 1) :=
    hq.extChain_of_le hj.le ▸ hq.extChain_of_le (j := j + 1) hj ▸ hq.two_smul_extChain_le j
  have quotient := dimTwo_le_finrank (fg_natural (fg.of_le le)) (natural_two.ge.trans (natural_mono two))
    (natural_mono (S := S) (hq.anti j hj))
  exact le_min (quotient.trans (finrank_natural_le fg le)) (dimTwo_natural_le (fg.of_le le) two le_rfl)

/-- Proof of 39.5: for `g ∈ O(Λ; 𝔮₀)` we have `(g - 1)^† = g⁻¹ - 1 ∈ 𝔮₀`; the map `g^(8)` is an isometry, maps `Λ^♮`
onto itself by 39.2 (b) for `g` and `g⁻¹`, and respects `Ω^♮`. -/
private theorem mapsTo_eightGL :
    Set.MapsTo (eightGL ι) (OrthQ S Λ Ω (q 0)) (OrthQ (eight S) (hull S Λ Λ Q) Ω♮ (natural S (q 0))) := fun g hg => by
  have hS := h.pair.posDef
  have ⟨⟨inv_orth, _⟩, inv_sub⟩ : g⁻¹ ∈ OrthQ S Λ Ω (q 0) := (orthQ h.pair Ω hq.isNil.mul_le).inv_mem hg
  obtain ⟨⟨orth, respects⟩, sub⟩ := hg
  have adj_eq {g : GL ι ℚ} (hg : g ∈ Orth S Λ) : adj S g.1 = (g⁻¹).1 :=
    (Units.inv_eq_of_mul_eq_one_left (adj_mul_self hS hg.form)).symm
  have maps {g : GL ι ℚ} (hg : g ∈ Orth S Λ) : eight g.1 ∈ nn (hull S Λ Λ Q) (hull S Λ Λ Q) :=
    h.endo_self.2 ⟨mem_nn_iff_act.2 hg.onto.le, adj_eq hg ▸ mem_nn_iff_act.2 (inv_mem hg).onto.le⟩
  have adj_sub : adj S (g.1 - 1) ∈ q 0 := by rwa [adj_sub_one hS, adj_eq orth]
  have form : (eight g.1)ᵀ * eight S * eight g.1 = eight S := by
    rw [← eight_transpose, ← eight_mul, ← eight_mul, orth.form]
  have onto : act (eight g.1) (hull S Λ Λ Q) = hull S Λ Λ Q :=
    le_antisymm (mem_nn_iff_act.1 (maps orth)) fun y hy => ⟨_, maps inv_orth y hy, (mulVec_mulVec ..).trans
      ((congrArg (· *ᵥ y) (eightGL ι g).mul_inv).trans (one_mulVec y))⟩
  exact ⟨⟨⟨form, onto⟩, (respects_natStr hS orth.form).2 respects⟩, _, ⟨sub, adj_sub⟩, eight_sub_one _⟩

/-- Proof of 39.5, converse: `h = g^(8)` with `g - 1 ∈ 𝔮₀⁺`, so that `g Λ ⊆ Λ`; the map `g` preserves `b`, which
is the first block of `b_8`; hence `det g = ± 1`, so that `g Λ = Λ`; and `g` respects `Ω`. -/
private theorem surjOn_eightGL :
    Set.SurjOn (eightGL ι) (OrthQ S Λ Ω (q 0)) (OrthQ (eight S) (hull S Λ Λ Q) Ω♮ (natural S (q 0))) := by
  rintro G ⟨⟨orth, respects⟩, X, ⟨sub, -⟩, e⟩
  have hS := h.pair.posDef
  obtain ⟨g, rfl⟩ : ∃ g, X = g - 1 := ⟨X + 1, by simp⟩
  replace e : eight g = G.1 := sub_left_injective ((eight_sub_one _).symm.trans e)
  have into : act g Λ ≤ Λ := act_le_iff.2 fun y hy => by simpa [sub_mulVec] using add_mem ((hq.le sub).1 y hy) hy
  have form : gᵀ * S * g = S := by
    simpa only [← e, ← eight_transpose, ← eight_mul, corner_eight] using congrArg corner orth.form
  have onto : act g Λ = Λ := act_eq_of_det h.pair into (abs_det_eq_one h.pair form)
  have left := adj_mul_self hS form
  exact ⟨⟨g, _, mul_eq_one_comm.1 left, left⟩, ⟨⟨⟨form, onto⟩, (respects_natStr hS form).1 (e ▸ respects)⟩, sub⟩,
    Units.ext e⟩

omit h hq in
/-- PAPER. Proposition 39.5. -/
theorem transfer (h : IsHull S Λ Λ Q) (hq : IsChain (rr Λ Λ Ω) q j₀) :
    finrank ℤ (rr (hull S Λ Λ Q) (hull S Λ Λ Q) Ω♮) ≤ finrank ℤ (rr Λ Λ Ω) ∧
    IsChain (rr (hull S Λ Λ Q) (hull S Λ Λ Q) Ω♮) (fun j => natural S (q j)) j₀ ∧
    (∀ j < j₀, dimTwo (natural S (q j)) (natural S (q (j + 1))) ≤
      min (finrank ℤ (rr Λ Λ Ω)) (2 * dimTwo (q j) (q (j + 1)))) ∧
    Set.BijOn (eightGL ι) (OrthQ S Λ Ω (q 0)) (OrthQ (eight S) (hull S Λ Λ Q) Ω♮ (natural S (q 0))) := by
  rw [← congrArg (rr · _ _) h.self, h.rr_natStr]
  exact ⟨finrank_natural_le h.pair.fg_rr le_rfl, h.isChain_natural hq, fun _ => h.dimTwo_natural_le_min hq,
    h.mapsTo_eightGL hq, eightGL_injective.injOn, h.surjOn_eightGL hq⟩

end IsHull

/-- From generators of `O(Λ^♮; 𝔮₀^♮)` to generators of `O(Λ; 𝔮₀)`. -/
theorem allIn_map_corner {H : Set (GL ι ℚ)} {H' : Set (GL (Oct × ι) ℚ)} (h : Set.BijOn (eightGL ι) H H')
    {l : List (Matrix (Oct × ι) (Oct × ι) ℚ)} (hl : AllIn l H') :
    AllIn (l.map corner) H ∧ (Generates l H' → Generates (l.map corner) H) := by
  have key (x) (hx : x ∈ l) : ∃ g ∈ H, eight g.1 = x := by
    obtain ⟨_, hG, rfl⟩ := hl x hx
    obtain ⟨g, hg, rfl⟩ := h.surjOn hG
    exact ⟨g, hg, rfl⟩
  refine ⟨List.forall_mem_map.2 fun x hx => ?_, fun e => eightGL_injective.image_injective ?_⟩
  · obtain ⟨g, hg, rfl⟩ := key x hx
    exact ⟨g, hg, (corner_eight _).symm⟩
  rw [h.image_eq, ← e, ← Subgroup.coe_map, MonoidHom.map_closure]
  congr 2
  refine le_antisymm ?_ fun G hG => ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hg
    obtain ⟨g', -, rfl⟩ := key x hx
    rwa [← corner_eight g'.1, e] at hx
  · obtain ⟨g, -, e⟩ := key _ hG
    exact ⟨g, List.mem_map.2 ⟨_, hG, e ▸ corner_eight _⟩, Units.ext e⟩

end QL.Eight
