/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Geometry.Codes
import QL.P01.Pair.Integral
public import QL.P01.Pair.Signed
public import QLStatement.P01.Applications
import QL.LinAlg.Integer.Codes
import QL.LinAlg.Field.Perp

/-! # Isometries of Construction A lattices of codes with trivial hull (proof of Corollary 42.6 (a), Steps 1 to 3) -/

public section

namespace QL.Codes

open Matrix Pair
open scoped Pointwise

variable {q m : ℕ}

/-- `Y = (L ∩ q L^♯) / q`. -/
abbrev hullLat {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℕ) (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) :
    Submodule ℤ (ι → ℚ) := hullOf q L ((q : ℤ) • sharp S L)

/-- `Y/qY` is the direct sum of `L/qY` and `qL^♯/qY`. (The intersection of `L` and `qL^♯` is `qY` by definition.) -/
@[expose] def Splits {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℕ) (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) :
    Prop :=
  L ⊔ (q : ℤ) • sharp S L = hullLat q S L

/-- The classes modulo `q` of the integer vectors of `L`. -/
@[expose] def codeOf (q : ℕ) (L : Submodule ℤ (Fin m → ℚ)) : Code q m where
  carrier := {x | ∃ z : Fin m → ℤ, ratV z ∈ L ∧ x = fun i => (z i : ZMod q)}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, map_add ratV z w ▸ L.add_mem hz hw, by ext; simp⟩
  zero_mem' := by exact ⟨0, by simp, by ext; simp⟩
  neg_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, by convert L.neg_mem hz using 1; ext; simp [ratV], by ext; simp⟩

/-- `P` is the matrix of the projection onto `C` along `C^⊥`. -/
structure IsProj (C : Code q m) (P : Matrix (Fin m) (Fin m) (ZMod q)) : Prop where
  fix : ∀ x ∈ C, P *ᵥ x = x
  kill : ∀ y ∈ dualCode C, P *ᵥ y = 0

/-- The permutation `Ŝ (i, a) = (σ i, a_i a)` of `I`. -/
@[expose] def hat (σ : Equiv.Perm (Fin m)) (a : Fin m → Fin 2) : Equiv.Perm (Signed m) :=
  .prodShear σ fun i => .addLeft (a i)

variable {C C' : Code q m} {P P' : Matrix (Fin m) (Fin m) (ZMod q)}

/-! ## Construction A lattices in `ℚ^m` -/

theorem mem_latA {y} : y ∈ latA C ↔ ∃ z : Fin m → ℤ, (fun i => (z i : ZMod q)) ∈ C ∧ ratV z = y := Iff.rfl

theorem ratV_mem_latA {z : Fin m → ℤ} : ratV z ∈ latA C ↔ (fun i => (z i : ZMod q)) ∈ C :=
  ratV_mem_ratL

private theorem single_mem_latA (i : Fin m) : Pi.single i (q : ℚ) ∈ latA C :=
  ⟨_, single_mem_preimage C i, by ext; simp [Pi.single_apply]⟩

/-- PAPER. The two forms of the lattice of Definition 42.5: `consA C` is the image of `latA C` in `ℝ^m`. -/
theorem coe_consA : (consA C : Set (EuclideanSpace ℝ (Fin m))) =
    (fun x : Fin m → ℚ => WithLp.toLp 2 fun i => (x i : ℝ)) '' latA C := by
  rw [consA, latA, Submodule.map_coe, Submodule.map_coe, Set.image_image]
  exact Set.image_congr fun z _ => by ext; simp

theorem latA_top : latA (⊤ : Code q m) = ℤ^m := ratL_top

theorem latA_bot : latA (⊥ : Code q m) = (q : ℤ) • ℤ^m := by
  have mem_bot (z : Fin m → ℤ) : (fun i => (z i : ZMod q)) ∈ (⊥ : Code q m) ↔ ∀ i, (q : ℤ) ∣ z i := by
    simp [funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  ext y
  simp only [mem_latA, mem_bot, Submodule.mem_smul_pointwise_iff_exists, mem_integerVectors_iff_ratV]
  constructor
  · rintro ⟨z, multiple, rfl⟩
    choose w hw using multiple
    exact ⟨ratV w, ⟨w, rfl⟩, by ext; simp [hw, ratV]⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨(q : ℤ) • w, by simp, by ext; simp [ratV]⟩

private theorem latA_inf : latA (C ⊓ C') = latA C ⊓ latA C' := ratL_inf (P := preimage C) (Q := preimage C')

private theorem latA_sup : latA (C ⊔ C') = latA C ⊔ latA C' := by
  have preimage_sup : preimage (C ⊔ C') = preimage C ⊔ preimage C' := by
    refine Submodule.toAddSubgroup_injective ?_
    rw [Submodule.sup_toAddSubgroup]
    exact (C.comap_sup_eq ((Int.castAddHom (ZMod q)).compLeft (Fin m)) C' ZMod.intCast_surjective.comp_left).symm
  rw [latA, preimage_sup, Submodule.map_sup, latA, latA]

theorem codeOf_latA : codeOf q (latA C) = C := by
  ext x
  refine ⟨fun ⟨z, h, e⟩ => e ▸ ratV_mem_latA.1 h, fun h => ?_⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective.comp_left x
  exact ⟨z, ⟨z, h, rfl⟩, rfl⟩

/-- A lattice between `qℤ^m` and `ℤ^m` is the Construction A lattice of its code. -/
private theorem latA_codeOf {X : Submodule ℤ (Fin m → ℚ)} (lower : latA (⊥ : Code q m) ≤ X)
    (upper : X ≤ ℤ^m) :
    latA (codeOf q X) = X := by
  refine le_antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨z, ⟨w, hw, congruent⟩, rfl⟩ := mem_latA.1 hy
    have diff_mem : ratV (z - w) ∈ X := lower (ratV_mem_latA.2 (by ext i; simp [congrFun congruent i]))
    convert add_mem hw diff_mem using 1
    ext
    simp [ratV]
  · obtain ⟨z, rfl⟩ := mem_integerVectors_iff_ratV.1 (upper hy)
    exact ⟨z, ⟨z, hy, rfl⟩, rfl⟩

private theorem act_latA_le {M : Matrix (Fin m) (Fin m) ℤ} :
    act (M.map Int.cast) (latA C) ≤ latA C' ↔ ∀ x ∈ C, M.map Int.cast *ᵥ x ∈ C' := by
  have image_mem (z : Fin m → ℤ) :
      ratM M *ᵥ ratV z ∈ latA C' ↔ M.map Int.cast *ᵥ (fun i => (z i : ZMod q)) ∈ C' := by
    rw [← castVec_mulVec, ratV_mem_latA]
    congr! with i
    simp [mulVec, dotProduct]
  rw [act_le_iff]
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective.comp_left x
    exact (image_mem z).1 (h _ ⟨z, hx, rfl⟩)
  · rintro h _ ⟨z, hz, rfl⟩
    exact (image_mem z).2 (h _ hz)

/-! ## Step 1: reduction to rotations of `ℤ^m` -/

section Rotations

variable {ι ι' : Type} [Fintype ι] {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ} {L : Submodule ℤ (ι → ℚ)}
  {L' : Submodule ℤ (ι' → ℚ)}

theorem act_smul (φ : Matrix ι' ι ℚ) (c : ℤ) (X) : act φ (c • X) = c • act φ X :=
  Submodule.map_pointwise_smul ..

variable [DecidableEq ι] [Fintype ι']

private theorem act_injective {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1) :
    Function.Injective (act φ) :=
  Function.LeftInverse.injective (g := act ψ) fun X => by rw [← act_mul, e, act_one]

omit [DecidableEq ι] in
/-- PAPER. Proof of Corollary 42.6 (a), last clause of Step 1: `L/qY` and `qL^♯/qY` are orthogonal for the form with
values in `ℤ/q`. In an orthonormal basis of `Y` they are `C` and `C^⊥` (`exists_code`, `smul_sharp_latA`). -/
theorem pair_mem_of_mem_smul_sharp {x y} (hx : x ∈ L) (hy : y ∈ (q : ℤ) • sharp S L) :
    ∃ n : ℤ, S.bilin y x = q * n := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hy
  refine (mem_sharp.1 hz x hx).imp fun n e => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ, LinearMap.map_smul₂, e, Int.cast_natCast, smul_eq_mul]

/-- An isometry `L → L'` maps `Y` onto `Y'`, and `Splits` holds for `L` if and only if it holds for `L'`. -/
theorem isIsometry_hullLat [DecidableEq ι'] (hS : S.PosDef) [L'.IsLattice ℚ] {φ} (hφ : IsIsometry S L S' L' φ) :
    IsIsometry S (hullLat q S L) S' (hullLat q S' L') φ ∧ (Splits q S L ↔ Splits q S' L') := by
  obtain ⟨ψ, left_inv, -⟩ := hφ.exists_inv hS
  have injective : Function.Injective (φ.mulVecLin.restrictScalars ℤ) :=
    Function.LeftInverse.injective (g := (ψ *ᵥ ·)) fun x => by simp [left_inv]
  have onto_dual : act φ ((q : ℤ) • sharp S L) = (q : ℤ) • sharp S' L' := by rw [act_smul, (hφ.sharp hS).onto]
  have onto_hull : act φ (hullLat q S L) = hullLat q S' L' :=
    calc act φ (hullLat q S L) = act (φ * (1 / q : ℚ) • 1) (L ⊓ (q : ℤ) • sharp S L) := (act_mul ..).symm
      _ = act ((1 / q : ℚ) • 1) (act φ (L ⊓ (q : ℤ) • sharp S L)) := by simp [← act_mul]
      _ = act ((1 / q : ℚ) • 1) (act φ L ⊓ act φ ((q : ℤ) • sharp S L)) :=
        congrArg _ (Submodule.map_inf _ injective)
      _ = hullLat q S' L' := by rw [hφ.onto, onto_dual, hullLat, hullOf]
  have onto_sum : act φ (L ⊔ (q : ℤ) • sharp S L) = L' ⊔ (q : ℤ) • sharp S' L' := by
    rw [← onto_dual, ← hφ.onto]
    exact Submodule.map_sup ..
  exact ⟨⟨hφ.form, onto_hull⟩, by rw [Splits, Splits, ← onto_hull, ← onto_sum, (act_injective left_inv).eq_iff]⟩

variable [NeZero q]

private theorem act_inv_smul (X : Submodule ℤ (ι → ℚ)) : act ((1 / q : ℚ) • 1) ((q : ℤ) • X) = X := by
  have smul_eq_act : (q : ℤ) • X = act ((q : ℚ) • 1) X := by
    ext
    simp [mem_act, Submodule.mem_smul_pointwise_iff_exists, Nat.cast_smul_eq_nsmul]
  rw [smul_eq_act, ← act_mul]
  simp [smul_smul, NeZero.ne q]

private theorem smul_hullLat : (q : ℤ) • hullLat q S L = L ⊓ (q : ℤ) • sharp S L := by
  rw [hullLat, hullOf, ← act_smul, act_inv_smul]

instance : (latA C).IsLattice ℚ := by
  refine ⟨(IsNoetherian.noetherian _).map _, eq_top_iff.2 ?_⟩
  refine (Pi.basisFun ℚ (Fin m)).span_eq.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  refine (Submodule.smul_mem_iff _ (NeZero.natCast_ne q ℚ)).1 ?_
  refine Submodule.subset_span (Set.mem_of_eq_of_mem ?_ (single_mem_latA (C := C) i))
  simp [← Pi.single_smul]

/-- `y ∈ L₀^♯` if and only if `qy ∈ ℤ^m` and the class of `qy` lies in `C^⊥`. -/
private theorem mem_sharp_latA {y} : y ∈ sharp 1 (latA C) ↔ (q : ℤ) • y ∈ latA (dualCode C) := by
  rw [mem_sharp, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ]
  simp only [bilin_apply, one_mulVec]
  exact Set.forall_mem_image.trans integral_iff

/-- `q L₀^♯ = C^⊥ + qℤ^m`. -/
theorem smul_sharp_latA : (q : ℤ) • sharp 1 (latA C) = latA (dualCode C) := by
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_sharp_latA.1 hx
  · intro hy
    have cancel : (q : ℤ) • (q : ℚ)⁻¹ • y = y := by
      ext
      simp [NeZero.ne q]
    exact ⟨_, mem_sharp_latA.2 (cancel.symm ▸ hy), cancel⟩

/-- `L₀ ∩ q L₀^♯ = qℤ^m` and `(ℤ/q)^m = C ⊕ C^⊥`. -/
theorem hullLat_latA (h : hull C = ⊥) : hullLat q 1 (latA C) = ℤ^m ∧ Splits q 1 (latA C) := by
  have inter_eq : latA C ⊓ (q : ℤ) • sharp 1 (latA C) = (q : ℤ) • ℤ^m := by
    rw [smul_sharp_latA, ← latA_inf, ← hull, h, latA_bot]
  have hull_eq : hullLat q 1 (latA C) = ℤ^m := by rw [hullLat, hullOf, inter_eq, act_inv_smul]
  refine ⟨hull_eq, ?_⟩
  rw [Splits, hull_eq, smul_sharp_latA, ← latA_sup, (isCompl_dualCode C h).sup_eq_top, latA_top]

/-- Proof of Corollary 42.6 (a), end of Step 1: `Y` is a rotation of `ℤ^m` with `qY ⊆ L ⊆ Y`, and `Y/qY` is the direct
sum of `L/qY` and `qL^♯/qY`. -/
theorem rotation (h : hull C = ⊥) [L.IsLattice ℚ] {φ} (hφ : IsIsometry 1 (latA C) S L φ) :
    IsIsometry 1 ℤ^m S (hullLat q S L) φ ∧ (q : ℤ) • hullLat q S L ≤ L ∧ L ≤ hullLat q S L ∧
      Splits q S L := by
  obtain ⟨isometry, splits_iff⟩ := isIsometry_hullLat (q := q) .one hφ
  obtain ⟨hull_eq, splits_std⟩ := hullLat_latA h
  have splits : Splits q S L := splits_iff.1 splits_std
  exact ⟨hull_eq ▸ isometry, smul_hullLat.trans_le inf_le_left, le_sup_left.trans_eq splits, splits⟩

/-- Conversely, in an orthonormal basis of `Y` such a lattice is the Construction A lattice of a code with trivial
hull. -/
theorem exists_code [L.IsLattice ℚ] (h : Splits q S L) {B}
    (hB : IsIsometry 1 ℤ^m S (hullLat q S L) B) :
    ∃ C : Code q m, hull C = ⊥ ∧ IsIsometry 1 (latA C) S L B := by
  have le_hull : L ≤ hullLat q S L := le_sup_left.trans_eq h
  have : (hullLat q S L).IsLattice ℚ := .of_le_of_isLattice_of_fg ℚ le_hull <|
    hB.onto ▸ (Submodule.IsLattice.fg (A := ℚ)).map _
  obtain ⟨ψ, left_inv, right_inv⟩ := hB.exists_inv .one
  set X := act ψ L
  have isometry : IsIsometry 1 X S L B := ⟨hB.form, by rw [← act_mul, right_inv, act_one]⟩
  have hull_eq : hullLat q 1 X = ℤ^m :=
    act_injective left_inv ((isIsometry_hullLat .one isometry).1.onto.trans hB.onto.symm)
  have inter_eq : latA (⊥ : Code q m) = X ⊓ (q : ℤ) • sharp 1 X := by rw [latA_bot, ← hull_eq, smul_hullLat]
  have le_std : X ≤ ℤ^m := (Submodule.map_mono le_hull).trans_eq (hB.inv left_inv right_inv).onto
  have lat_eq : latA (codeOf q X) = X := latA_codeOf (inter_eq.trans_le inf_le_left) le_std
  refine ⟨codeOf q X, ?_, lat_eq.symm ▸ isometry⟩
  rw [← codeOf_latA (C := hull _), hull, latA_inf, ← smul_sharp_latA, lat_eq, ← inter_eq, codeOf_latA]

end Rotations

/-! ## Step 2: signed permutations -/

theorem IsProj.mulVec_add (hP : IsProj C P) {c d} (hc : c ∈ C) (hd : d ∈ dualCode C) : P *ᵥ (c + d) = c := by
  rw [Matrix.mulVec_add, hP.fix c hc, hP.kill d hd, add_zero]

private theorem isIsometry_signedMat {σ a} (h : ∀ x ∈ C, signedMat _ σ a *ᵥ x ∈ C')
    (h' : ∀ x ∈ C', (signedMat _ σ a)ᵀ *ᵥ x ∈ C) : IsIsometry 1 (latA C) 1 (latA C') (signedMat ℚ σ a) := by
  have orthogonal : (signedMat ℚ σ a)ᵀ * signedMat ℚ σ a = 1 := transpose_mul_signedMat ℚ σ a
  rw [← map_signedMat] at h h' orthogonal ⊢
  refine ⟨by rwa [Matrix.mul_one], le_antisymm (act_latA_le.2 h) ?_⟩
  rw [← act_one (latA C'), ← mul_eq_one_comm.1 orthogonal, act_mul]
  exact Submodule.map_mono (act_latA_le (M := _ᵀ).2 h')

section
variable [NeZero q]

theorem exists_add (h : hull C = ⊥) (x) : ∃ c ∈ C, ∃ d ∈ dualCode C, c + d = x :=
  AddSubgroup.mem_sup.1 ((isCompl_dualCode C h).sup_eq_top.ge trivial)

theorem exists_isProj (h : hull C = ⊥) : ∃! P, IsProj C P := by
  have compl : IsCompl (C.toZModSubmodule q) ((dualCode C).toZModSubmodule q) :=
    (AddSubgroup.toZModSubmodule q).isCompl (isCompl_dualCode C h)
  refine existsUnique_of_exists_of_unique ⟨LinearMap.toMatrix' (Submodule.projection _ _ compl), fun x hx => ?_,
    fun x hx => ?_⟩ fun P P' hP hP' => ext_iff_mulVec.2 fun x => ?_
  · rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_of_mem_left compl hx]
  · rw [LinearMap.toMatrix'_mulVec, (Submodule.projection_apply_eq_zero_iff compl).2 hx]
  · obtain ⟨c, hc, d, hd, rfl⟩ := exists_add h x
    rw [hP.mulVec_add hc hd, hP'.mulVec_add hc hd]

/-- Proof of Corollary 42.6 (a), Step 2: `P` is symmetric, as the two summands are orthogonal. -/
theorem IsProj.isSymm (h : hull C = ⊥) (hP : IsProj C P) : P.IsSymm := by
  have symmetric (x y) : x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
    obtain ⟨c, hc, d, hd, rfl⟩ := exists_add h x
    obtain ⟨c', hc', d', hd', rfl⟩ := exists_add h y
    calc (c + d) ⬝ᵥ P *ᵥ (c' + d') = c ⬝ᵥ c' + c' ⬝ᵥ d := by
          rw [hP.mulVec_add hc' hd', add_dotProduct, dotProduct_comm d]
      _ = c' ⬝ᵥ c + c ⬝ᵥ d' := by
          rw [Submodule.mem_perp.1 hd c' hc', Submodule.mem_perp.1 hd' c hc, dotProduct_comm]
      _ = (c' + d') ⬝ᵥ P *ᵥ (c + d) := by rw [hP.mulVec_add hc hd, add_dotProduct, dotProduct_comm d']
  exact .ext fun i j => by simpa using symmetric (Pi.single j 1) (Pi.single i 1)

theorem isIsometry_latA_iff (h : hull C = ⊥) (h' : hull C' = ⊥) (hP : IsProj C P) (hP' : IsProj C' P')
    {A : Matrix (Fin m) (Fin m) ℚ} : IsIsometry 1 (latA C) 1 (latA C') A ↔
      ∃ σ a, A = signedMat ℚ σ a ∧ signedMat _ σ a * P * (signedMat _ σ a)ᵀ = P' := by
  have image_mem {C : Code q m} {P} (h : hull C = ⊥) (hP : IsProj C P) (x) : P *ᵥ x ∈ C := by
    obtain ⟨c, hc, d, hd, rfl⟩ := exists_add h x
    rwa [hP.mulVec_add hc hd]
  constructor
  · intro hA
    obtain ⟨σ, a, rfl⟩ := isIsometry_std_iff.1 ((hullLat_latA h').1 ▸ (rotation h hA).1)
    have maps_code : act (signedMat ℚ σ a) (latA C) ≤ latA C' := hA.onto.le
    have maps_dual : act (signedMat ℚ σ a) (latA (dualCode C)) ≤ latA (dualCode C') := by
      rw [← smul_sharp_latA, ← smul_sharp_latA, act_smul, (hA.sharp .one).onto]
    rw [← map_signedMat, act_latA_le, map_signedMat] at maps_code maps_dual
    have intertwines : signedMat _ σ a * P = P' * signedMat _ σ a := ext_iff_mulVec.2 fun x => by
      obtain ⟨c, hc, d, hd, rfl⟩ := exists_add h x
      rw [← mulVec_mulVec, ← mulVec_mulVec, hP.mulVec_add hc hd, mulVec_add,
        hP'.mulVec_add (maps_code c hc) (maps_dual d hd)]
    refine ⟨σ, a, rfl, ?_⟩
    rw [intertwines, Matrix.mul_assoc, mul_eq_one_comm.1 (transpose_mul_signedMat (ZMod q) σ a), mul_one]
  · rintro ⟨σ, a, rfl, conj⟩
    set T := signedMat (ZMod q) σ a
    have orthogonal : Tᵀ * T = 1 := transpose_mul_signedMat (ZMod q) σ a
    have intertwines : T * P = P' * T := by rw [← conj, Matrix.mul_assoc _ Tᵀ, orthogonal, mul_one]
    have transposed : Tᵀ * P' = P * Tᵀ := by
      rw [← hP.isSymm h, ← hP'.isSymm h', ← transpose_mul, ← transpose_mul, intertwines]
    refine isIsometry_signedMat (fun x hx => ?_) fun x hx => ?_
    · rw [← hP.fix x hx, mulVec_mulVec, intertwines, ← mulVec_mulVec]
      exact image_mem h' hP' _
    · rw [← hP'.fix x hx, mulVec_mulVec, transposed, ← mulVec_mulVec]
      exact image_mem h hP _

end

/-! ## Step 3: reduction to string isomorphism -/

private theorem hat_apply (σ : Equiv.Perm (Fin m)) (a) (x) : hat σ a x = (σ x.1, a x.1 + x.2) := rfl

/-- The `Ŝ` are the permutations of `I` that permute the pairs `{(i, 1), (i, -1)}`. -/
theorem exists_eq_hat_iff {τ : Equiv.Perm (Signed m)} :
    (∃ σ a, τ = hat σ a) ↔ ∀ x y, (τ x).1 = (τ y).1 ↔ x.1 = y.1 := by
  refine ⟨by rintro ⟨σ, a, rfl⟩; simp [hat_apply], fun pairs => ?_⟩
  have injective : Function.Injective fun i => (τ (i, 0)).1 := fun i j => (pairs _ _).1
  refine ⟨.ofBijective _ injective.bijective_of_finite, fun i => (τ (i, 0)).2, Equiv.ext fun ⟨i, s⟩ => ?_⟩
  have same_pair : (τ (i, s)).1 = (τ (i, 0)).1 := (pairs _ _).2 rfl
  have same_sign_iff : (τ (i, s)).2 = (τ (i, 0)).2 ↔ s = 0 := by
    simpa [Prod.ext_iff (x := τ _), same_pair] using τ.apply_eq_iff_eq (x := (i, s)) (y := (i, 0))
  have signs : ∀ s u v : Fin 2, (u = v ↔ s = 0) → u = v + s := by decide
  exact Prod.ext same_pair (signs _ _ _ same_sign_iff)

theorem conj_eq_iff {σ a} : signedMat _ σ a * P * (signedMat _ σ a)ᵀ = P' ↔
    ∀ x y, string P' (hat σ a x) (hat σ a y) = string P x y := by
  have entry (i j) : (signedMat (ZMod q) σ a * P * (signedMat (ZMod q) σ a)ᵀ) (σ i) (σ j) =
      (-1) ^ (a i : ℕ) * (-1) ^ (a j : ℕ) * P i j := by
    simp [signedMat, mul_apply, mul_right_comm]
  have cancel (i j) (c : ZMod q) :
      (-1) ^ (a i : ℕ) * (-1) ^ (a j : ℕ) * ((-1) ^ (a i : ℕ) * (-1) ^ (a j : ℕ) * c) = c := by
    rw [← pow_add, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  constructor
  · rintro rfl ⟨i, s⟩ ⟨j, t⟩
    have sign_add (u v : Fin 2) : (-1 : ZMod q) ^ ((u + v : Fin 2) : ℕ) = (-1) ^ (u : ℕ) * (-1) ^ (v : ℕ) := by
      fin_cases u <;> fin_cases v <;> simp
    simp only [string, hat_apply, entry, sign_add, σ.apply_eq_iff_eq]
    refine if_congr (and_congr_right fun h => by simp [h]) rfl (congrArg _ ?_)
    linear_combination (-1) ^ (s : ℕ) * (-1) ^ (t : ℕ) * cancel i j (P i j)
  · intro h
    ext k l
    obtain ⟨i, rfl⟩ := σ.surjective k
    obtain ⟨j, rfl⟩ := σ.surjective l
    have value : (-1) ^ (a i : ℕ) * (-1) ^ (a j : ℕ) * P' (σ i) (σ j) = P i j := by
      simpa +contextual [string, hat_apply] using h (i, 0) (j, 0)
    rw [entry, ← value, cancel]

/-- Both strings take the value `*` exactly at the elements `((i, a), (i, -a))`. -/
theorem exists_eq_hat {τ : Equiv.Perm (Signed m)} (h : ∀ x y, string P' (τ x) (τ y) = string P x y) :
    ∃ σ a, τ = hat σ a := by
  refine exists_eq_hat_iff.2 fun x y => ?_
  have star_iff : (τ x).1 = (τ y).1 ∧ (τ x).2 ≠ (τ y).2 ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
    simpa [string] using congrArg (· = none) (h x y)
  have eq_iff : (τ x).1 = (τ y).1 ∧ (τ x).2 = (τ y).2 ↔ x.1 = y.1 ∧ x.2 = y.2 := by
    simpa only [Prod.ext_iff] using τ.apply_eq_iff_eq (x := x) (y := y)
  tauto

end QL.Codes
