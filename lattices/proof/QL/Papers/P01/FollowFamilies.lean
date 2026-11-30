/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowForms
import QL.P01.Square.Root

/-! # Families of forms, chains and numbers of the constructions in the words of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Approx
open scoped MatrixOrder

variable {k δ D : ℕ} {U : LatData (EN k) (Fin δ)} {sb : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ} {ν : Shape δ}

/-! ## Tables -/

variable (U sb D) in
/-- The entries at the shapes with at most `D` columns. -/
@[expose] def table (C : Family (EN k) δ) : (kit U sb).Tab D := fun ν => C ν.1

open Classical in
/-- The table as a family. -/
noncomputable def familyOf (C : (kit U sb).Tab D) : Family (EN k) δ := fun ν =>
  if h : ∃ shape : Antitone ν, Shape.cols ⟨ν, shape⟩ ≤ D then C ⟨⟨ν, h.1⟩, mem_upTo.2 h.2⟩ else ⟨0, 0, 0⟩

theorem familyOf_apply (C : (kit U sb).Tab D) (h : ν.cols ≤ D) : familyOf C ν = C ⟨ν, mem_upTo.2 h⟩ :=
  dite_eq_left ⟨ν.antitone, h⟩

theorem table_familyOf (C : (kit U sb).Tab D) : table D U sb (familyOf C) = C :=
  funext fun ν => familyOf_apply C (mem_upTo.1 ν.2)

theorem table_update (C : Family (EN k) δ) (ν : Shape δ) (c : MForm (EN k) (SST ν)) :
    table D U sb (Function.update C ν c) = (table D U sb C).set ν c := by
  funext ⟨μ, _⟩
  by_cases same : ν = μ
  · subst same
    exact (Function.update_self ..).trans (.symm (dite_eq_left rfl))
  · exact (Function.update_of_ne (fun e => same (DFunLike.coe_injective e).symm) ..).trans (.symm (dite_eq_right same))

theorem get_table (C : Family (EN k) δ) (h0 : ν ≠ 0) (h : ν.cols ≤ D) : (table D U sb C).get ν = C ν :=
  Kit.Tab.get_eq _ h0 h

/-- The factors, with their shapes as vectors. -/
abbrev onVectors (l : List (Σ μ, (kit U sb).Form μ)) : List (Σ μ : Fin δ → ℕ, Triple (EN k) μ) :=
  l.map fun f => ⟨f.1, f.2⟩

theorem factor_eq (C : Family (EN k) δ) (h : ν.cols ≤ D) : factor C ν = onVectors ((table D U sb C).factor ν) := by
  unfold factor Kit.Tab.factor
  by_cases zero : ν = 0
  · rw [ite_eq_left zero]
    exact ite_eq_left (zero ▸ rfl)
  · rw [ite_eq_right zero, get_table C zero h]
    exact ite_eq_right fun e => zero (DFunLike.coe_injective e)

theorem factors_eq (O C : Family (EN k) δ) (h : ν.cols ≤ D) :
    factors O C ν = onVectors ((table D U sb O).factors (table D U sb C) ν) := by
  have first : factor C (reduced ν) = _ := factor_eq (U := U) (sb := sb) C (ν.cols_reduced_le.trans h)
  unfold factors Kit.Tab.factors
  rw [first]
  split_ifs with red
  · rw [red.reduced_eq, factor, ite_eq_left (by rw [show columnCount ν δ = 0 from red, zero_smul]), List.append_nil]
  · have pos : 0 < δ := Nat.pos_of_ne_zero fun e => red (by subst e; rfl)
    exact (congrArg _ (factor_eq (ν := ν.mult δ • ω δ δ) O
      ((cols_smul_ω pos le_rfl _).trans_le ((ν.mult_le_cols δ).trans h)))).trans List.map_append.symm

/-- The product is the one that the library computes. -/
theorem isProduct_iff_eq {l : List (Σ μ, (kit U sb).Form μ)} (e : Kit.shape l = ν) {c : MForm (EN k) (SST ν)} :
    IsProduct (ν := ν) (onVectors l) c ↔ c = (kit U sb).product ν l :=
  isProduct_iff.trans ⟨fun h => (product_eq U h).symm, fun h => h ▸ (product_spec U e).1⟩

theorem isReducedShape_iff {l : ℕ} : IsReducedShape l ν ↔ ν.IsReduced ∧ ν.cols = l := and_iff_right ν.antitone

theorem side_sub {g j : ℕ} (α : EvenPartition δ g j) : α.side (g - ·) = lamMinus g α.toShape :=
  .symm (coe_sum ..)

theorem side_add {g j : ℕ} (α : EvenPartition δ g j) : α.side (g + ·) = lamPlus g α.toShape :=
  .symm (coe_sum ..)

section Ascent

variable (O C G : Family (EN k) δ) {g i : ℕ} (h0 : 0 < g) (hg : g < δ) (hD : 2 * (i + 1) ≤ D)
include h0 hg hD

private theorem next_eq {n : ℕ} (hn : n ≤ 2) : factor G ((2 * i) • fundamentalWeight δ g) ++ factors O C (n • ω δ g :) =
    onVectors ((table D U sb G).factor ((2 * i) • ω δ g) ++ (table D U sb O).factors (table D U sb C) (n • ω δ g)) :=
  (congrArg₂ _ (factor_eq (ν := (2 * i) • ω δ g) G (by rw [cols_smul_ω h0 hg.le]; omega))
    (factors_eq O C (by rw [cols_smul_ω h0 hg.le]; omega))).trans List.map_append.symm

theorem odd_iff {c : MForm (EN k) (SST ((2 * i + 1) • ω δ g))} :
    IsProduct (ν := (2 * (i + 1) - 1) • fundamentalWeight δ g)
    (factor G ((2 * (i + 1) - 2) • fundamentalWeight δ g) ++ factors O C (fundamentalWeight δ g)) c ↔
    c = (kit U sb).product _ ((table D U sb G).factor ((2 * i) • ω δ g) ++
      (table D U sb O).factors (table D U sb C) (ω δ g)) := by
  have same := next_eq (U := U) (sb := sb) O C G h0 hg hD one_le_two
  rw [one_smul] at same
  exact (iff_of_eq (congrArg (IsProduct · c) same)).trans (isProduct_iff_eq
    ((congrArg _ (by rw [one_smul])).trans (Kit.Tab.shape_next _ _ _ g i 1)))

theorem even_iff {c : MForm (EN k) (SST ((2 * (i + 1)) • ω δ g))} :
    IsProduct (ν := (2 * (i + 1)) • fundamentalWeight δ g)
    (factor G ((2 * (i + 1) - 2) • fundamentalWeight δ g) ++ factors O C (2 • fundamentalWeight δ g)) c ↔
    c = (kit U sb).product _ ((table D U sb G).factor ((2 * i) • ω δ g) ++
      (table D U sb O).factors (table D U sb C) (2 • ω δ g)) :=
  (iff_of_eq (congrArg (IsProduct · c) (next_eq O C G h0 hg hD le_rfl))).trans
    (isProduct_iff_eq (Kit.Tab.shape_next _ _ _ g i 2))

theorem piece_eq (α : EvenPartition δ g (i + 1)) :
    let row := factor G ((2 * (i + 1) - α.columns) • fundamentalWeight δ g)
    row ++ row ++ factors O C (α.side (g - ·)) ++ factors O C (α.side (g + ·)) =
      onVectors ((table D U sb O).piece (table D U sb C) (table D U sb G) g (2 * (i + 1)) α.toShape) := by
  have mem := (mem_Pset.1 (partitions δ g (i + 1) α).2).1
  have cols_le : α.toShape.cols ≤ D := (mem_Aset.1 mem).1.trans hD
  have row := factor_eq (U := U) (sb := sb) (D := D) (ν := (2 * (i + 1) - α.toShape.cols) • ω δ g) G
    (by rw [cols_smul_ω h0 hg.le]; omega)
  simp only [side_sub, side_add, Kit.Tab.piece, onVectors, List.map_append]
  exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ row row) (factors_eq O C ((cols_lamMinus_le _).trans cols_le)))
    (factors_eq O C ((cols_lamPlus h0 hg mem).trans_le cols_le))

end Ascent

theorem rows_eq (G : Family (EN k) δ) (h : ν.cols ≤ D) :
    ((List.range' 1 δ).flatMap fun g => factor G (columnCount ν g • fundamentalWeight δ g)) =
      onVectors ((table D U sb G).rows ν) := by
  rw [onVectors, List.map_flatMap]
  refine List.flatMap_congr fun g mem => factor_eq (ν := ν.mult g • ω δ g) G ?_
  obtain ⟨pos, lt⟩ := List.mem_range'_1.1 mem
  exact (cols_smul_ω pos (by omega) _).trans_le ((ν.mult_le_cols g).trans h)

/-- The forms that are given to the square-root step. -/
theorem given_eq (O C C' : Family (EN k) δ) (h : 2 * ν.cols ≤ D) (α : DominantTableau ν ν)
    {c : Triple (EN k) α.shape} :
    IsProduct (factors O (if ν.cols < extendByZero (reduced α.shape) 0 then C' else C) α.shape) c ↔
      c = ((table D U sb O).rootIn (table D U sb C) (table D U sb C') ν).2
        ⟨_, shape_mem_rootShapes ⟨α.1, α.2⟩⟩ := by
  let μ := Path.shape (⟨α.1, α.2⟩ : Path ν ν)
  have le : μ.cols ≤ D := (QL.Square.cols_shape_le _).trans h
  change IsProduct (factors O (if ν.cols < μ.reduced.cols then C' else C) μ) c ↔ c = (kit U sb).product μ
    ((table D U sb O).factors (if ν.cols < μ.reduced.cols then table D U sb C' else table D U sb C) μ)
  rw [factors_eq (U := U) (sb := sb) O _ le, ← apply_ite (table D U sb)]
  exact isProduct_iff_eq (Kit.shape_factors ..)

/-! ## Chains -/

theorem polygonOf_map {W : List (Span k δ)} (bot : ⊥ ∈ chainOf U.lat.saturatedCut W)
    (top : ⊤ ∈ chainOf U.lat.saturatedCut W) :
    polygonOf U.lat {Y | Y ∈ W.map U.lat.saturatedCut} = U.lat.polygonOf (chainOf U.lat.saturatedCut W) :=
  (congrArg _ (Set.ext fun _ : U.lat.Saturated => List.mem_map.trans (by simp [chainOf]))).trans (polygonOf_coe bot top)

theorem map_adjoin (Y : Span k δ) (W : List (Span k δ)) : ((kit U sb).adjoin Y W).map U.lat.saturatedCut =
    (W.map U.lat.saturatedCut).orderedInsert (moduleRank ·.1 ≤ moduleRank ·.1) (U.lat.saturatedCut Y) := by
  refine List.map_orderedInsert _ _ _ _ _ (fun _ _ => ?_) fun _ _ => ?_ <;>
    simp only [HermitianLattice.rk_saturatedCut] <;> rfl

theorem map_ends : (ends U).map U.lat.saturatedCut = [⊥, ⊤] :=
  congrArg₂ (fun a b => [a, b]) HermitianLattice.saturatedCut_bot HermitianLattice.saturatedCut_top

theorem Codes.chain_iff {x} (codes : Codes U x) {W : List (Span k δ)} {chain} :
    List.Forall₂ (fun Y rows => IsHNFBasis (thetaBasis k) x U.lat rows ∧
      submoduleOfRows (thetaBasis k) x U.lat rows = Y) (W.map U.lat.saturatedCut) chain ↔ chain = W.map U.written := by
  simp only [List.forall₂_map_left_iff, codes.written_iff]
  exact (List.forall₂_map_left_iff (R := fun a b => b = a)).symm.trans
    ⟨fun h => (List.forall₂_eq_eq_eq ▸ h.flip :), fun e => e ▸ List.forall₂_same.2 fun _ _ => rfl⟩

/-- A form on `L_(ω₁)`, read on `U`. -/
theorem onLattice_iff (hδ : 0 < δ) {φ : Matrix (SST (ω δ 1)) (SST (ω δ 1)) (EN k)} {F : Matrix (Fin δ) (Fin δ) (EN k)} :
    (∀ (Q Q' : SemistandardTableau (fundamentalWeight δ 1)) a b, column Q.1 0 = {a} → column Q'.1 0 = {b} →
      F a b = φ Q Q') ↔ F = φ.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm := by
  have pos : 0 < extendByZero (fundamentalWeight δ 1) 0 := (cols_ω one_pos hδ).ge
  have box (a : Fin δ) : column (ν := fundamentalWeight δ 1) ((SST.oneEquiv hδ).symm a).1 0 = {a} := dite_eq_left pos
  refine ⟨fun h => Matrix.ext fun a b => h _ _ a b (box a) (box b), ?_⟩
  rintro rfl Q Q' a b ha hb
  obtain ⟨a', rfl⟩ := (SST.oneEquiv hδ).symm.surjective Q
  obtain ⟨b', rfl⟩ := (SST.oneEquiv hδ).symm.surjective Q'
  rw [box, Finset.singleton_inj] at ha hb
  rw [ha, hb, submatrix_apply]

/-! ## The form of (Square root) -/

private theorem atMost_iff {v : Place (EN k)} {F G : Matrix (SST ν) (SST ν) ℝ} {F' G' : Matrix (Tab ν) (Tab ν) ℝ}
    (hF : F.IsSymm) (hG : G.IsSymm) (left : ∀ z, quad F' (yM ν ℝ *ᵥ z) = quad F z)
    (right : ∀ z, quad G' (yM ν ℝ *ᵥ z) = quad G z) : (weylLattice ν U.lat).IsAtMostAt v F' G' ↔ F ≤ G := by
  rw [le_iff_quad hF hG]
  refine ⟨fun h z => (left z).ge.trans
      ((h _ ((fiber_weylLattice (U := U.lat) v).ge (yMat_mulVec_mem z))).trans_eq (right z)),
    fun h y hy => ?_⟩
  rw [← yMat_mulVec_coord ((fiber_weylLattice (U := U.lat) v).le hy)]
  exact (left _).trans_le ((h _).trans_eq (right _).symm)

theorem isBalanced_iff {c : MForm (EN k) (SST ν)} (maj : (U.weylN ν).IsMajorized c) :
    IsBalanced (thetaBasis k) U.lat (writeForm (ν := ν) (thetaBasis k) c) ↔ IsRootForm U c := by
  have forms : (writeForm (ν := ν) (thetaBasis k) c).1.map (thetaBasis k).equivFun.symm = c.φ := map_coord_map _
  have metric : (writeForm (ν := ν) (thetaBasis k) c).2.1.map (thetaBasis k).equivFun.symm = c.G := map_coord_map _
  have read (v : Place (EN k)) (ψ : Matrix (SST ν) (SST ν) (EN k)) (a : ℝ) (z) :
      quad (a • (onTableaux (ν := ν) ψ).map v) (yM ν ℝ *ᵥ z) = quad (a • ψ.map v) z := by
    rw [map_smul, map_smul, onTableaux_map (ν := ν) v ψ]
    exact congrArg (a • ·) ((dot_extend (p := Word.Semistandard) _ _ _).trans
      (congrArg (fun y => y ⬝ᵥ ψ.map v *ᵥ y) (funext (yMat_mulVec_apply z))))
  have gram (v : Place (EN k)) (a : ℝ) (z) : quad (a • (weylLattice ν U.lat).metric.gram v) (yM ν ℝ *ᵥ z) =
      quad (a • (ssForm ν U.T).map v) z := by
    rw [map_smul, map_smul, show (ssForm ν U.T).map v = _ from U.weylN_T_map ν v]
    exact congrArg _ (form_pull ..).symm
  have T (v : Place (EN k)) (a : ℝ) : (a • (ssForm ν U.T).map v).IsSymm := ((U.weyl ν).pos.isSymm.map v).smul a
  have G (v : Place (EN k)) : (c.G.map v).IsSymm := maj.pos.isSymm.map v
  have F (v : Place (EN k)) : ((dimV ν : ℝ) • c.φ.map v).IsSymm := (maj.integral.symm.map v).smul _
  have place (v : Place (EN k)) : (let L := weylLattice ν U.lat
      let F := (onTableaux (ν := ν) c.φ).map v; let G := (onTableaux (ν := ν) c.G).map v
      let sT := (c.s : ℝ) • L.metric.gram v
      L.IsAtMostAt v G sT ∧ L.IsAtMostAt v sT G ∧
        L.IsAtMostAt v ((3 / 10 : ℝ) • sT) ((L.rank : ℝ) • F) ∧ L.IsAtMostAt v ((L.rank : ℝ) • F) sT) ↔
      c.G.map v = ((c.s : EN k) • ssForm ν U.T).map v ∧
        (((3 / 10 * c.s : ℚ) : EN k) • ssForm ν U.T).map v ≤ ((dimV ν : EN k) • c.φ).map v ∧
        ((dimV ν : EN k) • c.φ).map v ≤ ((c.s : EN k) • ssForm ν U.T).map v := by
    simp only [rk_weylLattice, smul_smul, Matrix.map_smul_ringHom, map_natCast, map_ratCast]
    have whole (z) : quad ((onTableaux (ν := ν) c.G).map v) (yM ν ℝ *ᵥ z) = quad (c.G.map v) z := by
      simpa only [one_smul] using read v c.G 1 z
    push_cast
    exact and_assoc.symm.trans (and_congr ((and_congr (atMost_iff (G v) (T v _) whole (gram v _))
      (atMost_iff (T v _) (G v) (gram v _) whole)).trans le_antisymm_iff.symm) (and_congr
        (atMost_iff (T v _) (F v) (gram v _) (read v _ _)) (atMost_iff (F v) (T v _) (read v _ _) (gram v _))))
  unfold IsBalanced
  rw [forms, metric]
  refine ⟨?_, fun h => ⟨_, isWeylModule_iff.2 (isWeyl ν _), fun v =>
    (place v).2 ⟨congrArg (·.map v) h.G_eq, h.lower v, h.upper v⟩⟩⟩
  rintro ⟨L, weyl, h⟩
  obtain rfl := isWeyl_iff.1 ((isWeylModule_iff (L := L)).1 weyl)
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  exact ⟨Matrix.map_injective v.injective ((place v).1 (h v)).1, fun v => ((place v).1 (h v)).2.1,
    fun v => ((place v).1 (h v)).2.2⟩

/-! ## Numbers -/

theorem log_roundingFactor_eq : log (roundingFactor (2 ^ k : ℕ)) = theta0 (2 ^ k) := by
  simp [roundingFactor, theta0, Theta0, sq, mul_assoc]

theorem isSquareRoot_iff {Ω : ℝ} {c : MForm (EN k) (SST ν)} :
    IsSquareRoot (thetaBasis k) U.lat Ω (writeForm (ν := ν) (thetaBasis k) c) ↔ Square.IsRoot U (2 ^ k) Ω c := by
  have bound : Ω / 2 + log (roundingFactor (2 ^ k : ℕ)) + 6 * δ ^ 2 * log (1 + extendByZero ν 0) =
      Ω / 2 + theta0 (2 ^ k) + Boot.zErr Const.Cz δ ν.cols := by
    rw [log_roundingFactor_eq]
    exact congrArg (fun z : ℕ => Ω / 2 + theta0 (2 ^ k) + z * δ ^ 2 * log (1 + ν.cols)) Const.values.1.symm
  refine ⟨fun ⟨maj, balanced, le⟩ => ?_, fun h => ⟨majorized_iff.2 h.majorized,
    (isBalanced_iff h.majorized).2 ⟨h.G_eq, h.lower, h.upper⟩, h.log_le.trans_eq bound.symm⟩⟩
  have form := (isBalanced_iff (majorized_iff.1 maj)).1 balanced
  exact ⟨majorized_iff.1 maj, form.G_eq, form.lower, form.upper, le.trans_eq bound⟩

theorem weightedSum_excess : weightedSum ν (fun g => g * (δ - g)) = ν.f := by
  rw [Shape.f, eval_eq]
  exact Finset.sum_congr rfl fun g hg => by rw [tg, Nat.cast_mul, Nat.cast_sub (Finset.mem_Icc.1 hg).2]; rfl

theorem EvenPartition.isWeight_iff {g j : ℕ} {α : EvenPartition δ g j} {w : ℝ} : α.IsWeight w ↔
    ∃ ε : ℚ, Near ε (epsBound δ g (2 * j) α.toShape) ∧ w = wOf δ g j (fun _ => ε) α.toShape := by
  refine exists_congr fun ε => and_congr near_iff ?_
  unfold wOf eStar tg
  rw [apply_ite ((↑) : ℚ → ℝ)]
  push_cast
  rfl

variable (δ) in
/-- The numbers `w_α` of the library. -/
@[expose] noncomputable def weight (g j : ℕ) (α : EvenPartition δ g j) : ℝ :=
  wOf δ g j (fun α => Square.epsNear δ g (2 * j) α) α.toShape

theorem isWeight_weight (two : 2 ≤ δ) {g j : ℕ} (α : EvenPartition δ g j) : α.IsWeight (weight δ g j α) :=
  have ⟨mem, ne, _⟩ := mem_Pset.1 (partitions δ g j α).2
  EvenPartition.isWeight_iff.2 ⟨Square.epsNear δ g (2 * j) α.toShape,
    Square.isEps_epsNear two ((cols_pos.2 ne).trans_le (mem_Aset.1 mem).1) _ mem, by unfold weight wOf; rfl⟩

/-- The least power of two that is at least `B`. -/
noncomputable def least (B : ℝ) : ℚ := 2 ^ ⌈logb 2 B⌉

theorem least_spec {B : ℝ} (pos : 0 < B) : Near (least B) B ∧ ∀ {y : ℚ}, Near y B → least B ≤ y := by
  have power (n : ℤ) : B ≤ 2 ^ n ↔ ⌈logb 2 B⌉ ≤ n := by
    rw [Int.ceil_le, logb_le_iff_le_rpow one_lt_two pos, rpow_intCast]
  have half : 2 ^ (⌈logb 2 B⌉ - 1) < B := not_le.1 (mt (power _).1 (by omega))
  rw [zpow_sub_one₀ two_ne_zero] at half
  refine ⟨⟨⟨_, by rw [least]; push_cast; rfl⟩, by simpa [least] using (power _).2 le_rfl, ?_⟩, ?_⟩
  · rw [least]
    push_cast
    linarith
  · rintro y ⟨⟨n, e⟩, le, -⟩
    have := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) ((power n).1 (e ▸ le))
    rw [← e] at this
    exact (Rat.cast_le (K := ℝ)).1 (by simpa [least] using this)

end QL.P01
