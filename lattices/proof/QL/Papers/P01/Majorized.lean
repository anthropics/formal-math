/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Weyl
public import QL.P01.Maps.Text
import QL.LinAlg.Positive.Sup

/-! # Majorized forms and the partitions `𝒫_j` of `PaperDetails.P01` in the words of the library -/

public section

namespace QL.P01

open NumberField Matrix Real Shape

variable {k δ : ℕ} {ν : Shape δ}

section Forms

variable {E : Type} [Field E] [NumberField E] (φ : Matrix (SST ν) (SST ν) E)

/-- `onTableaux`, with the types of the library. -/
private noncomputable def filled : Matrix (Tab ν) (Tab ν) E := onTableaux (ν := ν) φ

omit [NumberField E] in
private theorem filled_eq : filled φ = ((ssCoord ν).map Int.cast)ᵀ * φ * (ssCoord ν).map (Int.cast : ℤ → E) := by
  ext A B
  have entry (Q : SST ν) (A : Tab ν) : (ssCoord ν).map (Int.cast : ℤ → E) Q A = if Q.1 = A then 1 else 0 := by
    simp [ssCoord]
  simp only [mul_apply, transpose_apply, entry, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  by_cases both : Word.Semistandard A ∧ Word.Semistandard B
  · rw [Finset.sum_eq_single ⟨B, both.2⟩ (fun Q _ ne => ite_eq_right fun e => ne (Subtype.ext e)) (by simp),
      ite_eq_left rfl, Finset.sum_eq_single ⟨A, both.1⟩ (fun Q _ ne => ite_eq_right fun e => ne (Subtype.ext e))
        (by simp), ite_eq_left rfl]
    exact dite_eq_left both
  · exact (dite_eq_right both).trans (Finset.sum_eq_zero fun Q _ => ite_eq_right_iff.2 fun (right : Q.1 = B) =>
      Finset.sum_eq_zero fun Q' _ => ite_eq_right fun (left : Q'.1 = A) => both ⟨left ▸ Q'.2, right ▸ Q.2⟩).symm

omit [NumberField E] in
private theorem pull_filled : (yM ν E)ᵀ * filled φ * yM ν E = φ := by
  have inverse : (ssCoord ν).map (Int.cast : ℤ → E) * yM ν E = 1 := by
    simp only [yM, ← Int.coe_castRingHom, ← Matrix.map_mul, ssCoord_mul_yMat,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [filled_eq, Matrix.mul_assoc, Matrix.mul_assoc, inverse, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul,
    inverse, transpose_one, Matrix.one_mul]

private theorem integral_filled [IsTotallyReal E] (U : LatData E (Fin δ)) :
    (weylLattice ν U.lat).IsIntegralForm (filled φ) ↔ (weylFull ν U.lat).IsIntegralForm φ := by
  refine ⟨fun h => pull_filled φ ▸ h.pull yMat_injective fun _ => id, fun h => ?_⟩
  have spans := range_yMat_eq ν U.lat
  refine ⟨filled_eq φ ▸ ?_, fun x hx y hy => ?_, fun v x hx ne => ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.symm.eq, Matrix.mul_assoc]
  · obtain ⟨x, rfl⟩ := spans.ge (Submodule.subset_span hx)
    obtain ⟨y, rfl⟩ := spans.ge (Submodule.subset_span hy)
    simpa only [mulVecLin_apply, ← form_pull, pull_filled] using h.val x hx y hy
  · have reached : (weylLattice ν U.lat).fiber v ≤ LinearMap.range ((yM ν E).map v).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := spans.ge (Submodule.subset_span hx)
      exact ⟨_, (atPlace_mulVec v _ y).symm⟩
    obtain ⟨y, rfl⟩ := reached hx
    rw [mulVecLin_apply, ← form_pull, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, pull_filled]
    exact h.pos v y ((HermitianLattice.fiber_eq_top _ v).ge trivial) fun e => ne (by simp [e])

private theorem integral_iff [IsTotallyReal E] (U : LatData E (Fin δ)) :
    (∃ L, IsWeylModule ν U.lat L ∧ L.IsIntegralForm (onTableaux (ν := ν) φ)) ↔ (U.weyl ν).lat.IsIntegralForm φ := by
  rw [U.lat_weyl, ← integral_filled]
  refine ⟨fun ⟨L, weyl, integral⟩ => ?_, fun h => ⟨weylLattice ν U.lat, isWeylModule_iff.2 (isWeyl ν _), h⟩⟩
  obtain rfl := isWeyl_iff.1 ((isWeylModule_iff (L := L)).1 weyl)
  exact integral

end Forms

/-- The triple that is written. -/
@[expose] noncomputable def readTriple (f : WrittenTriple (2 ^ k) ν) : MForm (EN k) (SST ν) :=
  readForm (thetaBasis k) f

/-- How a triple is written. -/
@[expose] noncomputable def writeTriple (c : MForm (EN k) (SST ν)) : WrittenTriple (2 ^ k) ν :=
  writeForm (ν := ν) (thetaBasis k) c

theorem read_writeTriple (c : MForm (EN k) (SST ν)) : readTriple (writeTriple c) = c := by
  ext <;> first | rfl | exact (thetaBasis k).equivFun.symm_apply_apply _

theorem write_readTriple (f : WrittenTriple (2 ^ k) ν) : writeTriple (readTriple f) = f :=
  Prod.ext (Matrix.ext fun _ _ => (thetaBasis k).equivFun.apply_symm_apply _)
    (Prod.ext (Matrix.ext fun _ _ => (thetaBasis k).equivFun.apply_symm_apply _) rfl)

private theorem enc_map {α β γ : Type} [Enc α] [Enc β] (l : List γ) (f : γ → α) (g : γ → β)
    (same : ∀ x, enc (f x) = enc (g x)) : enc (l.map f) = enc (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l tail => exact congrArg₂ BinaryTree.cons (same x) tail

private theorem enc_coord {ι : Type} [Enumeration ι] [Enc ι] (M : Matrix ι ι (EN k)) : enc (M.map coord) = enc M :=
  enc_map _ _ _ fun _ => congrArg₂ BinaryTree.cons rfl (enc_map _ _ _ fun _ => rfl)

theorem enc_writeTriple (c : MForm (EN k) (SST ν)) : enc (writeTriple c) = enc c :=
  congrArg₂ BinaryTree.cons (enc_coord c.φ) (congrArg₂ BinaryTree.cons (enc_coord c.G) rfl)

theorem enc_readTriple (f : WrittenTriple (2 ^ k) ν) : enc (readTriple f) = enc f := by
  rw [← enc_writeTriple, write_readTriple]

private theorem trace_congr {ι : Type} (a b : Fintype ι) (c d : DecidableEq ι) (G φ : Matrix ι ι ℝ) :
    (letI := a; letI := c; (G⁻¹ * φ).trace) = (letI := b; letI := d; (G⁻¹ * φ).trace) := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim c d
  rfl

private theorem herm_congr {ι : Type} (a b : Fintype ι) (G : Matrix ι ι ℝ) (p : ι → ℂ) :
    (letI := a; hermitianProduct G p) = (letI := b; hermitianProduct G p) := by
  cases Subsingleton.elim a b
  rfl

theorem isMajorized_iff (U : LatData (EN k) (Fin δ)) (f : WrittenTriple (2 ^ k) ν) :
    IsMajorized (thetaBasis k) U.lat f ↔ (U.weylN ν).IsMajorized (readTriple f) := by
  refine ⟨fun ⟨integral, pos, places⟩ => ⟨⟨fun v => (places v).1, pos,
    fun v => (trace_congr ..).trans_le (places v).2.1, fun v => supForm_le (mod_cast pos.le) ?_⟩,
      (integral_iff _ U).1 integral⟩, fun h => ⟨(integral_iff _ U).2 h.integral, h.s_pos, fun v =>
        ⟨h.pos v, (trace_congr ..).trans_le (h.trace_le v), fun p flag => (herm_congr ..).trans_le
          ((le_supForm ((U.weylN ν).compact v) _ ⟨p, flag, rfl⟩).trans (h.sup_le v))⟩⟩⟩
  rintro _ ⟨p, flag, rfl⟩
  exact (herm_congr ..).trans_le ((places v).2.2 p flag)

variable {g j : ℕ}

/-- The partition as a shape. -/
@[expose] def EvenPartition.toShape (α : EvenPartition δ g j) : Shape δ := ⟨fun a => α.1 a, fun _ _ le => α.2.1 le⟩

theorem toShape_mem_iff {f : Fin δ → Fin (2 * j + 1)} (h : Antitone fun a => (f a).1) :
    (⟨_, h⟩ : Shape δ) ∈ Pset δ g j ↔
      (∀ a : Fin δ, min g (δ - g) ≤ a → f a = 0) ∧ f ≠ 0 ∧ Even (∑ a, (f a).1) := by
  have columns : (⟨_, h⟩ : Shape δ).cols ≤ 2 * j :=
    Shape.mem_list.1 (List.mem_filterMap.2 ⟨f, Enumeration.complete _, dite_eq_left h⟩)
  have rows : (⟨_, h⟩ : Shape δ).row (min g (δ - g)) = 0 ↔ ∀ a : Fin δ, min g (δ - g) ≤ a → f a = 0 := by
    unfold Shape.row extendByZero
    split_ifs with inside
    · exact ⟨fun zero a le => Fin.ext (Nat.le_zero.1 ((h (a := ⟨_, inside⟩) le).trans_eq zero)),
        fun all => congrArg Fin.val (all ⟨_, inside⟩ le_rfl)⟩
    · exact iff_of_true rfl fun a le => absurd (le.trans_lt a.2) inside
  have zero : (⟨_, h⟩ : Shape δ) = 0 ↔ f = 0 :=
    ⟨fun e => funext fun a => Fin.ext (congrArg (· a) e), fun e => by subst e; rfl⟩
  rw [mem_Pset, mem_Aset, rows, Ne, zero, and_iff_right columns]
  rfl

/-- The two forms of `𝒫_j`. -/
@[expose] noncomputable def partitions (δ g j : ℕ) : EvenPartition δ g j ≃ Pset δ g j where
  toFun α := ⟨α.toShape, (toShape_mem_iff _).2 α.2.2⟩
  invFun α :=
    let f (a : Fin δ) : Fin (2 * j + 1) :=
      ⟨α.1 a, Nat.lt_succ_of_le ((α.1.le_cols a).trans (mem_Aset.1 (mem_Pset.1 α.2).1).1)⟩
    ⟨f, fun _ _ le => α.1.antitone le, (toShape_mem_iff (f := f) α.1.antitone).1 α.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem map_partitions : (Enumeration.list : List (EvenPartition δ g j)).map (partitions δ g j) = Enumeration.list := by
  simp only [Enumeration.list, Shape.list, List.map_filterMap, List.filterMap_filterMap]
  refine List.filterMap_congr fun f _ => ?_
  by_cases antitone : Antitone fun a => (f a).1
  · rw [dite_eq_left antitone, Option.bind_some]
    by_cases mem : (⟨_, antitone⟩ : Shape δ) ∈ Pset δ g j
    · rw [dite_eq_left mem, dite_eq_left ⟨fun _ _ le => antitone le, (toShape_mem_iff antitone).1 mem⟩]
      rfl
    · rw [dite_eq_right mem, dite_eq_right fun h => mem ((toShape_mem_iff antitone).2 h.2)]
      rfl
  · rw [dite_eq_right antitone, dite_eq_right fun h => antitone fun _ _ le => h.1 le]
    rfl

theorem shape_eq (hg : g < δ) :
    (EvenPartition.shape : EvenPartition δ g j → _) = fun α => ⇑(nuOf g (2 * j) α.toShape) := by
  ext α a
  have rows := row_nuOf hg (mem_Pset.1 (partitions δ g j α).2).1 a
  rw [Shape.row, extendByZero, dite_eq_left a.2, ← mul_assoc] at rows
  exact rows.symm

/-- A family of forms on the `L_ν(α)` has the same string in both forms. -/
theorem enc_family (forms : ∀ α : EvenPartition δ g j, WrittenTriple (2 ^ k) (nuOf g (2 * j) α.toShape)) :
    enc (fun α : Pset δ g j => readTriple (ν := nuOf g (2 * j) α.1) (forms ((partitions δ g j).symm α))) =
      enc forms := by
  let entry (α : Pset δ g j) : Σ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1)) :=
    ⟨α, readTriple (forms ((partitions δ g j).symm α))⟩
  change enc (Enumeration.list.map entry) = _
  rw [← map_partitions, List.map_map]
  exact enc_map _ _ _ fun α => congrArg₂ BinaryTree.cons (enc_map _ _ _ fun _ => rfl) (enc_readTriple (forms α))

end QL.P01
