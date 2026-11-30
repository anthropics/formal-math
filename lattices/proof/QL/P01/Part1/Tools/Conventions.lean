/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import QLStatement.Base.Routines.Reduce
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import QLStatement.Base.Tasks.Linear
public import QLStatement.Base.Tasks.Quick
import QL.Algo.Lattice.Rat.Poly
import QL.Algo.Lattice.Rat.Chol
import QL.Data.Real.Fun
import QL.LinAlg.Euclid.Numbers
import QL.Data.Matrix.F2
import QL.Algo.Lattice.Routines
import QL.Data.ZModule.Subgroup
import QL.Quantum.GateSets.Elementary
import QL.Close.Short.Quick
public import PaperDetails.Common.Spans

/-! # Definition A.8 and Convention A.9 in the words of the statements -/

public section

namespace QL.Part1

open InnerProductSpace (gramSchmidt)
open Matrix Real

/-! ## The set of gates -/

/-- PAPER. Definition A.8: there is such a set of gates. Universality as printed is `GateSet.universalOn_iff`. -/
theorem exists_elementary : ∃ 𝒢 : GateSet, 𝒢.Elementary := ⟨_, GateSet.elementary_nine⟩

/-! ## Distances and registers -/

/-- PAPER. Convention A.9, Distances and Registers: the basis states `t` of the qubits represent the elements `val t` of
`Z`. In the Hilbert space with the basis `(|z⟩)` the state `ψ` of the qubits is the vector `x`, and `StateNear` bounds
its distance from the vector `y`. -/
theorem stateNear_iff_norm {T Z : Type} {val : T → Z} {ψ : T → ℂ} {x y : lp (fun _ : Z => ℂ) 2} {δ : ℝ}
    (hx : ∀ z, x z = Function.extend val ψ 0 z) : StateNear val ψ y δ ↔ val.Injective ∧ ‖x - y‖ ≤ δ := by
  have total : HasSum (fun z => ‖Function.extend val ψ 0 z - y z‖ ^ 2) (‖x - y‖ ^ 2) := by
    simpa [hx] using lp.hasSum_norm (by simp) (x - y)
  refine and_congr_right' ⟨fun near => ?_, fun near F => ?_⟩
  · have nonneg : 0 ≤ δ := (sqrt_nonneg _).trans (near ∅)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) nonneg two_ne_zero).1
      (total.tsum_eq ▸ total.summable.tsum_le_of_sum_le fun F => (sqrt_le_left nonneg).1 (near F))
  · exact (sqrt_le_iff.2 ⟨norm_nonneg _, sum_le_hasSum F (fun _ _ => by positivity) total⟩).trans near

/-! ## The classical computations take polynomial time on the machine -/

/-- PAPER. Convention A.9, Classical computations: Hermite normal forms, of matrices with independent rows. -/
theorem fp_hermite : FP (ι := Σ r ν, {M : Matrix (Fin r) (Fin ν) ℤ // LinearIndependent ℤ M.row})
    (fun x => (UnaryNumber.mk x.2.1, x.2.2.1)) fun x => (hnfTransform x.2.2.1, hnf x.2.2.1) :=
  have input := Poly.given (x := fun x : Σ r ν, {M : Matrix (Fin r) (Fin ν) ℤ // LinearIndependent ℤ M.row} =>
    (UnaryNumber.mk x.2.1, x.2.2.1))
  have columns := PolyEnum.fin input.fst
  have matrix := input.snd
  Poly.fp (.mk (.hnfTransform columns matrix (·.2.2.2)) (.hnf columns matrix))

/-- PAPER. Section A.1: the basis in Hermite normal form of the lattice that any rows generate. -/
theorem fp_hermiteBasis : FP (ι := Σ r ν, Matrix (Fin r) (Fin ν) ℤ) (fun x => (UnaryNumber.mk x.2.1, x.2.2))
    fun x => hnfBasis (Module.finrank ℤ (rowSpan x.2.2)) (rowSpan x.2.2) :=
  have input := Poly.given (x := fun x : Σ r ν, Matrix (Fin r) (Fin ν) ℤ => (UnaryNumber.mk x.2.1, x.2.2))
  (Poly.rowSpan (.fin input.fst) input.snd).hnfBasis_finrank.fp

/-- PAPER. Section A.1 and Convention A.9: Smith normal forms. -/
theorem fp_smith : ∃ snf : ∀ {r ν}, Matrix (Fin r) (Fin ν) ℤ → Smith.Triple r ν,
    FP (ι := Σ r ν, Matrix (Fin r) (Fin ν) ℤ) (fun x => (UnaryNumber.mk x.2.1, x.2.2)) (fun x => snf x.2.2) ∧
    ∀ r ν A, (smithTask r ν).IsSolution A (snf A) :=
  have input := Poly.given (x := fun x : Σ r ν, Matrix (Fin r) (Fin ν) ℤ => (UnaryNumber.mk x.2.1, x.2.2))
  ⟨smith, (Poly.smith (.fin input.fst) input.snd).fp, fun _ _ => smith_spec⟩

/-- PAPER. Section A.1: duals. The rows of `B` are a basis of the lattice, those of `D` one of its dual. -/
theorem fp_dual : ∃ D : ∀ {k m}, Matrix (Fin m) (Fin m) ℚ → Matrix (Fin k) (Fin m) ℚ → Matrix (Fin k) (Fin m) ℚ,
    FP (ι := Σ k m, {x : Matrix (Fin m) (Fin m) ℚ × Matrix (Fin k) (Fin m) ℚ //
      x.1.PosDef ∧ LinearIndependent ℚ x.2.row}) (·.2.2.1) (fun x => D x.2.2.1.1 x.2.2.1.2) ∧
    ∀ k m (G : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin k) (Fin m) ℚ), G.PosDef → LinearIndependent ℚ B.row →
      LinearIndependent ℚ (D G B).row ∧ ∀ y, y ∈ Submodule.span ℤ (Set.range (D G B).row) ↔
        y ∈ Submodule.span ℚ (Set.range B.row) ∧
          ∀ x ∈ Submodule.span ℤ (Set.range B.row), ∃ z : ℤ, G.bilin y x = z := by
  let Bases := Σ k m, {x : Matrix (Fin m) (Fin m) ℚ × Matrix (Fin k) (Fin m) ℚ //
    x.1.PosDef ∧ LinearIndependent ℚ x.2.row}
  have input := Poly.given (x := fun x : Bases => x.2.2.1)
  have form := input.fst
  have rows := input.snd
  refine ⟨fun G B => RatLat.dualRows G B, Poly.fp (by poly), fun k m G B pos indep => ?_⟩
  have basis : IsBasis B.row (Submodule.span ℤ (Set.range B.row)) ℚ := ⟨indep, rfl⟩
  have dual := LinearMap.BilinForm.isBasis_dualFamily (pos.isInner.posDef indep).isUnit_det basis
  rw [LinearMap.BilinForm.dualFamily_bilin] at dual
  exact ⟨dual.indep, fun y => (SetLike.ext_iff.1 dual.spannedLattice_eq y).trans
    (LinearMap.BilinForm.mem_dualLattice.trans (basis.linearSpan_eq ▸ .rfl))⟩

/-- PAPER. Section A.1: sums and intersections of the lattices that the rows of two matrices generate; `zBasis X` is a
basis of `X`. -/
theorem fp_sum_inter : (FP (ι := Σ k k' m, Matrix (Fin k) (Fin m) ℚ × Matrix (Fin k') (Fin m) ℚ)
      (fun x => (UnaryNumber.mk x.2.2.1, x.2.2.2)) fun x =>
        let X := Submodule.span ℤ (Set.range x.2.2.2.1.row)
        let Y := Submodule.span ℤ (Set.range x.2.2.2.2.row)
        (zBasis (X ⊔ Y), zBasis (X ⊓ Y))) ∧
    ∀ m (X : Submodule ℤ (Fin m → ℚ)), X.FG →
      LinearIndependent ℚ (zBasis X) ∧ Submodule.span ℤ (Set.range (zBasis X)) = X :=
  have input := Poly.given (x := fun x : Σ k k' m, Matrix (Fin k) (Fin m) ℚ × Matrix (Fin k') (Fin m) ℚ =>
    (UnaryNumber.mk x.2.2.1, x.2.2.2))
  have hm := PolyEnum.fin input.fst
  have zero := Poly.pi_zero hm (.const (0 : ℚ))
  have X := Poly.zspan_range zero input.snd.fst.rows
  have Y := Poly.zspan_range zero input.snd.snd.rows
  have fg {k m} (B : Matrix (Fin k) (Fin m) ℚ) := Submodule.fg_span (R := ℤ) (Set.finite_range B.row)
  ⟨((X.zsup Y (fun _ => fg _) fun _ => fg _).zBasis.mk (X.zinf Y (fun _ => fg _) fun _ => fg _).zBasis).fp,
    fun _ _ fg => ⟨(isBasis_zBasis fg).indep, (isBasis_zBasis fg).spannedLattice_eq⟩⟩

/-- PAPER. Section A.1: kernels. The homomorphism `x ↦ x A` maps the lattice that the rows of `B` generate to the
quotient of `ℚ^m'` by the subgroup that the rows of `C` generate; the input is `(B, A, C)`. -/
theorem fp_kernel : FP (ι := Σ k k' m m', Matrix (Fin k) (Fin m) ℚ × Matrix (Fin m) (Fin m') ℚ ×
      Matrix (Fin k') (Fin m') ℚ) (fun x => (UnaryNumber.mk x.2.2.1, UnaryNumber.mk x.2.2.2.1, x.2.2.2.2)) fun x =>
    zBasis (Submodule.span ℤ (Set.range x.2.2.2.2.1.row) ⊓ LinearMap.ker
      ((Submodule.span ℤ (Set.range x.2.2.2.2.2.2.row)).mkQ ∘ₗ x.2.2.2.2.2.1.vecMulLinear.restrictScalars ℤ)) := by
  have input := Poly.given (x := fun x : Σ k k' m m', Matrix (Fin k) (Fin m) ℚ × Matrix (Fin m) (Fin m') ℚ ×
    Matrix (Fin k') (Fin m') ℚ => (UnaryNumber.mk x.2.2.1, UnaryNumber.mk x.2.2.2.1, x.2.2.2.2))
  have hm := PolyEnum.fin input.fst
  have hm' := PolyEnum.fin input.snd.fst
  have X := Poly.zspan_range (.pi_zero hm (.const (0 : ℚ))) input.snd.snd.fst.rows
  have Y := Poly.zspan_range (.pi_zero hm' (.const (0 : ℚ))) input.snd.snd.snd.snd.rows
  have map := input.snd.snd.snd.fst
  refine Poly.fp (.zBasis (.congr (X.zinf_comap Y ?_ (fun _ => Submodule.fg_span (Set.finite_range _))
    fun _ => Submodule.fg_span (Set.finite_range _)) fun _ => by rw [LinearMap.ker_comp, Submodule.ker_mkQ]))
  exact (Poly.const 1).vecMul hm'.weaken .var map.weaken

/-- PAPER. Convention A.9, Classical computations: Gram-Schmidt vectors, by their coordinates. -/
theorem fp_gsVectors : ∃ N : ∀ {m}, Matrix (Fin m) (Fin m) ℚ → Matrix (Fin m) (Fin m) ℚ,
    FP (ι := Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef}) (·.2.1) (fun x => N x.2.1) ∧
    ∀ m (G : Matrix (Fin m) (Fin m) ℚ), G.PosDef → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (v : Fin m → F), gram ℝ v = G.map (↑) → ∀ j, gramSchmidt ℝ v j = ∑ l, (N G j l : ℝ) • v l :=
  have input := Poly.given (x := fun x : Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef} => x.2.1)
  have pos (x : Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef}) := x.2.2
  ⟨fun G => (ldlU G)ᵀ⁻¹, Poly.fp (by poly), fun _ _ _ _ _ _ _ hv j => by
    simpa [← transpose_nonsing_inv] using Euclid.gramSchmidtVector_eq_sum_ldlU_inv hv j⟩

/-- PAPER. Convention A.9, Classical computations: the squared norms and the coefficients of the Gram-Schmidt vectors,
and size reduction. -/
theorem fp_gramSchmidt : FP (ι := Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef}) (·.2.1)
    fun x => (gsSq x.2.1, gsMu x.2.1, sizeRed x.2.1) := by
  have input := Poly.given (x := fun x : Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef} => x.2.1)
  have rank := input.enum_of_matrix
  have ne (x : Σ m, {G : Matrix (Fin m) (Fin m) ℚ // G.PosDef}) i : gsSq x.2.1 i ≠ 0 := (gsSq_pos x.2.2 i).ne'
  exact Poly.fp ((Poly.lam rank (.gsSq input.weaken (ne ·.1) .var)).mk
    ((Poly.lam rank (.lam rank.weaken (.gsMu input.weaken.weaken (ne ·.1.1) Poly.var.weaken .var))).mk
      (by poly)))

/-- PAPER. Convention A.9, Classical computations: remainders. -/
theorem fp_remainder : FP (ι := ℤ × ℤ) id fun x => (x.1 / x.2, x.1 % x.2) :=
  Poly.fp ((Poly.given.fst.int_div Poly.given.snd).mk (Poly.given.fst.int_mod Poly.given.snd))

/-- PAPER. Convention A.9, Classical computations: products and inverses of rational matrices. -/
theorem fp_matrix :
    FP (ι := Σ k l m, Matrix (Fin k) (Fin l) ℚ × Matrix (Fin l) (Fin m) ℚ) (fun x => (UnaryNumber.mk x.2.2.1, x.2.2.2))
      (fun x => x.2.2.2.1 * x.2.2.2.2) ∧
    FP (ι := Σ m, Matrix (Fin m) (Fin m) ℚ) (·.2) fun x => x.2⁻¹ :=
  have two := Poly.given (x := fun x : Σ k l m, Matrix (Fin k) (Fin l) ℚ × Matrix (Fin l) (Fin m) ℚ =>
    (UnaryNumber.mk x.2.2.1, x.2.2.2))
  have one := Poly.given (x := fun x : Σ m, Matrix (Fin m) (Fin m) ℚ => x.2)
  ⟨((Poly.const 1).matrix_mul (.fin two.fst) two.snd.fst two.snd.snd).fp, one.matrix_inv.fp⟩

/-- PAPER. Convention A.9, Classical computations: the same modulo an integer `q`. -/
theorem fp_matrix_mod :
    FP (ι := Σ q k l m, Matrix (Fin k) (Fin l) (ZMod q) × Matrix (Fin l) (Fin m) (ZMod q))
      (fun x => (x.1, UnaryNumber.mk x.2.2.2.1, x.2.2.2.2)) (fun x => x.2.2.2.2.1 * x.2.2.2.2.2) ∧
    FP (ι := Σ q m, Matrix (Fin m) (Fin m) (ZMod q)) (fun x => (x.1, x.2.2)) fun x => x.2.2⁻¹ :=
  have two := Poly.given (x := fun x : Σ q k l m, Matrix (Fin k) (Fin l) (ZMod q) × Matrix (Fin l) (Fin m) (ZMod q) =>
    (x.1, UnaryNumber.mk x.2.2.2.1, x.2.2.2.2))
  have one := Poly.given (x := fun x : Σ q m, Matrix (Fin m) (Fin m) (ZMod q) => (x.1, x.2.2))
  ⟨(two.fst.zmod_one.matrix_mul (.fin two.snd.fst) two.snd.snd.fst two.snd.snd.snd).fp,
    (one.fst.zmod_matrix_inv one.snd).fp⟩

open Echelon in
/-- PAPER. Convention A.9, Classical computations: echelon forms over `𝔽₂`. -/
theorem fp_echelon : ∃ E : ∀ D, List (Fin D → ZMod 2) → List (Fin D → ZMod 2),
    FP (ι := Σ D, List (Fin D → ZMod 2)) (fun x => (UnaryNumber.mk x.1, x.2)) (fun x => E x.1 x.2) ∧
    ∀ D o, (of (E D o).get).IsReducedRowEchelon ∧ LinearIndependent (ZMod 2) (E D o).get ∧
      Submodule.span (ZMod 2) {b | b ∈ E D o} = Submodule.span (ZMod 2) {b | b ∈ o} :=
  have input := Poly.given (x := fun x : Σ D, List (Fin D → ZMod 2) => (UnaryNumber.mk x.1, x.2))
  have length := PolyEnum.un (.fin input.fst)
  have list := input.snd
  ⟨fun D o => orthList D (orthList D o), Poly.fp (by poly), fun _ _ => ⟨(isReducedList_orthList _).echelon,
    (isReducedList_orthList _).linearIndependent, span_orthList.trans (by rw [span_orthList, Submodule.perp_perp])⟩⟩

/-- PAPER. Convention A.9, Classical computations: approximations of `exp` (the argument counts in unary; else the value
is too long), of `sin`, of square roots and of angles. -/
theorem quick_approximations : (∃ _ : ∀ x : ℚ, HasApp (exp x), QuickApp (fun x : ℚ => exp x) id (⌈·⌉₊)) ∧
    (∃ _ : ∀ x : ℚ, HasApp (sin x), QuickApp (fun x : ℚ => sin x) id) ∧
    (∃ _ : ∀ x : ℚ, HasApp √x, QuickApp (fun x : ℚ => √x) id) ∧
    (∃ _ : ∀ x : ℚ, HasApp (arcsin x), QuickApp (fun x : ℚ => arcsin x) id) ∧
    ∃ _ : ∀ x : ℚ, HasApp (arccos x), QuickApp (fun x : ℚ => arccos x) id :=
  ⟨⟨_, .of_rule fun _ φ bound hx => .expRat hx <|
      bound.bd.of_le fun i => Nat.ceil_le.2 (mod_cast Nat.le_ceil (φ i))⟩,
    ⟨_, .of_rule fun _ _ _ hx => (PolyA.ratCast hx).sin⟩, ⟨_, .of_rule fun _ _ _ hx => .sqrtRat hx⟩,
    ⟨_, .of_rule fun _ _ _ hx => (PolyA.ratCast hx).arcsin⟩, ⟨_, .of_rule fun _ _ _ hx => (PolyA.ratCast hx).arccos⟩⟩

/-- PAPER. Convention A.9, Classical computations: comparisons of rational numbers and tests of integrality. -/
theorem fp_compare : FP (ι := ℚ × ℚ) id fun x => (decide (x.1 < x.2), decide (x.1 = x.2), decide (x.1.den = 1)) := by
  have input := Poly.given (x := (id : ℚ × ℚ → _))
  have first : Poly (.given id) fun x : ℚ × ℚ => x.1 := input.fst
  have second : Poly (.given id) fun x : ℚ × ℚ => x.2 := input.snd
  exact Poly.fp (by poly)

/-- PAPER. Convention A.9, Classical computations: lexicographic sorting of bit strings. -/
theorem fp_sort : ∃ sort : List (List Bool) → List (List Bool), FP id sort ∧
    ∀ l, (sort l).Perm l ∧ (sort l).Pairwise (· ≤ ·) :=
  have input : Poly (.given id) fun l : List (List Bool) => l := .given
  ⟨List.insertionSort (· ≤ ·), Poly.fp (by poly [Poly.bits_le]),
    fun _ => ⟨List.perm_insertionSort .., List.pairwise_insertionSort ..⟩⟩

end QL.Part1
