/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Classes
public import QLStatement.P01.Lemmas.States.Prep
import QL.P01.Pair.Signs
import QL.P01.Pair.Prepare.Store
import QL.P01.Sieve.Group.Prep
import QL.P01.Part1.Intro.Stabilizer
import QL.Close.Short.FP

/-! # Sentences of the running text of Sections 33 and 34 -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

open Sieve Classical in
/-- PAPER. Section 33, first paragraph: the class state of Definition 3.4 is that of Definition 33.5 for `L = J^♯`,
`Ω = ∅` and the quotient map `J^♯ → J^♯ / 2^κ J`; `enc` writes the classes down as Section 3 does. -/
theorem classVector_eq {r ν κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (s sStar : ℝ) :
    let ψ := quot (dualLat G) ((2 : ℤ) ^ κ • ℤ^r)
    ∃ enc : Pair.Label _ r ν → _, (∀ p, enc (label (ratM G) [] ψ p) = classString G κ p) ∧
      Set.InjOn enc {l | l.grams = []} ∧ classVector G κ s sStar ν = Pair.classState (ratM G) [] s sStar ψ enc := by
  intro ψ
  have same {y y' : dualLat G} : level hG κ y = level hG κ y' ↔ ψ y = ψ y' := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨fun zero => (kernel_level hG).le (mem_kernel.2 ⟨_, zero⟩),
      fun mem => (mem_kernel.1 ((kernel_level hG).ge mem)).2⟩
  let enc (l : Pair.Label (Pair.Cls (dualLat G) ((2 : ℤ) ^ κ • ℤ^r)) r ν) : Option (Str r ν) :=
    some (fun i => (level hG κ (l.cls i).out).rep, l.gram, [], l.hnf)
  have written (p) : enc (label (ratM G) [] ψ p) = classString G κ p := by
    simp only [enc, classString, label, classRep_coords hG, same.2 (Quotient.out_eq _)]
  refine ⟨enc, written, fun l hl l' hl' equal => ?_, ?_⟩
  · simp only [enc, Option.some.injEq, Prod.mk.injEq] at equal
    refine Label.ext (funext fun i => ?_) equal.2.1 (hl.trans hl'.symm) equal.2.2.2
    have classes := congrArg (β := Sieve.Cls G κ) Submodule.Quotient.mk (congrFun equal.1 i)
    rw [Sieve.Cls.mk_rep hG, Sieve.Cls.mk_rep hG] at classes
    exact (Quotient.out_eq _).symm.trans ((same.1 classes).trans (Quotient.out_eq _))
  · simp only [classVector, Pair.classState, written]

/-- PAPER. After Theorem 33.2: an element of finite order of `GL_r(ℤ)` that is congruent to `1` modulo `2` has order at
most two. -/
theorem sq_eq_one_of_two {ι : Type} [Fintype ι] [DecidableEq ι] {h : GL ι ℤ} (finite : IsOfFinOrder h)
    (two : ∃ X : Matrix ι ι ℤ, h.1 = 1 + 2 • X) : h ^ 2 = 1 :=
  Part1.sq_eq_one_of_reduce_two finite (Part1.reduce_eq_one_iff.2 two)

/-- PAPER. After Theorem 33.2, the same sentence: for `N = L`, here in the coordinates of a basis, every element of
`O(L; 2𝔫)` is `1 - 2p` for an orthogonal projection `p` by this fact. -/
theorem exists_proj_of_two {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} (hS : S.PosDef) {h : GL ι ℚ}
    (mem : h ∈ OrthQ S (integerVectors ι) [] ((2 : ℤ) • nn (integerVectors ι) (integerVectors ι))) : ∃ p ∈ BB S
    (integerVectors ι) (integerVectors ι), h.1 = 1 - 2 • p := by
  obtain ⟨⟨isometry, -⟩, X, hX, (double : (2 : ℤ) • X = h.1 - 1)⟩ := mem
  have inverse : h⁻¹ ∈ Orth S (integerVectors ι) := inv_mem isometry
  obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std hX
  obtain ⟨W, hW⟩ := exists_int_of_mulVec_mem_std (mem_nn_of_mem_Orth inverse)
  let cast : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
  have value : cast (1 + 2 • Z) = h := by
    rw [map_add, map_one, map_nsmul, eq_add_of_sub_eq' double.symm]
    rfl
  have right_inv : (1 + 2 • Z) * W = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    change cast ((1 + 2 • Z) * W) = cast 1
    rw [map_mul, map_one, value]
    exact (congrArg _ hW).trans h.mul_inv)
  let g : GL ι ℤ := ⟨1 + 2 • Z, W, right_inv, mul_eq_one_comm.1 right_inv⟩
  have image : Units.map cast.toMonoidHom g = h := Units.ext value
  have inj : Function.Injective (Units.map cast.toMonoidHom) :=
    Units.map_injective (Matrix.map_injective Int.cast_injective)
  have finite : IsOfFinOrder g := by
    have := finite_Orth (L := integerVectors ι) hS
    rw [← inj.isOfFinOrder_iff, image]
    exact (Orth S (integerVectors ι)).subtype.isOfFinOrder
      (isOfFinOrder_of_finite (⟨h, isometry⟩ : Orth S (integerVectors ι)))
  have involution : h.1 * h.1 = 1 := by
    rw [← Units.val_mul, ← sq, ← image, ← map_pow, sq_eq_one_of_two finite ⟨Z, rfl⟩, map_one, Units.val_one]
  have sign : h.1 = 1 - 2 • -cast Z := by rw [← value, map_add, map_one, map_nsmul, smul_neg, sub_neg_eq_add]
  exact ⟨-cast Z, mem_BB.2 ⟨isOrthProj_of_involution (sign ▸ isometry.form) (sign ▸ involution), neg_mem hX⟩, sign⟩

/-- PAPER. Before Definition 33.5: the second sentence of Lemma 3.3 for every lattice. The pair `(B_Y, T_Y)` is computed
in polynomial time from a basis `e` of `L` and the coordinates `T` of `Y`. -/
theorem fp_split :
    let Tuple := Σ (r ν : ℕ) (L : Submodule ℤ (Fin r → ℚ)), {p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ //
      L.IsLattice ℚ ∧ IsBasis (vecs p.1) L ℚ ∧ Spans (comb p.1 p.2)}
    let Y (x : Tuple) := comb x.2.2.2.1.1 x.2.2.2.1.2
    FP (fun x : Tuple => (UnaryNumber.mk x.2.1, vecs x.2.2.2.1.1, x.2.2.2.1.2))
      fun x => (vecs (split x.1 (Y x)).1, (split x.1 (Y x)).2) := by
  intro Tuple Y
  have input := Poly.given (x := fun x : Tuple => (UnaryNumber.mk x.2.1, vecs x.2.2.2.1.1, x.2.2.2.1.2))
  have spans (x : Tuple) := have := x.2.2.2.2.1; (spans_comb_iff x.2.2.2.2.2.1).1 x.2.2.2.2.2.2
  have pair := poly_split (Γ := .given _) (L := fun x : Tuple => x.2.2.1) (e := fun x : Tuple => x.2.2.2.1.1)
    (fun x => x.2.2.2.2.1) (fun x => x.2.2.2.2.2.1) spans input.snd.fst.enum_of_fun input.fst input.snd.fst
    input.snd.snd
  exact (pair.1.mk pair.2).fp

/-- PAPER. After Definition 34.1: the representative of `y + M` that is reduced at `c` is computed in polynomial time
from the form, the basis `(e'_i)`, `c` and `y`. -/
theorem fp_reducedBy :
    let Data := Σ r : ℕ, {p : Matrix (Fin r) (Fin r) ℚ × (Fin r → Fin r → ℚ) × (Fin r → ℚ) × (Fin r → ℚ) // p.1.PosDef}
    FP (fun x : Data => x.2.1) fun x => reducedBy x.2.1.1 (planes x.2.1.1 x.2.1.2.1) x.2.1.2.2.1 x.2.1.2.2.2 := by
  intro Data
  have input := Poly.given (x := fun x : Data => x.2.1)
  have basis := input.snd.fst
  have low := Low.of_poly basis.matrix_of
  have rounds := poly_planeRounds input.fst basis low (·.2.2) (poly_planes input.fst basis (·.2.2))
    input.snd.snd.fst input.snd.snd.snd
  have zero := Poly.pi_zero input.fst.enum_of_matrix (.const (0 : ℚ))
  exact (rounds.list_getLastD zero).fp

end QL.Pair
