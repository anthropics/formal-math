/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Invert
import QL.Algo.Lattice.Rat.Frame
import QL.Algo.Lattice.Basis.Poly
public import QL.Algo.Lattice.Qary
import QL.Poly.Tactic.Reuse.Keep

/-! # Paper 3, Section 19: methods for the tasks of linear algebra -/

public section

namespace QL.P03

open QL.Common in
/-- The output of `invert`. -/
@[expose]
noncomputable def Invert.inverted [Invert.Methods] {N k q : ℕ} (A : Matrix (Fin N) (Fin k) (ZMod q)) (b : RatVector N)
    (z : Invert.Family N) : Fin k → ZMod q :=
  (Invert.invert A b z).val

export Invert (Family residues rightSide belowTask selectTask solveTask perpTask Methods invert inverted maxSq pick best
  incl pad onPadded projected lower allRanks solver solve)

open QL.Common Matrix Module Submodule

variable {n n' : ℕ}

/-- The least of `1` and the numbers `‖b̃ᵢ‖²`. -/
@[expose] def belowGs (B : RatMatrix n n) : ℚ := Finset.univ.fold min 1 (gsSq (colGram B))

/-- The vectors that are independent of the preceding ones. -/
@[expose] noncomputable def select (n' : ℕ) (u : Fin n → RatVector n') : Family n' :=
  if h : n' = finrank ℚ (span ℚ (Set.range u)) then fun a => u (indepIdx ℚ u (a.cast h)) else 0

theorem belowGs_spec {B : RatMatrix n n} (h : HasIndependentColumns B) : (belowTask n).IsSolution B (belowGs B) := by
  have pos : 0 < belowGs B := (Finset.lt_fold_min _).2 ⟨one_pos, fun i _ => gsSq_pos h.posDef i⟩
  obtain ⟨le_one, le_gsSq⟩ := (Finset.le_fold_min _).1 (le_refl (belowGs B))
  have sq_le : belowGs B ^ 2 ≤ belowGs B := by nlinarith
  refine ⟨pos, fun i => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [← h.isGram.gsSq_eq]
  exact_mod_cast sq_le.trans (le_gsSq i (Finset.mem_univ i))

theorem select_spec {u : Fin n → RatVector n'} (spans : span ℚ (Set.range u) = ⊤) :
    (selectTask n n').IsSolution u (select n' u) := by
  have rank : n' = finrank ℚ (span ℚ (Set.range u)) := by
    rw [spans]
    simp
  rw [select, dite_eq_left rank]
  exact ⟨(linearIndependent_indepIdx _).comp _ (Fin.cast_injective rank), fun _ => ⟨_, rfl⟩⟩

noncomputable instance : Methods where
  below _ := ⟨belowGs, fun _ => belowGs_spec⟩
  select _ n' := ⟨select n', fun _ => select_spec⟩
  solve _ _ _ := ⟨fun x => solveMod x.1 x.2, fun _ => mulVec_solveMod⟩
  perp _ _ _ := ⟨kernelBasis, fun A ne =>
    have := NeZero.mk ne
    ⟨isBasis_relBasis A.col, lat_relBasis A.col, kernelBasis_entry A⟩⟩

variable {Γ : Ctx} {n n' k q : Γ.ι → ℕ}

@[poly] theorem poly_below {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) :
    Poly Γ fun i => (belowTask (n i)).run (B i) := by
  have rows : PolyEnum Γ fun i => Fin (n i) := hB.enum_of_matrix
  refine (poly_colGram rows hB).share ?_
  keep gram
  refine (gram.gsSq_fun fun i => gsSq_ne_zero (h i).posDef).share ?_
  keep lengths
  exact .finset_fold_min (.finset_univ rows) (lengths.weaken.app .var) (by poly) (.const 1)

@[poly] theorem poly_select {u : ∀ i, Fin (n i) → RatVector (n' i)} (hn' : PolyU Γ n') (hu : Poly Γ u) :
    Poly Γ fun i => (selectTask (n i) (n' i)).run (u i) := by
  change Poly Γ fun i => select (n' i) (u i)
  refine (Poly.indepIdx (.const 1) hu).share ?_
  keep chosen
  poly [select]

@[poly] theorem poly_solve {x : ∀ i, Matrix (Fin (n i)) (Fin (k i)) (ZMod (q i)) × (Fin (n i) → ZMod (q i))}
    (hk : PolyEnum Γ fun i => Fin (k i)) (hq : Poly Γ q) (hx : Poly Γ x) :
    Poly Γ fun i => (solveTask (n i) (k i) (q i)).run (x i) := .solveMod hk hq hx.fst hx.snd

@[poly] theorem poly_perp {A : ∀ i, Matrix (Fin (k i)) (Fin (n i)) (ZMod (q i))} (hn : PolyEnum Γ fun i => Fin (n i))
    (hq : Poly Γ q) (hA : Poly Γ A) : Poly Γ fun i => (perpTask (k i) (n i) (q i)).run (A i) := .kernelBasis hn hq hA

end QL.P03
