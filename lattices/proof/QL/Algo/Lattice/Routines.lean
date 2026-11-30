/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import QL.Algo.Lattice.Rat.Reduce
import QL.Data.Matrix.Det
public import QL.Algo.Lattice.Rat.Plane
public import QL.Text.Alg.Value.NoCalls

/-! # Outputs, calls and rounds of the texts of lattice reduction -/

public section

namespace QL

open Alg hiding pure bind

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K] {S : Interface} {ans : AllowedAnswers S}
  {ok : S.Query → Prop}

/-- A loop over a list whose rounds are single steps. -/
private theorem meets_forEach_step {β σ : Type} [Enc σ] {line} {f : σ → β → σ} {v : List β} {s : σ} :
    Meets ans ok (forEach v s fun l t => Alg.step line (f t l)) 0 (v.length + 1) fun _ => True :=
  (Meets.forEach (c := 0) (e := 0) (fun _ _ => True) trivial fun _ _ _ _ _ _ => .step trivial).le (by simp)
    (by simp)

private theorem LLL.meets_pass (x : LLL.Data d K × ℕ) : Meets ans ok (LLL.pass x) 0 (d + 1) fun _ => True := by
  refine .step_bind ?_
  split_ifs
  · exact .pure trivial
  · refine .map (P := fun _ => True) (.step_bind (.step_bind ?_)) fun _ _ => trivial
    split_ifs
    · exact .step_bind (.pure trivial)
    · exact .map (meets_forEach_step.le le_rfl (by simp [LLL.below])) fun _ _ => trivial
  · exact .pure trivial

omit [LinearOrder K] [FloorRing K] in
private theorem LLL.meets_initial (Γ : Matrix (Fin d) (Fin d) K) :
    Meets ans ok (LLL.initial Γ) 0 (d * (d + 2) + 1) fun _ => True :=
  have round (i s) : Meets ans ok (LLL.orthogonalize Γ i s) 0 (d + 1) fun _ => True :=
    (meets_forEach_step.le le_rfl (by simp)).bind (c' := 0) (e' := 0) fun _ _ => .step trivial
  have rounds := Meets.forEach (fun _ _ => True) trivial fun _ i _ s _ _ => round i s
  (rounds.map fun _ _ => trivial).le (by simp) (by simp)

/-- A bound for the rounds of the loops of `lllTextInt G`. -/
@[expose] def lllRoundsInt (G : Matrix (Fin d) (Fin d) ℤ) : ℕ :=
  d * (d + 2) + 1 + (2 * (3 * (leafCount G * d * d) + 1) + d + 1) * (d + 2)

theorem meets_lllTextInt {G : Matrix (Fin d) (Fin d) ℤ} (hG : (G.map (Int.cast : ℤ → ℚ)).PosDef) :
    Meets ans ok (lllTextInt G) 0 (lllRoundsInt G) (· = lllBasis G) := by
  have hΓ := LLL.integral_leafCount hG
  have run : Meets ans ok (loop LLL.pass (LLL.start (G.map (Int.cast : ℤ → ℚ)), 1)) _ _ fun _ => True :=
    .loop_measure (LLL.Reached (G.map (↑))) (LLL.passesLeft (G.map (↑)) 1) LLL.reached_start fun x h =>
      ((LLL.meets_pass x).and fun _ => id).imp (by
        rintro (y | b) ⟨-, o⟩
        · have pass := LLL.out_pass_inl.1 o
          have valid := hΓ.valid h.occurs
          exact ⟨h.pass hΓ.posDef pass, pass.passesLeft_lt valid one_pos (hΓ.one_le_pot valid)⟩
        · trivial)
  have data : Meets ans ok (LLL.run (G.map (Int.cast : ℤ → ℚ))) _ _ _ :=
    ((LLL.meets_initial _).and fun _ => (LLL.out_initial_start hΓ.posDef).1).bind fun _ e => by
      rw [e.2]
      exact run
  have whole : Meets ans ok (lllTextInt G) _ _ fun _ => True := data.map fun _ _ => trivial
  refine (whole.and fun _ => (out_lllTextInt hG).1).mono (by simp) ?_ fun _ h => h.2
  rw [lllRoundsInt]
  gcongr
  exact hΓ.passesLeft_start le_rfl

theorem sure_lllTextInt {G : Matrix (Fin d) (Fin d) ℤ} (hG : (G.map (Int.cast : ℤ → ℚ)).PosDef) :
    (lllTextInt G).Sure ans (· = lllBasis G) := fun _ => (out_lllTextInt hG).1

instance {Γ : Matrix (Fin d) (Fin d) K} : NoCalls (LLL.run Γ : Alg S _) := by walk !

instance {G : Matrix (Fin d) (Fin d) ℤ} : NoCalls (lllTextInt G : Alg S _) := by walk !

/-- A bound for the rounds of the loops of `lllText Q`. -/
@[expose] def lllRounds (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ := lllRoundsInt Q.num

@[poly] theorem lllRoundsInt.bd {Γ : Ctx} {n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G) :
    PBd Γ fun i => lllRoundsInt (G i) := by poly [lllRoundsInt]

@[poly] theorem lllRounds.bd {Γ : Ctx} {n : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hQ : Poly Γ Q) :
    PBd Γ fun i => lllRounds (Q i) := lllRoundsInt.bd hQ.matrix_num

theorem meets_lllText {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) :
    Meets ans ok (lllText Q) 0 (lllRounds Q) (· = lllRat Q) := .step_bind (meets_lllTextInt (posDef_map_num hQ))

theorem sure_lllText {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) : (lllText Q).Sure ans (· = lllRat Q) :=
  fun _ => (out_lllText hQ).1

instance {Q : Matrix (Fin d) (Fin d) ℚ} : NoCalls (lllText Q : Alg S _) := by walk !

variable {G : Matrix (Fin d) (Fin d) K}

theorem sure_planeText {t} : (planeText G t).Sure ans (· = nearestPlane G t) := fun _ => out_planeText.1

theorem meets_planeText {t} : Meets ans ok (planeText G t) 0 (d + 1) (· = nearestPlane G t) :=
  have rounds : Meets ans ok (planeText G t) 0 _ _ := .step_bind meets_forEach_step
  (rounds.and sure_planeText).mono le_rfl (by simp [LLL.below]) fun _ h => h.2

instance {t} : NoCalls (planeText G t : Alg S _) := by walk !

variable [IsStrictOrderedRing K]

theorem meets_sizeRedText : Meets ans ok (sizeRedText G) 0 (d * (d + 2) + 1) (· = sizeRed G) :=
  have row (μ : Matrix (Fin d) (Fin d) K) (k) : Meets ans ok (sizeRedRow μ k) 0 (d + 1) fun _ => True :=
    meets_forEach_step.le le_rfl (by simp [LLL.below])
  have rounds : Meets ans ok (sizeRedText G) _ _ _ := .step_bind
    (.forEach (fun _ _ => True) trivial fun _ k _ _ _ _ => (row _ k).map fun _ _ => trivial)
  (rounds.and sure_sizeRedText).mono (by simp) (by simp) fun _ h => h.2

instance : NoCalls (sizeRedText G : Alg S _) := by walk !

/-! ## The basis from a full-rank set -/

section
variable {G : Matrix (Fin d) (Fin d) ℚ} {V : Matrix (Fin d) (Fin d) ℤ}

instance : NoCalls (basisOfFullRankText G V : Alg S _) := by walk !

theorem subst_basisOfFullRankText {S' : Interface} {h : ∀ q, Alg S' (S.Answer q)} :
    (basisOfFullRankText G V).subst h = basisOfFullRankText G V := by
  simp [basisOfFullRankText, sizeRedText, sizeRedRow, subst, subst_forEach]

end

attribute [poly] feas_basisOfFullRankText

end QL
