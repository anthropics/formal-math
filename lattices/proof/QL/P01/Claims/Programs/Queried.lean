/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.Performed
import QL.P01.Claims.Programs.WithOracle
import QL.Given.Programs.Plain
import QL.Given.Programs.Basic

/-! # Corollary 9.11 for a given program with a filtration oracle -/

public section

namespace QL.ModuleLattices

open Alg Common

variable (A : PolyOracleProgram)

section
variable {D : Type} [Enc D] (x : D → BinaryTree) (n k u q₀ : D → ℕ)

/-- On the data `d`, which give an input, bounds for the ring degrees and ranks of the queries, the number that the
program is told, and a bound for the number of queries, the program `A` computes a `good` output. -/
private def Suits (d : D) (good : BinaryTree → Prop) : Prop := 1 ≤ n d ∧ 2 ≤ k d ∧ 1 ≤ q₀ d ∧
  A.ComputesOn (u d) (x d) filtrationProblem (fun y => filtrationProblem.IsInstance y ∧ y.n ≤ n d ∧ y.k ≤ k d)
    (q₀ d) good

/-- The program `A` on all data that suit it. -/
private noncomputable def given :
    FiltProblem (ι := {d // ∃ good, Suits A x n k u q₀ d good}) (fun _ => D) fun _ => BinaryTree where
  n d := n d.1
  k d := k d.1
  queries d := q₀ d.1
  ρ _ := 1
  data d := d.1
  text d := A.plainly BinaryTree filtSig.Answer (u d.1) (x d.1)
  key d := enc (n d.1, k d.1)

private theorem solves (q : FiltQuery) (h : filtrationProblem.IsInstance q) :
    filtrationProblem.IsSolution q (filtrationOf q.q.G) :=
  (sol_iff h.1).2 rfl

variable {x n k u q₀}

private theorem feasible (read : ∀ {Γ : Ctx} {d : Γ.ι → D}, Poly Γ d → Poly Γ (fun i => x (d i)) ∧
    Poly Γ (fun i => n (d i)) ∧ Poly Γ (fun i => k (d i)) ∧ PolyU Γ (fun i => u (d i)) ∧ PolyU Γ fun i => q₀ (d i)) :
    (given A x n k u q₀).Feasible := by
  choose good n_pos two_le pos computes using fun d : {d // ∃ good, Suits A x n k u q₀ d good} => d.2
  let p := given A x n k u q₀
  obtain ⟨input, -, -, told, queries⟩ := read (poly_roomy (ρ := p.ρ) (x := p.data))
  obtain ⟨-, degree, rank, -⟩ := read (Poly.given (x := p.data))
  have text d := (computes d).plainly solves
  exact
    { oracular :=
        { brisk := A.brisk_plainly told input .val computes (fun _ => solves)
            (.filtrationOf (Given.poly_G (FiltQuery.poly_q .var)) fun p => p.2.2.1.1.posDef)
          within d := (text d).2.1.mono fun _ query => ⟨query.1.1, query.1.2, query.2⟩
          queries
          pos
          count d := (text d).2.2 }
      n_pos
      two_le
      room_pos _ := le_rfl
      room_le _ := Nat.one_le_two_pow
      room_le_rpow _ := Nat.cast_one.trans_le (Real.one_le_rpow one_le_two (sq_nonneg _))
      degree
      rank := ⟨_, rank, fun _ => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by decide)⟩, .of_enc id⟩ }

end

/-- Corollary 9.11 on the machine, over the algorithm `stop` of Corollary 9.9. -/
theorem exists_answering {stop} (hs : Certifies stop) : ∃ᵈ x : ReportingProg,
    ∀ [Sampler.Supplier] {T}, Budgeted stop T → @Answering _ (settings T) x.prog x.verifier x.C A := by
  let D := BinaryTree × ℕ × ℕ × UnaryNumber × UnaryNumber
  obtain ⟨x, solved⟩ := (feasible A (x := fun d : D => d.1) (n := (·.2.1)) (k := (·.2.2.1)) (u := (·.2.2.2.1.n))
    (q₀ := (·.2.2.2.2.n)) fun d =>
      ⟨d.fst, d.snd.fst, d.snd.snd.fst, d.snd.snd.snd.fst, d.snd.snd.snd.snd⟩).exists_solver hs
  refine ⟨x, fun paper => (solved.queries paper fun _ _ => id).imp
    fun _ queries y n k u q₀ κ good hn hk hq hκ computes => ?_⟩
  let d : D := (y, n, k, ⟨u⟩, ⟨q₀⟩)
  exact ⟨solved.solvesVerifiably hs (i := ⟨d, good, hn, hk, hq, computes⟩) hκ (computes.plainly solves).1,
    _, computes.runPlain solves, queries ⟨d, good, hn, hk, hq, computes⟩ κ⟩

end QL.ModuleLattices
