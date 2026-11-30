/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Maps
public import QLStatement.P01.Lemmas.Three.Filtration
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. Lemma C.8 of paper 1: the computation of Weyl modules. Nothing is assumed. -/

public section

namespace QL.AppC

open Matrix Shape Weyl

variable [WeylFacts] {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (ν : Shape δ) (A : Tab ν)

variable (k) in
/-- The encoding of `L_ν(U)`; the `γ_j`; the coordinates `x_Q` of the `w_j`, their Gram matrix, and `x ↦ x_A`. -/
abbrev WeylData : Type := (List (SST ν) × LatData (EN k) (SST ν)) × (SST ν → Matrix (Fin δ) (Fin δ) ℚ) ×
  (SST ν → SST ν → ℚ) × Matrix (SST ν) (SST ν) ℚ × (SST ν → ℚ)

/-- The algorithm in the proof of Lemma C.8. The list of the tableaux is the list of the indices of the recorded tables,
which the first line of `basisText` forms. -/
@[expose] noncomputable def weylDataText {S : Interface} : Alg S (WeylData k ν) := do
  let (F, Y) ← basisText fun _ : Unit => ν
  let L ← weylText F U
  let γ := (F ()).γ
  return ((Enumeration.list, L ()), γ, (Y ()).col, ← Alg.step [103, 8, 6]
    (of fun j j' => flagVal ν 1 (γ j) (γ j'), (fun j => wordVal ν.len (γ j) A) ᵥ* (F ()).inv))

/-- The three items of Lemma C.8 (a), for `w j = γ_j 𝗉_ν`. -/
structure IsWeylData (o : WeylData k ν) (w : SST ν → Tab ν → ℚ) : Prop where
  encoding : o.1 = (Enumeration.list, U.weyl ν)
  matrices : ∀ j, LowerUni (o.2.1 j) ∧ (∀ a b, ∃ n ≤ ν.cols, o.2.1 j a b = n) ∧ w j = wordMat ν.len (o.2.1 j) *ᵥ hw ν ℚ
  basis : LinearIndependent ℚ w ∧ Submodule.span ℚ (Set.range w) = V ν ℚ
  coordinates : ∀ j Q, o.2.2.1 j Q = w j Q.1
  gram : ∀ j j', o.2.2.2.1 j j' = w j ⬝ᵥ w j'
  functional : ∀ x ∈ V ν ℚ, x A = o.2.2.2.2 ⬝ᵥ fun Q => x Q.1

/-- LEMMA C.8 (a), (b): one program, which is told only the number of words of its input (no `δ`, `N`, `l`); `T` bounds
steps and memory. -/
@[expose] def WeylLattices (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)) (ν : Shape δ) (A : Tab ν) β, 1 ≤ ν.cols → bitLength U ≤ β →
    let within (T : ℕ) := DeterministicTime P (U, ν, A) T fun o => ∃ w, IsWeylData U ν A o w
    RunsText P (U, ν, A) (weylDataText U ν A) ∧ within (((1 + ν.cols) ^ δ ^ 2 * β) ^ C) ∧
      ∀ g m, 0 < g → g < δ → δ ^ 2 ≤ m → ν = m • ω δ g → within (((U.weyl ν).lat.rank * β) ^ C)

end QL.AppC
