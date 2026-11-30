/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.Reg09.Classical.Basic
public import QL.Algo.Lattice.Routines
public import QL.Run.Party.Texts.Unfold
import QL.Algo.Lattice.Basis.Babai
import QL.Algo.Lattice.Basis.Poly
public import QLStatement.Cited.Text.LWE.Reg09
import QL.Run.Party.Texts.Lines
public import QL.Text.Party.Supplied
public import QL.Close.Party.Next
import QL.Algo.Lattice.Rat.Reduce

/-! # Reg09: the algorithms of LLL and Babai as steps of the texts -/

public section

namespace QL.Reg09

open Common Cryptography Process

theorem meets_basisText {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop} {d n : ℕ} {B : RatMatrix d n}
    (hB : HasIndependentColumns B) :
    Alg.Meets ans ok (basisText B) 0 (lllRounds (colGram B)) (· = lllOf B) :=
  (meets_lllText hB.posDef).bind (c' := 0) (e' := 0) fun _ e => .step (by rw [e, lllOf])

theorem meets_babaiText {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop} {n : ℕ} {B : RatMatrix n n}
    (hB : HasIndependentColumns B) (y) :
    Alg.Meets ans ok (babaiText B y) 0 (lllRounds (colGram B) + (n + 1)) (· = nearest B y) :=
  (meets_basisText hB).bind (c' := 0) fun _ e => meets_planeText.bind (c' := 0) (e' := 0) fun _ e' =>
    .step (by rw [e', e]; rfl)

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {ex : Γ.ι → Bool}
  {d n : Γ.ι → ℕ}

theorem brisk_basisText_of {B : ∀ i, RatMatrix (d i) (n i)} (hn : PolyEnum Γ fun i => Fin (n i)) (hB : Poly Γ B)
    (basis : ∀ i, HasIndependentColumns (B i)) :
    Brisk Γ ans fun i => basisText (B i) :=
  .resize_sure (.bind (feas_lllText (poly_colGram hn hB) (fun i => (basis i).posDef)) (.step _ (by poly)))
    (poly_lllOf hn hB basis).small
    fun i => (meets_basisText (ok := ⊤) (basis i)).sure

variable {B : ∀ i, RatMatrix (n i) (n i)} {y : ∀ i, RatVector (n i)} (hB : Poly Γ B)
  (basis : ∀ i, HasIndependentColumns (B i))
include hB basis

/-- For full rank the rank is read off the basis. -/
theorem brisk_basisText : Brisk Γ ans fun i => basisText (B i) :=
  brisk_basisText_of hB.enum_of_matrix hB basis

/-- The inverse of the basis is known. -/
theorem brisk_babaiText_of (inverse : Poly Γ fun i => (B i)⁻¹) (hy : Poly Γ y) :
    Brisk Γ ans fun i => babaiText (B i) (y i) := by
  have hn := hB.enum_of_matrix
  let Δ := Γ.ext _ fun i => (basisText (B i)).Out (ans i)
  have reduced (p : Δ.ι) : HasIndependentColumns p.2.1 :=
    (meets_basisText (ok := ⊤) (basis _)).sure _ p.2.2 ▸ (basis _).isBasis_lllOf
  have close := poly_babai hn (poly_lllOf hn hB basis) (fun i => (basis i).isBasis_lllOf) hy
  refine .resize_sure (.bind (brisk_basisText hB basis)
    (.bind (feas_planeText_cols hn.weaken .var reduced hy.weaken)
      (.step _ (poly_latCoef inverse.weaken⁺ (by poly [ratV])))))
    (Poly.small (by poly [nearest])) fun i => (meets_babaiText (ok := ⊤) (basis i) _).sure

theorem brisk_babaiText (hy : Poly Γ y) : Brisk Γ ans fun i => babaiText (B i) (y i) :=
  brisk_babaiText_of hB basis (.matrix_inv hB) hy

theorem effT_basisText : EffT Γ ex ans fun i => ((basisText (B i)).unfold ⊤).inside :=
  .inside ((brisk_basisText hB basis).unfold nofun)

@[inherit_doc brisk_babaiText_of]
theorem effT_babaiText_of (inverse : Poly Γ fun i => (B i)⁻¹) (hy : Poly Γ y) :
    EffT Γ ex ans fun i => ((babaiText (B i) (y i)).unfold ⊤).inside :=
  .inside ((brisk_babaiText_of hB basis inverse hy).unfold nofun)

end QL.Reg09
