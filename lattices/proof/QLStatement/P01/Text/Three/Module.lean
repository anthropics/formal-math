/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Formats
public import QLStatement.P01.PartTwo
public import QLStatement.P01.Text.Three.Find
public import QLStatement.P01.Text.Three.Plane
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Math.ListSpan

/-! TRUSTED. Verify and Find on the module lattices of the statements (paper 1, Construction 24.6); what Theorem A (b)
and Corollaries 24.8, 24.9 say of the program Verify. -/

public section

namespace QL.ModuleLattices

variable [DegreeFacts] [Part3.Apps] [WeylFacts]

namespace ModuleLattice

variable (Λ : ModuleLattice)

/-- Chains of sublattices of `Λ` with strings. -/
abbrev Output : Type := List (List (Fin Λ.r → ℤ)) × List Bool

/-- A chain and a certificate, written as rows and a bit string. -/
@[expose] noncomputable def plain (r : Λ.query.Chain × Λ.query.Cert) : Λ.Output := (r.1.map basisRows, r.2)

/-- Verify on a chain that is written by generators and a bit string. -/
@[expose]
noncomputable def verify {S : Interface} (o : Λ.Output) : Alg S Bool :=
  Λ.query.verify (o.1.map (listSpan ℤ)) o.2

/-- Find, with its output written. -/
@[expose] noncomputable def find [FlagFacts] [SphereFacts] : Alg SamplingAndCoins Λ.Output :=
  (Λ.query.find Approx.approxN).bind fun o => .pure (Λ.plain o)

end ModuleLattice

open Crypto

/-- Theorem A: the algorithm Verify. -/
structure Verifier (V : Prog Empty Empty) (C : ℕ) : Prop where
  /-- a deterministic polynomial-time algorithm -/
  time : PolyTime V C
  /-- it carries out Construction 24.6 -/
  executes : ∀ (Λ : ModuleLattice) o, MapsBy V C (Λ.data, o) (Λ.verify o)
  /-- Theorem A (b): it accepts no other chain -/
  only : ∀ (Λ : ModuleLattice) Y (w : List Bool), ¬Λ.HasFiltration Y → Maps V C (Λ.data, Y, w) false
  /-- Corollary 24.8 -/
  certificate : ∀ (Λ : ModuleLattice) Y, Λ.HasFiltration Y → ∃ w, Λ.IsCertificate V C Y w

/-- On the string `s`, which gives `Λ`, the programs `V` and `V'` are the verifiers of the proof of Corollary 24.9 for
membership and for non-membership, with the test `D`; a witness is a chain with a string. -/
@[expose] def ModuleLattice.Judged (Λ : ModuleLattice) (V V' : Prog Empty Empty) (C : ℕ) (s : List Bool)
    (D : Λ.query.Chain → Alg noInterface Bool) : Prop :=
  ∀ Y π, MapsBy V C (s, bitsOf (Y, π)) (Λ.query.judge D true Y π) ∧
    MapsBy V' C (s, bitsOf (Y, π)) (Λ.query.judge D false Y π)

end QL.ModuleLattices
