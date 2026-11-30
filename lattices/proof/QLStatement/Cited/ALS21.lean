/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.ALNS20
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import QLStatement.Base.Tie.Run.Trace
public import PaperDetails.Common.Coins

/-! TRUSTED. The DBKZ algorithm as a reduction between ranks of Hermite-SVP [ALS21, Theorem 2.23]. The marks `[2021, k]`
number the values that the text forms around the algorithm. -/

public section

namespace QL.HSVP

open Common Alg Matrix Real

variable {d n : ℕ}

variable [∀ κ m n (B : Matrix (Fin m) (Fin n) ℤ), HasApp (DBKZ.enough κ B 1)]

/-- The DBKZ algorithm with the block size `κ + 1`; the first vector of the reduced basis is returned. -/
@[expose] noncomputable def dbkzVector (κ : ℕ) (B : Matrix (Fin d) (Fin n) ℤ) (pos : 0 < n) :
    Alg (DBKZ.hsvpSig d (κ + 1)) (RatVector d) := do
  let N ← Alg.step [2021, 1] (DBKZ.tours κ B 1)
  let C ← DBKZ.dbkz κ N B
  Alg.step [2021, 2] (ratV (C.col ⟨0, pos⟩))

/-- Given an oracle for Hermite-SVP in rank `β = κ + 1` (there is one if `h ≥ √β`). [ALS21, Theorem 2.23]: given `β` and
the basis, the program `V` executes the DBKZ algorithm, in polynomial time and with polynomially many calls. -/
@[expose] def DbkzFact (V : PolyOracleProgram) (C : ℕ) : Prop := ∀ (d m κ : ℕ) (lt : κ + 1 < m) (h : ℝ),
  2 ≤ κ + 1 → 1 ≤ h → h ≤ 2 ^ (κ + 1) → let oracle := HSVPIn (κ + 1) h d
  (√(κ + 1 : ℕ) ≤ h → oracle.Total) ∧ ∀ B : Matrix (Fin d) (Fin m) ℤ,
    HasIndependentColumns (B.map (↑) : RatMatrix d m) →
    oracle.Total → V.ExecutesWith 0 (κ + 1, B) oracle (dbkzVector κ B (by omega)) ∧
      V.Computes 0 (κ + 1, B) oracle HasIndependentColumns ((bitSize B + 2) ^ C : ℕ)
        ((HSVPIn m (2 * h ^ ((m - 1 : ℝ) / κ)) d).IsSolution (B.map (↑)))

end QL.HSVP
