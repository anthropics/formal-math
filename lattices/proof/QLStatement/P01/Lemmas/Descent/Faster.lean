/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.FindTwo
public import QLStatement.P01.Lemmas.Descent.Towers

/-! TRUSTED. Paper 1, Remark 23.8 for Theorem A. Nothing is assumed. -/

public section

namespace QL.Part3

open Crypto ModuleLattices
open scoped NNReal

variable [Facts] [Apps]

/-- Theorem A (a), of the text Verify in place of a program: the canonical filtration, and a string of at most
`(2kn)^(C k²) β^C` bits that Verify accepts. -/
@[expose] def Accepted (C : ℕ) (Λ : ModuleLattice) (o : Λ.Output) : Prop :=
  Λ.HasFiltration o.1 ∧ o.2.length ≤ (2 * Λ.k * Λ.n) ^ (C * Λ.k ^ 2) * bitSize Λ.data ^ C ∧
    (Λ.verify (S := noInterface) o).Sure ⊤ (· = true)

variable
  (H : ℕ → Prog Empty Empty → (G B : Prog (Adjoin (Adjoin Empty)) Empty) → Prog (Adjoin (Adjoin Empty)) Empty)
  (e : ℕ) (R : Prog Empty Empty) (F : Prog (Adjoin (Adjoin Empty)) Empty) (cs C : ℕ)

/-- REMARK 23.8 for Theorem A. `F` is Find with a rank-two oracle, and its calls may be answered by ANY rank-two
algorithm `B`; `H` is the host of Lemma 23.3; the number `e` and the program `R` tell it how long the outputs of its
guests may be. -/
@[expose] def FasterFind : Prop :=
  (∃ c, Common.HostsLetters H c) ∧ ∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β →
    let m := samplingRank C Λ.n Λ.k
    Consults F cs (RankTwo.a0 (2 ^ halfLog Λ.n)) Λ.data Λ.findTwo (Accepted C Λ) m ((m * β) ^ C) m ((m * β) ^ C) ∧
      ∀ B (t : ℝ≥0), 1 ≤ t → SolvesPlanes B cs (halfLog Λ.n) m m (m ^ C) t →
        SolvesBySamples (H e R F B) cs Λ.data (fun o => Accepted C Λ o ∧ bitSize o ≤ (m * β) ^ C) m ((m * β) ^ C)
          (t * (m * β) ^ C)

end QL.Part3
