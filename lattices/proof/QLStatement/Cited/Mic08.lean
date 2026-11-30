/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Repeating
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.Cited.Text.Lattice.Mic08

/-! TRUSTED. What is proved of the reductions of [GMSS99] and [Mic08] to the closest vector problem and of the algorithm
of [DH11]; Euclidean norm, rank `n` in dimension `d`. The programs read the answers bit by bit; they are told neither
the approximation factor nor the length of the answers. -/

public section

namespace QL.Common

variable {d n : ℕ}

namespace GMSS99

/-- A basis of a sublattice of `L(B)`, and a target in `L(B)`. -/
@[expose] def Inside (B : RatMatrix d n) (q : RatMatrix d n × RatVector d) :
    Prop := HasIndependentColumns q.1 ∧ latticeOf q.1 ≤ latticeOf B ∧ toSpace q.2 ∈ latticeOf B

/-- Nothing is assumed; `n ≥ 1`, `γ ≥ 1`. [GMSS99, Theorem 6], search version: with every oracle there are at most `n`
queries, each a pair `(B^(j), b_j)` on a sublattice of the same rank, and the time is polynomial in the lengths of the
input and of the longest answer. Paper 2, proof of Corollary 9.1: only one query, determined by the instance, has to be
answered by a solution; so the reduction succeeds with the probability `p` of the oracle. -/
@[expose] def Theorem6Search (P : BitwiseOracleProgram) : Prop :=
  ∀ d n (B : RatMatrix d n), 1 ≤ n → HasIndependentColumns B →
  ((svp B).CallsAtMost ⊤ n fun q => Inside B q ∧ ∃ j, q = (scaleCol B j 2, B.col j)) ∧
    P.Converses 1 B (fun _ => .univ) (svp B) ∧ ∀ γ ≥ 1, (CVPIn n γ d).Total ∧
      let solved (o : Option (RatVector d)) := ∃ v ∈ o, (SVPIn n γ d).IsSolution B v
      (∀ p ≤ 1, P.Finds B ((CVPIn n γ d).spec p) p solved) ∧
        ∃ j, P.Finds B (Search.spec ⟨(· = (scaleCol B j 2, B.col j)), (CVPIn n γ d).IsSolution⟩ 1) 1 solved

end GMSS99

namespace Mic08

open GMSS99 (Inside)

/-- A basis of `L(B)` with an index. -/
@[expose] def SameLat (B : RatMatrix d n) (q : RatMatrix d n × Fin n) : Prop :=
  HasIndependentColumns q.1 ∧ latticeOf q.1 = latticeOf B

/-- DETERMINISTIC. Oracles that solve `A` exist. With each of them `t` asks about `ok` only, the answers have size
polynomial in `g` and the size of `x`, and `P`, given `x`, executes `t` and returns a `good` output, in time polynomial
in `g`, the length of `x` and that of the longest answer. (It fails if an answer spells no vector.) -/
structure Via {α β I : Type} [Enc α] [Enc β] [Enc I] (P : BitwiseOracleProgram) (k g : ℕ) (x : α)
    (A : Search I fun _ => RatVector d)
    (t : Alg (askSig I fun _ => RatVector d) (Option β)) (ok : I → Prop) (good : β → Prop) : Prop where
  total : A.Total
  asks : t.Asks A.ans ok
  short : t.Asks A.ans fun q => ∀ y, A.IsSolution q y → leafCount y ≤ (g + leafCount x + 2) ^ k
  text : P.Converses (g + 1) x (A.spec 1) (answered t)
  output : P.Finds x (A.spec 1) 1 fun o : Option β => ∃ y ∈ o, good y

/-- Nothing is assumed; `1 ≤ γ ≤ 2^g`, here and below. [Mic08, Theorem 2]: from SMP to SVP'. -/
@[expose] def Theorem2 (P : BitwiseOracleProgram) (k : ℕ) : Prop := ∃ _ : ∀ r ν, (smithTask r ν).Method,
  ∀ d n g γ, 1 ≤ γ → γ ≤ 2 ^ g → ∀ B : RatMatrix d n, HasIndependentColumns B →
    Via P k g B (SVP' n γ d) (smp B) (SameLat B) ((SMPIn n γ d).IsSolution B)

/-- Nothing is assumed. [Mic08, Theorem 3]: from SVP' to CVP. -/
@[expose] def Theorem3 (P : BitwiseOracleProgram) (k : ℕ) : Prop :=
  ∀ d n g γ, 1 ≤ γ → γ ≤ 2 ^ g → ∀ x : RatMatrix d n × Fin n, HasIndependentColumns x.1 →
  Via P k g x (CVPIn n γ d) (svp' x) (Inside x.1) ((SVP' n γ d).IsSolution x)

/-- Nothing is assumed. [Mic08, Corollary 4]: from SMP and SIVP to CVP. -/
@[expose] def Corollary4 (P : BitwiseOracleProgram) (k : ℕ) : Prop := ∃ _ : ∀ r ν, (smithTask r ν).Method,
  ∀ d n g γ, 1 ≤ γ → γ ≤ 2 ^ g → ∀ B : RatMatrix d n, HasIndependentColumns B →
    Via P k g B (CVPIn n γ d) (smpCvp B) (Inside B) fun v => (SMPIn n γ d).IsSolution B v ∧ (SIVP n γ d).IsSolution B v

/-- Nothing is assumed. [Mic08, Corollary 5], from SAP to SVP' (the program `P`), and with Theorem 3 from SAP to CVP
(the program `Q`). The converse, that SVP' is a case of SAP, is quoted by no paper and is left out. -/
@[expose] def Corollary5 (P Q : BitwiseOracleProgram) (k k' : ℕ) : Prop := ∃ _ : ∀ r ν, (smithTask r ν).Method,
  ∀ d n g γ, 1 ≤ γ → γ ≤ 2 ^ g → ∀ x, (SAPIn n γ d).IsInstance x →
    Via P k g x (SVP' n γ d) (sap x) (SameLat x.1) ((SAPIn n γ d).IsSolution x) ∧
      Via Q k' g x (CVPIn n γ d) (sapCvp x) (Inside x.1) ((SAPIn n γ d).IsSolution x)

end Mic08

/-- Nothing is assumed; `n ≥ 1`, `1 ≤ γ ≤ 2^g`. [DH11, Theorem 2]: CVP within `γ² √n` in rank `n` reduces in
deterministic polynomial time to `SVP_γ` in ranks at most `n + 1`. -/
@[expose] def DH11.Theorem2 (P : BitwiseOracleProgram) (k : ℕ) : Prop := ∃ _ : ∀ r ν, (smithTask r ν).Method,
  ∀ d n g γ, 1 ≤ n → 1 ≤ γ → γ ≤ 2 ^ g → ∀ x : RatMatrix d n × RatVector d, HasIndependentColumns x.1 →
    Mic08.Via P k g x (SVPle (d + 1) (n + 1) γ) (cvpSvp x) (SVPle (d + 1) (n + 1) γ).IsInstance
      ((CVPIn n (γ ^ 2 * √n) d).IsSolution x)

end QL.Common
