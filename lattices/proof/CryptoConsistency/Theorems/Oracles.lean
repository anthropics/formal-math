/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
import CryptoConsistency.Deterministic.PSPACE
import CryptoConsistency.Languages.Inclusions
import CryptoConsistency.Oracle.Ask
import CryptoConsistency.Oracle.Bounded
import CryptoConsistency.Oracle.Complement
import CryptoConsistency.Oracle.Sure
import CryptoConsistency.Theorems.Classes

/-! # The classes relative to a language -/

namespace Crypto.Complexity

open Machine

variable {k : Model} {p : ℝ} {K L : Language Bool}

/-! ## The two forms -/

/-- An oracle takes nothing away. -/
public theorem polyTime_subset_onAllAnswers : PolyTime k p ⊆ PolyTime k p (.onAllAnswers L) :=
  fun _ h => ⟨0, h.withOracle L 0⟩

/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
public theorem PolyTime.onAllAnswers_subset_onTrueAnswers :
    PolyTime k p (.onAllAnswers L) ⊆ PolyTime k p (.onTrueAnswers L) :=
  fun _ ⟨d, h⟩ => ⟨d, h.won⟩

/-- An oracle takes nothing away. -/
public theorem polySpace_subset_onAllAnswers : PolySpace k p ⊆ PolySpace k p (.onAllAnswers L) :=
  fun _ h => ⟨0, h.withOracle L 0⟩

/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
public theorem PolySpace.onAllAnswers_subset_onTrueAnswers :
    PolySpace k p (.onAllAnswers L) ⊆ PolySpace k p (.onTrueAnswers L) :=
  fun _ ⟨d, h⟩ => ⟨d, h.won⟩

/-! ## An oracle from the class does not help -/

/-- For `L` in P, P^L = P in both forms. -/
public theorem relative_P (hL : L ∈ P) : P (.onTrueAnswers L) = P ∧ P (.onAllAnswers L) = P :=
  eq_of_cycle polyTime_subset_onAllAnswers PolyTime.onAllAnswers_subset_onTrueAnswers
    fun _ ⟨_, h⟩ => ((PutsVerdict.of_wonAtZero hL.won.atZero).link h.atZero).mem_P

/-- For `L` in BPP, BPP^L = BPP in both forms. -/
public theorem relative_BPP (hL : L ∈ BPP) : BPP (.onTrueAnswers L) = BPP ∧ BPP (.onAllAnswers L) = BPP :=
  eq_of_cycle polyTime_subset_onAllAnswers PolyTime.onAllAnswers_subset_onTrueAnswers
    (onTrueAnswers_subset_of_bounded hL)

/-- For `L` in BQP, BQP^L = BQP in both forms, the oracle being asked classically or coherently. -/
public theorem relative_BQP (hL : L ∈ BQP) : BQP (.onTrueAnswers L) = BQP ∧ BQP (.onAllAnswers L) = BQP :=
  eq_of_cycle polyTime_subset_onAllAnswers PolyTime.onAllAnswers_subset_onTrueAnswers
    (onTrueAnswers_subset_of_bounded hL)

/-- For `L` in PSPACE, PSPACE^L = PSPACE in both forms. -/
public theorem relative_PSPACE (hL : L ∈ PSPACE) :
    PSPACE (.onTrueAnswers L) = PSPACE ∧ PSPACE (.onAllAnswers L) = PSPACE :=
  eq_of_cycle polySpace_subset_onAllAnswers PolySpace.onAllAnswers_subset_onTrueAnswers
    fun _ ⟨_, h⟩ => mem_PSPACE_iff_polySpaceStr.2 ((PutsVerdict.of_wonAtZero hL.won.atZero).link h.atZero).polySpaceStr

/-- The same for programs without the coin, in terms of their runs under true answers. -/
public theorem mem_PSPACE_of_runs (hL : L ∈ PSPACE) {G : Prog Unit Unit} {c d : ℕ} (cl : G.classical)
    (runs : ∀ x : List Bool, ∃ T,
      ∀ r ∈ G.run (askArity (poly d x.length)) (member L) (fun _ => member L () []) [x.length] T (inputWords x) 1,
        r.halted ∧ r.space ≤ poly c x.length ∧ r.out = verdictBit K x) : K ∈ PSPACE :=
  mem_PSPACE_iff_polySpaceStr.2 ((PutsVerdict.of_wonAtZero hL.won.atZero).link_runs cl
    fun x => (runs x).imp fun _ h => ⟨_, h⟩).polySpaceStr

/-! ## The same as unions -/

/-- P^P = P. -/
public theorem iUnion_P_P : ⋃ L ∈ P, P (.onTrueAnswers L) = P :=
  (Set.iUnion₂_congr fun _ h => (relative_P h).1).trans
    (Set.biUnion_const ⟨_, startsWithOne_mem_P⟩ _)

/-- BPP^BPP = BPP. -/
public theorem iUnion_BPP_BPP : ⋃ L ∈ BPP, BPP (.onTrueAnswers L) = BPP :=
  (Set.iUnion₂_congr fun _ h => (relative_BPP h).1).trans
    (Set.biUnion_const ⟨_, P_subset_BPP startsWithOne_mem_P⟩ _)

/-- BQP^BQP = BQP. -/
public theorem iUnion_BQP_BQP : ⋃ L ∈ BQP, BQP (.onTrueAnswers L) = BQP :=
  (Set.iUnion₂_congr fun _ h => (relative_BQP h).1).trans
    (Set.biUnion_const ⟨_, BPP_subset_BQP (P_subset_BPP startsWithOne_mem_P)⟩ _)

/-- PSPACE^PSPACE = PSPACE. -/
public theorem iUnion_PSPACE_PSPACE : ⋃ L ∈ PSPACE, PSPACE (.onTrueAnswers L) = PSPACE :=
  (Set.iUnion₂_congr fun _ h => (relative_PSPACE h).1).trans
    (Set.biUnion_const ⟨_, P_subset_PSPACE startsWithOne_mem_P⟩ _)

/-- BQP^P = BQP. -/
public theorem iUnion_BQP_P : ⋃ L ∈ P, BQP (.onTrueAnswers L) = BQP :=
  (Set.iUnion₂_congr fun _ h => (relative_BQP (BPP_subset_BQP (P_subset_BPP h))).1).trans
    (Set.biUnion_const ⟨_, startsWithOne_mem_P⟩ _)

/-! ## Complements -/

/-- The time classes on true answers are closed under complement, though losing runs need not halt. -/
public theorem PolyTime.compl_mem_onTrueAnswers (h : K ∈ PolyTime k p (.onTrueAnswers L)) :
    Kᶜ ∈ PolyTime k p (.onTrueAnswers L) :=
  h.imp fun _ => WonBy.compl

/-- So are the time classes on all answers. -/
public theorem PolyTime.compl_mem_onAllAnswers (h : K ∈ PolyTime k p (.onAllAnswers L)) :
    Kᶜ ∈ PolyTime k p (.onAllAnswers L) :=
  h.imp fun _ => SolvedBy.compl

/-- P is closed under complement. -/
public theorem compl_mem_P (h : K ∈ P) : Kᶜ ∈ P :=
  (relative_P h).2.le (PolyTime.compl_mem_onAllAnswers (polyTime_subset_onAllAnswers h))

/-- BPP is closed under complement. -/
public theorem compl_mem_BPP (h : K ∈ BPP) : Kᶜ ∈ BPP :=
  (relative_BPP h).2.le (PolyTime.compl_mem_onAllAnswers (polyTime_subset_onAllAnswers h))

/-- BQP is closed under complement. -/
public theorem compl_mem_BQP (h : K ∈ BQP) : Kᶜ ∈ BQP :=
  (relative_BQP h).2.le (PolyTime.compl_mem_onAllAnswers (polyTime_subset_onAllAnswers h))

/-! ## The oracle is of use -/

/-- Every string shorter than the width of a query can be asked. -/
public theorem exists_spelled {w : ℕ} {x : List Bool} (h : x.length < w) : ∃ q : BitVec w, spelled q = x :=
  ⟨_, Oracles.spelled_marked h⟩

/-- One classical program without the coin decides every `L` in polynomial time and space, by one call of the oracle
for `L`. -/
public theorem one_call_decides : ∃ (P : Prog Unit Unit) (c : ℕ), P.classical ∧ ∀ n,
    P.Uses (askArity (poly 1 n)) [n] { time := poly c n, space := poly c n, queries := 1 } ∧ ∀ (L : Language Bool)
      (R : QOracle (askArity (poly 1 n))) (x : List Bool), x.length = n →
        ∀ r ∈ P.run (askArity (poly 1 n)) (member L) R [n] (poly c n) (inputWords x) 1, r.out = verdictBit L x :=
  have ⟨P, c, cl, uses, asks⟩ := Oracles.exists_timed_eq_ask
  ⟨P, c, cl, fun n => ⟨uses n, by
    rintro L R x rfl r hr
    exact (Oracles.out_eq_of_asks (asks x) cl _ R r hr).trans (Oracles.member_marked x [])⟩⟩

/-- An oracle for `L` decides `L`, whatever `L` is, in every time class. -/
public theorem mem_polyTime_onAllAnswers (hp : p ≤ 1) : L ∈ PolyTime k p (.onAllAnswers L) :=
  have ⟨P, c, cl, uses, asks⟩ := Oracles.exists_timed_eq_ask
  ⟨1, P.withCoin, c, Model.admits_iff.2 fun _ => (Prog.classical_mapNames ..).2 cl,
    fun n => Prog.uses_time_iff.2 (Prog.within_withCoin.2 (uses n).time), forall_strings.2 fun x => hp.trans_eq <| by
      rw [successProb_decisionWith, Oracles.meanUnder_withCoin_of_asks (asks x), Oracles.member_marked,
        ite_eq_left rfl]⟩

/-- And in every space class. -/
public theorem mem_polySpace_onAllAnswers (hp : p ≤ 1) : L ∈ PolySpace k p (.onAllAnswers L) :=
  (mem_polyTime_onAllAnswers hp).imp fun _ => SolvedBy.inSpace

/-- One program decides every `L` by one call, from the coherent oracle, whatever the classical one says. -/
public theorem coherent_call_decides : ∃ (P : Prog Unit Unit) (c : ℕ), ∀ n,
    P.Uses (askArity (poly 1 n)) [n] { time := poly c n, queries := 1 } ∧ ∀ (L : Language Bool)
      (O : Oracle (askArity (poly 1 n))) (x : List Bool), x.length = n →
        Prog.haltedPayoff (fun r => if r.out = verdictBit L x then 1 else 0)
          (P.run (askArity (poly 1 n)) O (fun _ => member L () []) [n] (poly c n) (inputWords x) 1) = 1 :=
  have ⟨P, c, uses, asks⟩ := Oracles.exists_run_eq_answer
  ⟨P, c, fun n => ⟨uses n, by
    rintro L O x rfl
    exact (asks x O _ fun y => if y = verdictBit L x then 1 else 0).trans (ite_eq_left (Oracles.member_marked x []))⟩⟩

end Crypto.Complexity
