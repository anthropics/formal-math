/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import Crypto.Machine.Space

/-! # Inclusions that keep the program -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Quantum

variable {k : Model} {p p' : ℕ → ℝ} {K : Language Bool}

/-- Three classes that include one another in a cycle are equal. -/
public theorem eq_of_cycle {A B C : Set (Language Bool)} (ab : A ⊆ B) (bc : B ⊆ C) (ca : C ⊆ A) : C = A ∧ B = A :=
  ⟨ca.antisymm (ab.trans bc), (bc.trans ca).antisymm ab⟩

section
variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {A : ℕ → Problem Ω Ξ}

/-- The demand on success may be lowered. -/
public theorem WonBy.mono (h : WonBy k p A) (hp : ∀ n, p' n ≤ p n) : WonBy k p' A :=
  have ⟨P, c, a, s⟩ := h
  ⟨P, c, a, fun n x => (hp n).trans (s n x)⟩

variable [Fintype Ω] [Fintype Ξ]

/-- The demand on success may be lowered. -/
public theorem SolvedBy.mono (h : SolvedBy k p A) (hp : ∀ n, p' n ≤ p n) : SolvedBy k p' A :=
  have ⟨P, c, a, s⟩ := h
  ⟨P, c, a, s.uses, fun n x => (hp n).trans (s.success n x)⟩

/-- A classical program is a quantum one. -/
public theorem SolvedBy.quantum (h : SolvedBy k p A) : SolvedBy .quantum p A :=
  have ⟨P, c, _, s⟩ := h
  ⟨P, c, trivial, s⟩

/-- What is solved is won. -/
public theorem SolvedBy.won (h : SolvedBy k p A) : WonBy k p A :=
  have ⟨P, c, a, s⟩ := h
  ⟨P, c, a, s.success⟩

/-- What is solved is won. -/
public theorem SolvedInSpace.won (h : SolvedInSpace k p A) : WonInSpace k p A :=
  have ⟨P, c, T, a, s⟩ := h
  ⟨P, c, a, fun n x => ⟨T n, s.success n x, fun _ r hr => Nat.cast_le.1 ((s.uses n).halts _ _ _ r hr).2.2.1⟩⟩

/-- Space is at most time. -/
public theorem SolvedBy.inSpace (h : SolvedBy k p A) : SolvedInSpace k p A :=
  have ⟨P, c, a, s⟩ := h
  ⟨P, c, poly c, a, fun n => uses_space_iff.2 ⟨(s.uses n).time, (s.uses n).time.spaceWithin⟩, s.success⟩

end

/-! ## An oracle takes nothing away -/

section
variable {P : Prog (Adjoin Empty) Empty} {T : ℕ} (L : Language Bool) (d : ℕ)

/-- The coin among the coin and the oracle. -/
abbrev coinOnly (w : ℕ) : coinArity.qsig.Hom (guestArity w).qsig :=
  ⟨Option.map Empty.elim, Empty.elim, fun | none => rfl, fun | none => rfl, nofun, nofun⟩

/-- The same program among the names of a guest of the oracle. -/
abbrev besideOracle (P : Prog (Adjoin Empty) Empty) : Prog (Adjoin Unit) Unit :=
  P.mapNames (Option.map Empty.elim) Empty.elim

theorem prices_coinOnly (w : ℕ) :
    ∀ o, (guestArity w).prices (o.map (coinOnly w).call (coinOnly w).qcall) = coinArity.prices o :=
  fun | .inl none => rfl

theorem successProb_besideOracle (n : ℕ) (x : Strings n) :
    (decisionWith L d K n).successProb (besideOracle P) [n] T x = (decision K n).successProb P [n] T x := by
  obtain ⟨x, rfl⟩ := x
  rw [successProb_decision, successProb_decisionWith, timed_mapNames (coinOnly _) (prices_coinOnly _), meanUnder,
    simulate_mapNames]
  exact meanUnder_coin rfl (fun _ _ => ITree.map_map ..) [] fun y => if y = verdictBit K x then 1 else 0

end

/-- What is solved without an oracle is solved with one. -/
public theorem SolvedBy.withOracle (h : SolvedBy k p (decision K)) (L : Language Bool) (d : ℕ) :
    SolvedBy k p (decisionWith L d K) :=
  have ⟨P, c, a, s⟩ := h
  ⟨besideOracle P, c, a.imp (classical_mapNames ..).2,
    fun n => uses_time_iff.2 ((within_mapNames (coinOnly _) (prices_coinOnly _)).2 (s.uses n).time),
    fun n x => (s.success n x).trans_eq (successProb_besideOracle L d n x).symm⟩

/-- The same in polynomial space. -/
public theorem SolvedInSpace.withOracle (h : SolvedInSpace k p (decision K)) (L : Language Bool) (d : ℕ) :
    SolvedInSpace k p (decisionWith L d K) :=
  have ⟨P, c, T, a, s⟩ := h
  ⟨besideOracle P, c, T, a.imp (classical_mapNames ..).2, fun n => have ⟨time, space⟩ := uses_space_iff.1 (s.uses n)
    uses_space_iff.2 ⟨(within_mapNames (coinOnly _) (prices_coinOnly _)).2 time,
      spaceWithin_mapNames (coinOnly _) space⟩,
    fun n x => (s.success n x).trans_eq (successProb_besideOracle L d n x).symm⟩

end Crypto.Complexity
