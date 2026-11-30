/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartThree

/-! TRUSTED. Paper 1, Part 3: programs with a sampling oracle and a rank-two oracle over `𝓞_N`, `N = 2^k`
(Convention 17.8); Proposition D.4. Queries and answers travel bit by bit; a program is told the length of its input
only. Messages are measured by the lengths of their strings (`bitSize`; for Definition C.2 see `bitLength_strings`,
`bitLength_strings_calls`). Nothing is assumed. -/

public section

namespace QL.Part3

open Crypto Common ModuleLattices _root_.QL.RankTwo

variable {k : ℕ}

/-- A query goes to the sampling oracle or to the rank-two oracle. -/
noncomputable abbrev bothSig (k : ℕ) : Interface := sampSig ⊞ planeSig (EN k)

noncomputable instance : Enc (bothSig k).Query := inferInstanceAs (Enc (SamplingInstance ⊕ Query (EN k)))

noncomputable instance : ∀ x, Enc ((bothSig k).Answer x)
  | .inl I => inferInstanceAs (Enc (Fin I.D → ℤ))
  | .inr _ => inferInstanceAs (Enc (Answer (EN k)))

/-- The answers have the laws `L` and `L'`. -/
@[expose] def bothLaws (L : Laws sampSig) (L' : Laws (planeSig (EN k))) :
    OracleClass (bothSig k).Query (bothSig k).Answer :=
  fun x => PMF.map some '' L.add L' x

/-- A query is sent and the answer is fetched; random bits come from the coin. -/
@[expose] noncomputable def spokenTwo : ∀ q, Alg (Ask (bothSig k).Query (bothSig k).Answer) ((Two (EN k)).Answer q) :=
  Alg.either (S₁ := SamplingAndCoins)
    (Alg.either (S₁ := sampSig) (fun I => (query (.inl I)).bind fun y => .pure (y.getD (0 : Fin I.D → ℤ))) toss)
    fun q => (query (.inr q)).bind fun y => .pure (y.getD (.inl 0 : Answer (EN k)))

/-- Given `x`, the classical program `F` executes the text `t` for every sampling oracle and every rank-two oracle, also
in runs that do not end. The outputs of `t` are `good`, and it calls the former on instances of rank at most `D`.
If the latter is correct for `a₀`, the instances have at most `B` bits and its inputs at most `B'` bits; if, moreover,
the former is Gaussian, `F` takes at most `T` steps on average. With every sampling oracle and a correct rank-two
oracle, `F` uses at most `B` words of memory at every time; they hold all objects that it computes. -/
structure Consults {α β : Type} [Enc α] [Enc β] (F : Prog (Adjoin (Adjoin Empty)) Empty) (cs : ℕ) (a₀ : ℚ) (x : α)
    (t : Alg (Two (EN k)) β) (good : β → Prop) (D B B' T : ℕ) : Prop where
  classical : F.classical
  executes : ByLetters F x (bothLaws (.on (IsBrief cs)) (.on ⊤)) (t.subst spokenTwo)
  begun : BegunByLetters F x (bothLaws (.on (IsBrief cs)) (.on ⊤)) (t.subst spokenTwo)
  outputs : t.Sure ⊤ good
  instances : t.Asks ⊤ (Sum.elim (OnInstance D) ⊤)
  lengths : t.Asks (((IsBrief cs).add ⊤).add (correct a₀)) (Sum.elim (Sum.elim (bitSize · ≤ B) ⊤) (bitSize · ≤ B'))
  steps : ∃ u : Query (EN k) → ℕ, (∀ q y, q.Correct a₀ y → bitSize y ≤ u q) ∧
    VegasByLetters F x (bothLaws (gaussOn (IsBrief cs)) (.on (correct a₀))) (Sum.elim (bitSize · ^ cs) u) T ∧
    ∀ O n, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) F [(wordsOf x).length] n (wordsOf x) O 0,
      Letter.AnswersFit (bothLaws (.on (IsBrief cs)) (.on (correct a₀))) (Sum.elim (bitSize · ^ cs) u) r.side.base.log →
        r.space ≤ B

/-- The numbers `a₀ ≃ C_a Θ₀(N)⁴` of Definition 17.7, for `N = 2^k`. -/
abbrev IsA0 (k : ℕ) (a₀ : ℚ) : Prop := Near a₀ (Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4)

/-- For large `c_s` there are such oracles, for every number `a₀ ≃ C_a Θ₀(N)⁴`. -/
@[expose] def BothExist : Prop :=
  ∀ cs, 5 ≤ cs → ∀ k a₀, IsA0 k a₀ → ∀ u : Query (EN k) → ℕ,
    (∀ q y, q.Correct a₀ y → bitSize y ≤ u q) → let L := bothLaws (gaussOn (IsBrief cs)) (.on (correct a₀))
    ∃ K : AnswerLaw (64 * 1),
      Letter.AnswersByLetters K L ∧
        ∀ t, K.law.chance t ≠ 0 → Letter.AnswersFit L (Sum.elim (bitSize · ^ cs) u) t.base.log

variable [Facts] [Apps] (F : Prog (Adjoin (Adjoin Empty)) Empty)

open Approx in
/-- Proposition D.4 (a): in every execution with a correct rank-two oracle, whether it ends or not, the value of each
line has at most `X^C` bits. -/
@[expose] def ShortValues (cs C : ℕ) : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β, 2 ≤ δ → 0 < η → η ≤ 1 → bits (U, η) ≤ β →
    (approx U η).Notes (((IsBrief cs).add ⊤).add (correct (a0 (2 ^ k))))
      (·.size ≤ (2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 * β) ^ C)

/-- Proposition D.4 (b), (c) and, for the memory, (a), for the constant `c_s`; the outputs are those of Theorem
17.16. -/
@[expose] def StepsOutside (cs C₀ C : ℕ) : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β, 2 ≤ δ → 0 < η → η ≤ 1 → bits (U, η) ≤ β →
    let D := Approx.DOf (2 ^ k) δ η
    let X := 2 ^ k * (2 * D + 1) ^ δ ^ 2 * β
    Consults F cs (a0 (2 ^ k)) (U, η) (Approx.approx U η) (Approximates C₀ U η)
      (2 ^ k * (2 * D + 1) ^ (δ * (δ - 1) / 2)) (X ^ C) (X ^ C) (X ^ C)

/-- PROPOSITION D.4, of the program `F`; only the constant `C` depends on `c_s`. -/
@[expose] def BitsAndSteps (C₀ : ℕ) (C : ℕ → ℕ) : Prop :=
  (∀ cs, ShortValues cs (C cs) ∧ StepsOutside F cs C₀ (C cs)) ∧ BothExist

end QL.Part3
