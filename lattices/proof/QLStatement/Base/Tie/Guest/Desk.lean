/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Guest.Plugged
public import QLStatement.Base.Tie.Guest.Clerk

/-! TRUSTED. A Las Vegas program with two oracles, whose messages to the second one are answered by another program.
Queries and answers travel bit by bit (`Run/Letters`). -/

public section

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I J α β : Type} [Enc I] [Enc J] [Enc α] [Enc β]

/-- Some run of `P` halts after the exchanges `x`, with the output `r`. -/
@[expose] def _root_.QL.HaltsAfter {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {m : ℕ} (P : Prog Ω Empty)
    (ps : List ℕ) (input : List Word) (x : Transcript ar) (r : BitVec m) : Prop :=
  ∃ O T, ∃ e ∈ runsWith P ps T input O m, e.halted ∧ e.side = x ∧ e.out = r

namespace Letter

open Classical in
/-- The number of queries in `A` whose answers have been begun. -/
@[expose] noncomputable def begun (A : I → Prop) : List (BitVec (64 * 1) × BitVec (64 * 1)) → ℕ
  | [] => 0
  | e :: log => begun A log +
      if bit e.1 = none ∧ (pending log).2 = [] ∧ ∃ y, A y ∧ (pending log).1 = bitsOf y then 1 else 0

/-- The exchanges, the latest first, in which the bits `s` are sent and the message `l` is fetched. -/
@[expose] def Spoken (s l : List Bool) (z : Transcript (oracleAndCoin (64 * 1))) : Prop :=
  ∃ answers : List (BitVec (64 * 1)), (answers.drop s.length).map bit = l.map some ++ [none] ∧
    z.reverse = (s.map some ++ .replicate (l.length + 1) none).zipWith
      (fun c a => ⟨some none, word _ (bitsOf c), a⟩) answers

/-- The tray after the first letter of the message `l` has been handed out. -/
abbrev Tray.after (sent l : List Bool) : Tray := l.casesOn ([], none) fun _ l => (sent, some l)

/-- The exchanges `g` of a program and `x` of its host, which acts as `clerk` does: a message to the first oracle is
passed on, without its address, and one to the second oracle is answered by a run of `B`. -/
inductive Relays (O : I ⊕ J → Type) [∀ y, Enc (O y)] (B : Prog (Adjoin (Adjoin Empty)) Empty) :
    Transcript (oracleAndCoin (64 * 1)) → Tray → Transcript (oracleAndCoin (64 * 1)) → Prop
  | start : Relays O B [] ([], none) []
  | coin {g tray x q a} : Relays O B g tray x → Relays O B (⟨none, q, a⟩ :: g) tray (⟨none, q, a⟩ :: x)
  | send {g s rest x q b} : Relays O B g (s, rest) x → bit q = some b →
      Relays O B (⟨some none, q, word _ (bitsOf (none : Option Bool))⟩ :: g) (s ++ [b], none) x
  | hand {g s l x q} : Relays O B g (s, some l) x → bit q = none →
      Relays O B (⟨some none, q, word _ (bitsOf l.head?)⟩ :: g) (.after s l) x
  | pass {g s l x q z} {y : I} : Relays O B g (s, none) x → bit q = none → s = bitsOf (.inl y : I ⊕ J) →
      Spoken (bitsOf y) l z → Relays O B (⟨some none, q, word _ (bitsOf l.head?)⟩ :: g) (.after s l) (z ++ x)
  | run {g s x q z m} {r : BitVec m} {y : J} {a : O (.inr y)} : Relays O B g (s, none) x → bit q = none →
      s = bitsOf (.inr y : I ⊕ J) → HaltsAfter B [(wordsOf y).length] (wordsOf y) z r → Says r a →
      Relays O B (⟨some none, q, word _ (bitsOf (bitsOf a).head?)⟩ :: g) (.after s (bitsOf a)) (z ++ x)

end Letter

open Letter

section

variable {O : I → Type} [∀ y, Enc (O y)] (P : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (L' : OracleClass I O)
  (u : I → ℕ)

/-- With the oracles of `L'` whose answer to a query `y` has at most `u y` bits, the expected number of queries in `A`
whose answers have been begun is at most `n`; runs that do not halt count as `0`. -/
@[expose] def CallsByLetters (A : I → Prop) (n : ℝ≥0∞) : Prop :=
  ∀ K : AnswerLaw (64 * 1), AnswersByLetters K L' → (∀ t, K.law.chance t ≠ 0 → AnswersFit L' u t.base.log) → ∀ T,
    (K.law.mean (m := 0) P [(wordsOf x).length] T (wordsOf x) fun r => begun A r.side.base.log) ≤ n

end

/-- The situation of Lemma 23.3 (paper 1, Lemma 23.3) on the machine. `G` has the oracles `I` and `J`; on average it
makes at most `T₀` steps, those that send and fetch bits included, and at most `n i` queries of the kind `i` to `J`. On
these `B`, which stands for all 𝔅_i and has the oracle `I`, returns answers that `G` accepts, in at most `T i` steps on
average. `L` holds the possible answers, `L'` the laws under which steps are counted; `L'` has a law within `u` for each
query to `J`, and answers each query that is `ok`. The messages of `G` have at most `b` bits. A guest of the machine
returns as many words as are fixed when it is called: the answers of `B` have at most `(|y| + 2)^e` bits, and `R`
computes, in `t` steps, a number `w` of words for the output of `G`. -/
structure Consulting {O : I ⊕ J → Type} [∀ y, Enc (O y)] {ι : Type} (e : ℕ) (R : Prog Empty Empty)
    (G B : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (L L' : OracleClass (I ⊕ J) O) (u : I ⊕ J → ℕ)
      (ok : I ⊕ J → Prop)
    (ok' : I → Prop) (good : β → Prop) (kind : J → ι) (T₀ : ℕ) (n : ι → ℝ≥0∞) (T : ι → ℕ) (w t b : ℕ) : Prop where
  outer : SolvesByLetters G x L L' u ok good T₀
  classical : B.classical
  calls : ∀ i, CallsByLetters G x L' u (Sum.elim ⊥ (kind · = i)) (n i)
  inner : ∀ y, ok (.inr y) → u (.inr y) ≤ (bitSize y + 2) ^ e ∧ SolvesByLetters B y (fun q => L (.inl q))
    (fun q => L' (.inl q)) (u ∘ .inl) ok' (fun a => .pure (some a) ∈ L' (.inr y)) (T (kind y))
  passed : ∀ q, ok (.inl q) → ok' q
  sub : ∀ y, L' y ⊆ L y
  total : ∀ y, ∃ μ ∈ L' (.inr y), ∀ a, some a ∈ μ.support → bitSize a ≤ u (.inr y)
  short : ∀ y, ok y → bitSize y ≤ b ∧ u y ≤ b ∧ ∀ μ ∈ L' y, μ none = 0 ∧ ∀ a, some a ∈ μ.support → bitSize a ≤ u y
  room : (∃ s : ℕ, DeterministicTime R x t (space := s) (· = w)) ∧ bitSize w < 64 * ((wordsOf x).length + 2) ^ e ∧
    ∀ y, good y → bitSize y < 64 * w

/-- `H e R G B` is a host with the guests `G` and `B`, whose texts it cannot read. In the situation `Consulting`, with
injective codes, it solves the problem of `G` with the first oracle alone. The expected number of steps is at most the
sum `T₀ + ∑ n i * T i` of Lemma 23.3, the whole number `S` bounding `∑ n i * T i`, up to what machine and host add:
once, the lengths of the three texts, twice the time `t` of `R` and a power of the length `ℓ` of input, output and
messages; at each run of `B`, of which there are at most `N` on average, the room for its result; on `T₀` and this room
a constant factor, as the host serves the letters of `G`, and the words of an address (`1` if `ℓ^c < 2^64`). Coin and
oracle are handed on to `B`, whose steps count once. A run that halts with answers that are possible for `L` is a run of
`G` in which each message to the second oracle is answered by a run of `B`; the first `64 w` bits of the outputs
agree. -/
@[expose] def HostsLetters
    (H : ℕ → Prog Empty Empty → (G B : Prog (Adjoin (Adjoin Empty)) Empty) → Prog (Adjoin (Adjoin Empty)) Empty)
    (c : ℕ → ℕ) : Prop :=
  (∀ e R B, Plugged (H e R · B)) ∧ (∀ e R G, Plugged (H e R G)) ∧
  ∀ (I J α β ι : Type) (O : I ⊕ J → Type) [Enc I] [Enc J] [Enc α] [Enc β] [∀ y, Enc (O y)] [Enc.Injective I]
    [Enc.Injective J]
    [∀ y, Enc.Injective (O y)] [Fintype ι] e R G B (x : α) (L L' : OracleClass (I ⊕ J) O) u ok ok' (good : β → Prop)
      (kind : J → ι)
    T₀ n T w t b (S N : ℕ), Consulting e R G B x L L' u ok ok' good kind T₀ n T w t b → ∑ i, n i * T i ≤ S →
    CallsByLetters G x L' u (Sum.elim ⊥ ⊤) N → let ℓ := bitSize x + w + b + 2
    SolvesByLetters (H e R G B) x (fun q => L (.inl q)) (fun q => L' (.inl q)) (u ∘ .inl) ok' good
      (R.length + G.length + B.length + 2 * t + ℓ ^ c e + c e * Prog.wt (ℓ ^ c e) * (T₀ + N * (b + 2) ^ e) +
        S : ℕ) ∧
    ∀ z m (r : BitVec m), HaltsAfter (H e R G B) [(wordsOf x).length] (wordsOf x) z r → m ≤ 64 * w →
      (∃ k, AnswersFit (fun q => L (.inl q)) (fun _ => k) z.base.log) → ∃ g tray,
        HaltsAfter (ar := oracleAndCoin (64 * 1)) G [(wordsOf x).length] (wordsOf x) g r ∧ Relays O B g tray z

end QL.Common
