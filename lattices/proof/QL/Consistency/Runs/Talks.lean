/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Trials
public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Routines.MV13.Voronoi
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import QLStatement.Base.Lattice.Sublattices
public import QLStatement.Base.Model.Listing
public import QL.Close.Letters.Clerk.Asked
import QL.Quantum.Closings.Passage
import QL.Machine.Recorded.Determined
import QL.Close.Words.Long
import QL.Machine.Recorded.TraceSide

/-! # Programs whose messages to an oracle travel in parts: the exceptions excuse no run with possible answers, and
the clauses on the time speak of the runs that matter -/

public section

namespace QL

open Common Crypto

section
variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {P : BitwiseOracleProgram} {x : α}
  {L : OracleClass I O}

/-- If all answers are allowed, every run executes the text. -/
theorem Common.ByLetters.executes_univ {P} {t : Alg (Ask I O) γ} (h : ByLetters P x (fun _ => .univ) t) (m) :
    QL.Executes (oracleAndCoin (64 * 1)) ⊤ [(wordsOf x).length] (wordsOf x) P
      ((t.subst Letter.chat).Shown (askDisplay (fun _ => 32) _)) (m := m) fun r y => bitSize y < m → Says r y := by
  refine (h m).mono ?_
  rintro l _ r (⟨y, ⟨⟩, shown⟩ | ⟨-, never⟩) spelt
  · exact ⟨y, Behavior.to_loose shown, spelt y rfl⟩
  · exact (never _ (Letter.kept_univ _)).elim

/-- A program that finds something with probability `p > 0` is classical. -/
theorem Common.BitwiseOracleProgram.Meets.classical [Enc.Injective I] [∀ x, Enc.Injective (O x)] {p : ℝ}
    {good : γ → Prop} (h : P.Meets x L p good) (pos : 0 < p) : P.prog.classical := by
  by_contra quantum
  obtain ⟨_, h⟩ := h
  have ⟨K, speaks, _⟩ := Letter.exists_speaks L
  exact (ENNReal.ofReal_pos.2 pos).not_ge ((h K speaks).trans (iSup_le fun _ => (OracleLaw.mean_eq_zero quantum).le))

/-- The clause on Las Vegas programs is not void: if every query has an answer and the answers are short, it speaks of
an oracle. -/
theorem Common.VegasByLetters.exists_oracle [Enc.Injective I] [∀ x, Enc.Injective (O x)] [L.Total] {P u N}
    (h : VegasByLetters P x L u N) (short : ∀ q, ∀ μ ∈ L q, ∀ y, some y ∈ μ.support → bitSize y ≤ u q) :
    ∃ K : AnswerLaw (64 * 1), Letter.AnswersByLetters K L ∧ K.law.LasVegas P [(wordsOf x).length] (wordsOf x) N :=
  have ⟨K, speaks, kept⟩ := Letter.exists_speaks L
  ⟨K, speaks, h K speaks (kept u short)⟩

omit [Enc γ] in
/-- For a text without coins, the clause is that on the exchanges alone. -/
theorem Common.Letter.subst_chat_inr (t : Alg (askSig I O) γ) : t.inr.subst Letter.chat = t.subst Letter.exchange :=
  Alg.subst_subst ..

/-- A run of positive weight in which the answers are possible for `L` writes an output of the text for such answers,
if this output is shorter than the `m` bits that are read. -/
theorem Common.ByLetters.out {P} {t : Alg (Ask I O) γ} (h : ByLetters P x L t) {𝒪 T m r u}
    (run : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 m) (weight : r.weight ≠ 0)
    (kept : Letter.AnswersFit L (fun _ => u) r.side.base.log) :
    ∃ y, t.Out (Letter.possible L) y ∧ (bitSize y < m → Says r.out y) := by
  obtain ⟨l, _, ⟨y, ⟨⟩, shown⟩ | ⟨-, never⟩, spelt, side⟩ := (h m).side run weight fun _ _ => trivial
  · exact ⟨y, Letter.out_of_shown shown (by simpa [Letter.logOf, side] using kept), spelt y rfl⟩
  · exact (never u (by simpa [side] using kept)).elim

/-- CONSISTENCY of `ByLetters`: the output is not chosen after the number `m` of bits that are read. For given exchanges
with possible answers there is one `y` that all runs of positive weight with these exchanges write, if it is shorter
than `m`. -/
theorem Common.ByLetters.says {P} {t : Alg (Ask I O) γ} (h : ByLetters P x L t) {z u}
    (kept : Letter.AnswersFit L (fun _ => u) (Transcript.base z).log) : ∃ o : Option γ, ∀ 𝒪 T m,
      ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 m,
        r.weight ≠ 0 → r.side = z → ∃ y ∈ o, bitSize y < m → Says r.out y := by
  classical
  let shows (y : γ) := ∃ l, (t.subst Letter.chat).Shown (askDisplay (fun _ => 32) (64 * 1)) l (some y) ∧
    Machine.exchanges (l.map (·.1)) = z.reverse
  refine ⟨if h : ∃ y, shows y then some h.choose else none, fun 𝒪 T m r run weight same => ?_⟩
  obtain ⟨l, _, ⟨y, ⟨⟩, shown⟩ | ⟨-, never⟩, spelt, side⟩ := (h m).side run weight fun _ _ => trivial
  · have some : ∃ y, shows y := ⟨y, l, shown, same ▸ side⟩
    obtain ⟨l', shown', side'⟩ := some.choose_spec
    obtain ⟨e, -⟩ := Machine.firm_askDisplay _ _ _ shown shown' (r := []) (r' := []) (by rw [side, side', same])
    exact ⟨y, by rw [dite_eq_left some, e]; rfl, spelt y rfl⟩
  · exact (never u (by simpa [side, same] using kept)).elim

omit [Enc γ] in
/-- A program that has begun a text which returns at once has made no call, whether it halts or not, if its answers are
possible for `L`. -/
theorem Common.BegunByLetters.side_eq_nil {P} {y : γ} (h : BegunByLetters P x L (.pure y)) {𝒪 T r u}
    (run : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 0)
    (kept : Letter.AnswersFit L (fun _ => u) r.side.base.log) : r.side = [] := by
  obtain ⟨_, ⟨rfl, -⟩, side⟩ := h 𝒪 T r run ⟨u, kept⟩
  exact List.reverse_eq_nil_iff.1 side.symm

end

/-- The exception in `PolyOracleProgram.Relays` does not apply to the exchanges with an oracle that runs circuits. -/
theorem Common.RunsListed.possible_of_chance {G : Type} [Gates G] [Enc G] {a W ρ ω : ℕ} [Gates.Matrices G]
    {σ : QState a} {K : AnswerLaw W} (hK : RunsListed G ρ ω σ K) {t} (occurs : K.law.chance t ≠ 0) :
    Possible G ρ ω σ t := by
  induction t with
  | nil => exact fun _ _ _ last => by simp [Transcript.base, Transcript.log] at last
  | cons e t ih =>
    have earlier := ih (left_ne_zero_of_mul occurs)
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, r⟩ := e
    exacts [earlier, hK.possible (right_ne_zero_of_mul occurs) earlier]

/-- In `HasRun` no listing is left unfinished. -/
theorem Common.waiting_flatten {G : Type} [Gates G] [Enc G] {a W ρ ω : ℕ} {parts : List (List (BitVec W × BitVec W))}
    {l : List (Density.Routine a G)}
    (listed : List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) parts l) : waiting parts.flatten = [] := by
  obtain _ | @⟨_ | ⟨e, es⟩, _, _, _, first, -⟩ := listed
  · rfl
  · exact first.elim
  · simp [waiting, first.1]

/-- Theorems 6.6 and 8.3 of paper 2: the exchanges with trials are among those for which the time is bounded. -/
theorem P02.End.kept_of_trials {n c u : ℕ} {ε κ K : ℝ} {b P : ℚ} {T : List (QVec n) × ℚ → PMF (QOut n)}
    (trials : ∀ B s, TrialPair b B s → IsTrial ε b P κ K B s (realLaw (T (B, s)))) {log : List (BitVec 64 × BitVec 64)}
    (kept : Letter.AnswersFit (fun q => {μ | leafCount q ≤ c → μ = (T q).map some}) u log) :
    Letter.AnswersFit ((End.Procedures n b c).spec 1) u log := by
  refine kept.mono ?_
  rintro q μ law ⟨pair, short⟩
  refine (PMF.pr_eq_one fun _ possible => ?_).ge
  obtain ⟨o, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 (law short ▸ possible)
  refine ⟨o, rfl, by_contra fun bad => ?_⟩
  have zero := MeasureTheory.measure_mono_null (s := {((o.1.map Rat.cast, o.2) : TrialOut n)})
    (by rintro _ rfl; exact bad) (MeasureTheory.ae_iff.1 (trials q.1 q.2 pair).vec)
  rw [realLaw, PMF.toMeasure_apply_singleton _ _ (.singleton _)] at zero
  exact (PMF.mem_support_map_iff ..).2 ⟨o, drawn, rfl⟩ zero

end QL
