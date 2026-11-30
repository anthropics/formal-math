/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Shown
import QL.Close.Format.Reading
public import QL.Close.Words.Hosted
public import QL.Close.Format.Marks
import QL.Data.Read.Spells
import QL.Data.Ring.Sum
public import QL.Close.Texts.Stateful

/-! # From texts to classical programs of the trusted machine

A fast text with coins and an oracle is carried out by one program: in polynomial time in every run, with the queries of
the text, and with a law of the output that is possible for the text. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

/-! ## Oracles exist -/

section
variable {I : Type} {O : I → Type} {A : Search I O} {p : ℝ}

instance (𝒪 : RandomFunction I O) : 𝒪.spec.Total := ⟨fun x => ⟨𝒪 x, rfl⟩⟩

instance {X Y : Type} (D : X → PMF Y) : (asOracle D).Total := ⟨fun _ => ⟨_, rfl⟩⟩

instance : OracleClass.Total (O := O) fun _ => .univ := ⟨fun _ => ⟨.pure none, trivial⟩⟩

instance {O : Empty → Type} (L : OracleClass Empty O) : L.Total := ⟨nofun⟩

/-- A stateless oracle that never errs. -/
theorem Search.Total.exists_orc (h : A.Total) (hp : p ≤ 1 := by norm_num) : ∃ 𝒪 : RandomFunction I O, 𝒪.Solves A p := by
  classical
  refine ⟨fun x => .pure (if hx : A.IsInstance x then some (h x hx).choose else none), fun x hx => hp.trans ?_⟩
  simp [wins, PMF.prob, hx, (h x hx).choose_spec]

theorem Search.Total.spec (h : A.Total) (hp : p ≤ 1 := by norm_num) : (A.spec p).Total :=
  have ⟨𝒪, solves⟩ := h.exists_orc hp
  ⟨fun x => ⟨𝒪 x, solves x⟩⟩

end

/-! ## One program, one text -/

/-- What determines a program: the host's text, and the exponents of width and time. -/
structure Made : Type where
  host : Tape.Source
  (e C : ℕ)

/-- The classical program with the coin and the oracle. -/
@[expose] def Made.oalg (s : Made) : PolyOracleProgram := ⟨s.host.oracle, s.e, s.C⟩

/-- The program halts in time on every input. -/
@[expose] def Made.Clocked (s : Made) : Prop := ∀ (u : ℕ) (input : List Crypto.Word),
  HaltsWith (oracleAndCoin (s.oalg.width input.length u)) s.oalg.prog [input.length, u] (s.oalg.time input.length u)
    input

/-- Words of `W` bits hold the queries, the answers as far as they are read, and the output. -/
structure FitsWords {γ I : Type} {O : I → Type} [Enc γ] [Enc I] (bd : I → ℕ) (t : Alg (Ask I O) (Option γ))
    (ans : AllowedAnswers (Ask I O)) (W : ℕ) : Prop where
  query : ∀ y, t.Asked ans (.inr y) → 2 * leafCount y ≤ W
  answer : ∀ y, t.Asked ans (.inr y) → 2 * bd y ≤ W
  output : t.Sure ans (2 * leafCount · ≤ W)
  coins : ∀ n, t.Asked ans (.inl n) → ∀ a, ans (.inl n) a

/-- The program `P` halts in time, and its run inside a text is worth at most what `t` on words is worth, as long as
the answers lie in `ans`. -/
structure Echoes {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (ans : AllowedAnswers (Ask I O))
      (t : Alg (Ask I O) (Option γ)) : Prop where
  halts : P.Halts u x
  recites : ∃ _ : ∀ x, Dec (O x), ∀ κ input, Gives κ input x → FitsWords bd t ans (P.width κ u) ∧
    Machine.Recites (P.width κ u) (Admitted bd t ans) (P.time κ u) P.prog [κ, u] input
      ((t.subst (inWords bd)).bind fun o => .pure (Machine.markO o))

/-- The program `P`, told `u` and given `x`, carries out the text `t`. -/
structure Carries {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (t : Alg (Ask I O) (Option γ)) : Prop where
  runs : ∀ (L : OracleClass I O) [L.Total] (ok : I → Prop) (Q : ℕ∞) (Φ : PMF (Option γ) → Prop),
    t.Asks (askLaws bd L).ans (Sum.elim ⊤ ok) → t.wp ((Laws.on (askLaws bd L).ans).fn queryPrice) 0 0 ≤ Q →
    (∀ μ, Below t (askLaws bd L) μ → Φ μ) → P.Runs u x L ok Q Φ
  spends : ∀ (L : OracleClass I O) (p : I → ℕ) (Q : ℕ),
    t.wp ((Laws.on (askLaws bd L).ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤ Q → P.Spends u x L p Q
  noCoin : t.Asks (askAns bd) (Sum.elim ⊥ ⊤) → P.NoCoin u x
  executes : P.Executes u x bd t
  runsIn : ∀ (𝒮 : Set (RandomFunction I O)) (Φ : PMF (Option γ) → Prop), (∀ μ, BelowIn t bd 𝒮 μ → Φ μ) →
    P.RunsIn u x 𝒮 Φ
  runsLog : ∀ (𝒮 : Set (RandomFunction I O)) (Φ : PMF (Option γ) → Prop), (∀ μ, BelowLog t bd 𝒮 μ → Φ μ) →
    P.RunsLog u x 𝒮 Φ
  recalls : (∀ y (z : O y), leafCount z ≤ bd y) → ∀ F (Φ : PMF (Option γ) → Prop),
    (∀ μ, (∀ f : Option γ → ℝ≥0∞, ∑' o, μ o * f o ≤ t.wp (logFn (recalled F)) 0 (fun o _ => f o) []) → Φ μ) →
    P.Outputs u x (Recalls · F) Φ
  echoes : Echoes P u x bd (askAns bd) t

/-- When `t` asks, the answers that `L` allows, read up to `bd`, lie in `ans`. -/
@[expose]
def Lawful {γ I : Type} {O : I → Type} [∀ x, Enc (O x)] (bd : I → ℕ) (ans : AllowedAnswers (Ask I O))
    (t : Alg (Ask I O) γ) (L : OracleClass I O) : Prop := ∀ q, t.Asked ans q → ∀ a, (askLaws bd L).ans q a → ans q a

/-- The program `P`, told `u` and given `x`, halts in polynomial time for every oracle and carries out the text `t` as
long as the answers lie in `ans`. -/
structure CarriesOn {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (ans : AllowedAnswers (Ask I O)) (t : Alg (Ask I O) (Option γ))
    (coin : Bool) : Prop where
  runs : ∀ (L : OracleClass I O) [L.Total] (ok : I → Prop) (Q : ℕ∞) (Φ : PMF (Option γ) → Prop), Lawful bd ans t L →
    t.Asks ans (Sum.elim ⊤ ok) → t.wp ((Laws.on ans).fn queryPrice) 0 0 ≤ Q →
    (∀ μ, Below t (askLaws bd L) μ → Φ μ) → P.Runs u x L ok Q Φ
  noCoin : coin = false → P.NoCoin u x
  spends : ∀ (L : OracleClass I O) (p : I → ℕ) (Q : ℕ), Lawful bd ans t L →
    t.wp ((Laws.on ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤ Q → P.Spends u x L p Q
  shows : ∀ L : OracleClass I O, Lawful bd ans t L → P.Shows u x bd L t
  echoes : Echoes P u x bd ans t

section
variable {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
  {P : PolyOracleProgram} {u : ℕ} {x : α}

theorem CarriesOn.executes {bd ans coin} {t : Alg (Ask I O) (Option γ)} (h : CarriesOn P u x bd ans t coin)
    {L : OracleClass I O} [L.Total] (hL : Lawful bd ans t L) : P.ExecutesOn u x bd L t := (h.shows L hL).executesOn

/-- Nothing is said of the queries. -/
theorem Carries.law {bd : I → ℕ} {t : Alg (Ask I O) (Option γ)} (h : Carries P u x bd t) {L : OracleClass I O}
    [L.Total] {Φ : PMF (Option γ) → Prop} (hΦ : ∀ μ, Below t (askLaws bd L) μ → Φ μ) : P.Runs u x L ⊤ ⊤ Φ :=
  h.runs L ⊤ ⊤ Φ (by rintro (_ | _) _ <;> trivial) (by simp) hΦ

/-- A program that carries out a text halts in time. -/
theorem Carries.halts {bd : I → ℕ} {t : Alg (Ask I O) (Option γ)} (h : Carries P u x bd t) : P.Halts u x :=
  (h.law (L := fun _ => .univ) (Φ := ⊤) fun _ _ => trivial).halts

/-- There is no oracle. -/
theorem Carries.returns {bd : Empty → ℕ} {t : Alg (Ask Empty fun _ => Unit) (Option γ)} (h : Carries P u x bd t)
    {L : OracleClass Empty fun _ => Unit} {Φ : PMF (Option γ) → Prop} (hΦ : ∀ μ, Below t (askLaws bd L) μ → Φ μ) :
    P.Returns u x Φ := by
  obtain rfl : L = nofun := funext nofun
  have free : queryPrice (I := Empty) (O := fun _ => Unit) = 0 := funext fun | .inl _ => rfl
  refine h.runs _ _ _ Φ (fun | .inl _, _ => trivial) ?_ hΦ
  simp [free, wp_zero]

end

/-! ## A program that acts as the text on words -/

section
variable {γ I : Type} {O : I → Type} [Enc γ] [Enc I] {bd : I → ℕ} {t : Alg (Ask I O) (Option γ)}
  {ans : AllowedAnswers (Ask I O)} {W N : ℕ} {P ps input}

private theorem FitsWords.mono {W' : ℕ} (h : FitsWords bd t ans W) (le : W ≤ W') : FitsWords bd t ans W' where
  query y asked := (h.query y asked).trans le
  answer y asked := (h.answer y asked).trans le
  output o out := (h.output o out).trans le
  coins := h.coins

variable [∀ x, Enc (O x)] [∀ x, Dec (O x)]

variable (bd t) in
/-- The text on words, which writes its output. -/
private def written : Alg bitSig (List Bool) := (t.subst (inWords bd)).bind fun o => .pure (Machine.markO o)

variable (bd t ans W N P ps input) in
/-- The program acts as the text on words, as long as the answers lie in `ans`. -/
private abbrev ActsOn : Prop := Machine.Acts W (Admitted bd t ans) N P ps input (written bd t)

variable (bd t) in
/-- The law `μ` is possible for the output of the text on words when the oracle is `K`. -/
private def BelowOn (K : AnswerLaw W) (μ : PMF (Option γ)) : Prop := ∀ f : Option γ → ℝ≥0∞,
  ∑' o, μ o * f o ≤ (t.subst (inWords bd)).wp (Machine.bitFn K) 0 (fun o _ => f o) []

private theorem exists_belowOn [Enc.Injective γ] (h : ActsOn bd t ans W N P ps input) (wide : FitsWords bd t ans W)
    {K : AnswerLaw W} (hK : Machine.Keeping (Admitted bd t ans) K.law) :
    ∃ μ, BelowOn bd t K μ ∧ ∀ y, K.law.prob (m := W) P ps N input (Says ·.out y) = μ (some y) := by
  classical
  obtain ⟨ν, hν⟩ := h.exists_law hK
  refine ⟨ν.map said, fun f => ?_, fun y => ?_⟩
  · have read_back o (out : (t.subst (inWords bd)).Out (bitAns (Admitted (W := W) bd t ans)) o) :
        said (Common.word W (Machine.markO o)) = o :=
      said_word ((Machine.length_markO_le o).trans
        (wide.output.subst_asked (sure_inWords_on wide.coins wide.query) o out))
    calc ∑' o, ν.map said o * f o = ∑' r, ν r * f (said r) := PMF.tsum_map_mul ..
      _ ≤ (written bd t).wp (Machine.bitFn K) 0 (fun l _ => f (said (Common.word W l))) [] :=
        (hν fun r => f (said r)).2
      _ ≤ _ := wp_mono_apply hK.good (fun o out _ => (congrArg f (read_back o out)).le) _
  · exact (hν fun r => if Says r y then 1 else 0).1.trans (map_said_apply ν y).symm

variable {L : OracleClass I O} {𝒮 : Set (RandomFunction I O)} {K : AnswerLaw W} {μ : PMF (Option γ)}

private theorem FitsWords.lawful (wide : FitsWords bd t ans W) (hK : Obeys K L) {y} (asked : t.Asked ans (.inr y)) {s a}
    (ha : K s (Common.word W (enc y).prefixCode) a ≠ 0) :
    (askLaws bd L).ans (.inr y) (readUp (bd y) (bitList a)) := by
  obtain ⟨μ, hμ, same_law⟩ := hK.map_readUp (wide.query y asked) (wide.answer y asked) s
  exact ⟨_, ⟨μ, hμ, same_law.symm⟩, (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩⟩

private theorem FitsWords.keeping (wide : FitsWords bd t ans W) (hK : Obeys K L) (hL : Lawful bd ans t L) :
    Machine.Keeping (Admitted bd t ans) K.law := fun _ _ _ ha y query asked =>
  hL _ asked _ (wide.lawful hK asked ((query.2.trans (isQuery_word (wide.query y asked)).2.symm) ▸ ha :))

omit [Enc γ] in
/-- An oracle on words that obeys `L` is worth at most what `L` is worth. -/
theorem Obeys.wp_inWords {t : Alg (Ask I O) γ} (hK : Obeys K L)
    (wide : ∀ y, t.Asked (askLaws bd L).ans (.inr y) → 2 * leafCount y ≤ W ∧ 2 * bd y ≤ W) (f : γ → ℝ≥0∞) :
    (t.subst (inWords bd)).wp (Machine.bitFn K) 0 (fun a _ => f a) [] ≤ t.wp ((askLaws bd L).fn 0) 0 f := by
  let law (q : BitVec W) : Set (PMF (BitVec W)) := Set.range (K · q)
  calc _ ≤ (t.subst (inWords bd)).wp ((bitLaws law).fn 0) 0 f := by
        refine wp_le_of_inv (f := fun a _ => f a) ⊤ (Laws.good _ 0) (fun q _ F x _ => ?_) (fun _ _ _ _ => le_rfl)
          trivial
        exact Machine.bitFn_le (ok := ⊤) (law := law) (fun s _ _ => ⟨s, rfl⟩) (fun _ _ => trivial)
          fun _ y => le_iSup₂_of_le y trivial le_rfl
    _ ≤ _ := by
        refine Common.wp_inWords ?_ f
        rintro y asked _ ⟨s, rfl⟩
        exact hK.map_readUp (wide y asked).1 (wide y asked).2 s

private theorem BelowOn.below (hμ : BelowOn bd t K μ) (wide : FitsWords bd t ans W) (hK : Obeys K L)
    (hL : Lawful bd ans t L) : Below t (askLaws bd L) μ := fun f => (hμ f).trans <| hK.wp_inWords
  (fun y asked => have asked' := (mono_of_asked hL).2 _ asked; ⟨wide.query y asked', wide.answer y asked'⟩) f

/-- The states of an oracle that obeys `𝒮`, as a function of its earlier queries and answers. -/
private theorem ObeysIn.exists_state (hK : ObeysIn K 𝒮) (wide : FitsWords bd t (askAns bd) W) :
    ∃ st : List (BitVec W × BitVec W) → RandomFunction I O, (∀ l, st l ∈ 𝒮) ∧ ∀ y, t.Asked (askAns bd) (.inr y) →
      ∀ x : Crypto.Transcript (oracleAndCoin W), (K x (Common.word W (enc y).prefixCode)).map
        (fun a => readUp (bd y) (bitList a)) = (st x.base.log).clip bd y := by
  choose st mem answers using hK
  refine ⟨st, mem, fun y asked x => ?_⟩
  have frozen : Obeys (fun _ => K x) (st x.base.log).spec := fun _ q z hq => ⟨_, rfl, answers _ x rfl q z hq⟩
  obtain ⟨_, rfl, same_law⟩ := frozen.map_readUp (wide.query y asked) (wide.answer y asked) x
  exact same_law

private theorem BelowOn.belowIn (hμ : BelowOn bd t K μ) (wide : FitsWords bd t (askAns bd) W) (hK : ObeysIn K 𝒮) :
    BelowIn t bd 𝒮 μ := by
  obtain ⟨st, mem, law⟩ := hK.exists_state wide
  exact ⟨_, fun x : Crypto.Transcript (oracleAndCoin W) => st x.base.log, [], fun _ => mem _,
    fun f => (hμ f).trans (wp_inWords_state (fun _ _ => rfl) law _ _)⟩

private theorem BelowOn.belowLog (hμ : BelowOn bd t K μ) (wide : FitsWords bd t (askAns bd) W) (hK : ObeysIn K 𝒮)
    (blind : ∀ x x', x.base.log = x'.base.log → K x = K x') : BelowLog t bd 𝒮 μ := by
  classical
  obtain ⟨st, mem, law⟩ := hK.exists_state wide
  let Occurs (l : List (BitVec W × BitVec W)) (y : I) : Prop :=
    t.Asked (askAns bd) (.inr y) ∧ ∃ x : Crypto.Transcript (oracleAndCoin W), x.base.log = l
  let step (l : List (BitVec W × BitVec W)) (y : I) : PMF (Option (O y) × List (BitVec W × BitVec W)) :=
    if h : Occurs l y then (K h.2.choose (Common.word W (enc y).prefixCode)).map fun a =>
      (readUp (bd y) (bitList a), (Common.word W (enc y).prefixCode, a) :: l)
    else ((st l).clip bd y).map (·, l)
  have steps : StepsIn bd 𝒮 step := by
    refine fun l => ⟨st l, mem l, fun y => ?_⟩
    simp only [step]
    split_ifs with occurs
    · exact (PMF.map_comp ..).trans ((law y occurs.1 _).trans (by rw [occurs.2.choose_spec]))
    · exact (PMF.map_comp ..).trans (PMF.map_id _)
  refine ⟨_, step, [], steps, fun f => (hμ f).trans (wp_inWords_log steps (fun y asked x => ?_) _ _)⟩
  have occurs : Occurs x.base.log y := ⟨asked, x, rfl⟩
  simp only [step, dite_eq_left occurs, blind _ _ occurs.2.choose_spec]

variable {α : Type} [Enc α] {A : PolyOracleProgram} {u : ℕ} {x : α}

variable (A u x bd ans t) in
/-- On every input that gives `x` the program acts as the text on words that are wide enough. -/
private abbrev Renders : Prop := ∀ κ input, Gives κ input x →
  ActsOn bd t ans (A.width κ u) (A.time κ u) A.prog [κ, u] input ∧ FitsWords bd t ans (A.width κ u)

private theorem Renders.echoes (h : Renders bd t ans A u x) : Echoes A u x bd ans t :=
  ⟨fun κ input given => (h κ input given).1.halts, inferInstance,
    fun κ input given => ⟨(h κ input given).2, (h κ input given).1.recites⟩⟩

private theorem Renders.outputs [Enc.Injective γ] (h : Renders bd t ans A u x) {𝒦 : ∀ {W}, AnswerLaw W → Prop}
    {Φ : PMF (Option γ) → Prop} (hΦ : ∀ {W} (K : AnswerLaw W), FitsWords bd t ans W → 𝒦 K →
      Machine.Keeping (Admitted bd t ans) K.law ∧ ∀ μ, BelowOn bd t K μ → Φ μ) : A.Outputs u x 𝒦 Φ := by
  intro κ input given K hK
  obtain ⟨acts, wide⟩ := h κ input given
  obtain ⟨μ, below, law⟩ := exists_belowOn acts wide (hΦ K wide hK).1
  exact ⟨μ, (hΦ K wide hK).2 μ below, law⟩

private theorem Renders.shows (h : Renders bd t ans A u x) (hL : Lawful bd ans t L) : A.Shows u x bd L t := by
  intro κ input given
  obtain ⟨acts, wide⟩ := h κ input given
  have asked := (mono_of_asked hL).2
  refine (acts.executes (allowed' := Admitted bd t ans ⊓ Admitted bd t (askLaws bd L).ans)
    inf_le_left fun q a fair => ⟨fun y hq o => hL _ o _ (fair.readUp hq (wide.answer y o)),
      fun y hq o => fair.readUp hq (wide.answer y (asked _ o))⟩).mono ?_
  rintro l _ _ onWords rfl
  obtain ⟨o, run, rfl⟩ := shown_map.1 onWords
  have shown := shown_of_inWords (fun n _ a => ⟨_, rfl, PMF.mem_support_uniformOfFintype (α := Fin n → Bool) a⟩)
    (fun y o => wide.query y (asked _ o)) (fun y o => wide.answer y (asked _ o)) inf_le_right run
  refine ⟨o, Behavior.to_loose shown, ?_⟩
  have fits := (Machine.length_markO_le o).trans
    (wide.output o ((mono_of_asked hL).1 o (shown.out fun _ _ _ h => by exact h.2 _ rfl)))
  cases o
  exacts [Machine.word_nil _, prefix_bitList_word fits]

private theorem Renders.halts (h : Renders bd t ans A u x) : A.Halts u x := fun κ input given =>
  (h κ input given).1.halts

private theorem Renders.runs [Enc.Injective γ] (h : Renders bd t ans A u x) [total : L.Total] {ok : I → Prop} {Q : ℕ∞}
    {Φ : PMF (Option γ) → Prop} (hL : Lawful bd ans t L) (asks : t.Asks (askLaws bd L).ans (Sum.elim ⊤ ok))
    (hQ : t.wp ((Laws.on (askLaws bd L).ans).fn queryPrice) 0 0 ≤ Q) (hΦ : ∀ μ, Below t (askLaws bd L) μ → Φ μ) :
    A.Runs u x L ok Q Φ where
  halts := h.halts
  total := total
  calls := (h.shows hL).calls h.halts asks hQ
  output := h.outputs fun _ wide hK => ⟨wide.keeping hK hL, fun μ hμ => hΦ μ (hμ.below wide hK hL)⟩

private theorem Renders.carriesOn [Enc.Injective γ] (h : Renders bd t ans A u x)
    {coin : Bool} (noCoin : coin = false → A.NoCoin u x) :
    CarriesOn A u x bd ans t coin :=
  have worst {L} (hL : Lawful bd ans t L) (p) :
      t.wp ((Laws.on (askLaws bd L).ans).fn p) 0 0 ≤ t.wp ((Laws.on ans).fn p) 0 0 :=
    wp_mono_fn (good_on ans p) le_rfl fun q o _ =>
      Laws.fn_mono (L := .on _) (L' := .on _) (fun _ hμ a ha => hL q o a (hμ a ha)) le_rfl
  { runs _ _ _ _ _ hL asks hQ := h.runs hL (fun q o => asks q ((mono_of_asked hL).2 q o)) ((worst hL _).trans hQ)
    noCoin
    shows _ := h.shows
    echoes := h.echoes
    spends _ _ _ hL hQ := (h.shows hL).spends h.halts ((worst hL _).trans hQ) }

private theorem Renders.carries [Enc.Injective γ] (h : Renders bd t (askAns bd) A u x) : Carries A u x bd t :=
  have any {W} (K : AnswerLaw W) : Machine.Keeping (Admitted bd t (askAns bd)) K.law := fun _ _ _ _ _ _ _ =>
    leafCount_le_of_readUp
  { runs _ _ _ _ _ := h.runs fun q _ => askAns_of_laws q
    spends _ _ _ := (h.shows fun q _ => askAns_of_laws q).spends h.halts
    executes := (h.shows fun q _ => askAns_of_laws q).executesOn.executes
    noCoin silent := (h.shows fun q _ => askAns_of_laws q).noCoin h.halts fun q o => silent q (o.mono askAns_of_laws)
    echoes := h.echoes
    runsIn _ _ hΦ := h.outputs fun K wide hK => ⟨any K, fun μ hμ => hΦ μ (hμ.belowIn wide hK)⟩
    runsLog _ _ hΦ := h.outputs fun K wide hK => ⟨any K, fun μ hμ => hΦ μ (hμ.belowLog wide hK.1 hK.2)⟩
    recalls short _ _ hΦ := h.outputs fun K wide hK => ⟨any K, fun μ hμ => hΦ μ fun f =>
      (hμ f).trans (wp_inWords_recalled hK short (fun y o => ⟨wide.query y o, wide.answer y o⟩) f)⟩ }

end

/-! ## One program for a family of texts -/

private theorem FastOn.exists_wide {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ}
    {ans : ∀ i, AllowedAnswers (Ask (I i) (O i))} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))}
    (h : FastOn Γ bd ans t) :
    Γ.Bdd fun i W => FitsWords (bd i) (t i) (ans i) W := by
  obtain ⟨K, hK, asks⟩ := h.brisk.feas.asks
  have query i y (asked : (t i).Asked (ans i) (.inr y)) : leafCount y ≤ K i :=
    (Nat.le_add_left ..).trans (asks i _ asked)
  obtain ⟨B, hB, answer⟩ := h.readable.bound.bd.of_ext (.of_le hK query)
  obtain ⟨m, hm, output⟩ := h.brisk.feas.small
  exact ⟨fun i => 2 * max (K i) (max (B i) (m i)), by poly, fun i =>
    { query y asked := Nat.mul_le_mul_left 2 (le_max_of_le_left (query i y asked))
      answer y asked := Nat.mul_le_mul_left 2 (le_max_of_le_right (le_max_of_le_left (answer i y asked)))
      output o out := Nat.mul_le_mul_left 2 (le_max_of_le_right (le_max_of_le_right (output i o out)))
      coins := h.coins i }⟩

variable {ι : Type} {u : ι → ℕ} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {x : ∀ i, α i}

variable (u x) in
/-- The situations of the program: the words of an input that gives `x`, and `u`. The size counts the bits. -/
abbrev onInputs : Ctx :=
  Tape.fed (ι := {p : ι × List Crypto.Word // Gives p.2.length p.2 (x p.1)}) (fun p => 64 * p.1.2.length + u p.1.1)
    (fun p => u p.1.1) fun p => p.1.2

/-- The program reads `x` off the input. -/
theorem onInputs_le : (onInputs u x).Le (told u x) fun p => p.1.1.1 := by
  have hx : Poly (onInputs u x) fun p => x p.1.1.1 :=
    Tape.poly_fed.fst.of_prefix fun p => Machine.inputBits_length _ ▸ p.1.2.begins
  refine .of_sz (Poly.mk Tape.poly_fed.snd hx).1 ((PBd.sz.weaken.add (.const 1)).of_le fun p => ?_)
  have fits : (enc (x p.1.1.1)).size ≤ 32 * p.1.1.2.length := p.1.2.begins.size_le
  change (BinaryTree.ofUnary (u p.1.1.1) ⫶ enc (x p.1.1.1)).size ≤ 64 * p.1.1.2.length + u p.1.1.1 + 1
  simp only [BinaryTree.size_cons, BinaryTree.size_ofUnary]
  omega

theorem pbd_width (e : ℕ) : PBd (onInputs u x) fun p => 64 * (p.1.1.2.length + u p.1.1.1 + 2) ^ e :=
  (PBd.const 64).mul (((PBd.sz.weaken.of_le fun _ => by dsimp only; omega).add (.const 2)).pow e)

omit [∀ i, Enc.Injective (γ i)] in
private theorem FastOn.exists_renders {bd : ∀ i, I i → ℕ} {ans : ∀ i, AllowedAnswers (Ask (I i) (O i))}
    {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (h : FastOn (told u x) bd ans t) (coin : Bool)
    (hc : ∀ i, (t i).Asks (ans i) fun q => q.isLeft → coin) : ∃ᵈ s : Made, s.Clocked ∧ ∀ i,
      Renders (bd i) (t i) (ans i) s.oalg (u i) (x i) ∧ (coin = false → s.oalg.NoCoin (u i) (x i)) := by
  obtain ⟨W, hW, wide⟩ := h.exists_wide
  obtain ⟨e, -, room⟩ := hW.exists_le_base
  have wide' i κ input (given : Gives κ input (x i)) : FitsWords (bd i) (t i) (ans i) (64 * (κ + u i + 2) ^ e) := by
    have words : 1 ≤ κ := given.begins.pos
    refine (wide i).mono ?_
    calc W i ≤ (κ + u i + 2) ^ e := room i _ (by omega) (Nat.lt_of_succ_lt (sz_told_le given _))
      _ ≤ 64 * (κ + u i + 2) ^ e := by omega
  have brisk := ((h.le onInputs_le).inWords (pbd_width e) (fun p => (wide' _ _ _ p.1.2).query)
    coin fun _ => hc _)
  obtain ⟨s, C, halts, acts⟩ := Feas.exists_acts (ι := {p : ι × _ // Gives p.2.length p.2 (x p.1)})
    (u := fun p => u p.1.1) (input := fun p => p.1.2) (t := fun p => written (bd p.1.1) (t p.1.1))
    (allowed := fun p => Admitted (bd p.1.1) (t p.1.1) (ans p.1.1)) e coin
    (brisk.bind (k := fun _ o => .pure (Machine.markO o)) (.pure Poly.var.markO)) fun p => .bind (.subst_asked
      (sure_inWords_on (h.coins _) (wide' _ _ _ p.2).query) fun q o => asks_inWords (hc _ q o)) fun _ _ => .pure
  refine ⟨⟨s, e, C⟩, fun u input => (halts u input).1, fun i => ⟨?_, fun no => ?_⟩⟩ <;> rintro _ input ⟨rfl, given⟩
  exacts [⟨acts ⟨(i, input), rfl, given⟩, wide' i _ input ⟨rfl, given⟩⟩, (halts _ input).2 no]

/-- Closing, classical with an oracle; on other inputs the program halts in time too. -/
theorem Fast.exists_clocked {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))}
    (h : Fast (told u x) bd t) : ∃ᵈ s : Made, s.Clocked ∧ ∀ i, Carries s.oalg (u i) (x i) (bd i) (t i) :=
  have ⟨s, clocked, hs⟩ := h.on.exists_renders true fun _ _ _ _ => rfl
  ⟨s, clocked, fun i => (hs i).1.carries⟩

/-- Closing, classical with an oracle. -/
theorem Fast.exists_oalg {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))}
    (h : Fast (told u x) bd t) : ∃ᵈ s : Made, ∀ i, Carries s.oalg (u i) (x i) (bd i) (t i) :=
  h.exists_clocked.imp fun _ h => h.2

/-- Closing, classical with an oracle, for a text that is fast for the answers in `ans`. -/
theorem FastOn.exists_oalg {bd : ∀ i, I i → ℕ} {ans : ∀ i, AllowedAnswers (Ask (I i) (O i))}
    {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (h : FastOn (told u x) bd ans t) (coin : Bool)
    (hc : ∀ i, (t i).Asks (ans i) fun q => q.isLeft → coin) :
    ∃ᵈ s : Made, ∀ i, CarriesOn s.oalg (u i) (x i) (bd i) (ans i) (t i) coin :=
  have ⟨s, _, hs⟩ := h.exists_renders coin hc
  ⟨s, fun i => (hs i).1.carriesOn (hs i).2⟩

/-- Closing, classical without oracle. -/
theorem exists_draws {t : ∀ i, Alg coinSig (Option (γ i))} (h : Brisk (told u x) (fun _ => ⊤) t) :
    ∃ᵈ s : Made, ∀ i, s.oalg.Executes (I := Empty) (O := fun _ => Unit) (u i) (x i) (fun _ => 0) (t i).inl ∧
      ((t i).Asks ⊤ ⊥ → s.oalg.NoCoin (u i) (x i)) ∧
      ∀ Φ, (∀ μ, Below (t i) .fair μ → Φ μ) → s.oalg.Returns (u i) (x i) Φ := by
  have fast : Fast (I := fun _ => Empty) (O := fun _ _ => Unit) (told u x) (fun _ _ => 0) fun i => (t i).inl :=
    ⟨.inl h, .const _, .unit⟩
  obtain ⟨s, carries⟩ := fast.exists_oalg
  exact ⟨s, fun i => ⟨(carries i).executes, fun silent => (carries i).noCoin (.inl silent), fun Φ hΦ =>
    (carries i).returns (L := nofun) fun μ hμ => hΦ μ fun f => (hμ f).trans_eq (wp_inl _)⟩⟩

/-- The same without the clause on the execution. -/
theorem exists_returns {t : ∀ i, Alg coinSig (Option (γ i))} (h : Feas (told u x) (fun _ => ⊤) t) {E : ι → ℕ}
    (hE : PBd (told u x) E) (events : ∀ i, (t i).events (.on ⊤) ≤ E i) :
    ∃ᵈ s : Made, ∀ i Φ, (∀ μ, Below (t i) .fair μ → Φ μ) → s.oalg.Returns (u i) (x i) Φ :=
  have ⟨s, hs⟩ := exists_draws (h.brisk ⟨E, hE, events⟩)
  ⟨s, fun i => (hs i).2.2⟩

end QL.Common
