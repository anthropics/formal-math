/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Untold
public import QL.Close.Words.Classical
public import QL.Close.Long.Hosted
public import QL.Host.Told.Handing
public import QL.Host.Told.Numbers
public import QL.Host.Told.Prefaced
import QL.Close.Short.ToPoly
import QL.Data.Read.Spells
import QL.Data.Ring.Sum
import QL.Machine.Events.Occurs
import QLStatement.Base.Tie.Party.Marks

/-! # Programs that compute the number `u` in their bounds and do not use what they are told

A guest computes `u` from the input; then a given program, classical or quantum, is run as if it were told `u`.
Conversely, a guest puts the number that is told into the input of a given program. -/

public section

namespace QL

open Crypto Crypto.Comp ITree Machine Tape Alg
open Prog (Store)

namespace Common

/-- A guest that hands words over, and the exponent of its time. -/
abbrev Ticker : Type := Tape.Source × ℕ

/-- The guest hands over the input with ones behind it, which are counted. -/
abbrev Ticker.counting (g : Ticker) : Prog (Adjoin Empty) Empty := (g.1.handing .nil).andThen tallying

/-- Given `x` in any number of words, the guest finds `u` in time polynomial in `u` and this number. -/
@[expose] def Ticker.Finds {α : Type} [Enc α] (g : Ticker) (u : ℕ) (x : α) : Prop :=
  ∀ input, Gives input.length input x → Prefaces (erasing.andThen g.counting) [input.length, u] input []
    [input.length, u] input ((64 * input.length + u + 2) ^ g.2) ⊤

/-- The program `P` behind the instructions that erase what it is told and put what `g` finds in its place. -/
@[expose] def Bounded.after {Ω : Type} (P : Bounded Ω) (g : Ticker) : Bounded Ω :=
  ⟨(g.counting.before P.prog).behind [.atom (.acopy 2 3)], P.widthExponent, P.timeExponent + g.2 + 1⟩

theorem Bounded.untold_after {Ω : Type} (P : Bounded Ω) (g : Ticker) : (P.after g).Untold := rfl

theorem Bounded.prog_after {Ω : Type} (P : Bounded Ω) (g : Ticker) :
    (P.after g).prog = (erasing.andThen g.counting).before P.prog := (before_andThen.trans (before_erasing _)).symm

theorem Bounded.classical_after {Ω : Type} {P : Bounded Ω} (g : Ticker) (h : P.prog.Classical) :
    (P.after g).prog.Classical :=
  (classical_before ((classical_taking (g.1.classical_prog (classical_extHand (Prog.classical_tame _)))).andThen
    rfl) h).behind _ rfl

/-- CONSISTENCY. After its first step, the state of an `Untold` program does not depend on `u` (for fixed
widths of the calls). -/
theorem Bounded.Untold.step_start {Ω : Type} [DecidableEq Ω] {P : Bounded Ω} (h : P.Untold) (ar : Arity Ω Empty)
    (O : Oracle ar) (κ u u' : ℕ) (input : List Word) :
    Prog.step ar O nofun (.start P.prog [κ, u] input []) = Prog.step ar O nofun (.start P.prog [κ, u'] input []) := by
  have erased : (Prog.Atom.acopy 2 3).act (.start [κ, u] input) = (Prog.Atom.acopy 2 3).act (.start [κ, u'] input) := by
    simp only [Prog.Atom.act, Store.start]
    congr 1
    funext a
    rcases a with _ | _ | _ | a <;> simp [writeAt]
  simp only [Prog.step, show P.prog.at? 0 = _ from h, Prog.atomEffect, Prog.Control.C, List.getD_cons_zero, erased,
    List.map, Prog.Control.advance, List.set]
  rfl

section
variable {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] {g : Ticker} {u : ℕ} {x : α}
  (finds : g.Finds u x)

omit [Enc α] in
/-- The time of the guest is within the larger bound. -/
theorem time_after {Ω : Type} (P : Bounded Ω) (κ : ℕ) :
    P.time κ u + (64 * κ + u + 2) ^ g.2 ≤ (P.after g).time κ u := by
  simp only [Bounded.time, Bounded.after, pow_add]
  have own : 1 ≤ (64 * κ + u + 2) ^ P.timeExponent := Nat.one_le_pow _ _ (by omega)
  have guest : 1 ≤ (64 * κ + u + 2) ^ g.2 := Nat.one_le_pow _ _ (by omega)
  generalize (64 * κ + u + 2) ^ P.timeExponent = a, (64 * κ + u + 2) ^ g.2 = b at *
  nlinarith [Nat.mul_le_mul_left a guest, Nat.mul_le_mul_right b own, Nat.zero_le (a * b * (64 * κ + u))]

include finds

namespace PolyOracleProgram

variable {P : PolyOracleProgram} (halts : P.Halts u x)
include halts

theorem Halts.after : PolyOracleProgram.Halts (P.after g) u x := by
  rintro _ input ⟨rfl, given⟩
  have ⟨classical, ends⟩ := halts _ input ⟨rfl, given⟩
  have prefaces := finds input ⟨rfl, given⟩
  exact P.prog_after g ▸ ⟨classical_before prefaces.classical classical, prefaces.ceases ends (time_after P _)⟩

theorem Halts.prob_after {κ input} (given : Gives κ input x) (K : AnswerLaw (P.width κ u))
    (E : BitVec (P.width κ u) → Transcript (oracleAndCoin (P.width κ u)) → Prop) :
    (PolyOracleProgram.prob (P.after g) u input K fun r => E r.out r.side) =
      P.prob u input K fun r => E r.out r.side := by
  classical
  obtain rfl := given.1
  have ⟨classical, ends⟩ := halts _ input given
  have same := (finds input given).mean ends (time_after P _) classical K.law fun o y => if E o y then 1 else 0
  rwa [← P.prog_after g] at same

theorem Asks.after {L : OracleClass I O} {E : List I → Prop} (h : P.Asks u x L E) :
    PolyOracleProgram.Asks (P.after g) u x L E :=
  fun κ input given K hK =>
    (halts.prob_after finds given K fun _ y => QueriesIn E y.base.log).trans (h κ input given K hK)

theorem Outputs.after {𝒦 : ∀ {W}, AnswerLaw W → Prop} {Φ : PMF (Option γ) → Prop} (h : P.Outputs u x 𝒦 Φ) :
    PolyOracleProgram.Outputs (P.after g) u x 𝒦 Φ := fun κ input given K hK =>
  (h κ input given K hK).imp fun _ law => ⟨law.1, fun y =>
    (halts.prob_after finds given K fun r _ => Says r y).trans (law.2 y)⟩

theorem NoCoin.after (h : P.NoCoin u x) : PolyOracleProgram.NoCoin (P.after g) u x := by
  rintro _ input ⟨rfl, given⟩ 𝒪 r run
  obtain ⟨𝒪', r', run', side⟩ := (finds input ⟨rfl, given⟩).side (halts _ input ⟨rfl, given⟩).2 (time_after P _)
    (P.prog_after g ▸ run)
  exact side ▸ h _ input ⟨rfl, given⟩ 𝒪' r' run'

theorem Halts.executes_after {κ input} (given : Gives κ input x) {β fair m} {B : Behavior (Sight (oracleAndCoin _)) β}
    {spells : BitVec m → β → Prop} (h : QL.Executes (oracleAndCoin (P.width κ u)) fair [κ, u] input P.prog B spells) :
    QL.Executes (oracleAndCoin (P.width κ u)) fair [κ, u] input (P.after g).prog B spells := by
  obtain rfl := given.1
  exact P.prog_after g ▸ (finds input given).executes (halts _ input given).1 (Ceases.steps (halts _ input given).2) h

theorem Behaves.after {fair} {B : ∀ W, Behavior (Sight (oracleAndCoin W)) (Option γ)} (h : P.Behaves u x fair B) :
    PolyOracleProgram.Behaves (P.after g) u x fair B :=
  fun κ input given => halts.executes_after finds given (h κ input given)

omit halts in
theorem Runs.after {L : OracleClass I O} {ok Q} {Φ : PMF (Option γ) → Prop} (h : P.Runs u x L ok Q Φ) :
    PolyOracleProgram.Runs (P.after g) u x L ok Q Φ :=
  ⟨h.halts.after finds, h.total, h.calls.after finds h.halts, h.output.after finds h.halts⟩

omit halts in
theorem Maps.after {y : γ} (h : P.Maps u x y) : PolyOracleProgram.Maps (P.after g) u x y :=
  ⟨h.1.after finds h.2.halts, Runs.after finds h.2⟩

end PolyOracleProgram

variable {P : PolyOracleProgram} {bd : I → ℕ} {ans : AllowedAnswers (Ask I O)} {t : Alg (Ask I O) (Option γ)}

theorem Echoes.after (h : Echoes P u x bd ans t) : Echoes (P.after g) u x bd ans t := by
  obtain ⟨_, recites⟩ := h.recites
  refine ⟨h.halts.after finds, ‹_›, ?_⟩
  rintro _ input ⟨rfl, given⟩
  have ⟨classical, ends⟩ := h.halts _ input ⟨rfl, given⟩
  have prefaces := finds input ⟨rfl, given⟩
  refine ⟨(recites _ input ⟨rfl, given⟩).1, fun hE sure f μ => le_of_eq_of_le ?_
    ((recites _ input ⟨rfl, given⟩).2 hE sure f μ)⟩
  refine congrFun (((glossed_stopped (h.halts.after finds _ input ⟨rfl, given⟩).1).wp ..).trans
    (.trans ?_ ((glossed_stopped classical).wp ..).symm)) μ
  have same := prefaces.stopped (m := P.width input.length u) classical ends (time_after P _)
  rw [← P.prog_after g] at same
  exact congrArg (fun t => (recited _ t).wp _ 0 f) same

theorem Carries.after (h : Carries P u x bd t) : Carries (P.after g) u x bd t where
  runs L _ ok Q Φ asks count hΦ := (h.runs L ok Q Φ asks count hΦ).after finds
  spends L p Q paid := (h.spends L p Q paid).after finds h.halts
  noCoin silent := (h.noCoin silent).after finds h.halts
  executes := h.executes.after finds h.halts
  runsIn 𝒮 Φ hΦ := (h.runsIn 𝒮 Φ hΦ).after finds h.halts
  runsLog 𝒮 Φ hΦ := (h.runsLog 𝒮 Φ hΦ).after finds h.halts
  recalls short F Φ hΦ := (h.recalls short F Φ hΦ).after finds h.halts
  echoes := h.echoes.after finds

theorem CarriesOn.after {coin} (h : CarriesOn P u x bd ans t coin) : CarriesOn (P.after g) u x bd ans t coin where
  runs L _ ok Q Φ lawful asks count hΦ := (h.runs L ok Q Φ lawful asks count hΦ).after finds
  noCoin none := (h.noCoin none).after finds h.echoes.halts
  spends L p Q lawful paid := (h.spends L p Q lawful paid).after finds h.echoes.halts
  shows L lawful κ input given := h.echoes.halts.executes_after finds given (h.shows L lawful κ input given)
  echoes := h.echoes.after finds

namespace PolyQuantumProgram

variable {P : PolyQuantumProgram}

theorem Returns.after {Φ : PMF (Option γ) → Prop} (h : P.Returns u x Φ) :
    PolyQuantumProgram.Returns (P.after g) u x Φ := by
  rintro _ input ⟨rfl, given⟩
  obtain ⟨qubits, halts, law⟩ := h _ input ⟨rfl, given⟩
  have late := time_after (g := g) (u := u) P input.length
  obtain ⟨μ, good, law⟩ := law
  obtain ⟨few, N, le, ends, same⟩ := (finds input ⟨rfl, given⟩).within (m := P.width input.length u)
    (Φ := (· = outputWeight P.prog _ _ input)) ⟨qubits, _, le_rfl, halts, rfl⟩
  rw [← P.prog_after g] at few ends same
  replace le : N ≤ (P.after g).time input.length u := (Nat.cast_le (α := ℝ)).1 (le.trans (mod_cast late))
  exact ⟨few.mono (Nat.cast_le.2 (by omega)), ends.mono le, μ, good, fun y =>
    (ends.outputWeight_eq le _).trans ((congrFun same _).trans (law y))⟩

theorem Behaves.after {B : Behavior (Sight .empty) (Option γ)} {Φ : PMF (Option γ) → Prop} (h : P.Behaves u x B)
    (halts : P.Returns u x Φ) : PolyQuantumProgram.Behaves (P.after g) u x B := by
  rintro _ input ⟨rfl, given⟩
  refine (P.prog_after g ▸ (finds input ⟨rfl, given⟩).executes_after
    (haltsOn_iff_ceases.1 (halts _ input ⟨rfl, given⟩).2.1).steps (h _ input ⟨rfl, given⟩)).mono ?_
  rintro _ o r ⟨l₁, l, rfl, none, shown⟩ spelt
  obtain rfl := List.map_eq_nil_iff.1 none
  exact ⟨o, Behavior.to_loose shown, spelt⟩

end PolyQuantumProgram

end

/-! ## The number that is told is put into the input -/

/-- The number that is told is written behind the input, and the guest hands over what it makes of both. -/
abbrev Ticker.pairing (g : Ticker) : Prog (Adjoin Empty) Empty := notching.andThen (g.1.handing .nil)

/-- Given `x` in any number of words and told `j + 1`, the guest hands over `j + 1` words more, which give `x` and
`j`. -/
@[expose] def Ticker.Pairs {α : Type} [Enc α] (g : Ticker) (x : α) : Prop :=
  ∀ input, Gives input.length input x → ∀ j, Prefaces g.pairing [input.length, j + 1] input []
    [input.length + (j + 1), 0] ((wordsOf (x, unary j)).rightpad (input.length + (j + 1)) 0)
    ((64 * input.length + (j + 1) + 2) ^ g.2) ⊤

/-- Told `j + 1` and given `x`, the program runs `P` on `x` and `j`. -/
@[expose] def Bounded.paired {Ω : Type} (P : Bounded Ω) (g : Ticker) : Bounded Ω :=
  ⟨g.pairing.before P.prog, P.widthExponent, 2 * P.timeExponent + g.2 + 1⟩

section
variable {α γ : Type} [Enc α] [Enc γ] {g : Ticker} {x : α} {κ j : ℕ} {input : List Word}

/-- CONSISTENCY. The words of `x` and `j` have room in `j + 1` words more than `x` is given in. -/
theorem _root_.QL.Gives.paired (given : Gives κ input x) (j : ℕ) :
    Gives (κ + (j + 1)) ((wordsOf (x, unary j)).rightpad (κ + (j + 1)) 0) (x, unary j) := by
  have room : (wordsOf (x, unary j)).length ≤ κ + (j + 1) := by
    have short := given.begins.size_le
    have leaves : leafCount (x, unary j) = (enc x).size + (j + 1) := congrArg _ (leafCount_unary j)
    have bits : bitSize (x, unary j) + 1 = 2 * leafCount (x, unary j) := length_bitsOf _
    simp only [wordsOf, length_toWords, words, wordBits]
    omega
  obtain ⟨rest, more⟩ := Nat.exists_eq_add_of_le room
  refine ⟨by simp; omega, (gives_wordsOf _).begins.trans ?_⟩
  change _ <+: inputBits _ _
  rw [more, List.rightpad, inputBits_append rfl, inputBits_length]
  exact List.prefix_append ..

private theorem time_paired {Ω : Type} (P : Bounded Ω) (pos : 1 ≤ κ) :
    P.time (κ + (j + 1)) 0 + (64 * κ + (j + 1) + 2) ^ g.2 ≤ (P.paired g).time κ (j + 1) := by
  have base : 64 * (κ + (j + 1)) + 0 + 2 ≤ (64 * κ + (j + 1) + 2) ^ 2 := by nlinarith
  exact (Nat.add_le_add_right ((Nat.pow_le_pow_left base _).trans_eq (pow_mul ..).symm) _).trans
    (time_after (g := g) ⟨P.prog, 0, 2 * P.timeExponent⟩ κ)

namespace PolyOracleProgram

variable {P : PolyOracleProgram} (halts : P.Halts 0 (x, unary j)) (pairs : g.Pairs x)
include halts pairs

theorem Halts.paired : PolyOracleProgram.Halts (P.paired g) (j + 1) x := by
  rintro _ input ⟨rfl, given⟩
  have ⟨classical, ends⟩ := halts _ _ (Gives.paired ⟨rfl, given⟩ j)
  have prefaces := pairs input ⟨rfl, given⟩ j
  exact ⟨classical_before prefaces.classical classical, (prefaces.ceases ends (time_paired P
      (Gives.begins ⟨rfl, given⟩).pos) :)⟩

theorem Halts.prob_paired (given : Gives κ input x) (K : AnswerLaw (P.width κ (j + 1)))
    (E : BitVec (P.width κ (j + 1)) → Transcript (oracleAndCoin (P.width κ (j + 1))) → Prop) :
    (PolyOracleProgram.prob (P.paired g) (j + 1) input K fun r => E r.out r.side) =
      P.prob 0 (κ := κ + (j + 1)) ((wordsOf (x, unary j)).rightpad (κ + (j + 1)) 0) K fun r => E r.out r.side := by
  classical
  obtain rfl := given.1
  have ⟨classical, ends⟩ := halts _ _ (given.paired j)
  exact (pairs input given j).mean ends (time_paired P given.begins.pos) classical K.law
    fun o y => if E o y then 1 else 0

theorem Halts.executes_paired (given : Gives κ input x) {β fair m} {B : Behavior (Sight (oracleAndCoin _)) β}
    {spells : BitVec m → β → Prop} (h : QL.Executes (oracleAndCoin (P.width (κ + (j + 1)) 0)) fair [κ + (j + 1), 0]
      ((wordsOf (x, unary j)).rightpad (κ + (j + 1)) 0) P.prog B spells) :
    QL.Executes (oracleAndCoin (P.width κ (j + 1))) fair [κ, j + 1] input (P.paired g).prog B spells := by
  obtain rfl := given.1
  have ⟨classical, ends⟩ := halts _ _ (given.paired j)
  exact (pairs input given j).executes classical (Ceases.steps ends) h

theorem Outputs.paired {𝒦 : ∀ {W}, AnswerLaw W → Prop} {Φ : PMF (Option γ) → Prop} (h : P.Outputs 0 (x, unary j) 𝒦 Φ) :
    PolyOracleProgram.Outputs (P.paired g) (j + 1) x 𝒦 Φ := fun _ _ given K hK =>
  (h _ _ (given.paired j) K hK).imp fun _ law => ⟨law.1, fun y =>
    (halts.prob_paired pairs given K fun r _ => Says r y).trans (law.2 y)⟩

theorem Behaves.paired {fair} {B : ∀ W, Behavior (Sight (oracleAndCoin W)) (Option γ)}
    (h : P.Behaves 0 (x, unary j) fair B) : PolyOracleProgram.Behaves (P.paired g) (j + 1) x fair B :=
  fun _ _ given => halts.executes_paired pairs given (h _ _ (given.paired j))

end PolyOracleProgram

end

/-! ## Closing -/

variable {ι : Type} {u : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}

/-- Closing: one guest finds `u i` from `x i`. -/
theorem exists_ticker (hu : Poly (untoldCtx u x) u) : ∃ᵈ g : Ticker, ∀ i, g.Finds (u i) (x i) := by
  let J := {p : ι × List Word // Gives p.2.length p.2 (x p.1)}
  let sz (p : J) := 64 * p.1.2.length + u p.1.1
  let Γ := fed sz (fun _ => 0) (·.1.2)
  have bits : Poly Γ fun p => unpack p.1.1.2 := poly_fed.fst
  have given : Poly Γ fun p => x p.1.1.1 := bits.of_prefix fun p => inputBits_length p.1.1.2 ▸ p.1.2.begins
  have known : Γ.Le (untoldCtx u x) fun p => p.1.1.1 :=
    .of_sz given.1 ((PBd.sz.weaken.of_le fun p => Nat.le_add_left ..).add given.2)
  have count : PolyU Γ fun p => u p.1.1.1 := (PolyU.of_bd hu pbd_untold).le known
  have words : PBd (bare sz) fun p => p.1.2.length := PBd.sz.of_le fun p => by change _ ≤ _ + _; omega
  obtain ⟨s, T, hT, passes⟩ := Poly.exists_handing (v := fun p => unpack (notched p.1.2 (u p.1.1)))
    ((bits.list_append ((Poly.const (unpack [0])).list_append
      (count.list_replicate (.const (unpack [1]))).list_flatten)).congr fun p => by
        simp [unpack, List.flatMap_replicate]) words
  obtain ⟨d, hd⟩ := (show PBd (bare sz) fun p => sz p + 4 + (T p + 10 * (sz p + 3)) by
    have := PBd.sz (Γ := bare sz)
    poly).exists_le
  refine ⟨(s, d), fun i input given => ?_⟩
  have handed := passes ⟨(i, input), given⟩
  rw [pack_unpack, show (notched input (u i)).length = input.length + u i + 1 by simp; omega] at handed
  exact (prefaces_erasing.trans (handed.trans prefaces_tallying)).mono
    (le_trans (by dsimp only [sz]; omega) (hd ⟨(i, input), given⟩)) le_rfl

private theorem poly_lowest {Γ : Ctx} {L : Γ.ι → ℕ} {w : Γ.ι → List Bool} (hL : PolyU Γ L) (hw : Poly Γ w) :
    Poly Γ fun i => (List.range (L i)).map fun k => (w i).getD (64 * (L i - 1 - k)) false := by poly

/-- The ones behind the words `l i` are counted from their end. -/
theorem polyU_notched {Γ : Ctx} {l : Γ.ι → List Word} {j : Γ.ι → ℕ} {w : Γ.ι → List Bool}
    (hL : PolyU Γ fun i => (l i).length + j i + 1) (hw : Poly Γ w)
    (begins : ∀ i, inputBits ((l i).length + j i + 1) (notched (l i) (j i)) <+: w i) : PolyU Γ j := by
  refine PolyT.congr ((Poly.const false).un_idxOf (poly_lowest hL hw)) fun i =>
    congrArg (fun n => enc (UnaryNumber.mk n)) ?_
  have bit n (hn : n ≤ j i) : (w i).getD (64 * ((l i).length + j i + 1 - 1 - n)) false = decide (n < j i) := by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨rest, whole⟩ := begins i
    rw [show (l i).length + j i + 1 - 1 - n = (l i).length + d by omega, ← whole,
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [inputBits, List.getElem_ofFn, Crypto.testBit_wordsNum, Crypto.wordBits]
    rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right, List.getElem?_append_right (Nat.le_add_right ..), e]
    cases d <;> simp
  refine (List.findIdx_eq (by simp)).2 ⟨by simpa using bit _ le_rfl, fun n hn => ?_⟩
  simpa [hn] using bit n hn.le

/-- Closing: one guest writes the pair of `x i` and the number behind it. -/
theorem exists_pairer : ∃ᵈ g : Ticker, ∀ i, g.Pairs (x i) := by
  let J := {p : ι × List Word // Gives p.2.length p.2 (x p.1)} × ℕ
  let words (p : J) := notched p.1.1.2 (p.2 + 1)
  let sz (p : J) := 64 * p.1.1.2.length + (p.2 + 1)
  let Γ := fed sz (fun _ => 0) words
  have len (p : J) : (words p).length = p.1.1.2.length + (p.2 + 1) + 1 := by simp [words, Nat.add_assoc]
  have bits : Poly Γ fun p => unpack (words p.1) := poly_fed.fst
  have long : PolyU Γ fun p => p.1.1.1.2.length + (p.1.2 + 1) + 1 := (bits.un_length.un_div (.const 64)).congr
    fun p => congrArg UnaryNumber.mk (by simp [len])
  have given : Poly Γ fun p => x p.1.1.1.1 := bits.of_prefix fun p =>
    p.1.1.2.begins.trans (by rw [inputBits_length, unpack_append]; exact List.prefix_append ..)
  have count : PolyU Γ (·.1.2 + 1) := polyU_notched long bits fun p => by rw [← len, inputBits_length]
  have less : PolyU Γ (·.1.2) := (count.un_sub (.un_const 1)).congr fun _ => rfl
  have code := (given.mk (less.list_replicate (.const ()))).enc.val_prefixCode
  have words' : PolyU Γ fun p => p.1.1.1.2.length + (p.1.2 + 1) := (long.un_sub (.un_const 1)).congr fun _ => rfl
  obtain ⟨s, T, hT, passes⟩ := Poly.exists_handing (sz := sz) (input := words) (v := fun p =>
    (bitsOf (x p.1.1.1, unary p.2)).rightpad (64 * (p.1.1.2.length + (p.2 + 1))) false)
    ((code.list_append ((((Poly.un_const 64).un_mul words').un_sub code.un_length).list_replicate (.const false))).congr
      fun _ => by rw [bitsOf_eq]; rfl) ((PBd.sz.add (.const 1)).of_le fun p => by rw [len]; change _ ≤ _ + _ + _; omega)
  obtain ⟨d, hd⟩ := (show PBd (bare sz) fun p => 9 * (sz p + 3) + T p by
    have := PBd.sz (Γ := bare sz)
    poly).exists_le
  refine ⟨(s, d), fun i input given j => ?_⟩
  have handed := passes (⟨(i, input), given⟩, j)
  have room := (given.paired j).1
  have padded : pack ((bitsOf (x i, unary j)).rightpad (64 * (input.length + (j + 1))) false) =
      (wordsOf (x i, unary j)).rightpad (input.length + (j + 1)) 0 := by
    have short : (wordsOf (x i, unary j)).length ≤ input.length + (j + 1) := room ▸ (List.prefix_append ..).length_le
    rw [wordsOf_eq, ← bitsOf_eq] at short ⊢
    refine pack_eq (k := 0) ?_ (by decide)
    rw [List.rightpad, List.rightpad, unpack_append, unpack_pack, show (0 : Word) = .fill 64 false from rfl,
      unpack_replicate, List.append_assoc, ← List.replicate_add, List.replicate_zero, List.append_nil]
    congr 2
    rw [length_pack] at short ⊢
    omega
  rw [len, padded, room] at handed
  exact ((prefaces_notching.trans handed).congr (Store.start_append_zero [_] _).symm).mono
    (le_trans (by dsimp only [sz]; omega) (hd (⟨(i, input), given⟩, j))) le_rfl

theorem of_input (found : Poly (.given x) x → Poly (.given x) u) : Poly (.given x) u := found .given

/-- The number is computed from the input alone. -/
theorem exists_ticker_given (hu : Poly (.given x) u) : ∃ᵈ g : Ticker, ∀ i, g.Finds (u i) (x i) :=
  exists_ticker (hu.le poly_untold.le_given)

/-- The number is computed from the first part of the input. -/
theorem exists_ticker_pair {β : ι → Type} [∀ i, Enc (β i)] (hu : Poly (untoldCtx u x) x → Poly (untoldCtx u x) u) :
    ∃ᵈ g : Ticker, ∀ i (y : β i), g.Finds (u i) (x i, y) :=
  have both := poly_untold (u := fun p : Σ i, β i => u p.1) (x := fun p => (x p.1, p.2))
  have ⟨g, finds⟩ := exists_ticker (u := fun p : Σ i, β i => u p.1) (x := fun p => (x p.1, p.2)) ((hu poly_untold).le
    (.of_sz both.fst.1 (pbd_untold.add both.fst.2)))
  ⟨g, fun i y => finds ⟨i, y⟩⟩

/-- A classical program that is made from a text, behind the guest. -/
abbrev MadeAfter : Type := Ticker × Made

/-- The program. -/
@[expose] def MadeAfter.oalg (s : MadeAfter) : PolyOracleProgram := s.2.oalg.after s.1

theorem MadeAfter.untold (s : MadeAfter) : s.oalg.Untold := rfl

variable {γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))}

/-- Closing, classical with an oracle: the program computes `u`. -/
theorem Fast.exists_untold (h : Fast (told u x) bd t) (hu : Poly (.given x) u) :
    ∃ᵈ s : MadeAfter, ∀ i, Carries s.oalg (u i) (x i) (bd i) (t i) :=
  have ⟨g, finds⟩ := exists_ticker_given hu
  have ⟨s, carries⟩ := h.exists_oalg
  ⟨(g, s), fun i => (carries i).after (finds i)⟩

/-- The same for a text that is fast for the answers in `ans`. -/
theorem FastOn.exists_untold {ans : ∀ i, AllowedAnswers (Ask (I i) (O i))} (h : FastOn (told u x) bd ans t)
    (coin : Bool) (hc : ∀ i, (t i).Asks (ans i) fun q => q.isLeft → coin) (hu : Poly (.given x) u) :
    ∃ᵈ s : MadeAfter, ∀ i, CarriesOn s.oalg (u i) (x i) (bd i) (ans i) (t i) coin :=
  have ⟨g, finds⟩ := exists_ticker_given hu
  have ⟨s, carries⟩ := h.exists_oalg coin hc
  ⟨(g, s), fun i => (carries i).after (finds i)⟩

/-- The same without oracle. -/
theorem exists_drawsUntold {t : ∀ i, Alg coinSig (Option (γ i))} (h : Brisk (told u x) (fun _ => ⊤) t)
    (hu : Poly (.given x) u) : ∃ᵈ s : MadeAfter, ∀ i,
      s.oalg.Executes (I := Empty) (O := fun _ => Unit) (u i) (x i) (fun _ => 0) (t i).inl ∧
      ∀ Φ, (∀ μ, Below (t i) .fair μ → Φ μ) → s.oalg.Returns (u i) (x i) Φ := by
  have fast : Fast (I := fun _ => Empty) (O := fun _ _ => Unit) (told u x) (fun _ _ => 0) fun i => (t i).inl :=
    ⟨.inl h, .const _, .unit⟩
  obtain ⟨s, carries⟩ := fast.exists_untold hu
  exact ⟨s, fun i => ⟨(carries i).executes, fun Φ hΦ =>
    (carries i).returns (L := nofun) fun μ hμ => hΦ μ fun f => (hμ f).trans_eq (wp_inl _)⟩⟩

end Common

end QL
