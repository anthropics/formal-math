/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Law
public import QL.P01.Zero.Trusted.Written
import QL.Quantum.Long.Closings.Closing
import QL.Close.Format.Bounds
public import QL.Quantum.Long.Closings.Self
import QL.P01.Zero.Answers.Queries
public import QL.Data.Sizes.Binary
public import QL.P01.Oracle.Filtration
import QL.Quantum.Built.OneCircuit.Program
import QL.Quantum.Listing.Trusted.Given
import Batteries.Data.BitVec.Lemmas
import QL.Machine.Runs.Halting
public import QL.Close.Format.Marks

/-! # Programs that are told only the length of their input

The program computes from its input a number `e` such that `2 ^ e` bounds its steps, up to a polynomial. The last
section reads the law of its output off the circuits of Lemma 13.1. -/

public section

namespace QL

open Alg Machine
open scoped Function

/-- The output is written after a one. -/
@[expose] def Long.marked {β : Type} [Enc β] (t : Alg runSig (Option β)) : Alg runSig (List Bool) :=
  t.bind fun o => .pure (markO o)

section Programs
variable {β : Type} [Enc β] (s : Long.Source) (κ : ℕ) (x : BinaryTree)

/-- Told `κ` and given `x` in `κ` words, the program of `s` carries out `t` within `T` steps, on at most `T` qubits, at
one of the `levels`. -/
structure Long.Runs (t : Alg runSig (Option β)) (T : ℕ) (levels : Set ℕ := .univ) : Prop where
  halts : ∀ input, input.length = κ → Begins κ input x → QubitsOn s.prog [κ] input T ∧ HaltsOn s.prog [κ] input T
  /-- every branch that occurs returns «failure» or an output of `t`, and a good output is at least as likely as
  for `t` -/
  out : ∀ input, input.length = κ → Begins κ input x → ∃ m ≤ T,
    (∀ r ∈ runs s.prog [κ] T input m, r.weight ≠ 0 → r.out = 0 ∨ ∃ y, t.Out runLaws.ans (some y) ∧ Says r.out y) ∧
    ∀ good : β → Prop, 1 - (t.prob runLaws fun o => ¬∃ y, o = some y ∧ good y) ≤
      .ofReal (outputWeight s.prog [κ] T input fun r : BitVec m => ∃ y, good y ∧ Says r y)
  /-- the program executes `t` and writes its output -/
  enacted : ∀ input, input.length = κ → Begins κ input x → ∃ O ≥ 1,
    (Long.marked t).Sure runLaws.ans (·.length ≤ O) ∧ Long.Enacted s.prog [κ] input O (Long.marked t) levels
  /-- it holds qubits only while it runs a circuit -/
  frugal : ∀ input, input.length = κ → Begins κ input x → Frugal s.prog [κ] input
  /-- «failure» is at least as likely as for `t` -/
  fails : ∀ input, input.length = κ → Begins κ input x →
    1 - t.prob runLaws (· ≠ none) ≤ .ofReal (outputWeight s.prog [κ] T input fun r : BitVec 1 => r = 0)

variable {s κ x} {T : ℕ} {good : β → Prop} {levels : Set ℕ}

/-- Zero error (Definition 9.8). -/
theorem Long.Runs.solvesWithin {α : Type} [Enc α] {x : α} {t : Alg runSig (Option β)} {N : ℝ}
    (h : Long.Runs s κ (enc x) t T levels) (ht : NoError t good) (le : T ≤ N) : SolvesWithin s.prog κ x N good := by
  intro input given
  obtain ⟨qubits, halts⟩ := h.halts input given.1 given.begins
  obtain ⟨m, short, out, law⟩ := h.out input given.1 given.begins
  refine ⟨fun fuel r hr => (qubits fuel r hr).trans le, _, m, le, (Nat.cast_le.2 short).trans le, halts,
    fun r hr occurs => (out r hr occurs).imp_right fun ⟨y, o, e⟩ => ⟨y, ht.sure _ o y rfl, e⟩,
    half_le_of_one_sub_le ((prob_mono ?_).trans ht.fail) (law good)⟩
  rintro (_ | y) o bad
  · rfl
  · exact (bad ⟨y, rfl, ht.sure _ o y rfl⟩).elim

end Programs

/-- If `2 ^ e` is polynomial in `X`, the steps of the long run are polynomial in `X` and `κ`. -/
private theorem exists_time_le {J : Type} {κ e X p O : J → ℕ} {input : J → List Crypto.Word} {c : ℕ} (d : ℕ × ℕ × ℕ)
    (pos : ∀ j, 1 ≤ κ j) (hX : ∀ j, 2 ^ 4 ≤ X j) (he : ∀ j, 2 ^ e j ≤ X j ^ c)
    (hp : PBd (Long.scale κ e fun j => (κ j).size) p) (hO : PBd (Long.main κ e (fun j => (κ j).size) input) O) :
    ∃ᵈ C : ℕ × ℕ, ∀ j, p j * Long.streamCost (Long.linExp d (e j) (κ j).size) (Long.linExp d (e j) (κ j).size) ≤
      X j ^ C.1 * (64 * κ j) ^ C.2 ∧ 64 * O j ≤ X j ^ C.1 * (64 * κ j) ^ C.2 := by
  let Δ : Ctx := .two J (fun j => Machine.start (κ j) (input j)) X κ
  have hκ : PBd Δ κ := .two_of_two
  have he' : PBd Δ fun j => 2 ^ e j := (PBd.one_of_two.pow c).of_le he
  have ha := Long.pbd_two_pow_linExp he' hκ.two_pow_size d
  have ha' : PBd Δ fun j => Long.linExp d (e j) (κ j).size := ha.of_le fun _ => Nat.lt_two_pow_self.le
  have steps := (Long.of_scale hp hκ he' hκ.two_pow_size).mul ((ha.add ha).mul ((ha'.add ha').add (.const 1)))
  have main : Δ.Le (Long.main κ e (fun j => (κ j).size) input) fun j => j := .of_two .inp he' hκ.two_pow_size
  obtain ⟨C, hC⟩ := (steps.max ((PBd.const 64).mul (hO.le main))).exists_pow_mul hX pos
  exact ⟨C, fun j => max_le_iff.1 (hC j)⟩

variable {ι : Type} {n k e : ι → ℕ} {x : ι → BinaryTree} {β : ι → Type} [∀ i, Enc (β i)]

/-- ONE program, told `κ`, carries out the algorithms `t i` within `2^(C log² m_*) β^C` steps; the qubits are bounded
through the space of a single circuit. Its level depends on `κ` and `key i` only. -/
theorem Timed.performs_self {t : ∀ i, Alg runSig (Option (β i))} (h : Long.Prompt (budgeted n k x) t) (c : ℕ)
    (hk : ∀ i, 1 ≤ k i) (he : Poly (.given x) e) (le : ∀ i, budget (n i) (k i) ≤ 2 ^ e i)
    (le' : ∀ i, 2 ^ e i ≤ budget (n i) (k i) ^ c) {key : ι → BinaryTree} (blind : Indifferent (Eq on key) e) :
    ∃ᵈ (s : Long.Source) (C : ℕ × ℕ), ∃ tier : ℕ → BinaryTree → ℕ, ∀ i κ,
      Long.Runs s κ (x i) (t i) (budgetTime C (n i) (k i) κ) {tier κ (key i)} := by
  let J := {p : ι × ℕ × List Crypto.Word // p.2.2.length = p.2.1 ∧ Begins p.2.1 p.2.2 (x p.1)}
  let κ (p : J) := p.1.2.1
  let input (p : J) := p.1.2.2
  let e' (p : J) := e p.1.1
  let f' (p : J) := (κ p).size
  have size (p : J) : (x p.1.1).size ≤ 32 * κ p := p.2.2.size_le
  have hx : Poly (Machine.top κ input) fun p => x p.1.1 := top_begins fun p => p.2.2
  have hκ : Poly (Machine.top κ input) κ := top_level.toPoly
  have he' : Poly (Machine.top κ input) e' := PolyT.via (Γ := Machine.top κ input) he (fun p : J => p.1.1) hx.1 hx.2
  have hf' : Poly (Machine.top κ input) f' := hκ.un_size.toPoly
  have hL (p : J) : κ p ≤ 2 ^ f' p := (κ p).lt_size_self.le
  have up : (Long.main κ e' f' input).Le (budgeted n k x) fun p => p.1.1 :=
    .of_two (hx.le (Long.main_le_top hL)).1 (PBd.one_of_two.of_le fun _ => le _)
      (((PBd.const 32).mul .two_of_two).of_le fun p => (size p).trans (Nat.mul_le_mul_left _ (hL p)))
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, F, factor, under⟩ := h.fits
  obtain ⟨d, hd⟩ := Long.exists_lt_two_pow (factor.le up)
  have fits (p : J) : (t p.1.1).Asks runLaws.ans
      (Stream.Fits (B p.1.1) (2 ^ Long.linExp d (e' p) (f' p)) (2 ^ Long.linExp d (e' p) (f' p))) := by
    rintro K asked
    obtain ⟨acts, cells, acts_le, cells_le, fit⟩ := under _ K asked
    exact fit.mono le_rfl (le_trans (by simpa using acts_le) (hd p).le) (le_trans (by simpa using cells_le) (hd p).le)
  have hF : Feas (Long.main κ e' f' input) (fun _ => runLaws.ans) fun p => Long.marked (t p.1.1) :=
    (h.feas.le up).bind (.pure (.option_elim .var .nil (.cons (.const true) (.val_prefixCode .var))))
  obtain ⟨O, hO, O_pos, small⟩ : ∃ O, PBd (Long.main κ e' f' input) O ∧ (∀ p, 1 ≤ O p) ∧
      ∀ p y, (Long.marked (t p.1.1)).Out runLaws.ans y → leafCount y ≤ O p :=
    have ⟨_, hO, small⟩ := hF.small
    ⟨_, hO.add (.const 1), fun _ => Nat.le_add_left .., fun p y o => le_add_right (small p y o)⟩
  have ha := Long.poly_linExp he' hf' d
  have sizes : Indifferent (Eq on fun p : J => (κ p, key p.1.1)) fun p => (e' p, κ p) :=
    fun _ _ same => have ⟨told, keyed⟩ := Prod.ext_iff.1 same; Prod.ext (blind _ _ keyed) told
  obtain ⟨c, _, hK, sim⟩ := hF.sim
  obtain ⟨P, q, hq, Λ, level, made⟩ := Long.exists_long (k := κ) (L := κ) (input := input) (given := input)
    (a := fun p => Long.linExp d (e' p) (f' p)) (b := fun p => Long.linExp d (e' p) (f' p)) (front := none)
    (same := Eq on fun p : J => (κ p, key p.1.1))
    (sz := (Long.main κ e' f' input).sz) (sz' := (Long.scale κ e' f').sz) (fun p => .told p.2.1.le)
    (fun _ => .none) hκ (ha.share fun ha => ha.mk ha) Long.scale_level
    (fun n hn => (Long.exists_exponent_main he' hf' n hn).imp fun _ hj =>
      ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.mono (sizes.comp fun x => (x.1, x.2.size))⟩)
    (PBd.two_of_two.of_le hL) c hK (hE.le up) (hB.le up) hO
    (sizes.comp fun x => (Long.linExp d x.1 x.2.size, Long.linExp d x.1 x.2.size, x.2))
  have H p := (made p).2 (sim p) ((fits p).bind fun _ _ => .pure)
  obtain ⟨tier, found⟩ := level.exists_comp
  obtain ⟨C, time⟩ := exists_time_le (X := fun p : J => budget (n p.1.1) (k p.1.1)) d (fun p => p.2.2.pos)
    (fun p => le_budget (hk _)) (fun p => le' p.1.1) hq hO
  have ev (p : J) : (Long.marked (t p.1.1)).events (.on runLaws.ans) ≤ E p.1.1 := events _
  refine ⟨P, C, tier.curry, fun i κ => ⟨fun l hl hx => ?_, fun l hl hx => ?_, fun l hl hx =>
    ⟨_, O_pos _, fun y o => (length_lt_leafCount y).le.trans (small ⟨(i, κ, l), hl, hx⟩ y o),
      (found ⟨(i, κ, l), hl, hx⟩ ▸ (H ⟨(i, κ, l), hl, hx⟩).2.enacted (ev ⟨(i, κ, l), hl, hx⟩) :)⟩,
    fun l hl hx => (H ⟨(i, κ, l), hl, hx⟩).2.frugal, fun l hl hx => ?_⟩⟩ <;>
    obtain ⟨hc, -⟩ := H ⟨(i, κ, l), hl, hx⟩ <;> obtain ⟨t₁, t₂⟩ := time ⟨(i, κ, l), hl, hx⟩
  · refine ⟨fun fuel r hr => (hc.qubitsOn fuel r hr).trans (Nat.cast_le.2 (le_trans (Nat.mul_le_mul_left _ ?_) t₁)),
      hc.haltsOn t₁⟩
    exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have writes {y} (o : (t i).Out runLaws.ans (some y)) :
        Says (word (64 * O ⟨(i, κ, l), hl, hx⟩) (markO (some y))) y := by
      have := (length_lt_leafCount _).trans_le (small ⟨(i, κ, l), hl, hx⟩ _ ⟨_, o, rfl⟩)
      exact prefix_bitList_word (by change (markO (some y)).length ≤ _; omega)
    refine ⟨_, t₂, fun r hr occurs => ?_, fun good => ?_⟩
    · obtain e | ⟨_, ⟨_ | y, hy, rfl⟩, e⟩ := hc.sure _ _ t₁ le_rfl r hr occurs
      · exact .inl e
      · exact .inl (e.trans (word_nil _))
      · exact .inr ⟨y, hy, e ▸ writes hy⟩
    · refine le_trans (tsub_le_tsub_left ((prob_bind_pure _).le.trans (prob_mono fun o ho e => ?_)) 1)
        (hc.law (ev _) _ _ t₁ le_rfl _)
      rintro ⟨y, rfl, hy⟩
      exact e ⟨y, hy, writes ho⟩
  · refine le_trans (tsub_le_tsub_left ((prob_bind_pure _).le.trans (prob_mono fun o _ e => ?_)) 1)
      (hc.law (ev _) _ _ t₁ (Nat.mul_pos (by decide) (O_pos _)) _)
    rintro rfl
    exact e (word_nil _)

variable {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {k' : ι → ℕ} {t : ∀ i, Alg runSig (Option (β i))}
  {key : ι → BinaryTree}

variable (n k x t key) in
/-- Told `κ`, the program of `s` carries out `t i` on `x i` within `2^(C log² m_*) β^C` steps, at a level that depends
on `κ` and `key i` only. -/
@[expose] def Long.RunsAll (s : Long.Source) (C : ℕ) : Prop := ∃ tier : ℕ → BinaryTree → ℕ, ∀ i κ, ∃ T,
  Long.Runs s κ (enc (x i)) (t i) T {tier κ (key i)} ∧ (1 ≤ κ → T ≤ ModuleLattices.steps C (n i) (k i) κ)

theorem Long.RunsAll.solvesWithin {s C} (h : Long.RunsAll n k x t key s C) {i κ good} (hκ : 1 ≤ κ)
    (ht : NoError (t i) good) : SolvesWithin s.prog κ (x i) (ModuleLattices.steps C (n i) (k i) κ) good :=
  have ⟨_, runs, le⟩ := h.choose_spec i κ
  runs.solvesWithin ht (le hκ)

/-- ONE program carries out the algorithms `t i`; it computes `n` and a number `k'` between `k` and `c k` from its
input. -/
theorem Timed.carries (h : Long.Prompt (budgeted n k fun i => enc (x i)) t) (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i)
    (c : ℕ) (pn : Poly (.given x) n) (pk : Poly (.given x) k') (le : ∀ i, k i ≤ k' i) (le' : ∀ i, k' i ≤ c * k i)
    (blind : Indifferent (Eq on key) fun i => (n i, k' i)) :
    ∃ᵈ (s : Long.Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → Long.RunsAll n k x t key s C :=
  have ⟨s, C, tier, H⟩ := h.performs_self (c ^ 8) hk (pn.budgetExp pk) (fun i => budget_le_of_le (le i))
    (fun i => two_pow_budgetExp_le (le' i)) (blind.comp fun x => budgetExp x.1 x.2)
  ⟨s, stepsConst C, fun _ hC =>
    ⟨tier, fun i κ => ⟨_, H i κ, fun hκ => ModuleLattices.budgetTime_le_steps (hn i) hκ hC⟩⟩⟩

/-! ## The single circuit of Lemma 13.1 for a program that carries out an algorithm -/

open Crypto Common

variable {input : List Crypto.Word} {T m : ℕ}

/-- A program that carries out `t` misses a good output with at most the probability with which `t` does; the output is
read on any number of bits that suffices. -/
theorem Long.Runs.le_says {α : Type} [Enc α] {s κ x levels} {t : Alg runSig (Option α)}
    (h : Long.Runs s κ x t T levels)
    (hl : input.length = κ) (hx : Begins κ input x) {good : α → Prop}
    (fits : ∀ y, good y → bitSize y < T → bitSize y < m) {ε : ℝ} (hε : 0 ≤ ε)
    (miss : (t.prob runLaws fun o => ¬∃ y, o = some y ∧ good y) ≤ .ofReal ε) :
    1 - ε ≤ outputWeight s.prog [κ] T input fun r : BitVec m => ∃ y, good y ∧ Says r y := by
  obtain ⟨m', le, -, law⟩ := h.out input hl hx
  have prob_le := (tsub_le_tsub_left miss 1).trans (law good)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hε, ENNReal.ofReal_le_ofReal_iff (outputWeight_nonneg _)] at prob_le
  refine prob_le.trans ?_
  rw [outputWeight_setWidth (le_max_left m' m), outputWeight_setWidth (le_max_right m' m)]
  refine outputWeight_mono fun r ⟨y, good_y, writes⟩ => ⟨y, good_y, ?_⟩
  obtain ⟨short, bits⟩ := List.prefix_iff_getElem.1 writes
  rw [List.length_ofFn] at short
  have fits := fits y good_y (Nat.le_trans short le)
  refine List.prefix_iff_getElem.2 ⟨List.length_ofFn.symm ▸ fits, fun i hi => (bits i hi).trans ?_⟩
  simp [bitList, -BitVec.getLsbD_eq_getElem, *]

end QL
