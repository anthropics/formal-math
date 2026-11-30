/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Record
public import QL.Host.Device.Carries
import QL.Data.Index.Words
import QL.Poly.Machine.Interpreter
import QL.Machine.Runs.Priced

/-! # Texts with a coin and an oracle on words, and the programs that carry them out -/

public section

namespace QL

open Crypto Alg Machine Tape
open QL.BinaryTree hiding id
open scoped ENNReal

/-- A coin (64 bits come back) or a query to the oracle. -/
@[expose, reducible] def bitSig : Interface := ⟨Option (List Bool), fun _ => List Bool⟩

@[instance_reducible] instance : InterfaceCode bitSig := ⟨enc, fun _ => inferInstanceAs (Enc (List Bool))⟩

variable {W : ℕ}

/-- The answers of coin and oracle; a query is cut or padded to `W` bits. -/
@[expose] def bitAns (allowed : BitVec W → BitVec W → Prop) : AllowedAnswers bitSig
  | none, l => l.length = 64
  | some q, l => ∃ a, l = bitList a ∧ allowed (word W q) a

/-- Their laws. -/
@[expose] noncomputable def bitLaws (L : BitVec W → Set (PMF (BitVec W))) : Laws bitSig
  | none => {(PMF.uniformOfFintype (BitVec 64)).map bitList}
  | some q => (·.map bitList) '' L (word W q)

namespace Machine

variable {allowed : BitVec W → BitVec W → Prop} {law : BitVec W → Set (PMF (BitVec W))} {ok : BitVec W → Prop}
  {K : OracleLaw (oracleAndCoin W)} {κ : AnswerLaw W} {x : Transcript (oracleAndCoin W)} {n : ℕ} {v k : BinaryTree}

theorem good_bitLaws (supp : ∀ q, ∀ μ ∈ law q, ∀ a, μ a ≠ 0 → allowed q a) (p) :
    ((bitLaws law).fn p).Good (bitAns allowed) := by
  refine Laws.good_of ?_ p
  rintro (_ | q) _ hμ l hl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (hμ ▸ hl :); exact List.length_ofFn ..
  · obtain ⟨μ, hμ, rfl⟩ := hμ
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl; exact ⟨a, rfl, supp _ μ hμ a ha⟩

variable (K) in
/-- Coin and oracle, with the exchanges as the state. -/
@[expose] noncomputable def askFn : FnT bitSig (Transcript (oracleAndCoin W))
  | none => fun f x =>
    ∑' a : BitVec 64, K x none (0 : BitVec 0) a * f (bitList a) (⟨none, (0 : BitVec 0), a⟩ :: x)
  | some q => fun f x => ∑' a, K x (some none) (word W q) a * f (bitList a) (⟨some none, word W q, a⟩ :: x)

variable (κ) in
/-- The same with a fair coin. -/
noncomputable abbrev bitFn : FnT bitSig (Transcript (oracleAndCoin W)) := askFn κ.law

variable (K allowed) in
/-- The oracle gives allowed answers only. -/
abbrev Keeping : Prop := ∀ x q a, K x (some none) q a ≠ 0 → allowed q a

theorem Keeping.good (hK : Keeping allowed K) : (askFn K).Good (bitAns allowed) := by
  refine ⟨?_⟩
  rintro (_ | q) f g c h x
  · exact PMF.tsum_mul_le_add fun a _ => h _ (List.length_ofFn ..) _
  · exact PMF.tsum_mul_le_add fun a ha => h _ ⟨a, rfl, hK _ _ a ha⟩ _

/-- An oracle whose answers to queries that are `ok` have laws in `law`. -/
theorem bitFn_le (hκ : ∀ t q, ok q → κ t q ∈ law q) {q : bitSig.Query} (hq : ∀ l ∈ q, ok (word W l)) {g g'}
    (h : ∀ l y, g l y ≤ g' l) : bitFn κ q g x ≤ (bitLaws law).fn 0 q g' := by
  have mean {w : ℕ} (μ : PMF (BitVec w)) (hμ : μ.map bitList ∈ bitLaws law q) (y : BitVec w → _) :
      ∑' a, μ a * g (bitList a) (y a) ≤ (bitLaws law).fn 0 q g' := by
    refine le_trans (le_add_left ?_) (Laws.le_fn (p := 0) hμ)
    rw [PMF.tsum_map_mul]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h ..) _
  cases q with
  | none => exact mean (w := 64) _ rfl _
  | some q => exact mean (κ x (word W q)) ⟨_, hκ _ _ (hq q rfl), rfl⟩ _

/-! ## Allowed answers -/

theorem bitAns_mono {allowed'} (le : allowed' ≤ allowed) (q l) (h : bitAns allowed' q l) : bitAns allowed q l := by
  cases q
  exacts [h, h.imp fun _ h => ⟨h.1, le _ _ h.2⟩]

/-- An answer is a word of the coin or of the oracle. -/
theorem length_answer : ∀ q l, bitAns allowed q l → l.length ≤ 64 + W
  | none, _, word => (le_of_eq word).trans (Nat.le_add_right ..)
  | some _, _, ⟨_, e, _⟩ => e ▸ List.length_ofFn.le.trans (Nat.le_add_left ..)

theorem _root_.QL.word_takeD (W : ℕ) (q : List Bool) : word W (q.takeD W false) = word W q :=
  bitList_injective (by rw [bitList_word_of_length (List.takeD_length ..), bitList_word])

/-- What fails with probability zero for the oracle with uniform answers holds for every oracle. -/
theorem of_prob_eq_zero {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P ps N input} {A : Transcript ar → Prop}
    (halts : HaltsWith ar P ps N input)
    (h : OracleLaw.prob (m := 0) (fun _ _ _ => PMF.uniformOfFintype _) P ps N input (fun r => ¬A r.side) = 0) {O r}
    (hr : r ∈ runsWith P ps N input O 0) : A r.side := by
  have chance (x : Transcript ar) : OracleLaw.chance (fun _ _ _ => PMF.uniformOfFintype _) x ≠ 0 := by
    induction x with
    | nil => exact one_ne_zero
    | cons _ _ ih => exact mul_ne_zero ih (PMF.mem_support_uniformOfFintype _)
  exact not_not.1 ((OracleLaw.prob_eq_zero_iff halts.1).1 h O r hr (halts.halted hr) (chance _))

end Machine

end QL
