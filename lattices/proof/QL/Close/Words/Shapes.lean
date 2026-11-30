/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Classical
import Batteries.Data.BitVec.Lemmas
import QL.Data.Read.Spells
import QL.Data.Ring.Sum
import QL.Data.Basic.Prefix

/-! # The closing theorems in the shapes `Reduces`, `Returns`, `Maps`, `Solves`; inputs and oracles exist -/

public section

namespace QL

namespace Common

open Alg

/-! ## Inputs and oracles exist -/

section
variable {I α : Type} {O : I → Type} [Enc α] {W : ℕ}

theorem exists_gives {κ : ℕ} {x : α} (h : (bitsOf x).length ≤ 64 * κ) : ∃ input, Gives κ input x := by
  refine ⟨Crypto.toWords (word (64 * κ) (bitsOf x)), ?_, ?_⟩
  · simp [Crypto.toWords, Crypto.words, Crypto.wordBits]
    omega
  · rw [Crypto.wordsNum_toWords]
    exact prefix_bitList_word h

theorem holds_word {y : α} (h : (bitsOf y).length ≤ W) : Holds (word W (bitsOf y)) y := prefix_bitList_word h

variable [Enc I] [∀ x, Enc (O x)]

theorem Holds.unique [Enc.Injective α] {r : BitVec W} {y y' : α} (h : Holds r y) (h' : Holds r y') : y = y' :=
  eq_of_bitsOf_prefix h h'

theorem holds_word_iff [Enc.Injective α] {a y : α} (hy : (bitsOf y).length ≤ W) :
    Holds (word W (bitsOf a)) y ↔ y = a := by
  refine ⟨fun holds => ?_, by rintro rfl; exact holds_word hy⟩
  obtain fits | long := le_total (bitsOf a).length W
  · exact holds.unique (holds_word fits)
  · refine eq_of_bitsOf_prefix (holds.trans (List.prefix_iff_getElem.2 ⟨by simpa, fun i hi => ?_⟩)) List.prefix_rfl
    have : i < (bitsOf a).length := lt_of_lt_of_le (by simpa using hi) long
    simp [bitList, word, BitVec.getElem_ofFnLE, this]

/-- The string of an object has a zero. -/
theorem not_holds_allOnes (y : α) : ¬Holds (.allOnes W) y := by
  intro h
  have size_pos : 0 < (enc y).size := (enc y).size_pos
  rw [← BinaryTree.count_prefixCode, List.countP_pos_iff] at size_pos
  obtain ⟨b, mem, zero⟩ := size_pos
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (h.subset (bitsOf_eq y ▸ mem))
  simp at zero

theorem IsQuery.unique [Enc.Injective I] {q : BitVec W} {x x' : I} (h : IsQuery q x) (h' : IsQuery q x') : x = x' :=
  (h.2 ▸ holds_word h.1).unique (h'.2 ▸ holds_word h'.1)

theorem holds_writeAns [Enc.Injective α] {o : Option α} {y : α} :
    Holds (writeAns W o) y ↔ (bitsOf y).length ≤ W ∧ o = some y := by
  simp only [writeAns, ← bitsOf_eq]
  refine ⟨fun h => ?_, by rintro ⟨fits, rfl⟩; simpa [fits] using holds_word fits⟩
  obtain _ | z := o
  · exact (not_holds_allOnes y h).elim
  · rw [Option.elim_some] at h
    split_ifs at h with fits
    exacts [(holds_word fits).unique h ▸ ⟨fits, rfl⟩, (not_holds_allOnes y h).elim]

/-- Every stateless oracle is an oracle of the machine. -/
theorem RandomFunction.exists_obeys [Enc.Injective I] [∀ x, Enc.Injective (O x)] (𝒪 : RandomFunction I O) (W : ℕ) :
    ∃ K : AnswerLaw W, Obeys K 𝒪.spec := by
  classical
  let K : AnswerLaw W := fun _ q => if h : ∃ x : I, IsQuery q x then (𝒪 h.choose).map (writeAns W) else .pure 0
  refine ⟨K, fun t q x hq => ⟨𝒪 x, rfl, fun y hy => ?_⟩⟩
  have query : ∃ x : I, IsQuery q x := ⟨x, hq⟩
  have answer : K t q = (𝒪 x).map (writeAns W) := by
    simp only [K]
    rw [dite_eq_left query, query.choose_spec.unique hq]
  rw [answer, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton]
  exact congrArg _ (Set.ext fun _ => holds_writeAns.trans (and_iff_right hy))

/-- If every query has an answer, the machine has an oracle that gives such answers. -/
theorem exists_obeys [Enc.Injective I] [∀ x, Enc.Injective (O x)] (L : OracleClass I O) [h : L.Total] (W : ℕ) :
    ∃ K : AnswerLaw W, Obeys K L := by
  obtain ⟨K, hK⟩ := RandomFunction.exists_obeys (fun x => (h.nonempty x).some) W
  refine ⟨K, fun t q x hq => ?_⟩
  obtain ⟨_, rfl, law⟩ := hK t q x hq
  exact ⟨_, (h.nonempty x).some_mem, law⟩

end

/-! ## One program, one input -/

section
variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {P : PolyOracleProgram} {u : ℕ}
  {x : α} {L L' : OracleClass I O} {Φ Φ' : PMF (Option γ) → Prop}

theorem Obeys.mono {W : ℕ} {K : AnswerLaw W} (h : Obeys K L') (hL : ∀ z, L' z ⊆ L z) : Obeys K L :=
  fun t q z hq => (h t q z hq).imp fun _ h => ⟨hL z h.1, h.2⟩

theorem PolyOracleProgram.Asks.mono {E E' : List I → Prop} (h : P.Asks u x L E) (hL : ∀ z, L' z ⊆ L z)
    (hE : ∀ l, E l → E' l) :
    P.Asks u x L' E' := fun κ input g K hK =>
  Tape.prob_eq_one_of_imp (h κ input g K (hK.mono hL)) fun _ ⟨l, queries, e⟩ => ⟨l, queries, hE l e⟩

theorem PolyOracleProgram.Spends.mono {p : I → ℕ} {Q Q' : ℕ} (h : P.Spends u x L p Q) (le : Q ≤ Q') :
    P.Spends u x L p Q' :=
  PolyOracleProgram.Asks.mono h (fun _ => subset_rfl) fun _ => (·.trans le)

theorem PolyOracleProgram.Outputs.mono {𝒦 𝒦' : ∀ {W}, AnswerLaw W → Prop} (h : P.Outputs u x 𝒦 Φ)
    (h𝒦 : ∀ {W} (K : AnswerLaw W), 𝒦' K → 𝒦 K) (hΦ : ∀ μ, Φ μ → Φ' μ) : P.Outputs u x 𝒦' Φ' := fun κ input g K hK =>
  (h κ input g K (h𝒦 K hK)).imp fun μ h => ⟨hΦ μ h.1, h.2⟩

theorem PolyOracleProgram.Runs.mono [L'.Total] {ok ok' : I → Prop} {Q Q' : ℕ∞} (h : P.Runs u x L ok Q Φ)
    (hL : ∀ z, L' z ⊆ L z) (hok : ∀ z, ok z → ok' z) (hQ : Q ≤ Q') (hΦ : ∀ μ, Φ μ → Φ' μ) :
    P.Runs u x L' ok' Q' Φ' where
  halts := h.halts
  total := inferInstance
  calls := h.calls.mono hL fun _ ⟨le, all⟩ => ⟨le.trans hQ, fun y hy => hok y (all y hy)⟩
  output := h.output.mono (fun _ hK => hK.mono hL) hΦ

theorem PolyOracleProgram.Runs.imp {ok : I → Prop} {Q : ℕ∞} (h : P.Runs u x L ok Q Φ) (hΦ : ∀ μ, Φ μ → Φ' μ) :
    P.Runs u x L ok Q Φ' :=
  { h with output := h.output.mono (fun _ => id) hΦ }

theorem PolyOracleProgram.Returns.mono (h : P.Returns u x Φ) (hΦ : ∀ μ, Φ μ → Φ' μ) : P.Returns u x Φ' :=
  PolyOracleProgram.Runs.imp h hΦ

end

section
variable {I : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ}

variable {γ : Type} [Enc I] [Enc γ] {P : PolyOracleProgram} {u : ℕ}
  {t : Alg (Ask I O) (Option γ)}

variable {I₀ β : Type} {O₀ : I₀ → Type} [Enc I₀] [∀ x, Enc (O₀ x)] [Enc β] {a : β} {A : Search I₀ O₀} {p : ℝ}

theorem Carries.reduces {B : Search I O} {bd : ∀ x, A.IsInstance x → I → ℕ}
    {t : ∀ x, A.IsInstance x → Alg (Ask I O) (Option (O₀ x))} (h : ∀ x hx, Carries P u (a, x) (bd x hx) (t x hx))
    (hp : p ≤ 1) (total : B.Total) (wins : ∀ 𝒪 : RandomFunction I O, 𝒪.Solves B (2 / 3) → ∀ x hx,
      ((t x hx).prob (askLaws (bd x hx) 𝒪.spec) fun o => ¬∃ y ∈ o, A.IsSolution x y) ≤ .ofReal (1 - p)) :
    P.Reduces u a A B p :=
  ⟨total.exists_orc, fun 𝒪 h𝒪 x hx => (h x hx).law fun _ hμ => hμ.le_pr hp (wins 𝒪 h𝒪 x hx)⟩

end

/-! ## One program for a family of problems -/

variable {κ : Type} {β I I' : κ → Type} {O : ∀ k, I k → Type} {O' : ∀ k, I' k → Type} [∀ k, Enc (β k)]
  [∀ k, Enc (I k)]

/-- The program is told `u k` and given the parameters `a k` and an instance of `A k`. -/
@[expose, reducible] def posed (u : κ → ℕ) (a : ∀ k, β k) (A : ∀ k, Search (I k) (O k)) : Ctx :=
  told (ι := Σ k, {x // (A k).IsInstance x}) (fun i => u i.1) fun i => (a i.1, i.2.1)

variable {u : κ → ℕ} {a : ∀ k, β k} {A : ∀ k, Search (I k) (O k)} {p : κ → ℝ}

/-- What is told and given. -/
theorem poly_posed : PolyU (posed u a A) (fun i => u i.1) ∧ Poly (posed u a A) (fun i => a i.1) ∧
    Poly (posed u a A) fun i => i.2.1 := by poly

variable [∀ k x, Enc (O k x)] [∀ k x, Enc.Injective (O k x)] [∀ k, Enc (I' k)] [∀ k x, Enc (O' k x)]
  [∀ k x, Dec (O' k x)]

/-- Closing of a reduction. -/
theorem exists_reduces {B : ∀ k, Search (I' k) (O' k)} {bd : ∀ i : (posed u a A).ι, I' i.1 → ℕ}
    {t : ∀ i : (posed u a A).ι, Alg (Ask (I' i.1) (O' i.1)) (Option (O i.1 i.2.1))} (h : Fast (posed u a A) bd t)
    (hp : ∀ k, p k ≤ 1) (total : ∀ k, (B k).Total)
    (wins : ∀ i, ∀ 𝒪 : RandomFunction (I' i.1) (O' i.1), 𝒪.Solves (B i.1) (2 / 3) →
      ((t i).prob (askLaws (bd i) 𝒪.spec) fun o => ¬∃ y ∈ o, (A i.1).IsSolution i.2.1 y) ≤ .ofReal (1 - p i.1)) :
    ∃ᵈ s : Made, (∀ i, Carries s.oalg (u i.1) (a i.1, i.2.1) (bd i) (t i)) ∧
      ∀ k, s.oalg.Reduces (u k) (a k) (A k) (B k) (p k) :=
  have ⟨s, hs⟩ := h.exists_oalg
  ⟨s, hs, fun k => Carries.reduces (fun x hx => hs ⟨k, x, hx⟩) (hp k) (total k) fun 𝒪 h x hx =>
    wins ⟨k, x, hx⟩ 𝒪 h⟩

end Common

/-! ## Functions that are computed in polynomial time, as deterministic programs -/

open Common

variable {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
  {x : ∀ i, α i}

/-- Closing, deterministic, for a function that may have no value. -/
theorem Poly.exists_returns_option {f : ∀ i, Option (γ i)} (h : Poly (told u x) f) :
    ∃ᵈ s : Made, ∀ i, s.oalg.NoCoin (u i) (x i) ∧ s.oalg.Returns (u i) (x i) (· = PMF.pure (f i)) := by
  have fast : Fast (O := fun _ (_ : Empty) => Unit) (told u x) (fun _ _ => 0) fun i => .pure (f i) :=
    ⟨Feas.brisk (.pure h) ⟨_, .const 0, fun _ => by simp⟩, .un_const 0, .unit⟩
  obtain ⟨s, carries⟩ := fast.exists_oalg
  refine ⟨s, fun i => ⟨(carries i).noCoin .pure, ?_⟩⟩
  exact (carries i).returns (L := nofun) fun _ hμ => hμ.eq_pure (.pure rfl)

/-- Closing, deterministic. -/
theorem Poly.exists_returns {f : ∀ i, γ i} (h : Poly (told u x) f) :
    ∃ᵈ s : Made, ∀ i, s.oalg.Maps (u i) (x i) (f i) :=
  h.some.exists_returns_option

/-- A function that solves the problems `A k`. -/
theorem Poly.exists_solves {κ : Type} {β I : κ → Type} {O : ∀ k, I k → Type} [∀ k, Enc (β k)] [∀ k, Enc (I k)]
    [∀ k x, Enc (O k x)] [∀ k x, Enc.Injective (O k x)] {u : κ → ℕ} {a : ∀ k, β k} {A : ∀ k, Search (I k) (O k)}
    {f : ∀ i : (posed u a A).ι, O i.1 i.2.1} (h : Poly (posed u a A) f)
    (sol : ∀ i, (A i.1).IsSolution i.2.1 (f i)) : ∃ᵈ s : Made, ∀ k, s.oalg.Solves (u k) (a k) (A k) 1 ∧
      ∀ x hx, s.oalg.Maps (u k) (a k, x) (f ⟨k, x, hx⟩) := by
  obtain ⟨s, maps⟩ := h.exists_returns
  refine ⟨s, fun k => ⟨fun x hx => ?_, fun x hx => maps ⟨k, x, hx⟩⟩⟩
  obtain ⟨-, returns⟩ := maps ⟨k, x, hx⟩
  refine returns.mono ?_
  rintro _ rfl
  simp [Search.wins, PMF.prob, PMF.toOuterMeasure_pure_apply, sol ⟨k, x, hx⟩]

end QL
