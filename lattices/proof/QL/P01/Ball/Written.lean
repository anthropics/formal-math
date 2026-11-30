/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Lists
public import QL.P01.Part1.Written.Basic
public import QL.P01.Ball.Long
import QL.P01.Ball.Fast
import QL.P01.LongCircuits.Bridge
import QL.P01.Part1.Inputs
import QL.Data.Sizes.Rules
import QL.P01.Sieve.Group.Params

/-! # The uniform circuits of Proposition 27.1 and Corollary 27.2 are written out -/

public section

namespace QL.IntLat

open Sieve Ball Network

/-! ## Lists with a fixed number of entries of fixed length -/

section
variable {α : Type} [Enc α]

private theorem append_lt_append {u v : List Bool} (lt : u < v) (apart : ¬u <+: v) (s t : List Bool) :
    u ++ s < v ++ t := by
  induction lt with
  | nil => simp at apart
  | rel lt => exact .rel lt
  | cons _ ih => exact .cons (ih (by simpa using apart))

private theorem replicate_false_le (v : List Bool) : List.replicate v.length false ≤ v := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp [List.replicate_succ, ← not_lt, List.cons_lt_cons_iff, ih.not_gt, Bool.lt_iff]

/-- No string of an object is the beginning of another, so zeros at the end do not change the order. -/
private theorem takeD_le {a b : α} (le : bitsOf a ≤ bitsOf b) {κ : ℕ} (ha : (true :: bitsOf a).length ≤ κ)
    (hb : (true :: bitsOf b).length ≤ κ) : (true :: bitsOf a).takeD κ false ≤ (true :: bitsOf b).takeD κ false := by
  rcases le.eq_or_lt with e | lt
  · rw [e]
  · have apart : ¬bitsOf a <+: bitsOf b := fun start =>
      lt.ne (congrArg BinaryTree.prefixCode (BinaryTree.eq_of_prefixCode_prefix start List.prefix_rfl))
    rw [List.takeD_of_length_le ha, List.takeD_of_length_le hb]
    exact le_of_lt (List.Lex.cons (append_lt_append lt apart ..))

variable {l : List α} {n κ : ℕ}

/-- A list in the order of the strings of its members is sorted in its register. -/
theorem sortedIn (h : l.Pairwise fun a b => bitsOf a ≤ bitsOf b) (fits : FitsIn n κ l) : SortedIn n κ l := by
  refine ⟨by simp [slots, fits.1], fun s hs => ?_, List.pairwise_append.2 ⟨by simp, List.pairwise_map.2
    (h.imp_of_mem fun ha hb le => takeD_le le (fits.2 _ ha) (fits.2 _ hb)), fun s hs s' _ => ?_⟩⟩
  · rcases List.mem_append.1 hs with empty | member
    · simp [List.eq_of_mem_replicate empty]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 member
      exact fits.2 a ha
  · simpa [List.eq_of_mem_replicate hs] using replicate_false_le (s'.takeD κ false)

theorem length_inCells_slots (short : l.length ≤ n) : (Common.inCells κ (slots n l)).length = n * κ := by
  have count : (slots n l).length = n := by simp [slots, short]
  simp [Common.inCells, List.length_flatMap, count]

theorem poly_inCells_slots {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {n κ : Γ.ι → ℕ} {l : ∀ i, List (α i)}
    (hn : PolyU Γ n) (hκ : PolyU Γ κ) (hl : Poly Γ l) : Poly Γ fun i => Common.inCells (κ i) (slots (n i) (l i)) := by
  refine hl.share fun held => ?_
  clear hl
  poly [Poly.list_takeD, slots, Common.inCells]

/-- The cells that hold the places hold the entries. -/
private theorem getD_slots (short : l.length ≤ n) {c : ℕ} (hc : c < n) (k : ℕ) :
    ((slots n l).getD c []).getD k false = Lay.code (enc (inRow n l c)) k := by
  have entries : slots n l = ((List.range n).map (inRow n l)).map (List.flatMap (true :: bitsOf ·)) := by
    simp [map_inRow short, slots]
  rw [entries, List.getD_eq_getElem (n := c) _ _ (by simpa), List.getElem_map, List.getElem_map, List.getElem_range]
  match inRow n l c, isRow_inRow.one (n := n) (x := inRow n l) c with
  | [], _ => exact (congrFun Lay.code_nil k).symm
  | [a], _ =>
    change ((true :: bitsOf a) ++ []).getD k false = ((true :: bitsOf a) ++ [false]).getD k false
    grind

end

/-- Nothing is asked of parameters for which there is no input. -/
theorem UniformList.of_input {α X Y : Type} [Enc α] [Enc X] [Enc Y] {𝒢 P C r β n} {p : α} {T s : ℝ}
    {R : X → Trial (List Y)} {among} (h : X → UniformList 𝒢 P C r β p T s n R among) :
    UniformList 𝒢 P C r β p T s n R among :=
  (isEmpty_or_nonempty X).elim (fun _ => ⟨1, one_pos, isEmptyElim, fun ⟨x⟩ => isEmptyElim x⟩) fun ⟨x⟩ => h x

theorem UniformList.among {α X Y : Type} [Enc α] [Enc X] [Enc Y] {𝒢 P C r β n} {p : α} {T s : ℝ}
    {R : X → Trial (List Y)} {A B} (h : UniformList 𝒢 P C r β p T s n R A) (le : A ⊆ B) :
    UniformList 𝒢 P C r β p T s n R B :=
  h.imp fun _ => .imp_right (.imp_right fun written x => (written x).imp fun _ => .imp_left (le ·))

section
variable [Extra] {𝒢 : GateSet} [Extra.In 𝒢] {table : BinaryTree} (words : 𝒢.Worded table) {α : Type} [Enc α]
include words

omit [Extra.In 𝒢] in
/-- The circuit is written out; its output register has `n` entries of `κ` bits. -/
theorem exists_uniform_slots [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] {ι : Type} {r β : ι → ℕ} {p : ι → α}
    (one : ∀ i, 1 ≤ β i)
    (bits : PBd (Tape.bare β) fun i => leafCount (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) {X Y : ι → Type}
    [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] {N W n : ι → ℕ} {R : ∀ i, X i → Trial (List (Y i))}
    (h : RTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N W n
      (fun j => R j.1 j.2.1) fun j => inRow (n j.1))
    (short : ∀ i x l, (R i x).Occurs l → l.length ≤ n i)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ∃ κ, 0 < κ ∧
      (∀ x l, (R i x).Occurs l → FitsIn (n i) κ l) ∧
      UniformIn 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((W i + 1) * (β i + 2) ^ C) (R i)
        (fun l => Common.inCells κ (slots (n i) l)) {n i * κ} (𝒢.forward table) := by
  obtain ⟨s, C, uniform⟩ := exists_uniform_row words one bits (ρ := fun i => inRow (n i)) h
    (cells := fun i => slots (n i))
    (fun i x l occurs => ⟨by simp [slots, short i x l occurs], fun _ => getD_slots (short i x l occurs)⟩) hN pos le
  refine ⟨s, C, fun i => (uniform i).imp fun κ ⟨wide, bits, written⟩ =>
    ⟨wide, fun x l occurs => ⟨short i x l occurs, ?_⟩, written⟩⟩
  intro a ha
  obtain ⟨k, hk, member⟩ := List.mem_flatMap.1 ((flatMap_inRow (short i x l occurs)).symm ▸ ha)
  have := bits x l occurs k (List.mem_range.1 hk)
  have := leafCount_le_of_mem member
  have := length_bitsOf a
  omega

omit [Extra.In 𝒢] in
/-- A circuit of size `N poly(β)` and space `poly(β)` that returns at most `n` objects is written out. -/
theorem exists_uniformList_among [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] {ι : Type} {r β : ι → ℕ} {p : ι → α}
    (one : ∀ i, 1 ≤ β i)
    (bits : PBd (Tape.bare β) fun i => leafCount (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) {X Y : ι → Type}
    [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] [∀ i, Enc.Injective (Y i)] {N n : ι → ℕ}
    {R : ∀ i, X i → Trial (List (Y i))}
    (h : CTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N
      (fun _ => 0)
      fun j => R j.1 j.2.1)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (hn : PolyU (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) n)
    (few : ∀ i x, ∃ K, (R i x).HasLaw K ∧ ∀ l ∈ K.support, l.length ≤ n i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      UniformList 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((β i + 2) ^ C) (n i) (R i)
        (𝒢.forward table) :=
  have ⟨s, C, uniform⟩ := exists_uniform_slots words one bits (RTrial.spread h hn)
    (fun i x l occurs => have ⟨_, law, le⟩ := few i x; le l (law.mem_support.2 occurs)) hN pos fun _ => Nat.zero_le _
  ⟨s, C, fun i => (uniform i).imp fun _ ⟨wide, fits, written⟩ =>
    ⟨wide, fun x _ law l mem => fits x l (law.mem_support.1 mem), written.mono le_rfl le_rfl (by simp)⟩⟩

/-- The same without sockets. -/
theorem exists_uniformList {ι : Type} {r β : ι → ℕ} {p : ι → α} (one : ∀ i, 1 ≤ β i)
    (bits : PBd (Tape.bare β) fun i => leafCount (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) {X Y : ι → Type}
    [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] [∀ i, Enc.Injective (Y i)] {N n : ι → ℕ}
    {R : ∀ i, X i → Trial (List (Y i))}
    (h : CTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N
      (fun _ => 0)
      fun j => R j.1 j.2.1)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (hn : PolyU (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) n)
    (few : ∀ i x, ∃ K, (R i x).HasLaw K ∧ ∀ l ∈ K.support, l.length ≤ n i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      UniformList 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((β i + 2) ^ C) (n i) (R i) :=
  have ⟨s, C, uniform⟩ := exists_uniformList_among words one bits h hN pos hn few
  ⟨s, C, fun i => (uniform i).among (Set.subset_univ _)⟩

/-- `exists_uniform_slots` for parameters of `O(β)` bits. -/
theorem exists_uniformIn_slots {ok : α → ℕ → Prop} {X Y : Par ok → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)]
    [∀ i, Enc (Y i)] {N W n : Par ok → ℕ} {R : ∀ i, X i → Trial (List (Y i))}
    (h : RTrial (reading X) N W n (fun j => R j.1 j.2.1) fun j => inRow (n j.1))
    (short : ∀ i x l, (R i x).Occurs l → l.length ≤ n i) (hN : Poly (given ok) N) (pos : ∀ i, 0 < N i)
    (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ∃ κ, (∀ x l, (R i x).Occurs l → FitsIn (n i) κ l) ∧
      UniformIn 𝒢 s.det C i.r i.β i.p (N i * (i.β + 2) ^ C) ((W i + 1) * (i.β + 2) ^ C) (R i)
        (fun l => Common.inCells κ (slots (n i) l)) {n i * κ} :=
  have ⟨s, C, uniform⟩ := exists_uniform_slots words (fun i => i.one_le.trans i.le) (short_par id) h short hN pos le
  ⟨s, C, fun i => (uniform i).imp fun _ ⟨_, fits, written⟩ =>
    ⟨fits, fun x => (written x).imp fun _ => .imp_left fun _ => trivial⟩⟩

end

section
variable {m β : ℕ} {Rsq τ : ℚ} (x : DecoderData m β Rsq)

private theorem DecoderData.ballInput (hm : 1 ≤ m) (le : m ≤ β) (pos : 0 < Rsq) (bits : leafCount Rsq ≤ β) :
    Ball.Input β Rsq x.G x.W x.t :=
  ⟨hm, le, pos, bits, x.bits, x.form, x.short⟩

/-- The output of a list decoder, as it stands in its register. -/
theorem listsSet {R : Trial (List (Fin m → ℚ))} {E} {ε : ℝ} {n κ : ℕ} (h : Ball.Listing R E ε)
    (fits : ∀ l, R.Occurs l → FitsIn n κ l) : ListsSet n κ R E ε :=
  have ⟨μ, law, h⟩ := h
  ⟨μ, law, fun l hl => ⟨sortedIn (h.sorted l hl).2 (fits l (law.mem_support.1 hl)), (h.sorted l hl).1, h.subset l hl⟩,
    h.all⟩

end

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)
include words

/-- Proposition 27.1, whole: the circuit is written out. -/
theorem list_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), ListCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let ok (p : ℚ × ℚ × ℚ) (β : ℕ) := Slack β p.2.1 ∧ 0 < p.2.2 ∧ leafCount p.2.2 ≤ β
  obtain ⟨hm, hβ, hp⟩ := poly_given (ok := ok)
  let X (i : Par ok) := DecoderData i.r i.β i.p.2.2
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  have circuit := rtrial_listDecoder (fine_reading (X := X) fun _ x => x.bits) hm hβ hp.fst hp.snd.fst hp.snd.snd
    input.fst input.snd.fst input.snd.snd (fun j => j.2.1.ballInput j.1.one_le j.1.le j.1.ok.2.1 j.1.ok.2.2)
    (·.1.ok.1)
  obtain ⟨s, C, uniform⟩ := exists_uniformIn_slots words (X := X)
    (N := fun i => listDen i.r i.p.2.1 i.p.2.2 * parN (i.r + 1) (listBound i.p.2.1 i.p.2.2))
    (R := fun i x => listDecoderTrial x.G x.W x.t i.β i.p.1 i.p.2.1 i.p.2.2) (by exact circuit)
    (fun _ _ _ => length_of_listTrial) circuit.space
    (fun _ => Nat.mul_pos (sqrtUp_pos _) (parN_pos (Nat.succ_pos _))) fun _ => le_rfl
  refine ⟨s, C, fun m β ε τ Rsq hm le pos _ h₀ h₁ hR bits_ε bits_τ bits_R => ?_⟩
  have slack : Slack β τ := ⟨h₀, h₁, bits_τ⟩
  let i : Par ok := ⟨m, β, (ε, τ, Rsq), hm, le, by size [bits_ε, bits_τ, bits_R], slack, hR, bits_R⟩
  obtain ⟨κ, fits, written⟩ := uniform i
  refine ⟨κ, by simpa only [Nat.cast_mul] using written.uniform, fun x => ?_⟩
  have h := x.ballInput hm le hR bits_R
  exact ⟨listsSet (h.listing_list slack pos) (fits x), h.encard_errors_le slack⟩

/-- Corollary 27.2, whole: the circuit is written out. -/
theorem ball_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), BallCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let ok (p : ℚ × ℚ) (β : ℕ) := 0 < p.2 ∧ leafCount p.2 ≤ β
  obtain ⟨hm, hβ, hp⟩ := poly_given (ok := ok)
  let X (i : Par ok) := DecoderData i.r i.β i.p.2
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  have circuit := rtrial_oneDecoder (fine_reading (X := X) fun _ x => x.bits) hm hβ hp.fst hp.snd input.fst
    input.snd.fst input.snd.snd fun j => j.2.1.ballInput j.1.one_le j.1.le j.1.ok.1 j.1.ok.2
  have targets : Poly (given ok) fun i => 2 * i.r + 1 := by poly
  obtain ⟨s, C, uniform⟩ := exists_uniformIn_slots words (X := X)
    (N := fun i => (2 * i.r + 1) * (listDen i.r (1 / (10 * i.r)) i.p.2 *
      parN (i.r + 1) (listBound (1 / (10 * i.r)) i.p.2)))
    (R := fun i x => oneDecoderTrial x.G x.W x.t i.β i.p.1 i.p.2) (by exact circuit) (fun _ _ _ => length_of_oneTrial)
    (targets.nat_mul circuit.space)
    (fun i => Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (sqrtUp_pos _) (parN_pos (Nat.succ_pos _))))
    fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨s, C, fun m β ε Rsq hm le hε _ hR bits_ε bits_R => ?_⟩
  let i : Par ok := ⟨m, β, (ε, Rsq), hm, le, by size [bits_ε, bits_R], hR, bits_R⟩
  obtain ⟨κ, fits, written⟩ := uniform i
  refine ⟨κ, by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_assoc] using written.uniform,
    fun x => listsSet ((x.ballInput hm le hR bits_R).listing_one hε) (fits x)⟩

end QL.IntLat
