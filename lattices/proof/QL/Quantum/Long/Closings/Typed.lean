/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Chain
import QL.Poly.Given.Held
import QL.Host.Device.Input
import QL.Text.Alg.Loops.Counter

/-! # Many rounds that pass on a short state, for algorithms

The closing for chains of rounds, and its case of a long loop whose results are written one after the other. -/

public section

namespace QL

open Crypto QL.BinaryTree Alg Machine
open scoped ENNReal

namespace Long

/-- In every execution `t` makes at most `E` calls and rounds, and its streams keep the bounds `B`, `M`, `W`. -/
structure Spends {α : Type} (t : Alg runSig α) (E B M W : ℕ) : Prop where
  events : t.events (.on runLaws.ans) ≤ E
  fits : t.Asks runLaws.ans (Stream.Fits B M W)

namespace Spends

variable {α β : Type} {t : Alg runSig α} {E B M W j : ℕ}

protected theorem pure (a : α) : Spends (.pure a) E B M W := ⟨zero_le, .pure⟩

theorem map (h : Spends t E B M W) (f : α → β) : Spends (t.bind fun a => .pure (f a)) E B M W :=
  ⟨h.events, h.fits.bind fun _ _ => .pure⟩

private theorem carried (h : Spends t E B M W) (hB : B ≤ 2 ^ j) {c x out K}
    (sim : Sim runLaws.ans c x (t.bind fun y => .pure (out y)) K) (rounds : 2 * (6 + K + (K + 1) * E) ≤ 2 ^ j) :
    Carried c x t out E (actExp M.size W.size j) (cellExp W.size j) j :=
  ⟨⟨K, sim, rounds⟩, h.fits.mono fun _ hJ => fits_level (fits_size hJ) hB, h.events⟩

end Spends

/-! ## Steps and qubits -/

/-- The factor that a stream and `2 ^ j` rounds of the machine contribute. -/
@[expose] def levelCost (j M W : ℕ) : ℕ := weight j * digitCost M W

theorem pbd_levelCost {Γ : Ctx} {j M W : Γ.ι → ℕ} (hj : PBd Γ fun i => 2 ^ j i) (hM : Poly Γ M) (hW : Poly Γ W) :
    PBd Γ fun i => levelCost (j i) (M i) (W i) := (pbd_weight hj).mul (digitCost.bd hM hW)

theorem steps_le_levelCost (j M W : ℕ) :
    2 ^ (19 * j) * (2 ^ actExp M.size W.size j * (actExp M.size W.size j + 1)) ≤ levelCost j M W * (M + W + 1) :=
  calc _ ≤ weight j * streamCost M.size W.size := steps_le_weight ..
    _ ≤ weight j * (digitCost M W * (M + W + 1)) := Nat.mul_le_mul_left _ (streamCost_size_le M W)
    _ = _ := (mul_assoc ..).symm

theorem qubits_le_levelCost (j M W : ℕ) : 2 ^ 101 * ((2 ^ j) ^ 6 * 2 ^ cellExp W.size j) ≤ levelCost j M W * (W + 1) :=
  calc _ ≤ weight j * 2 ^ W.size := qubits_le_weight ..
    _ ≤ weight j * (digitCost M W * (W + 1)) := Nat.mul_le_mul_left _ (two_pow_size_le_digitCost M W)
    _ = _ := (mul_assoc ..).symm

theorem pbd_cost {Γ : Ctx} {k : Γ.ι → ℕ} (hk : PBd Γ k) (s : Source₂) (x : ℕ) : PBd Γ fun i => s.cost x (k i) :=
  (pbd_firstCost hk _ x).mul (.const _)

/-! ## The codes of the first run and of the rounds -/

/-- The situations of a round: the state is given. -/
abbrev states (Γ : Ctx) {σ : Γ.ι → Type} [∀ i, Enc (σ i)] (I : ∀ i, σ i → Prop) : Ctx :=
  Γ.pull (κ := Σ i, {s // I i s}) (·.1) fun p => enc p.2.1

/-- One code carries out `t i` and writes its output, a state of at most `u i` bits. -/
theorem exists_first {ι : Type} {input : ι → List Word} {k M W E B sz : ι → ℕ} [Parts sz] {σ : ι → Type}
    [∀ i, Enc (σ i)] {I : ∀ i, σ i → Prop} {t : ∀ i, Alg runSig (σ i)} {same} (s : Scaled k input sz same)
    (h : Feas (sized k input sz) (fun _ => runLaws.ans) t) (small : Small (sized k input sz) σ I)
    (hE : PBd (sized k input sz) E) (hB : PBd (sized k input sz) B)
    (spends : ∀ i, Spends (t i) (E i) (B i) (M i) (W i)) :
    ∃ᵈ c : BinaryTree, ∃ u j : ι → ℕ, Poly (sized k input sz) u ∧ PBd (sized k input sz) u ∧
      PolyU (sized k input sz) j ∧ PBd (sized k input sz) (fun i => 2 ^ j i) ∧
      Indifferent same (fun i => (u i, j i)) ∧ ∀ i,
        (∀ y, I i y → leafCount y ≤ u i) ∧ u i ≤ 2 ^ j i ∧
        Stage c (actExp (M i).size (W i).size (j i)) (cellExp (W i).size (j i)) (j i) (k i) ∧
        Carried c (start (k i) (input i)) (t i) (fun y => (enc y).prefixCode) (E i) (actExp (M i).size (W i).size (j i))
          (cellExp (W i).size (j i)) (j i) := by
  obtain ⟨z, hz, small⟩ := small
  obtain ⟨c, K, hK, sim⟩ :=
    (h.bind (k := fun _ s => .pure (enc s).prefixCode) (.pure (Poly.val_prefixCode Poly.var.enc))).sim
  obtain ⟨u, hu, hu₂, words, blind⟩ := s.binary _ hz
  obtain ⟨j, hj, hj₂, big, blind'⟩ := s.binary.exists_exponent
    (((((pbd_rounds hK hE).max hB).max hu₂).max s.level).max (.const (3 * textSize (hosted c) + 5)))
  simp only [max_lt_iff] at big
  refine ⟨c, u, j, hu, hu₂, hj, hj₂, blind.mk blind', fun i => ?_⟩
  obtain ⟨⟨⟨⟨rounds_lt, bound_lt⟩, state_lt⟩, level_lt⟩, code_lt⟩ := big i
  exact ⟨fun y hy => (small i y hy).trans (words i), state_lt.le,
    ⟨⟨level_lt, lt_cellExp .., cellExp_lt_actExp ..⟩, code_lt.le⟩, (spends i).carried bound_lt.le (sim i) rounds_lt.le⟩

private theorem poly_levelOf {Γ : Ctx} {M W j L : Γ.ι → ℕ} (hMW : Poly Γ fun i => (M i, W i)) (hj : PolyU Γ j)
    (hL : Poly Γ L) : Poly Γ fun i => levelOf (M i) (W i) (j i) (L i) := by
  replace hj : Poly Γ fun i => UnaryNumber.mk (j i) := hj
  have hM := hMW.fst
  have hW := hMW.snd
  have cells : Poly Γ fun i => UnaryNumber.mk (cellExp (W i).size (j i)) := (hW.un_size.un_add hj).un_add (.un_const 1)
  have acts : PolyU Γ fun i => actExp (M i).size (W i).size (j i) := (hM.un_size.un_max cells).un_add (.un_const 1)
  poly [levelOf, packed]

/-- The lengths `k`, `u`, `w` are computed once. -/
private theorem poly_layout {Γ : Ctx} {k M W j M' W' j' u w r : Γ.ι → ℕ} (hk : Poly Γ k)
    (hMW : Poly Γ fun i => (M i, W i)) (hj : PolyU Γ j) (hMW' : Poly Γ fun i => (M' i, W' i)) (hj' : PolyU Γ j')
    (hu : Poly Γ u)
    (hw : Poly Γ w) (hr : Poly Γ r) : Poly Γ fun i => Rounds.layout (levelOf (M i) (W i) (j i) (k i))
      (levelOf (M' i) (W' i) (j' i) (u i)) (k i) (u i) (w i) (r i) := by
  poly [Rounds.layout, poly_levelOf hMW hj hk, poly_levelOf hMW' hj' hu]

/-- One code writes the numbers for the host of the rounds. -/
theorem exists_numbers {ι : Type} {input : ι → List Word} {k M W j M' W' j' u w r sz : ι → ℕ} [Parts sz] {same}
    (s : Scaled k input sz same) (hMW : Poly (sized k input sz) fun i => (M i, W i))
    (hj : PolyU (sized k input sz) j) (hMW' : Poly (sized k input sz) fun i => (M' i, W' i))
    (hj' : PolyU (sized k input sz) j') (hu : Poly (sized k input sz) u) (hw : Poly (sized k input sz) w)
    (hr : Poly (sized k input sz) r) :
    ∃ᵈ (c : BinaryTree) (a : ℕ × ℕ), ∀ i, ∃ n, Announces c a (k i) (input i) n (Rounds.layout
      (levelOf (M i) (W i) (j i) (k i)) (levelOf (M' i) (W' i) (j' i) (u i)) (k i) (u i) (w i) (r i)) :=
  have ⟨c, a, numbers⟩ :=
    exists_announces (s.poly (poly_layout (top_level.toPoly.le s.le_top) hMW hj hMW' hj' hu hw hr))
  ⟨c, a, fun i => ⟨_, numbers i⟩⟩

private derive_poly spell [pad, fill] given unary u

/-- One code carries out the rounds on states that are written in `u` words. -/
theorem exists_turn {Γ : Ctx} {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S} {σ : Γ.ι → Type}
    [∀ i, Enc (σ i)] {I : ∀ i, σ i → Prop} {step : ∀ i, σ i → Alg S (σ i × Option (List Bool))} {u : Γ.ι → ℕ}
    (hs : Feas (states Γ I) (fun _ => ans) fun p => step p.1 p.2.1) (hu : PBd Γ u)
    (fit : ∀ i s, I i s → leafCount s ≤ u i) :
    ∃ᵈ c : BinaryTree, ∃ K, PBd Γ K ∧ ∀ i s, I i s →
      Sim ans c (resume (u i) s) ((step i s).bind fun o => .pure (spell (u i) o)) (K i) := by
  let Δ := Γ.pull (κ := Σ i, {s // I i s}) (·.1) fun p => resume (u p.1) p.2.1
  have bound : PBd Δ fun p => u p.1 := hu.pull _
  have words : PolyU Δ fun p => u p.1 := ⟨Computes.inp.hd, bound.leafCount_un⟩
  have padded : Poly Δ fun p => pad (64 * u p.1) (enc p.2.1) :=
    ⟨Computes.inp.tl.congr fun _ => (enc_bits _).symm,
      (((PBd.const 2).mul ((PBd.const 64).mul bound)).add (.const 1)).of_le fun p =>
        (leafCount_bits_le _).trans_eq (by simp [pad])⟩
  have state : Poly Δ fun p => enc p.2.1 :=
    padded.val_parse.congr fun p => parse_pad (by have : (enc p.2.1).size ≤ _ := fit _ _ p.2.2; omega)
  have toStates : Δ.Le (states Γ I) fun p => p := ⟨state.1, Ctx.Le.refl.bounds⟩
  have round : Feas Δ (fun _ => ans) fun p => (step p.1 p.2.1).bind fun o => .pure (spell (u p.1) o) :=
    (hs.le toStates).bind (.pure (spell.poly .var words.weaken))
  obtain ⟨c, K, hK, sim⟩ := round.sim
  obtain ⟨K', hK', le⟩ := hK.of_pull
  exact ⟨c, K', hK', fun i s hs => (sim ⟨i, s, hs⟩).mono (le ⟨i, s, hs⟩)⟩

end Long

/-! ## The closing -/

open Long

section
variable {ι : Type} {ps : ι → List ℕ} {given input : ι → List Word} {k M W M' W' r w E B sz : ι → ℕ} [Parts sz]
  {σ : ι → Type} [∀ i, Enc (σ i)] {I : ∀ i, σ i → Prop} {t : ∀ i, Alg runSig (σ i)}
  {step : ∀ i, σ i → Alg runSig (σ i × Option (List Bool))} {lv : Par} {x : ℕ}
  {front : Option Front} {same : ι → ι → Prop}

/-- One program carries out `t i` and then `r i` rounds on the short states in `I i`; the times add. All but the
streams, whose bounds are computed in binary, and the number of rounds is polynomial in the length `k` of the input. -/
theorem Feas.exists_chain (told : ∀ i, Spans lv x (ps i) (input i) (k i))
    (handed : ∀ i, Handed front x (ps i) (given i) (input i) (k i)) (s : Scaled k input sz same)
    (hMW : Poly (sized k input sz) fun i => (M i, W i)) (hMW' : Poly (sized k input sz) fun i => (M' i, W' i))
    (hr : Poly (sized k input sz) r) (hw : PolyU (sized k input sz) w)
    (h : Feas (sized k input sz) (fun _ => runLaws.ans) t)
    (hs : Feas (states (sized k input sz) I) (fun _ => runLaws.ans) fun p => step p.1 p.2.1)
    (small : Small (sized k input sz) σ I) (begins : ∀ i, (t i).Sure runLaws.ans (I i))
    (keeps : ∀ i y, I i y → (step i y).Sure runLaws.ans (I i ·.1)) (hE : PBd (sized k input sz) E)
    (hB : PBd (sized k input sz) B) (spends : ∀ i, Spends (t i) (E i) (B i) (M i) (W i))
    (spends' : ∀ i y, I i y → Spends (step i y) (E i) (B i) (M' i) (W' i))
    (blind : Indifferent same fun i => ((M i, W i), (M' i, W' i), k i)) :
    ∃ᵈ P : Source₂, ∃ p, PBd (sized k input sz) p ∧ ∃ Λ Λ', (Levels same Λ ∧ Levels same Λ') ∧ ∀ i,
      Long.Performs P.prog (ps i) (given i) (p i * (M i + W i + 1 + (r i + 1) * (M' i + W' i + 1)))
        (p i * (W i + W' i + 1)) ((t i).bind (chain (w i) (step i) (r i))) ∧
      ∀ O, EnactedThen P.prog (ps i) (given i) O (t i) (chain (w i) (step i) (r i)) (Λ i) (Λ' i) := by
  obtain ⟨c, u, j, hu, hu₂, hj, hj₂, numbers, start⟩ := exists_first s h small hE hB spends
  obtain ⟨c', K, hK, sim⟩ := exists_turn hs hu₂ fun i => (start i).1
  obtain ⟨j', hj', hj₂', big, rounds⟩ := s.binary.exists_exponent
    ((((pbd_rounds hK hE).max hB).max ((hu₂.add (.const 1)).add hw.bd)).max (.const (3 * textSize (hosted c') + 5)))
  simp only [max_lt_iff] at big
  obtain ⟨c₀, a₀, first⟩ := exists_numbers s hMW hj hMW' hj' hu hw.toPoly hr
  let P : Source₂ := ⟨⟨⟨lv, c₀, a₀⟩, c, front⟩, c', false⟩
  let Z i := max (levelCost (j i) (M i) (W i)) (levelCost (j' i) (M' i) (W' i))
  refine ⟨P, fun i => (P.cost x (k i) + 1) * Z i, ((pbd_cost s.level P x).add (.const 1)).mul
    ((pbd_levelCost hj₂ hMW.fst hMW.snd).max (pbd_levelCost hj₂' hMW'.fst hMW'.snd)), _, _,
    ⟨.one ((blind.mk numbers).comp fun (((M, W), _, k), _, j) => levelOf M W j k),
      .one ((blind.mk (numbers.mk rounds)).comp fun ((_, (M', W'), _), (u, _), j') => levelOf M' W' j' u)⟩,
    fun i => ?_⟩
  obtain ⟨-, state, stage, carried⟩ := start i
  obtain ⟨_, first⟩ := first i
  obtain ⟨⟨⟨rounds_lt, bound_lt⟩, words_lt⟩, code_lt⟩ := big i
  have stage' : Stage P.round _ _ (j' i) (u i) :=
    ⟨⟨by omega, lt_cellExp (W' i).size _, cellExp_lt_actExp (M' i).size ..⟩, code_lt.le⟩
  have carried' y l (hy : I i y) (hl : Machine.start (u i) l = resume (u i) y) :=
    (spends' i y hy).carried bound_lt.le (hl ▸ sim i y hy) rounds_lt.le
  have cells {j M W W₀} (le : levelCost j M W ≤ Z i) (hW : W ≤ W₀) :
      2 ^ 101 * ((2 ^ j) ^ 6 * 2 ^ cellExp W.size j) ≤ (P.cost x (k i) + 1) * Z i * (W₀ + 1) :=
    (qubits_le_levelCost j M W).trans
      (Nat.mul_le_mul (le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) (Nat.succ_le_succ hW))
  refine ⟨P.performs (told i) (handed i) first stage stage'.toPacks state words_lt carried (begins i) (keeps i)
    (fun y l hy hl => (carried' y l hy hl).averages stage' fun _ _ => rfl) ?_
    (cells (le_max_left ..) (Nat.le_add_right ..)) fun _ =>
      qubitsWithin_heard stage'.toPacks (cells (le_max_right ..) (Nat.le_add_left ..)) _,
    fun O => P.enacted (told i) (handed i) first stage stage'.toPacks state words_lt carried (begins i) (keeps i) rfl
      fun B hB y l hy hl => (carried' y l hy hl).reveals stage' (fun _ _ => rfl) hB rfl⟩
  rw [mul_assoc (_ + 1), mul_add (Z i), mul_left_comm (Z i)]
  refine Nat.mul_le_mul (Nat.le_succ _) (add_le_add ?_ (Nat.mul_le_mul_left _ ?_)) <;>
    refine (steps_le_levelCost ..).trans (Nat.mul_le_mul_right _ ?_)
  exacts [le_max_left .., le_max_right ..]

end

/-! ## A short part, then a long loop -/

namespace Long

/-- The strings `l` behind `carry`, cut into blocks of `w` words; the last block is filled up with zeros. -/
@[expose] def blocks (w : ℕ) (carry : List Bool) : List (List Bool) → List Bool
  | [] => fill (64 * w) carry
  | y :: l => if 64 * w ≤ (carry ++ y).length then fill (64 * w) (carry ++ y) ++ blocks w ((carry ++ y).drop (64 * w)) l
      else blocks w (carry ++ y) l

theorem fill_eq (n : ℕ) (l : List Bool) : fill n l = l.take n ++ .replicate (n - l.length) false := by
  refine List.ext_getElem (by simp [fill]; omega) fun i h h' => ?_
  rw [List.getElem_eq_getD false (h := h')]
  replace h : i < n := by simpa [fill] using h
  simp only [fill, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.getElem?_replicate, List.getElem?_take, List.length_take]
  grind

theorem blocks_eq {w : ℕ} {carry : List Bool} {l : List (List Bool)} (short : carry.length ≤ 64 * w)
    (fit : ∀ y ∈ l, y.length ≤ 64 * w) : ∃ z, blocks w carry l = carry ++ l.flatten ++ .replicate z false := by
  induction l generalizing carry with
  | nil => exact ⟨_, by rw [blocks, fill_eq, List.take_of_length_le short, List.flatten_nil, List.append_nil]⟩
  | cons y l ih =>
    have := fit y (.head _)
    rw [blocks]
    split
    · obtain ⟨z, e⟩ := ih (carry := (carry ++ y).drop (64 * w)) (by simp; omega) fun _ h => fit _ (.tail _ h)
      refine ⟨z, ?_⟩
      rw [e, fill_eq, Nat.sub_eq_zero_of_le ‹_›, List.replicate_zero, List.append_nil, ← List.append_assoc,
        ← List.append_assoc, List.take_append_drop, List.flatten_cons, List.append_assoc carry]
    · simpa using ih (carry := carry ++ y) (by omega) fun _ h => fit _ (.tail _ h)

/-- One round; the state is the input, the result of the first part, the counter and the bits that are not yet written.
The round after the last writes these. -/
@[expose] def nextRound {H : Type} (w : ℕ) (n : H → ℕ) (f : H → ℕ → Alg runSig (List Bool))
    (s : (BinaryTree × H) × ℕ × List Bool) : Alg runSig (((BinaryTree × H) × ℕ × List Bool) × Option (List Bool)) :=
  if s.2.1 < n s.1.2 then (f s.1.2 s.2.1).bind fun y =>
    .pure (if 64 * w ≤ (s.2.2 ++ y).length then ((s.1, s.2.1 + 1, (s.2.2 ++ y).drop (64 * w)), some (s.2.2 ++ y))
      else ((s.1, s.2.1 + 1, s.2.2 ++ y), none))
  else .pure ((s.1, n s.1.2 + 1, s.2.2), if s.2.1 = n s.1.2 then some s.2.2 else none)

variable {H : Type} {n : H → ℕ} {f : H → ℕ → Alg runSig (List Bool)} {w : ℕ} {x : BinaryTree} {h : H}

private theorem wp_chain_last (N : ℕ) (carry : List Bool) (F : List Bool → ℝ≥0∞) :
    (chain w (nextRound w n f) (N + 1) ((x, h), n h, carry)).wp (runLaws.fn 0) 0 F = F (blocks w carry []) := by
  have done N F : (chain w (nextRound w n f) N ((x, h), n h + 1, carry)).wp (runLaws.fn 0) 0 F = F [] := by
    induction N generalizing F <;> simp [chain, nextRound, *]
  simp [chain, nextRound, done, blocks]

private theorem shown_chain_last {E : Type} {D : Display runSig E} {N : ℕ} {carry l r}
    (run : (chain w (nextRound w n f) (N + 1) ((x, h), n h, carry)).Shown D l (some r)) :
    l = [] ∧ r = blocks w carry [] := by
  have step {N c l r} (le : n h ≤ c) (run : (chain w (nextRound w n f) (N + 1) ((x, h), c, carry)).Shown D l (some r)) :
      ∃ u, (chain w (nextRound w n f) N ((x, h), n h + 1, carry)).Shown D l (some u) ∧
        r = (if c = n h then some carry else none).elim [] (fill (64 * w)) ++ u := by
    obtain ⟨_, o, _, first, rest, rfl⟩ := shown_bind.1 run
    obtain ⟨u, later, rfl⟩ := shown_map.1 rest
    rw [nextRound, ite_eq_right le.not_gt] at first
    obtain ⟨rfl, rfl⟩ := shown_pure.1 first
    exact ⟨u, later, rfl⟩
  have done {N l r} (run : (chain w (nextRound w n f) N ((x, h), n h + 1, carry)).Shown D l (some r)) :
      l = [] ∧ r = [] := by
    induction N generalizing r with
    | zero => exact shown_pure.1 run
    | succ N ih =>
      obtain ⟨u, later, rfl⟩ := step (Nat.le_succ _) run
      simpa using ih later
  obtain ⟨u, later, rfl⟩ := step le_rfl run
  simpa [blocks] using done later

private theorem wp_chain_le_collect {N : ℕ} (enough : n h ≤ N) (lead : List Bool) (F : List Bool → ℝ≥0∞) :
    (chain w (nextRound w n f) (N + 1) ((x, h), 0, lead)).wp (runLaws.fn 0) 0 F ≤
      ((collect (n h) (f h)).bind fun l => .pure (blocks w lead l)).wp (runLaws.fn 0) 0 F := by
  have from_ (m N c : ℕ) (carry F) (left : c + m = n h) (enough : m ≤ N) :
      (chain w (nextRound w n f) (N + 1) ((x, h), c, carry)).wp (runLaws.fn 0) 0 F ≤
        (mapA (List.range' c m) (f h)).wp (runLaws.fn 0) 0 fun l => F (blocks w carry l) := by
    induction m generalizing N c carry F with
    | zero =>
      obtain rfl : c = n h := left
      simp [wp_chain_last, wp_mapA_nil (runLaws.good 0)]
    | succ m ih =>
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 (m.succ_pos.trans_le enough)
      rw [chain, nextRound, ite_eq_left (show c < n h by omega), List.range'_succ, wp_mapA_cons (runLaws.good 0),
        zero_add]
      refine wp_mono (t := f h c) (runLaws.good 0) fun y _ => ?_
      simp only [wp_pure, wp_bind, blocks]
      split <;> exact ih N _ _ _ (by omega) (by omega)
  rw [wp_bind, wp_collect (runLaws.good 0), List.range_eq_range']
  exact from_ _ N 0 lead F (zero_add _) enough

/-- The body of the loop `collect`. -/
private def gather {β : Type} (n : ℕ) (f : ℕ → Alg runSig β) (p : ℕ × List β) : Alg runSig (ℕ × List β ⊕ List β) :=
  if p.1 < n then (f p.1).bind fun b => .pure (.inl (p.1 + 1, b :: p.2)) else .pure (.inr p.2.reverse)

/-- The same for what the rounds show. -/
private theorem shown_chain {E : Type} {D : Display runSig E} {N c : ℕ} {carry l r}
    (run : (chain w (nextRound w n f) (N + 1) ((x, h), c, carry)).Shown D l (some r)) (le : c ≤ n h)
    (enough : n h ≤ c + N) (done : List (List Bool)) :
    ∃ ys, (loop (gather (n h) (f h)) (c, done)).Shown D l (some (done.reverse ++ ys)) ∧ r = blocks w carry ys := by
  have ended {N c carry l r} (last : c = n h) (done)
      (run : (chain w (nextRound w n f) (N + 1) ((x, h), c, carry)).Shown D l (some r)) :
      ∃ ys, (loop (gather (n h) (f h)) (c, done)).Shown D l (some (done.reverse ++ ys)) ∧ r = blocks w carry ys := by
    subst last
    obtain ⟨rfl, rfl⟩ := shown_chain_last run
    exact ⟨[], .last (by rw [gather, ite_eq_right (by simp)]; exact shown_pure.2 ⟨rfl, by simp⟩), rfl⟩
  induction N generalizing c carry done l r with
  | zero => exact ended (by omega) done run
  | succ N ih =>
    obtain last | lt := le.eq_or_lt
    · exact ended last done run
    obtain ⟨_, o, _, first, rest, rfl⟩ := shown_bind.1 run
    obtain ⟨r, later, rfl⟩ := shown_map.1 rest
    rw [nextRound, ite_eq_left lt] at first
    obtain ⟨y, one, rfl⟩ := shown_map.1 first
    clear rest
    by_cases full : 64 * w ≤ (carry ++ y).length <;> simp only [full, ite_true, ite_false] at later ⊢ <;>
      obtain ⟨ys, others, rfl⟩ := ih later lt (by omega) (y :: done) <;>
      exact ⟨y :: ys, .more (by rw [gather, ite_eq_left lt]; exact shown_map.2 ⟨y, one, rfl⟩)
         (by simpa using others), by simp only [blocks, full, ite_true, ite_false]; rfl⟩

variable (n w) in
/-- The states of the loop on the input `x`. -/
private structure Counting (x : BinaryTree) (pre : Alg runSig H) (s : (BinaryTree × H) × ℕ × List Bool) : Prop where
  input : s.1.1 = x
  result : pre.Out runLaws.ans s.1.2
  count : s.2.1 ≤ n s.1.2 + 1
  carry : s.2.2.length ≤ 64 * w

variable {pre : Alg runSig H} {s : (BinaryTree × H) × ℕ × List Bool}

private theorem Counting.keeps (h : Counting n w x pre s)
    (fit : s.2.1 < n s.1.2 → (f s.1.2 s.2.1).Sure runLaws.ans (·.length ≤ 64 * w)) :
    (nextRound w n f s).Sure runLaws.ans (Counting n w x pre ·.1) := by
  unfold nextRound
  split
  · rintro _ ⟨y, out, rfl⟩
    have := fit ‹_› y out
    have := h.carry
    split <;> exact ⟨h.input, h.result, by simp only; omega, by simp at *; omega⟩
  · exact .pure ⟨h.input, h.result, le_rfl, h.carry⟩

private theorem spends_nextRound {E B M W : ℕ} (h : s.2.1 < n s.1.2 → Spends (f s.1.2 s.2.1) E B M W) :
    Spends (nextRound w n f s) E B M W := by
  unfold nextRound
  split
  · exact (h ‹_›).map _
  · exact .pure _

end Long

variable {ι : Type} {ps : ι → List ℕ} {given input : ι → List Word} {k M W M' W' R w E B sz : ι → ℕ} [Parts sz]
  {H : ι → Type} [∀ i, Enc (H i)] {pre : ∀ i, Alg runSig (H i)} {n : ∀ i, H i → ℕ}
  {f : ∀ i, H i → ℕ → Alg runSig (List Bool)} {lv : Par} {x : ℕ}
  {front : Option Front} {same : ι → ι → Prop}

private theorem small_counting (s : Scaled k input sz same) (hw : PBd (sized k input sz) w)
    (small : Small (sized k input sz) H fun i => (pre i).Out runLaws.ans)
    (hn : Poly ((sized k input sz).ext H fun i => (pre i).Out runLaws.ans) fun p => n p.1 p.2.1) :
    Small (sized k input sz) (fun i => (BinaryTree × H i) × ℕ × List Bool) fun i =>
      Counting (n i) (w i) (start (k i) (input i)) (pre i) := by
  obtain ⟨_, hy, counter⟩ := Small.nat_le hn.nat_succ
  obtain ⟨y, hy, up⟩ := hy.of_ext small
  obtain ⟨z, hz, result⟩ := small
  refine ⟨_, ((top_start.le s.le_top).2.add hz).add
    (hy.add (((PBd.const 2).mul ((PBd.const 64).mul hw)).add (.const 1))), fun i s ⟨given, out, le, carry⟩ => ?_⟩
  exact Nat.add_le_add (Nat.add_le_add (congrArg size given).le (result i _ out))
    (Nat.add_le_add ((counter ⟨i, _, out⟩ _ le).trans (up ..)) ((leafCount_bits_le _).trans (by omega)))

private theorem feas_nextRound (s : Scaled k input sz same) (hw : PolyU (sized k input sz) w)
    (small : Small (sized k input sz) H fun i => (pre i).Out runLaws.ans)
    (hn : Poly ((sized k input sz).ext H fun i => (pre i).Out runLaws.ans) fun p => n p.1 p.2.1)
    (hf : Feas (((sized k input sz).ext H fun i => (pre i).Out runLaws.ans).ext (fun _ => ℕ) fun p c => c < n p.1 p.2.1)
      (fun _ => runLaws.ans) fun p => f p.1.1 p.1.2.1 p.2.1) :
    Feas (states (sized k input sz) fun i => Counting (n i) (w i) (start (k i) (input i)) (pre i))
      (fun _ => runLaws.ans) fun p => nextRound (w p.1) (n p.1) (f p.1) p.2.1 := by
  let Γ := states (sized k input sz) fun i => Counting (n i) (w i) (start (k i) (input i)) (pre i)
  obtain ⟨z, hz, short⟩ := small_counting s hw.bd small hn
  have state : Poly Γ fun p => p.2.1 := ⟨.inp, (hz.pull _).of_le fun p => short _ _ p.2.2⟩
  have afterPre :
      Γ.Le ((sized k input sz).ext H fun i => (pre i).Out runLaws.ans) fun p => ⟨p.1, p.2.1.1.2, p.2.2.result⟩ :=
    (Ctx.Le.refl.pull (PolyT.congr state.fst.fst fun p => p.2.2.input).1).cut state.fst.snd fun p => p.2.2.result
  have count := hn.le afterPre
  have words : PolyU Γ fun p => w p.1 := hw.le (afterPre.trans Ctx.Le.refl.ext)
  refine .ite (state.snd.fst.nat_lt count) ?_ (.pure (by poly))
  exact (hf.le (afterPre.sub.cut state.snd.fst.weakenSub fun p => p.2)).bind (.pure (by poly))

/-- One program carries out `pre i` and then at most `R i` rounds `f i h c`, whose results, of at most `w i` words each,
are written one after the other behind `lead`; the times add. All but the streams and the number of rounds is polynomial
in the length `k` of the input. -/
theorem Feas.exists_collect (lead : List Bool) (told : ∀ i, Spans lv x (ps i) (input i) (k i))
    (handed : ∀ i, Handed front x (ps i) (given i) (input i) (k i)) (s : Scaled k input sz same)
    (hMW : Poly (sized k input sz) fun i => (M i, W i)) (hMW' : Poly (sized k input sz) fun i => (M' i, W' i))
    (hR : Poly (sized k input sz) R) (hw : PolyU (sized k input sz) w)
    (h : Feas (sized k input sz) (fun _ => runLaws.ans) pre)
    (hn : Poly ((sized k input sz).ext H fun i => (pre i).Out runLaws.ans) fun p => n p.1 p.2.1)
    (hf : Feas (((sized k input sz).ext H fun i => (pre i).Out runLaws.ans).ext (fun _ => ℕ) fun p c => c < n p.1 p.2.1)
      (fun _ => runLaws.ans) fun p => f p.1.1 p.1.2.1 p.2.1)
    (hE : PBd (sized k input sz) E) (hB : PBd (sized k input sz) B)
    (rounds : ∀ i h, (pre i).Out runLaws.ans h → n i h ≤ R i) (room : ∀ i, lead.length ≤ 64 * w i)
    (fit : ∀ i h, (pre i).Out runLaws.ans h → ∀ c < n i h, (f i h c).Sure runLaws.ans (·.length ≤ 64 * w i))
    (spends : ∀ i, Spends (pre i) (E i) (B i) (M i) (W i))
    (spends' : ∀ i h, (pre i).Out runLaws.ans h → ∀ c < n i h, Spends (f i h c) (E i) (B i) (M' i) (W' i))
    (blind : Indifferent same fun i => ((M i, W i), (M' i, W' i), k i)) :
    ∃ᵈ P : Source₂, ∃ p, PBd (sized k input sz) p ∧ ∃ Λ Λ', (Levels same Λ ∧ Levels same Λ') ∧ ∀ i,
      let rounds h := (collect (n i h) (f i h)).bind fun l => .pure (blocks (w i) lead l)
      Long.Performs P.prog (ps i) (given i) (p i * (M i + W i + 1 + (R i + 1 + 1) * (M' i + W' i + 1)))
        (p i * (W i + W' i + 1)) ((pre i).bind rounds) ∧
      ∀ O, EnactedThen P.prog (ps i) (given i) O (pre i) rounds (Λ i) (Λ' i) := by
  have begins : Feas (sized k input sz) (fun _ => runLaws.ans) fun i =>
      (pre i).bind fun h => .pure ((start (k i) (input i), h), 0, lead) :=
    h.bind (.pure (((top_start.le s.le_top).weaken.mk .var).mk (.const _)))
  obtain ⟨P, p, hp, Λ, Λ', hΛ, hP⟩ := begins.exists_chain told handed s hMW hMW' hR.nat_succ hw
    (feas_nextRound s hw h.small hn hf) (small_counting s hw.bd h.small hn)
    (fun i => Sure.bind (fun _ => id) fun _ out => .pure ⟨rfl, out, Nat.zero_le _, room i⟩)
    (fun i _ now => now.keeps (fit i _ now.result _)) hE hB (fun i => (spends i).map _)
    (fun i s now => spends_nextRound (spends' i _ now.result _)) blind
  refine ⟨P, p, hp, Λ, Λ', hΛ, fun i => ⟨(hP i).1.of_le fun F => ?_, fun O B B' hB hB' m hm =>
    ((hP i).2 O B B' hB hB' m hm).mono fun l o _ run result => ⟨o, Behavior.to_loose ?_, result⟩⟩⟩
  · exact wp_mono (t := pre i) (runLaws.good 0) fun h out => wp_chain_le_collect (rounds i h out) lead F
  · obtain ⟨_, _, _, begun, rest, rfl⟩ := run
    obtain ⟨h, one, rfl⟩ := shown_map.1 begun
    obtain ⟨ys, later, rfl⟩ := shown_chain rest (Nat.zero_le _)
      ((rounds i h (one.out hB.answers_display)).trans_eq (Nat.zero_add _).symm) []
    exact ⟨_, h, _, one, shown_map.2 ⟨ys, later, rfl⟩, rfl⟩

end QL
