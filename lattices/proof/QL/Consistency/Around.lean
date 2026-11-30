/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import QL.Machine.Runs.Halting
public import QL.Host.Device.Input
public import Crypto.Asm.Guest
import QL.Close.Short.ToPoly
import QL.Close.Short.FP
import Crypto.Machine.Space
import Crypto.Machine.Footprint

/-! # A given program between two formats

The library `Crypto` tells a program the number of bits of its input and reads bits; the statements tell a number of
words and
read encoded objects. One host, which rewrites input and answer, serves both directions. -/

namespace QL.Around

open Crypto Complexity Common Machine Tape Asm Asm.Code Par ITree
open Prog (Store awt memOf)
open scoped PolyBd

/-! ## Programs that halt -/

section
variable {P : Prog Empty Empty} {ps : List ℕ} {l : List Word} {T : ℕ}

theorem output_classical (classical : P.Classical) (h : P.Uses .empty ps { time := T }) (n : ℕ) :
    P.output noOracle ps 0 T l (64 * n) = .done (P.result .empty nofun ps l (64 * n) T) := by
  have fits := (words_mul n).le
  rw [(h.time.computes_final classical n).output_eq (p := 0) trivial le_rfl fits,
    h.time.result_eq_final classical trivial, ← Store.bitsOfWords_words _ fits, map_done]

/-- On `l` the program halts within `T` steps, and it takes at most `S` words beside its text. -/
public structure HaltsIn (P : Prog Empty Empty) (ps : List ℕ) (l : List Word) (T S : ℕ) : Prop where
  halts : HaltsOn P ps l T
  space : (P.tree noOracle 0 0 (.start ps l) T).All fun _ r => r.2.space ≤ S

/-- Space is at most time. -/
public theorem HaltsIn.of_halts {p : ℕ} (h : HaltsOn P [p] l T) : HaltsIn P [p] l T T := by
  refine ⟨h, (QL.haltsOn_iff.1 h).of_path fun _ r path => ?_⟩
  have steps := (QL.haltsOn_iff.1 h).path path
  have start := Store.fp_start_le (ps := [p]) (T := p) (by simp) l
  have grown := Prog.space_le_of_path_tree path
  simp at steps start
  omega

/-- The call of a program that halts. -/
theorem HaltsIn.runs_call {fr b C v ℓ n p S X H} (h : HaltsIn P [p] l T S) (entry : Frame.Reads fr b C v ℓ n 0 p)
    (given : Store.start [p] (readWords C.mem v ℓ) = .start [p] l) (hX : v + ℓ + n ≤ X) (hp : p ≤ X)
    (hl : l.length ≤ X) (hH : S + 6 * (X + 1) ≤ H) :
    (callClosed P fr b).Runs noOracle 0 (inMemory (.Iio X) (H : ℕ)) 0 C (P.output noOracle [p] 0 T l (64 * n))
      fun y D k => D = C.write (v + ℓ) (toWords y) ∧ P.length + k ≤ T + 8 * (X + 1) := by
  have guest : P.Runs noOracle 0 0 (C.guest v ℓ p) (P.tree noOracle 0 0 (.start [p] l) T) fun r D κ =>
      D = r.1.forget ∧ P.length + κ.steps ≤ T ∧ κ.space ≤ S + X := by
    rw [Store.guest, given]
    refine (Prog.runs_guest h.halts.steps_le.total).of_path ?_
    rintro _ _ _ κ path ⟨rfl, steps, space⟩
    exact ⟨κ, le_rfl, rfl, steps ▸ h.halts.steps_le.path path, space.trans (add_le_add (h.space.path path) hl)⟩
  have address : awt X ≤ X := awt_le le_rfl
  have call := runs_closed_le (Θ := noOracle) (p := 0) (w := 0) (M := inMemory (.Iio X) (H : ℕ)) entry guest hX
    (fun i hi => show _ < X by omega) fun _ _ _ ⟨_, _, space⟩ => Nat.cast_le.2 (by omega)
  rw [Comp.nameless_self, Comp.fresh_zero] at call
  refine .map (call.mono ?_)
  rintro r _ _ ⟨_, κ, ⟨rfl, time, -⟩, rfl, cost⟩
  exact ⟨congrArg _ (Prog.toWords_readBits_words ..).symm, by omega⟩

end

/-! ## The host -/

/-- The number of words that the host reads, if it is told `n`. -/
public abbrev room (n : ℕ) : ℕ := 64 * (n + 1)

public theorem polyBd_room : PolyBd room := by
  unfold room
  poly_bd

/-- The words that it reads. -/
public abbrev firstWords (n : ℕ) (l : List Word) : List Word := readWords (memOf l) 0 (room n)

/-- `A` writes a number and `B` a string, `G` is told the number and run on the string, and the bit `j` of its result
decides whether `yes` or `no` is returned. -/
def around (A B G : Prog Empty Empty) (j yes no : Word) : Code Empty Empty :=
  let size := (num 64).mul ((par 0).add (lit 1))
  let classical P : Code Empty Empty := callClosed P ⟨.reg 5, .reg 5, .lit 0, .reg 5⟩ (.lit 0)
  (codes [size, (lit 2).mul size] 5).lift ;; classical A ;; atom (.ald 7 (.reg 5) (.reg 5)) ;; classical B ;;
    callClosed G ⟨.reg 5, .lit 1, .lit 0, .reg 7⟩ (.reg 5) ;; atom (.ld 0 (.reg 6)) ;;
    atom (.op .shr 0 (.reg 0) (.lit j)) ;; atom (.op .and 0 (.reg 0) (.lit 1)) ;;
    atom (.op .mul 0 (.reg 0) (.lit (yes - no))) ;; atom (.op .add 0 (.reg 0) (.lit no)) ;;
    atom (.st (.reg 6) (.reg 0)) ;; atom (.acopy 0 (.reg 6))

section
variable {A B G : Prog Empty Empty} {j yes no : Word} {ps : List ℕ} {l : List Word} {n p L T T' S H : ℕ} {u : List Bool}

theorem overhead_around :
    (around A B G j yes no).overhead = (around .nil .nil .nil j yes no).overhead + A.length + B.length + G.length := by
  simp only [around, overhead, length, pool, Prog.length]
  omega

theorem select_eq (w : Word) : (w >>> j.toNat &&& 1) * (yes - no) + no = bif w.getLsbD j.toNat then yes else no := by
  rw [shiftRight_and_one]
  cases w.getLsbD j.toNat <;> simp [BitVec.sub_add_cancel]

theorem wordsNum_bits (h : p ≤ L) : wordsNum (toWords (Machine.word (64 * L) p.bits)) = p := by
  rw [word_bits]
  exact (wordsNum_toWords _).trans (Nat.mod_eq_of_lt ((show p ≤ 64 * L by omega).trans_lt Nat.lt_two_pow_self))

theorem start_word (h : u.length ≤ 64 * L) :
    Store.start ps (toWords (Machine.word (64 * L) u)) = .start ps (inputWords u) := by
  have same : memOf (toWords (Machine.word (64 * L) u)) = memOf (inputWords u) := by
    rw [← setWidth_word (b := u.length) (.inl le_rfl), Machine.memOf_setWidth h, inputWords, ofBoolListLE_eq]
  exact congrArg (fun μ => ({ Store.start ps [] with mem := μ, input := μ } : Store)) same

/-- Told `L` and given `l`, the program `A` writes `u` within `T` steps. -/
structure Writes (A : Prog Empty Empty) (L : ℕ) (l : List Word) (T : ℕ) (u : List Bool) : Prop where
  halts : HaltsOn A [L] l T
  output : A.output noOracle [L] 0 T l (64 * L) = .done (Machine.word _ u)

theorem Writes.runs {C : Store} (h : Writes A L l T u) (size : C.aregs 5 = L) (input : readWords C.mem 0 L = l)
    (hH : T + 6 * (2 * L + 2) ≤ H) :
    (callClosed A ⟨.reg 5, .reg 5, .lit 0, .reg 5⟩ (.lit 0)).Runs noOracle 0 (inMemory (.Iio (2 * L + 1)) (H : ℕ)) 0 C
      (.done ())
      fun _ D k => D.aregs = C.aregs ∧ readWords D.mem 0 L = l ∧
        readWords D.mem L L = toWords (Machine.word (64 * L) u) ∧ A.length + k ≤ T + 8 * (2 * L + 2) := by
  have call := (HaltsIn.of_halts h.halts).runs_call (fr := ⟨.reg 5, .reg 5, .lit 0, .reg 5⟩) (b := .lit 0) (v := 0)
    (ℓ := L) (n := L)
    ⟨rfl, size, size, rfl, size⟩ (by rw [input]) (X := 2 * L + 1) (by omega) (by omega)
    (by simp [← input]; omega) hH
  rw [h.output] at call
  refine call.at_result.mono ?_
  rintro _ _ k ⟨rfl, time⟩
  have long : (toWords (Machine.word (64 * L) u)).length = L := length_toWords_mul _
  refine ⟨rfl, .trans (List.map_congr_left fun i hi => writeAt_outside _ _ _ (.inl (by simpa using hi))) input,
    ?_, time⟩
  simpa [long] using readWords_writeAt C.mem L (toWords (Machine.word (64 * L) u))

theorem runs_around (first : params ps 0 = n) (small : p ≤ room n) (short : u.length ≤ 64 * room n)
    (hA : Writes A (room n) (firstWords n l) T p.bits) (hB : Writes B (room n) (firstWords n l) T u)
    (hG : HaltsIn G [p] (inputWords u) T' S) (hH : T + S + 6 * (2 * room n + 2) ≤ H) :
    (around A B G j yes no).Runs noOracle 0 (inMemory (.Iio (2 * room n + 1)) (H : ℕ)) 0 (.start ps l)
      ((G.output noOracle [p] 0 T' (inputWords u) 64).map fun y => bif y.getLsbD j.toNat then yes else no) fun y D k =>
        y = D.result 64 ∧ (around A B G j yes no).overhead + k ≤
          (around .nil .nil .nil j yes no).overhead + 2 * T + T' + 10000 * (2 * room n + 2) ^ 3 := by
  unfold firstWords at hA hB
  generalize hL : room n = L at *
  unfold room at hL
  have values : Values (params ps) (2 * L + 1) [(num 64).mul ((par 0).add (lit 1)),
      (lit 2).mul ((num 64).mul ((par 0).add (lit 1)))] [L, 2 * L] := by
    have : (num 64).Below (params ps) (2 * L + 1) := below_num (by omega) (by omega)
    simp [Values, Par.eval, Par.Below, first, hL, this]
    omega
  obtain ⟨C, k₀, numbers, regs, time₀⟩ := reaches_codes le_rfl (aregs_start ps l) values
  have size : C.aregs 5 = L := regs 0 (by simp)
  have twice : C.aregs 6 = 2 * L := regs 1 (by simp)
  refine .map (.seq_pure (numbers.runs (le_inMemory nofun zero_le) (.seq_pure ((hA.runs size
    (congrArg (readWords · 0 L) (funext fun i => numbers.agree.mem i id)) (by omega)).mono ?_))))
  rintro _ D k₁ ⟨same, input, number, time₁⟩
  have loaded : wordsNum (readWords D.mem L L) = p := number ▸ wordsNum_bits small
  refine .atom_seq ⟨trivial, .inl ⟨5, by simpa [same, size, loaded] using small⟩⟩ (.seq_pure ((hB.runs
    (C := D.setAddr 7 _) (by simp [same, size]) input (by omega)).mono ?_))
  rintro _ E k₂ ⟨same', -, string, time₂⟩
  have entry : Frame.Reads ⟨.reg 5, .lit 1, .lit 0, .reg 7⟩ (.reg 5) E L L 1 0 p := by
    constructor <;> simp [same', loaded, same, size]
  have words_fit : (inputWords u).length ≤ L := by
    rw [inputWords, length_toWords, words_eq]
    omega
  refine .seq_done ((hG.runs_call entry (by rw [string, start_word short]) (X := 2 * L + 1) (by omega)
    (by omega) (words_fit.trans (by omega)) (by omega)).mono ?_)
  rintro y _ k₃ ⟨rfl, time₃⟩
  have place : E.aregs 6 = L + L := by simp [same', same, twice, two_mul]
  refine .atom_seq trivial <| .atom_seq trivial <| .atom_seq trivial <| .atom_seq trivial <| .atom_seq trivial <|
    .atom_seq (by simpa [Store.write, place] using show L + L < 2 * L + 1 by omega) <| .atom trivial ⟨?_, ?_⟩
  · have answer : writeAt E.mem (L + L) (toWords y) (L + L) = y := (readBits_word ..).symm.trans (readBits_writeAt ..)
    refine (select_eq y).symm.trans (.trans ?_ (readBits_word ..).symm)
    simp [Store.write, place, Op.eval, answer, writeAt_apply]
  · have cube : 2 * L + 2 ≤ (2 * L + 2) ^ 3 := Nat.le_self_pow (by decide) _
    have address : awt (L + L) ≤ L + L := awt_le le_rfl
    replace time₀ : k₀ ≤ 68 * (40 * (2 * L + 2) ^ 3) := time₀
    rw [overhead_around]
    simp [Store.write, place, same, size]
    omega

end

variable {ι : Type} {n p : ι → ℕ} {l : ι → List Word} {u : ι → List Bool}

/-- The situations of the classical programs of the host. -/
public abbrev atHost (n : ι → ℕ) (l : ι → List Word) : Ctx := top (fun i => room (n i)) fun i => firstWords (n i) (l i)

public theorem atHost_bits : Poly (atHost n l) fun i => inputBits (room (n i)) (l i) :=
  top_bits.congr fun i => List.ext_getElem? fun k => by
    simp only [getElem?_inputBits]
    split
    · simp [readWords, memOf, show k / 64 < room (n i) by omega]
    · rfl

public theorem atHost_take : Poly (atHost n l) fun i => (inputBits (room (n i)) (l i)).take (n i) := by
  have level : PolyU (atHost n l) fun i => room (n i) / 64 - 1 := by
    have := @top_level _ (fun i => room (n i)) fun i => firstWords (n i) (l i)
    poly
  exact .list_take_un (level.congr fun _ => by simp [room]) atHost_bits

theorem exists_writes (h : Poly (atHost n l) u) :
    ∃ A t, PolyBd t ∧ A.Classical ∧ ∀ i T, t (n i) ≤ T → Writes A (room (n i)) (firstWords (n i) (l i)) T (u i) := by
  obtain ⟨s, d, uses, result⟩ := h.exists_plain
  have := polyBd_room
  refine ⟨s.plain, fun n => (room n + 2) ^ d, by poly_bd, s.classical_plain, fun i T hT => ⟨fun r hr => ?_, ?_⟩⟩
  · exact ((uses _ T hT).halts _ _ _ r hr).imp_right And.left
  · exact (output_classical s.classical_plain (uses _ T hT) _).trans (congrArg _ (result i _ T le_rfl hT))

/-- The code of the host, with its steps and its memory: polynomially many cells, and the space of `G`. -/
public theorem exists_runs_around (number : Poly (atHost n l) p) (string : Poly (atHost n l) u)
    (small : ∀ i, p i ≤ room (n i)) (short : ∀ i, (u i).length ≤ 64 * room (n i)) (G : Prog Empty Empty)
    (j yes no : Word) : ∃ (c : Code Empty Empty) (t : ℕ → ℕ), PolyBd t ∧ (G.Classical → c.Classical) ∧
      ∀ i ps T S, params ps 0 = n i → HaltsIn G [p i] (inputWords (u i)) T S →
        c.Runs noOracle 0 (inMemory (.Iio (t (n i))) (t (n i) + S : ℕ)) 0 (.start ps (l i))
          ((G.output noOracle [p i] 0 T (inputWords (u i)) 64).map fun y => bif y.getLsbD j.toNat then yes else no)
          fun y D k => y = D.result 64 ∧ c.overhead + k ≤ t (n i) + T := by
  obtain ⟨A, a, ha, plainA, hA⟩ := exists_writes number.nat_bits
  obtain ⟨B, b, hb, plainB, hB⟩ := exists_writes string
  have := polyBd_room
  have plain (plainG : G.Classical) : (around A B G j yes no).Classical := by
    simpa [around] using ⟨avoids_codes .., plainA, plainB, plainG⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (around .nil .nil .nil j yes no).overhead := ⟨_, rfl⟩
  refine ⟨_, fun n => c + 2 * (a n + b n) + 10000 * (2 * room n + 2) ^ 3, by poly_bd, plain,
    fun i ps T S first keeps => ?_⟩
  have cube : 2 * room (n i) + 2 ≤ (2 * room (n i) + 2) ^ 3 := Nat.le_self_pow (by decide) _
  have run := runs_around (j := j) (yes := yes) (no := no) first (small i) (short i)
    (hA i _ (Nat.le_add_right _ (b (n i)))) (hB i _ (Nat.le_add_left ..)) keeps le_rfl
  beta_reduce
  generalize room (n i) = L at *
  refine .mono (run.enlarge (le_inMemory (Set.Iio_subset_Iio ?_) (Nat.cast_le.2 ?_)))
    fun _ _ _ ⟨result, time⟩ => ⟨result, ?_⟩
  all_goals omega

/-- The host: told `n i` first and given `l i`, it runs `G`, told `p i`, on the string `u i`. -/
public theorem exists_around (number : Poly (atHost n l) p) (string : Poly (atHost n l) u)
    (small : ∀ i, p i ≤ room (n i)) (short : ∀ i, (u i).length ≤ 64 * room (n i)) (G : Prog Empty Empty)
    (j yes no : Word) :
    ∃ H t, PolyBd t ∧ ∀ i ps T N, Informed ps (n i) → params ps 0 = n i → HaltsOn G [p i] (inputWords (u i)) T →
      t (n i) + T ≤ N → HaltsOn H ps (l i) N ∧ ∀ good : Word → Prop, outputWeight H ps N (l i) good =
        outputWeight G [p i] T (inputWords (u i)) fun y : Word => good (bif y.getLsbD j.toNat then yes else no) := by
  obtain ⟨c, t, ht, -, runs⟩ := exists_runs_around number string small short G j yes no
  refine ⟨c.assemble, fun n => t n + 4 * (n + 1), by poly_bd, fun i ps T N told first halts time => ?_⟩
  have numbers := told.words_le
  have run := runs_assemble (Q := fun y D => y = D.result 64) (decode_start told.four _)
    (runs i ps T T first (.of_halts halts))
  dsimp only at time
  have ends : HaltsOn c.assemble ps (l i) N := QL.haltsOn_iff.2
    (((run.rel_of_le (by omega)).all run.total).mono fun _ _ ⟨_, ⟨_, steps⟩, _⟩ => by omega)
  refine ⟨ends, fun good => ?_⟩
  rw [ends.outputWeight_eq_worth, halts.outputWeight_eq_worth, run.output_eq (by omega), worth_map]

/-! ## Bounds and strings of bits in both formats -/

public theorem poly_le_pow (d n : ℕ) : poly d n ≤ (n + 2) ^ (d + 1) := by
  have base : n ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have exponent : d < (n + 2) ^ d := Nat.lt_pow_self (by omega)
  have twice := Nat.mul_le_mul_left ((n + 2) ^ d) (show 2 ≤ n + 2 by omega)
  rw [poly, pow_succ]
  omega

public theorem bitSize_bits_le (s : List Bool) : bitSize s ≤ 4 * s.length + 2 :=
  (length_bitsOf_le s).trans (by have := leafCount_bits_le s; omega)

public theorem inputWords_bitsOf (s : List Bool) : inputWords (bitsOf s) = wordsOf s :=
  (congrArg toWords (ofBoolListLE_eq _)).trans (Tape.word_eq_pack _)

public theorem take_inputBits_inputWords (s : List Bool) :
    (inputBits (room s.length) (inputWords s)).take s.length = s := by
  rw [inputWords, ofBoolListLE_eq, Tape.word_eq_pack, inputBits_pack, bitList_word_of_le (by unfold room; omega),
    List.take_left]

end QL.Around
