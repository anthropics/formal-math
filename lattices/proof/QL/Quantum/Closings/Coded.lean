/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Sweep
public import QL.Quantum.Play.Unpack
public import QL.Close.Long.Quantum
import QL.Close.Long.Raw
import QL.Close.Short.ToPoly
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Beads.Sort
import QL.Run.Long.Library.Prefix
import QL.Run.Long.Library.Rulers
import QL.Data.Index.Strings
import QL.Num.Logs.Basic
import QL.Comb.List.Blocks
import QL.Num.Bits.Basic
import QL.Run.Long.Library.Lists.Tables
import QL.Run.Long.Rules.Trees

/-! # The quantum machine is given the standard code of the circuit

The code of the input `(x, D)` is turned into the words of `x` and the listing of `D` in time `|D| + 1` times a
polynomial in `|x|` and `log |D|`; then a program in the format of `PolyQuantumProgram.Applies` is run, or
rounds are made. -/

public section

namespace QL.Common

open Crypto Machine Play Tape

variable {G : Type} [Gates G] [Enc G] [Gates.Bounded G] {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (e : ℕ)
  (x : ∀ i, α i) (D : ι → Common.QuantumCircuit G)

/-- The words of `x` and the listing of `D`. -/
private abbrev found (i : ι) : List Word :=
  wordsOf (x i) ++ listing (5 + e) (sizeWords (D i).size + e) (D i).lines

/-- The record of a line. -/
private abbrev record (ω : ℕ) (v : List ℕ) : List Word := (numbers ω v).rightpad ((5 + e) * ω) 0

/-- The line of a step of a circuit. -/
private abbrev lineOf {n : ℕ} : Placed n G ⊕ Fin n → List ℕ := Sum.elim (gateLine false Fin.val) (measureLine ·.1)

/-- The numbers that the program is told, in unary; the host reads the number of words of `x` too. -/
private abbrev tallied (l : List Word) (i : ι) : List Word :=
  notched (notched (notched l (D i).size) (wordsOf (x i)).length) (wordsOf (x i)).length

/-- The length of `x` and the logarithm of the size of `D`. -/
private abbrev scale (i : ι) : ℕ := bitSize (x i) + ((D i).size + 1).log2

/-- The number of words that a round copies. -/
private abbrev window (i : ι) : ℕ :=
  (wordsOf (x i)).length + ((D i).size + 1) * ((5 + e) * (((D i).size + 1).log2 + (e + 1)))

/-- The number of words of the whole input. -/
private abbrev span (i : ι) : ℕ := (wordsOf (x i, D i)).length

section
variable {Γ : Ctx} {D : Γ.ι → Common.QuantumCircuit G}

/-- A step names a gate and a few qubits. -/
private theorem small_steps (lg : PBd Γ fun i => ((D i).size + 1).log2) :
    Small Γ _ fun i s => s ∈ (D i).steps := by
  obtain ⟨k, hk, bound⟩ := Gates.Bounded.exists_bound (G := G)
  have number : PBd Γ fun i => 2 * leafCount ((D i).size + 1) :=
    (PBd.const 2).mul (lg.leafCount_of_log2 fun _ => le_rfl)
  refine .of_le (((hk.add (.const 1)).mul number).add (hk.add (.const 3))) fun i s _ => ?_
  have qubit (q : Fin ((D i).inputQubits + (D i).outputQubits + (D i).otherQubits)) :
      leafCount q ≤ 2 * leafCount ((D i).size + 1) :=
    leafCount_nat_mono (by have := q.2; unfold Common.QuantumCircuit.size; omega)
  rw [add_one_mul]
  obtain g | q := s
  · have qubits : ((List.ofFn g.qubit).map leafCount).sum ≤ k * (2 * leafCount ((D i).size + 1)) :=
      (List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun q _ => qubit q)).trans
        (Nat.mul_le_mul_right _ (by simpa using (bound g.gate).1))
    have parts : leafCount (Sum.inl g : _ ⊕ Fin ((D i).inputQubits + (D i).outputQubits + (D i).otherQubits)) =
        1 + (leafCount g.gate + leafCount (List.ofFn g.qubit)) := rfl
    have := (bound g.gate).2
    rw [parts, leafCount_list]
    omega
  · have parts : leafCount (Sum.inr q : Placed ((D i).inputQubits + (D i).outputQubits + (D i).otherQubits) G ⊕ _) =
        2 + leafCount q := rfl
    have := qubit q
    omega

omit [Gates.Bounded G] in
/-- The line of a step is computed from the step. -/
private theorem poly_line {n : Γ.ι → ℕ} {s : ∀ i, Placed (n i) G ⊕ Fin (n i)} (h : Poly Γ s) :
    Poly Γ fun i => lineOf (s i) := by
  have numbered : Poly Γ fun i => (s i).map Placed.numbered Fin.val :=
    h.of_enc fun i => (Placed.enc_numbered_step _).symm
  have line : Poly Γ fun i => Sum.elim (fun g : BinaryTree × List ℕ => 1 :: natOfBits g.1.prefixCode :: g.2)
      (fun q => [3, 0, q])
    ((s i).map Placed.numbered Fin.val) := by poly
  exact line.congr fun i => by cases s i <;> rfl

private theorem poly_record {ω : Γ.ι → ℕ} {v : Γ.ι → List ℕ} (hω : PolyU Γ ω) (hv : Poly Γ v) :
    Poly Γ fun i => record e (ω i) (v i) := by poly [record, numbers, List.rightpad]

end

omit [Gates.Bounded G] in
/-- The four parts of the code of a circuit. -/
private theorem leafCount_circuit (V : Common.QuantumCircuit G) :
    leafCount V = leafCount (unary V.inputQubits) +
    (leafCount (unary V.outputQubits) +
      (leafCount (unary V.otherQubits) + leafCount V.steps)) := rfl

omit [Gates.Bounded G] in
/-- The parts are not longer than the whole input. -/
private theorem le_span (i : ι) : (D i).size + 1 ≤ 64 * span x D i ∧ (wordsOf (x i)).length ≤ 128 * span x D i := by
  have whole : bitSize (x i, D i) ≤ 64 * span x D i :=
    (gives_wordsOf (x i, D i)).2.length_le.trans_eq List.length_ofFn
  have parts : leafCount (x i) + leafCount (D i) ≤ bitSize (x i, D i) := leafCount_le_length_bitsOf (x i, D i)
  have words := (length_wordsOf_le_bitSize (x i)).trans (length_bitsOf_le _)
  have lengths (n : ℕ) : n < leafCount (unary n) := by simp
  have := And.intro (lengths (D i).inputQubits) (And.intro (lengths (D i).outputQubits) (lengths (D i).otherQubits))
  have := length_lt_leafCount (D i).steps
  rw [leafCount_circuit] at parts
  unfold Common.QuantumCircuit.size
  omega

/-- The input is linear in the size of the circuit. -/
private theorem fit_span : Fit (bare (scale x D)) (fun i => (D i).size) (span x D) := by
  have lg : PBd (bare (scale x D)) fun i => ((D i).size + 1).log2 := PBd.sz.of_le fun _ => Nat.le_add_left ..
  have short : PBd (bare (scale x D)) fun i => leafCount (x i) :=
    PBd.sz.of_le fun i => (leafCount_le_length_bitsOf _).trans (Nat.le_add_right ..)
  have zeros {n : ι → ℕ} (le : ∀ i, n i ≤ (D i).size) :
      Fit (bare (scale x D)) (fun i => (D i).size) fun i => leafCount (unary (n i)) :=
    .list .unit .refl fun i => ⟨by simpa using le i, fun _ _ => trivial⟩
  have steps : Fit (bare (scale x D)) (fun i => (D i).size) fun i => leafCount (D i).steps :=
    .list (small_steps lg) .refl fun i => ⟨Nat.le_add_left .., fun _ => id⟩
  refine (Fit.bitSize ((Fit.of_bd short).add ((zeros fun _ => ?_).add ((zeros fun _ => ?_).add
    ((zeros fun _ => ?_).add steps))))).of_le fun i => length_wordsOf_le_bitSize _
  all_goals
    simp only [Common.QuantumCircuit.size]
    omega

/-- There is room for what is laid out. -/
private theorem exists_room : ∃ d, ∀ i, (found e x D i).length + window e x D i + (D i).size +
    2 * (wordsOf (x i)).length + 3 ≤ (span x D i + 1) * ((span x D i + 1).log2 + 2) ^ d := by
  obtain ⟨k, hk, bound⟩ := Gates.Bounded.exists_bound (G := G)
  let Γ := bare fun i => (span x D i + 1).log2
  have size : Fit Γ (span x D ·) fun i => (D i).size + 1 := (Fit.refl.mul (.const 64)).of_le fun i => (le_span x D i).1
  have words : Fit Γ (span x D ·) fun i => (wordsOf (x i)).length :=
    (Fit.refl.mul (.const 128)).of_le fun i => (le_span x D i).2
  have lg : PBd Γ fun i => ((D i).size + 1).log2 := ((PBd.const _).log2_mul (m := fun _ => 64) .sz).log2_mono fun i =>
    (le_span x D i).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have record : PBd Γ fun i => (k + (10 + e)) * (sizeWords (D i).size + e) :=
    (hk.add (.const _)).mul ((lg.add (.const (e + 2))).of_le fun i => by unfold sizeWords; omega)
  have copied : Fit Γ (span x D ·) (window e x D) :=
    words.add (size.mul_right ((PBd.const _).mul (lg.add (.const _))))
  obtain ⟨d, bound'⟩ := ((((words.add (size.mul_right record)).add copied).add size).add
    ((words.mul (.const 2)).add (.const 3))).exists_pow
  refine ⟨d, fun i => le_trans ?_ (bound' i)⟩
  have listed : (listing (5 + e) (sizeWords (D i).size + e) (D i).lines).length ≤
      (D i).lines.length * ((k + (10 + e)) * (sizeWords (D i).size + e)) := by
    refine List.length_flatMap_le_mul fun v hv => ?_
    have few : v.length ≤ k + 5 := by
      obtain rfl | ⟨g | q, -, rfl⟩ := (List.mem_cons.1 hv).imp_right List.mem_map.1
      · simp
      · simpa [gateLine] using (bound g.gate).1.trans (Nat.le_add_right k 3)
      · simp
    have written : (numbers (sizeWords (D i).size + e) v).length = v.length * (sizeWords (D i).size + e) :=
      List.length_flatMap_of_forall fun _ _ => length_toWords_mul _
    rw [List.length_rightpad, written, max_le_iff]
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
  have lines : (D i).lines.length ≤ (D i).size + 1 := (D i).length_lines_le
  have := Nat.mul_le_mul_right ((k + (10 + e)) * (sizeWords (D i).size + e)) lines
  rw [List.length_append]
  omega

/-- The words are laid out in time linear in their number `R`. -/
private theorem lng_tallied {R : ι → ℕ} (input : ∀ i, span x D i ≤ R i)
    (room : ∀ i, (D i).size + 2 * (wordsOf (x i)).length + 3 ≤ R i) :
    Lng (bare (scale x D)) (fun i => [enc (inputBits (R i) (wordsOf (x i, D i)))]) R (R ·) fun i => unpack
      (tallied x D (copied (R i - ((D i).size + 2 * (wordsOf (x i)).length + 3)) (found e x D i)) i) := by
  let Γ := bare (scale x D)
  have lg : PBd Γ fun i => ((D i).size + 1).log2 := PBd.sz.of_le fun _ => Nat.le_add_left ..
  have short : PBd Γ fun i => leafCount (x i) :=
    PBd.sz.of_le fun i => (leafCount_le_length_bitsOf _).trans (Nat.le_add_right ..)
  have long : Fit Γ (R ·) fun i => leafCount (inputBits (R i) (wordsOf (x i, D i))) :=
    .list .bool (Fit.refl.mul (.const 64)) fun i => ⟨by simp, fun _ _ => trivial⟩
  have bits : Lng Γ (fun i => [enc (inputBits (R i) (wordsOf (x i, D i)))]) R (R ·) _ := .var long long
  have both : Lng Γ _ R (R ·) fun i => (x i, D i) := bits.of_prefix fun i =>
    (gives_wordsOf (x i, D i)).2.trans (List.prefix_iff_eq_take.2 ((take_inputBits (κ := span x D i) (L := R i)
      (input i) _).symm.trans (by rw [List.length_ofFn])))
  have parts :
      Lng Γ _ R (R ·) fun i => (unary (D i).inputQubits, unary (D i).outputQubits,
    unary (D i).otherQubits, (D i).steps) := both.snd.of_enc fun _ => rfl
  have count {β : ι → Type} [∀ i, Enc (β i)] {V} {l : ∀ i, List (β i)} (h : Lng Γ V R (R ·) l) {n : ι → ℕ}
      (len : ∀ i, (l i).length = n i) (le : ∀ i, n i ≤ (D i).size + 1) : Bead Γ V R (R ·) n :=
    ⟨(h.length (lg.log2_mono fun i => len i ▸ le i)).congr len, lg.leafCount_of_log2 le⟩
  have known := (Bead.mk both.fst short).pair ((count parts.fst (fun _ => List.length_replicate) ?_).pair
    ((count parts.snd.fst (fun _ => List.length_replicate) ?_).pair
      ((count parts.snd.snd.fst (fun _ => List.length_replicate) ?_).pair (count parts.snd.snd.snd (fun _ => rfl) ?_))))
  rotate_left
  iterate 4 exact fun _ => by simp only [Common.QuantumCircuit.size]; omega
  refine known.given fun held => ?_
  let Δ := Γ.ext _ fun i y => y = (x i, (D i).inputQubits, (D i).outputQubits, (D i).otherQubits, (D i).steps.length)
  have size : Poly Δ fun p => (D p.1).size :=
    ((held.snd.fst.nat_add held.snd.snd.fst).nat_add held.snd.snd.snd.fst).nat_add held.snd.snd.snd.snd
  have digits : PolyU Δ fun p => ((D p.1).size + 1).log2 := (size.nat_add (.const 1)).un_log2
  have width : PolyU Δ fun p => sizeWords (D p.1).size + e :=
    (((digits.un_add (.const _)).un_div (.const 64)).un_add (.const _)).un_add (.const _)
  have first : Poly Δ fun p => [4, 0, (D p.1).inputQubits, (D p.1).outputQubits, (D p.1).otherQubits] :=
    .cons (.const 4) (.cons (.const 0) (held.snd.fst.cons (held.snd.snd.fst.cons (held.snd.snd.snd.fst.cons .nil))))
  have steps := parts.snd.snd.snd.weaken.flatMap_small (small_steps lg).weaken
    (f := fun (p : Δ.ι) s => record e (sizeWords (D p.1).size + e) (lineOf s))
    (poly_record e width.weaken (poly_line .var))
  have head : Lng Δ _ (R ·.1) (R ·.1) fun p => found e x D p.1 :=
    ((Lng.small held.fst.wordsOf).append ((Lng.small (poly_record e width first)).append steps)).congr fun p => by
      simp only [found, listing, Common.QuantumCircuit.lines, List.flatMap_cons, List.flatMap_map]
  have tally {n : Δ.ι → ℕ} (hn : Poly Δ n) (le : ∀ p, n p ≤ R p.1 + 1) :
      Lng Δ (fun p => [enc (inputBits (R p.1) (wordsOf (x p.1, D p.1)))]) (R ·.1) (R ·.1)
        fun p => (0 : Word) :: .replicate (n p) 1 :=
    (Lng.const _).cons (.replicate_small hn (.const _) (.of_nat_le le) (.of_nat_le le))
  have words := tally (n := fun p => (wordsOf (x p.1)).length) held.fst.wordsOf.list_length fun p => by
    have := room p.1
    omega
  have tail := (tally size fun p => by have := room p.1; omega).append (words.append words)
  have rest := ((bits.weaken.strokes.unary_div 64).dropBy tail.strokes).strokes
  refine (((head.fillBy (.const 0) rest).append tail).flatMap_small (Small.word.mono fun _ _ _ => trivial)
    (f := fun _ => bitList) (poly_bitList (.un_const 64) .var)).congr fun p => congrArg unpack ?_
  rw [take_append_replicate, tallied, notched, notched, notched, List.append_assoc, List.append_assoc]
  congr 3
  simp [QL.unary]
  omega

omit [Enc G] [Gates.Bounded G] in
/-- What is linear in the size of the circuit has few digits. -/
private theorem pbd_log2 {n : ι → ℕ} (h : Fit (bare (scale x D)) (fun i => (D i).size) n) :
    PBd (bare (scale x D)) fun i => (n i).log2 :=
  h.log2 ((PBd.sz.of_le fun _ => Nat.le_add_left ..).log2_mono fun _ => Nat.le_succ _)

omit [Enc G] [Gates.Bounded G] in
/-- So the time for `n + 1` addresses up to `n` is linear too. -/
private theorem fit_addresses {n : ι → ℕ} (h : Fit (bare (scale x D)) (fun i => (D i).size) n) :
    Fit (bare (scale x D)) (fun i => (D i).size) fun i => (n i + 1) * Prog.wt (n i) :=
  h.succ.mul_right (((pbd_log2 x D h).add (.const 1)).of_le fun i => by rw [Prog.wt_eq_log2]; omega)

/-- The program `W` writes the words of `x` and the listing of `D`, filled up with zeros, and the numbers, `R` words in
all, in time `N₀`; both are linear in the size of `D`. -/
private theorem exists_laid : ∃ (d : ℕ) (W : Prog Empty Empty) (N₀ : ι → ℕ) (l : ι → List Word),
    let R i := (span x D i + 1) * ((span x D i + 1).log2 + 2) ^ d
    Fit (bare (scale x D)) (fun i => (D i).size) R ∧ Fit (bare (scale x D)) (fun i => (D i).size) N₀ ∧ ∀ i,
      (l i).length + (D i).size + 2 * (wordsOf (x i)).length + 3 = R i ∧ window e x D i ≤ (l i).length ∧
      (∀ v, (l i).getD v 0 = (found e x D i).getD v 0) ∧
      W.Runs noOracle 0 0 (Prog.Store.start [R i] (wordsOf (x i, D i))).forget (.done ()) fun _ E k =>
        readWords E.mem (E.aregs 0) (R i) = tallied x D (l i) i ∧ W.length + k.steps ≤ N₀ i := by
  obtain ⟨d, room⟩ := exists_room e x D
  let R i := (span x D i + 1) * ((span x D i + 1).log2 + 2) ^ d
  have short i : span x D i ≤ R i := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨W, c, lays⟩ := (lng_tallied e x D short fun i => le_trans (by omega) (room i)).exists_raw (fun _ => le_rfl)
    (.of_nat_le fun i => (Nat.log2_le_self _).trans (Nat.le_succ _)) short
  have laid : Fit (bare (scale x D)) (fun i => (D i).size) R :=
    (fit_span x D).succ.mul_right (((pbd_log2 x D (fit_span x D).succ).add (.const 2)).pow d)
  let l i := copied (R i - ((D i).size + 2 * (wordsOf (x i)).length + 3)) (found e x D i)
  refine ⟨d, W.raw, _, l, laid, (laid.add (fit_addresses x D laid)).mul (PBd.sz.add (.const 2) |>.pow c), fun i => ?_⟩
  have spare : _ ≤ R i := room i
  have len : (l i).length = R i - ((D i).size + 2 * (wordsOf (x i)).length + 3) := by
    rw [List.length_map, List.length_range]
  refine ⟨show _ = R i by omega, by omega, getD_append_copied [] (by omega),
    (lays i).mono fun _ E _ ⟨result, steps, _⟩ => ⟨injective_unpack ?_, steps⟩⟩
  have whole : (tallied x D (l i) i).length = R i := by simp [len]; omega
  rw [← Prog.toWords_readBits_words, unpack_toWords, ← bitList_word_of_length (l := unpack (tallied x D (l i) i))
    ((length_unpack _).trans (congrArg _ whole))]
  exact congrArg _ (result _ le_rfl)

variable [Gates.Matrices G]

/-- A program in the format of `PolyQuantumProgram.Applies` behind a host that is given the standard code of
`(x, D)` and is told the number of words only. The time stays linear in `N` and in the size of `D`. -/
theorem PolyQuantumProgram.exists_qtime_coded (P : PolyQuantumProgram) :
    ∃ (H : Prog Empty Empty) (C : ℕ), ∀ i {γ : Type} [Enc γ] [Enc.Injective γ]
    {Z P₀ Q N ε} {good : γ → Prop} {p : ℝ}, 1 ≤ N →
    P.Applies e Z P₀ (x i) (D i) Q N ε (p ≤ ·.prob {o | ∃ y ∈ o, good y}) →
    QuantumTime H (x i, D i) (N * ((D i).size + 1) * (bitSize (x i) + ((D i).size + 1).log2 + 2) ^ C : ℕ) good p := by
  obtain ⟨d, W, N₀, l, laid, first, lays⟩ := exists_laid e x D
  let Γ := bare (scale x D)
  let κ i := (wordsOf (x i)).length
  let R i := (span x D i + 1) * ((span x D i + 1).log2 + 2) ^ d
  have lg : PBd Γ fun i => ((D i).size + 1).log2 := PBd.sz.of_le fun _ => Nat.le_add_left ..
  have words : PBd Γ κ := PBd.sz.of_le fun i => (length_wordsOf_le_bitSize _).trans (Nat.le_add_right ..)
  have digits := pbd_log2 x D (fit_span x D).succ
  let T i := 2 * ((span x D i + 1).log2 + 2) ^ d + (span x D i + 1).log2 + 2 +
    (2 * (κ i + 2) ^ P.widthExponent + κ i + 2)
  let X i := 2 * R i + (κ i + 2) ^ P.widthExponent
  have far : Fit Γ (fun i => (D i).size) X := (laid.mul (.const 2)).add (.of_bd (by poly))
  have second : Fit Γ (fun i => (D i).size) fun i => ((D i).size + 1) * P.time (κ i) ((D i).size + 1).log2 :=
    Fit.refl.succ.mul_right (by poly [Bounded.time])
  have sizes : PBd Γ fun i => (4 * (d + P.widthExponent) + 11) * (140 * (T i + 1) ^ 3) :=
    have power {n : ι → ℕ} (h : PBd Γ n) (k : ℕ) : PBd Γ fun i => 2 * (n i + 2) ^ k + n i + 2 := by poly
    (PBd.const _).mul ((PBd.const _).mul ((((power digits d).add (power words P.widthExponent)).add (.const 1)).pow 3))
  obtain ⟨C, bound⟩ := (((first.add second).mul (.const 2)).add ((Fit.of_bd sizes).add
    (far.succ.mul (.const 2000)))).exists_pow
  refine ⟨unpacking d P.widthExponent W P.prog, C, fun i γ _ _ Z P₀ Q N ε good p pos applies => ?_⟩
  obtain ⟨qubits, N', time, halts, μ, success, law⟩ := (applies _ _ (gives_wordsOf (x i))).1
  obtain ⟨len, -, same, lays⟩ := lays i
  have run := within_unpacking (T := T i) (X := X i) (Φ := fun pr => p ≤ pr fun r => ∃ y, good y ∧ Says r y) rfl
    ⟨rfl, len⟩ same ⟨Nat.le_add_right .., Nat.le_add_left ..⟩ le_rfl lays
    ⟨qubits, N', time, halts, success.trans_eq (halts.pr_eq_outputProb law)⟩
  have total := Nat.mul_le_mul_left N (bound i)
  have once {y : ℕ} : y ≤ N * y := Nat.le_mul_of_pos_left _ pos
  rw [mul_add N, mul_add N, mul_left_comm N, mul_add N, ← mul_assoc N _ (_ ^ C)] at total
  refine ⟨_, run.mono (Nat.cast_le.2 (le_trans ?_ total)) (Nat.cast_le.2 (le_trans ?_ total)) fun _ => id⟩
  · rw [← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right once _)) once) once
  · exact le_add_right (once.trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ two_pos)))

/-- The rounds up to `J`, each with the time `N₀` for the start. -/
private theorem sum_add_le {c : ℕ → ℕ} {J N₀ S y y' a b : ℕ} (each : ∀ j ≤ J, 48 * c j ≤ 2 ^ j * (S * y' ^ a))
    (start : N₀ ≤ S * y ^ b) (le : y' ≤ 64 * y) (two : 2 ≤ y) :
    12 * ∑ j ∈ Finset.range (J + 1), (c j + N₀) ≤ 2 ^ J * S * y ^ (7 * a + (b + 5)) := by
  have rounds := Expand.sum_le each (Nat.le_mul_of_pos_left (2 ^ J) two_pos)
  have count : J + 1 ≤ 2 ^ J := J.lt_two_pow_self
  have powers : y' ^ a + 12 * y ^ b ≤ y ^ (7 * a + (b + 5)) :=
    calc _ ≤ (2 ^ 6 * y) ^ a + 2 ^ 4 * y ^ b := by gcongr <;> omega
      _ ≤ (y ^ 6 * y) ^ a * y ^ (b + 4) + y ^ (7 * a) * (y ^ 4 * y ^ b) := add_le_add
          ((by gcongr : _ ≤ (y ^ 6 * y) ^ a).trans (Nat.le_mul_of_pos_right _ (by positivity)))
          ((by gcongr : _ ≤ y ^ 4 * y ^ b).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      _ = y ^ (7 * a + (b + 4)) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ two
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add]
  calc _ ≤ 2 ^ J * (S * y' ^ a) + 12 * (2 ^ J * (S * y ^ b)) := by gcongr
    _ = 2 ^ J * S * (y' ^ a + 12 * y ^ b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ powers

open Expand in
/-- The closing for rounds `j = 0, 1, …` as in `Expand.exists_sweeps`, behind a host that is given the standard code of
`(x, D)` and is told the number of words only. If `s j` is at most the probability that one of the rounds `j, …, J` has
an output and that the first output is good, the program has returned a good output with probability `s 0`, up to a
small error, in time `2 ^ J |D|` times a polynomial. If `p` bounds the probability that one of the first `n` rounds has
an output, for every `n`, then at no time has the program halted with a probability above `p`, up to a small error. -/
theorem exists_sweeps_coded [Letters G] [Gates.Lawful G] [Enc.Injective G] [Gates.Equipped G] (narrow : Narrow G e)
    (P : PolyOracleProgram) {g : Ticker} {w} (ample : Ample e G P.widthExponent (P.paired g).timeExponent w)
    {γ : ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] (pairs : ∀ i, g.Pairs (x i)) (c : ℕ) :
    ∃ (H : Prog Empty Empty) (C : ℕ), ∀ i (Q : ℕ → ℕ) (μ : ℕ → PMF (Option (γ i))), (D i).WellFormed →
      (∀ j, Steady P 0 (x i, unary j) (D i) (2 ^ j * (bitSize (x i) + j + 2) ^ c) ((bitSize (x i) + j + 2) ^ c) (Q j)
        (μ j)) → (∀ (good : γ i → Prop) (s : ℕ → ℝ) J, (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
      (∀ j ≤ J, s j ≤ (μ j).prob {o | ∃ y ∈ o, good y} + (μ j).prob {none} * s (j + 1)) → s (J + 1) ≤ 0 →
      ∃ m, ∃ T ≤ 2 ^ J * ((D i).size + 1) * (bitSize (x i) + J + ((D i).size + 1).log2 + 2) ^ C,
        s 0 - 2⁻¹ ^ bitSize (x i) ≤ outputWeight H [(wordsOf (x i, D i)).length] T (wordsOf (x i, D i))
          fun r : BitVec m => ∃ y, good y ∧ Says r y) ∧
      ∀ p : ℝ, (∀ n, ∃ s : ℕ → ℝ, s 0 ≤ p ∧ (∀ j, 0 ≤ s j) ∧ ∀ j < n, 1 - (μ j).prob {none} * (1 - s (j + 1)) ≤ s j) →
        ∀ T, outputWeight H [(wordsOf (x i, D i)).length] T (wordsOf (x i, D i)) (fun _ : BitVec 0 => True) ≤
          p + 2⁻¹ ^ bitSize (x i) := by
  obtain ⟨d, W, N₀, l, laid, first, lays⟩ := exists_laid e x D
  obtain ⟨s, turns⟩ := exists_turning (γ := γ) narrow P ample pairs c
  let T i := 2 * ((span x D i + 1).log2 + 2) ^ d + (span x D i + 1).log2 + 2
  let X i := 2 * ((span x D i + 1) * ((span x D i + 1).log2 + 2) ^ d)
  have digits := pbd_log2 x D (fit_span x D).succ
  have sizes : PBd (bare (scale x D)) fun i => (4 * d + 6) * (140 * (T i + 1) ^ 3) := by poly [T]
  obtain ⟨C, bound⟩ := (((first.mul (.const 2)).add (Fit.of_bd sizes)).add
    ((laid.mul (.const 2)).succ.mul (.const 2000))).exists_pow
  let H := player P.widthExponent e s.2.1 (writer e w (P.paired g)).prog
  refine ⟨silence (sweeperAfter (relaying d W) (s.1.girth P.widthExponent) (s.1.guest H)), 7 * s.2.2 + (C + 5),
    fun i Q μ wf steady => ?_⟩
  obtain ⟨Λ, N, q, time, _, played, turning, late⟩ := turns i (D i) Q μ wf steady _ _ (gives_wordsOf (x i))
  obtain ⟨len, room, same, lays⟩ := lays i
  have sweeps := turning.sweeps_after (by simp)
    (runs_relaying (T := T i) (X := X i) rfl ⟨rfl, len⟩ same room le_rfl le_rfl lays)
  have words : (wordsOf (x i)).length ≤ bitSize (x i) := length_wordsOf_le_bitSize _
  choose B run _ using fun j => (steady j).few
  have ends j := (run j).paired (steady j).halts (pairs i) _ _ (gives_wordsOf (x i))
  have small : (4 * 2⁻¹ ^ (bitSize (x i) + 0 + 7) : ℝ) ≤ 2⁻¹ ^ bitSize (x i) := by
    rw [pow_add, add_zero]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (bitSize (x i))]
  let E j : ℝ := 4 * 2⁻¹ ^ (bitSize (x i) + j + 7)
  have errors j : 0 ≤ E j ∧ 2 * 2⁻¹ ^ (bitSize (x i) + j + 7) + E (j + 1) ≤ E j := ⟨by positivity, le_of_eq (by ring)⟩
  refine ⟨fun good p J unit round last => ⟨_, _, sum_add_le (b := C) (late J) ?_ (by omega) (Nat.le_add_left ..),
    (sub_le_sub_left small _).trans
      (le_outputProb_of_played played sweeps (fun j => ⟨_, ends j⟩) unit round last errors le_rfl)⟩,
    fun p rounds T => (outputWeight_le_of_played played sweeps (fun j => ⟨_, ends j⟩) rounds (fun j => ⟨(errors j).1,
      le_trans (add_le_add_left (le_mul_of_one_le_left (by positivity) one_le_two) _) (errors j).2⟩) T _).trans
        (add_le_add_right small p)⟩
  exact (bound i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change bitSize _ + _ + 2 ≤ _; omega) _))

end QL.Common
