/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Written.Uniform
public import QL.Quantum.Built.Party.Device
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Stages.Count
import QL.Comb.List.Blocks
public import QLStatement.P01.Circuits.Space
import QL.Quantum.Built.OneCircuit.Written
import QL.Quantum.Stages.Rules.Forms

/-! # A given circuit, followed by a classical loop over the cells of its output register

Each round reads the input, one cell and the last state, and writes the next state on fresh qubits; after the result
is computed the rounds are undone. -/

public section

namespace QL

open Crypto Matrix Common Function Staged

/-! ## Classical circuits that are followed along one basis state -/

namespace Chain

variable {G X : Type} [Gates G] [Gates.Matrices G] {N : ℕ} {A B C K : X → Type}

open Classical in
/-- Only the basis state `a x` occurs, as the word `w x`. -/
@[expose] noncomputable def sole (a : ∀ x, A x) (w : X → BitVec N) : Layout (BitVec N) A :=
  fun p => if p.2 = a p.1 then some (w p.1) else none

private theorem of_sole {a : ∀ x, A x} {w : X → BitVec N} {x y z} (h : sole a w ⟨x, y⟩ = some z) :
    y = a x ∧ w x = z := (Option.ite_none_right_eq_some.1 h).imp_right Option.some.inj

/-- The gates `l` carry out `D x` from the state `a x` to the state `b x`. -/
@[expose] def Tracks (l : List (Placed N G)) (D : ∀ x, Staged (A x) (B x)) (a : ∀ x, A x) (b : ∀ x, B x)
    (w w' : X → BitVec N) : Prop := Compiles (Placed.hardware N G) l D (sole a w) (sole b w')

variable {l l' : List (Placed N G)} {a : ∀ x, A x} {b : ∀ x, B x} {c : ∀ x, C x} {w w' w'' : X → BitVec N}

open Classical in
private theorem Tracks.step {U : ∀ x, Matrix (B x) (A x) ℂ} (inj : w'.Injective)
    (column : ∀ x y, U x y (a x) = if y = b x then 1 else 0)
    (run : ∀ x, circuitOperator l *ᵥ Pi.single (w x) 1 = Pi.single (w' x) 1) :
    Tracks l (fun x => step (U x)) a b w w' := by
  refine Compiles.step (Hardware.applies_inOrder (f := fun x _ => b x)
    (fun x _ y e => (of_sole (Option.get_mem e)).1 ▸ column x y) (fun ⟨x, y⟩ ⟨x', y'⟩ _ e e' => ?_) fun x _ _ e => ?_)
  · obtain ⟨rfl, rfl⟩ := of_sole e
    obtain ⟨rfl, same⟩ := of_sole e'
    rw [inj same]
  · obtain ⟨rfl, rfl⟩ := of_sole e
    exact ⟨w' x, ite_eq_left rfl, (foldl_op_mulVec ..).trans (run x)⟩

theorem Tracks.map {f : ∀ x, A x → B x} (inj : w'.Injective)
    (run : ∀ x, circuitOperator l *ᵥ Pi.single (w x) 1 = Pi.single (w' x) 1 := by exact fun _ => one_mulVec _) :
    Tracks l (fun x => map (f x)) a (fun x => f x (a x)) w w' := .step inj (fun _ _ => rfl) run

theorem Tracks.unmap {f : ∀ x, A x → B x} (inj : w'.Injective) (apart : ∀ x, (f x).Injective)
    (run : ∀ x, circuitOperator l *ᵥ Pi.single (w x) 1 = Pi.single (w' x) 1 := by exact fun _ => one_mulVec _) :
    Tracks l (fun x => (Staged.map (f x)).adj) (fun x => f x (a x)) a w w' :=
  .step inj (fun x y => by by_cases same : y = a x <;> simp [(apart x).eq_iff, same, Ne.symm]) run

theorem Tracks.holds {v : ∀ x, A x → BinaryTree} {p m : ℕ} (spelt : ∀ x, ∀ i < (v x (a x)).prefixCode.length,
    (v x (a x)).prefixCode.getD i false = (decide (i < m) && (w x).getLsbD (p + i))) :
    Tracks (G := G) [] (fun x => holds (v x)) a a w w := by
  refine Compiles.holds ⟨rfl, p, 1, m, none, one_pos, fun _ _ => trivial, fun ⟨x, _⟩ _ e => ?_⟩
  obtain ⟨_, placed, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := of_sole placed
  exact fun i lt => by simpa only [one_mul, id] using (spelt x i lt).symm

theorem Tracks.seq {D : ∀ x, Staged (A x) (B x)} {E : ∀ x, Staged (B x) (C x)} (h : Tracks l D a b w w')
    (h' : Tracks l' E b c w' w'') : Tracks (l ++ l') (fun x => D x ⨾ E x) a c w w'' := Compiles.seq h h'

private theorem Tracks.last {D : ∀ x, Staged (A x) (B x)} {E : ∀ x, Staged (B x) (C x)} (h : Tracks l D a b w w')
    (h' : Tracks (G := G) [] E b c w' w'') : Tracks l (fun x => D x ⨾ E x) a c w w'' := l.append_nil ▸ h.seq h'

/-- The controlling register holds `k x`. -/
theorem Tracks.ctl {D : ∀ x, K x → Staged (A x) (B x)} {k : ∀ x, K x}
    (h : Tracks l (fun x => D x (k x)) a b w w') :
    Tracks l (fun x => ctl (D x)) (fun x => ⟨k x, a x⟩) (fun x => ⟨k x, b x⟩) w w' := by
  have off {A : X → Type} {a : ∀ x, A x} {w : X → BitVec N} (p : Σ y : Σ x, K x, A y.1)
      (other : p.1 ∉ Set.range fun x => (⟨x, k x⟩ : Σ x, K x)) :
      sole (A := fun x => Σ _ : K x, A x) (fun x => ⟨k x, a x⟩) w ⟨p.1.1, p.1.2, p.2⟩ = none :=
    ite_eq_right fun same => other ⟨p.1.1, congrArg _ (congrArg Sigma.fst same).symm⟩
  have seen {A : X → Type} {a : ∀ x, A x} {w : X → BitVec N} : sole a w =
      fun p => sole (A := fun x => Σ _ : K x, A x) (fun x => ⟨k x, a x⟩) w ⟨p.1, k p.1, p.2⟩ :=
    funext fun ⟨x, y⟩ => by
      by_cases same : y = a x
      · exact (ite_eq_left same).trans (ite_eq_left (congrArg _ same)).symm
      · exact (ite_eq_right same).trans (ite_eq_right fun e => same (congrArg (·.2) e)).symm
  unfold Tracks at h
  rw [seen, seen (a := b)] at h
  exact Compiles.ctl (.occurring (fun x => ⟨x, k x⟩) (fun _ _ => congrArg Sigma.fst) h off off)

private theorem Tracks.settled {D : ∀ x, Staged (A x) (B x)} (h : Tracks l D a b w w') :
    Tracks l (fun x => settled (D x)) a b w w' :=
  Compiles.settled trivial h (fun _ => .inl rfl) (fun _ => .inl rfl) (Compiles.onward Hardware.onward_inOrder h)

variable {D : ∀ x, K x → Staged (A x) (B x)} {k : ∀ x, K x} (inj : w.Injective) (inj' : w'.Injective)
include inj inj'

private theorem Tracks.onSnd (h : Tracks l (fun x => D x (k x)) a b w w') :
    Tracks l (fun x => onSnd (D x)) (fun x => (k x, a x)) (fun x => (k x, b x)) w w' :=
  Tracks.seq (l := []) (.map inj) (h.ctl.last (.map inj'))

private theorem Tracks.onFst (h : Tracks l (fun x => D x (k x)) a b w w') :
    Tracks l (fun x => onFst (D x)) (fun x => (a x, k x)) (fun x => (b x, k x)) w w' :=
  Tracks.seq (l := []) (.map inj) (h.ctl.last (.map inj'))

private theorem Tracks.onSnd_adj (h : Tracks l (fun x => (D x (k x)).adj) b a w w') :
    Tracks l (fun x => (Staged.onSnd (D x)).adj) (fun x => (k x, b x)) (fun x => (k x, a x)) w w' :=
  have first := Tracks.unmap (G := G) (l := []) (f := fun x (p : Σ _ : K x, B x) => (p.1, p.2))
    (a := fun x => (⟨k x, b x⟩ : Σ _ : K x, B x)) inj fun _ => by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  have last := Tracks.unmap (G := G) (l := []) (f := fun x (p : K x × A x) => (⟨p.1, p.2⟩ : Σ _ : K x, A x))
    (a := fun x => (k x, a x)) inj' fun _ => by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  ((first.seq (Tracks.ctl (D := fun x k => (D x k).adj) h)).last last :)

private theorem Tracks.onFst_adj (h : Tracks l (fun x => (D x (k x)).adj) b a w w') :
    Tracks l (fun x => (Staged.onFst (D x)).adj) (fun x => (b x, k x)) (fun x => (a x, k x)) w w' :=
  have first := Tracks.unmap (G := G) (l := []) (f := fun x (p : Σ _ : K x, B x) => (p.2, p.1))
    (a := fun x => (⟨k x, b x⟩ : Σ _ : K x, B x)) inj fun _ => by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  have last := Tracks.unmap (G := G) (l := []) (f := fun x (p : A x × K x) => (⟨p.2, p.1⟩ : Σ _ : K x, A x))
    (a := fun x => (a x, k x)) inj' fun _ => by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  ((first.seq (Tracks.ctl (D := fun x k => (D x k).adj) h)).last last :)

end Chain

/-- The given circuit; the number `n` and the length `b` of the cells; the length `m` of the states and of what the
last program writes, of which the first `o` bits form the output register; the number of ancillas; the programs
for a round and for the result, and their time. -/
structure Chain (𝒢 : GateSet) : Type where
  C : Common.QuantumCircuit 𝒢.Gate
  (n b m o A fuel : ℕ)
  (round last : BinaryTree)

namespace Chain

variable {𝒢 : GateSet} (P : Chain 𝒢) (W : 𝒢.Wording)

/-! ## The circuit -/

/-- The place of the state after `k` rounds: behind the input, the result and the other qubits of the given circuit. -/
@[expose] def state (k : ℕ) : ℕ := P.C.inputQubits + P.m + P.C.outputQubits + P.C.otherQubits + k * P.m

/-- The places of the data end here. -/
abbrev top : ℕ := P.state (P.n + 1)

/-- The qubits outside the two registers: data, ancillas, and the qubit that the words borrow. -/
@[expose] def rest : ℕ := P.m - P.o + P.C.outputQubits + P.C.otherQubits + (P.n + 1) * P.m + 1 + P.A + 1

theorem room : P.top + 1 + P.A < P.C.inputQubits + P.o + P.rest := by unfold top state rest; omega

/-- The place `p` among those of the data. -/
@[expose] def slot (p : ℕ) : Fin (P.top + 1) := ⟨min p P.top, by omega⟩

/-- What round `k` reads; round `n` computes the result. -/
@[expose] def reads (k : ℕ) : List ℕ :=
  .range P.C.inputQubits ++ (List.range P.b).map (P.C.inputQubits + P.m + k * P.b + ·) ++
    (List.range P.m).map (P.state k + ·)

/-- Where it writes. -/
@[expose] def writes (k : ℕ) : ℕ := if k < P.n then P.state (k + 1) else P.C.inputQubits

/-- Its program. -/
@[expose] def code (k : ℕ) : BinaryTree := if k < P.n then P.round else P.last

/-- The classical step of round `k`. -/
@[expose] def gate (k : ℕ) : Gate (Fin (P.top + 1)) :=
  .xor (P.code k) P.fuel ((P.reads k).map P.slot) ((List.range P.m).map fun i => P.slot (P.writes k + i))

/-- The gates for a classical step. -/
noncomputable abbrev spell (γ : Gate (Fin (P.top + 1))) : List (Placed (P.C.inputQubits + P.o + P.rest) 𝒢.Gate) :=
  W.write P.room (Fin.castAdd P.A) (.ofFn (Fin.natAdd (P.top + 1))) γ

/-- The gates of round `k`. -/
@[expose] noncomputable def written (k : ℕ) : List (Placed (P.C.inputQubits + P.o + P.rest) 𝒢.Gate) :=
  P.spell W (P.gate k)

/-- The places of the qubits of the given circuit. -/
@[expose] def place (q : Fin (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits)) :
    Fin (P.C.inputQubits + P.o + P.rest) :=
  ⟨if q < P.C.inputQubits then q else q + P.m, by unfold rest; split <;> omega⟩

theorem place_injective : P.place.Injective := fun q q' same => by
  simp only [place, Fin.ext_iff] at same ⊢
  split_ifs at same <;> omega

/-- An operation of the given circuit on the places of its qubits. -/
@[expose] noncomputable def copied :
    Placed (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) 𝒢.Gate ⊕
      Fin (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) →
    Placed (P.C.inputQubits + P.o + P.rest) 𝒢.Gate ⊕ Fin (P.C.inputQubits + P.o + P.rest) :=
  Sum.map (·.move P.place_injective) P.place

/-- The rounds, the result, and the rounds in reverse order. -/
@[expose] def order : List ℕ := .range (P.n + 1) ++ (List.range P.n).reverse

/-- The given circuit, followed by the rounds. -/
@[expose, reducible] noncomputable def circuit : Common.QuantumCircuit 𝒢.Gate :=
  ⟨P.C.inputQubits, P.o, P.rest, P.C.steps.map P.copied ++ (P.order.flatMap (P.written W)).map .inl⟩

theorem begins : P.circuit W ∈ P.C.extensions :=
  ⟨rfl, ⟨P.place, P.place_injective⟩, fun _ low => ite_eq_left low, List.prefix_append ..⟩

/-- The cells lie in the output register of the given circuit, and the places and the ancillas suffice. -/
structure Fits : Prop where
  output : P.o ≤ P.m
  cells : P.n * P.b ≤ P.C.outputQubits
  anc : ∀ k, Circ.anc [P.gate k] ≤ P.A

/-! ## One round -/

variable {P} {k p : ℕ} {f : ℕ → Bool}

private theorem state_succ : P.state (k + 1) = P.state k + P.m := by unfold state; ring

private theorem state_mono {k' : ℕ} (le : k ≤ k') : P.state k ≤ P.state k' :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

private theorem state_zero : P.state 0 = P.C.inputQubits + P.m + P.C.outputQubits + P.C.otherQubits := by simp [state]

private theorem writes_le : P.writes k + P.m ≤ P.top := by
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le (P.n + 1))
  unfold writes top
  split
  · exact state_succ.ge.trans (state_mono (by omega))
  · omega

private theorem mem_outs {j : Fin (P.top + 1)} : j ∈ (List.range P.m).map (fun i => P.slot (P.writes k + i)) ↔
    P.writes k ≤ j ∧ j < P.writes k + P.m := by
  have := writes_le (P := P) (k := k)
  simp only [List.mem_map, List.mem_range, slot, Fin.ext_iff]
  exact ⟨fun ⟨i, lt, e⟩ => by omega, fun h => ⟨j - P.writes k, by omega, by omega⟩⟩

private theorem nodup_outs : ((List.range P.m).map fun i => P.slot (P.writes k + i)).Nodup := by
  have := writes_le (P := P) (k := k)
  refine List.nodup_range.map_on fun i hi j hj same => ?_
  simp only [List.mem_range, slot, Fin.ext_iff] at hi hj same
  omega

theorem Fits.wf (h : P.Fits) : (P.gate k).WF := by
  refine ⟨nodup_outs, List.disjoint_left.2 fun j mem written => ?_⟩
  have inside := mem_outs.1 written
  have below := writes_le (P := P) (k := k)
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le k)
  have := state_succ (P := P) (k := k)
  have := h.cells
  obtain ⟨p, read, rfl⟩ := List.mem_map.1 mem
  simp only [reads, List.mem_append, List.mem_map, List.mem_range] at read
  simp only [slot, writes] at inside below
  have cell (round : k < P.n) : k * P.b + P.b ≤ P.n * P.b :=
    (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ round)
  rcases read with (lt | ⟨i, lt, rfl⟩) | ⟨i, lt, rfl⟩ <;> split_ifs at inside below <;> omega

/-- The basis state with the bits `f` on the places of the data. -/
private noncomputable def word (P : Chain 𝒢) (f : ℕ → Bool) : BitVec (P.C.inputQubits + P.o + P.rest) :=
  wordAt (Fin.castLE P.room.le ∘ Fin.castAdd P.A) fun i => f i

private theorem getLsbD_word : (P.word f).getLsbD p = (decide (p ≤ P.top) && f p) := by
  have inj := (Fin.castLE_injective P.room.le).comp (Fin.castAdd_injective _ P.A)
  have := P.room
  by_cases le : p ≤ P.top
  · rw [BitVec.getLsbD_eq_getElem (by omega), decide_eq_true le]
    exact (getElem_wordAt _ _ ⟨p, by omega⟩).trans (inj.extend_apply _ _ ⟨p, by omega⟩)
  · obtain lt | ge := lt_or_ge p (P.C.inputQubits + P.o + P.rest)
    · rw [BitVec.getLsbD_eq_getElem lt, decide_eq_false le]
      refine (getElem_wordAt _ _ ⟨p, lt⟩).trans (extend_apply' _ _ _ fun ⟨i, same⟩ => le ?_)
      exact (congrArg Fin.val same).ge.trans (Nat.le_of_lt_succ i.2)
    · simp [le, BitVec.getLsbD_of_ge _ _ ge]

/-- What the program of round `k` answers. -/
private noncomputable def reply (P : Chain 𝒢) (k : ℕ) (f : ℕ → Bool) : List Bool :=
  answer (P.code k) P.fuel ((P.reads k).map fun p => f (min p P.top))

variable (P) in
/-- The bits after `k` rounds. -/
private noncomputable def bits (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => f
  | k + 1 => fun p => if P.writes k ≤ p ∧ p < P.writes k + P.m then
      (P.reply k (bits f k)).getD (p - P.writes k) false else bits f k p

private theorem spell_single {c fuel ins outs} (wf : (Gate.xor c fuel ins outs).WF)
    (anc : Circ.anc [.xor c fuel ins outs] ≤ P.A) (u : Fin (P.top + 1) → Bool) :
    circuitOperator (P.spell W (.xor c fuel ins outs))
    *ᵥ Pi.single (wordAt (Fin.castLE P.room.le ∘ Fin.castAdd P.A) u) 1 =
      Pi.single (wordAt (Fin.castLE P.room.le ∘ Fin.castAdd P.A) (Gate.flip c fuel ins outs u)) 1 := by
  have run := GateSet.Wording.circuitOp_write (W := W) (lt := P.room) (anc := .ofFn (Fin.natAdd (P.top + 1))) wf
    (Fin.castAdd_injective _ P.A) (List.nodup_ofFn.2 (Fin.natAdd_injective ..))
    (fun i => by simpa [List.mem_ofFn] using fun j same => by simp [Fin.ext_iff] at same; omega)
    (anc.trans_eq List.length_ofFn.symm) (Amp.ket u)
  rw [Gate.act_xor_ket wf] at run
  simpa only [Amp.ket, funMatrix_mulVec_single] using run

/-- The answer is added to what the places hold. -/
private theorem Fits.written_single (h : P.Fits) {f' : ℕ → Bool} (same : ∀ p, f' p =
    (f p ^^ (decide (P.writes k ≤ p ∧ p < P.writes k + P.m) && (P.reply k f).getD (p - P.writes k) false))) :
    circuitOperator (P.written W k) *ᵥ Pi.single (P.word f) 1 = Pi.single (P.word f') 1 := by
  refine (spell_single W h.wf (h.anc k) _).trans (congrArg (fun u => Pi.single (wordAt _ u) 1) (funext fun j => ?_))
  simp only [Gate.flip, same, mem_outs, List.map_map]
  by_cases inside : P.writes k ≤ j ∧ j < P.writes k + P.m
  · have at' : ((List.range P.m).map fun i => P.slot (P.writes k + i)).idxOf j = j - P.writes k := by
      have lt : j - P.writes k < ((List.range P.m).map fun i => P.slot (P.writes k + i)).length := by simp; omega
      rw [← nodup_outs.idxOf_getElem _ lt]
      exact congrArg (List.idxOf · _) (Fin.ext (by simp [slot]; omega))
    rw [at']
    rfl
  · simp [inside]

/-! ## All rounds -/

/-- The places of the qubits of the given circuit. -/
def Kept (P : Chain 𝒢) (p : ℕ) : Prop := p < P.C.inputQubits ∨ P.C.inputQubits + P.m ≤ p ∧ p < P.state 0

private theorem bits_of_kept (kept : P.Kept p) : P.bits f k p = f p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := state_mono (P := P) (Nat.zero_le (k + 1))
    have := state_zero (P := P)
    refine (ite_eq_right ?_).trans ih
    unfold Kept at kept
    unfold writes
    split <;> omega

private theorem bits_eq_false (blank : ∀ p, ¬P.Kept p → f p = false) (le : k ≤ P.n)
    (fresh : P.C.inputQubits ≤ p ∧ p < P.C.inputQubits + P.m ∨ P.state (k + 1) ≤ p) : P.bits f k p = false := by
  have := state_zero (P := P)
  induction k with
  | zero =>
    have := state_succ (P := P) (k := 0)
    exact blank p (by unfold Kept; omega)
  | succ k ih =>
    have := state_mono (P := P) (Nat.zero_le (k + 1))
    have := state_succ (P := P) (k := k + 1)
    exact (ite_eq_right (by rw [writes, ite_eq_left (show k < P.n from le)]; omega)).trans (ih (by omega) (by omega))

private theorem writes_fresh (blank : ∀ p, ¬P.Kept p → f p = false) (le : k ≤ P.n) (i : ℕ) (hi : i < P.m) :
    P.bits f k (P.writes k + i) = false := bits_eq_false blank le (by unfold writes; split <;> omega)

/-- The answer `s` is the string `u`, which fits into `m` places. -/
@[expose] def Gives (m : ℕ) (u s : List Bool) : Prop := u.length ≤ m ∧ s = u

private theorem word_injective {X : Type} {start f : X → ℕ → Bool}
    (apart : ∀ x x', (∀ p, P.Kept p → start x p = start x' p) → x = x') (keeps : ∀ x p, P.Kept p → f x p = start x p) :
    Injective fun x => P.word (f x) := fun x x' same => apart x x' fun p kept => by
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le (P.n + 1))
  have le : p ≤ P.top := by
    unfold Kept at kept
    unfold top
    omega
  simpa [getLsbD_word, le, keeps _ _ kept] using congrArg (·.getLsbD p) same

/-- The bits when the result is written and all rounds but the first `k` are undone. -/
private noncomputable def back (P : Chain 𝒢) (f : ℕ → Bool) (k p : ℕ) : Bool :=
  P.bits f (if P.C.inputQubits ≤ p ∧ p < P.C.inputQubits + P.m then P.n + 1 else k) p

private theorem back_last : P.back f P.n = P.bits f (P.n + 1) := funext fun p => by
  unfold back
  split
  · rfl
  · exact (ite_eq_right (by rwa [writes, ite_eq_right (lt_irrefl _)])).symm

private theorem Fits.forward (h : P.Fits) (blank : ∀ p, ¬P.Kept p → f p = false) (le : k ≤ P.n) :
    circuitOperator (P.written W k) *ᵥ Pi.single (P.word (P.bits f k)) 1 = Pi.single (P.word (P.bits f (k + 1))) 1 := by
  refine h.written_single W fun p => ?_
  by_cases inside : P.writes k ≤ p ∧ p < P.writes k + P.m
  · have zero := writes_fresh blank le (p - P.writes k) (by omega)
    rw [Nat.add_sub_cancel' inside.1] at zero
    simp [bits, inside, zero]
  · simp [bits, inside]

private theorem Fits.backward (h : P.Fits) (blank : ∀ p, ¬P.Kept p → f p = false) (lt : k < P.n) :
    circuitOperator (P.written W k) *ᵥ Pi.single (P.word (P.back f (k + 1))) 1 = Pi.single (P.word (P.back f k)) 1 := by
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le (k + 1))
  have high : P.writes k = P.state (k + 1) := ite_eq_left lt
  have same : P.reply k (P.back f (k + 1)) = P.reply k (P.bits f k) := by
    refine congrArg (answer _ _) (List.map_congr_left fun p read => ?_)
    have free := mt mem_outs.2 (List.disjoint_left.1 (h.wf (k := k)).2 (List.mem_map_of_mem read))
    have := writes_le (P := P) (k := k)
    have := state_mono (P := P) (Nat.zero_le k)
    simp only [reads, List.mem_append, List.mem_map, List.mem_range] at read
    rw [back, ite_eq_right (by rcases read with (_ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩ <;> omega)]
    exact ite_eq_right free
  refine h.written_single W fun p => ?_
  by_cases inside : P.writes k ≤ p ∧ p < P.writes k + P.m
  · have zero := writes_fresh blank lt.le (p - P.writes k) (by omega)
    rw [Nat.add_sub_cancel' inside.1] at zero
    simp [back, bits, inside, zero, same, show ¬(P.C.inputQubits ≤ p ∧ p < P.C.inputQubits + P.m) by omega]
  · unfold back
    split <;> simp [bits, inside]

/-- After round `k` the answer lies where the round has written. -/
private theorem spelt {u v : List Bool} (gives : Gives P.m (v ++ u) (P.reply k (P.bits f k))) {f' : ℕ → Bool}
    (same : ∀ i < P.m, f' (P.writes k + i) = P.bits f (k + 1) (P.writes k + i)) (i) (hi : i < u.length) :
    u.getD i false = (decide (i < P.m) && (P.word f').getLsbD (P.writes k + v.length + i)) := by
  obtain ⟨short, gives⟩ := gives
  have := writes_le (P := P) (k := k)
  have lt : v.length + i < P.m := (Nat.add_lt_add_left hi _).trans_le (List.length_append.ge.trans short)
  simp [getLsbD_word, add_assoc, same _ lt, bits, lt, show P.writes k + (v.length + i) ≤ P.top by omega, gives,
    show i < P.m by omega, List.getElem?_append_right]

/-- Names change; the qubits do not. -/
private theorem compiles_map {G X : Type} [Gates G] [Gates.Matrices G] {w : ℕ} {A B : X → Type} {e : ∀ x, A x → B x}
    {lay : Layout (BitVec w) A} {lay' : Layout (BitVec w) B} (apart : Apart lay')
    (same : ∀ x a, lay ⟨x, a⟩ = lay' ⟨x, e x a⟩) : Compiles (Placed.hardware w G) [] (fun x => map (e x)) lay lay' :=
  .step (Hardware.applies_inOrder (fun _ _ _ _ => rfl) apart fun x a y hy => ⟨y, same x a ▸ hy, rfl⟩)

/-- The input as the programs read it. -/
@[expose] def input (P : Chain 𝒢) (f : ℕ → Bool) : List Bool := (List.range P.C.inputQubits).map f

variable (P) in
/-- The cell `k`, if `f` are the bits of the given circuit. -/
@[expose] def cell (f : ℕ → Bool) (k : ℕ) : List Bool := (List.range P.b).map fun i => f (P.C.inputQubits + k * P.b + i)

/-- The programs carry out the rounds of the loop over `l` and compute the result from the last state, if `f` are the
bits of the given circuit. They read the state, or zeros at the beginning. The result is written twice: as `output`,
which fills the output register, and by its bits. -/
structure Loops (P : Chain 𝒢) {S H Y : Type} [Enc S] [Enc Y] (f : ℕ → Bool) (l : List H) (g : S → H → S) (s₀ : S)
    (result : S → Y) (output : Y → List Bool) : Prop where
  fills : (output (result ((l.take P.n).foldl g s₀))).length = P.o
  round : ∀ k < P.n, ∀ s : List Bool, s.length = P.m →
    k = 0 ∧ s = .replicate P.m false ∨ bitsOf ((l.take k).foldl g s₀) <+: s →
    Gives P.m (bitsOf ((l.take (k + 1)).foldl g s₀)) (answer P.round P.fuel (P.input f ++ P.cell f k ++ s))
  last : ∀ c s : List Bool, c.length = P.b → s.length = P.m →
    P.n = 0 ∧ s = .replicate P.m false ∨ bitsOf ((l.take P.n).foldl g s₀) <+: s →
    let y := result ((l.take P.n).foldl g s₀)
    Gives P.m (output y ++ bitsOf y) (answer P.last P.fuel (P.input f ++ c ++ s))

/-- The bits `f` of the given circuit at their places. -/
def spread (P : Chain 𝒢) (f : ℕ → Bool) (p : ℕ) : Bool :=
  if p < P.C.inputQubits then f p else if P.C.inputQubits + P.m ≤ p ∧ p < P.state 0 then f (p - P.m) else false

private theorem spread_blank (p : ℕ) (h : ¬P.Kept p) : P.spread f p = false := by
  unfold Kept at h
  rw [spread, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What the places of the state hold after `k` rounds. -/
private noncomputable abbrev held (P : Chain 𝒢) (f : ℕ → Bool) (k : ℕ) : List Bool :=
  (List.range P.m).map fun i => P.bits (P.spread f) k (P.state k + i)

private theorem reply_eq (h : P.Fits) (le : k ≤ P.n) : ∃ c : List Bool, c.length = P.b ∧ (k < P.n → c = P.cell f k) ∧
    P.reply k (P.bits (P.spread f) k) = answer (P.code k) P.fuel (P.input f ++ c ++ P.held f k) := by
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le k)
  have := state_succ (P := P) (k := k)
  have : P.state (k + 1) ≤ P.top := state_mono (by omega)
  refine ⟨(List.range P.b).map fun i => P.bits (P.spread f) k (min (P.C.inputQubits + P.m + k * P.b + i) P.top), by
    simp,
    fun round => List.map_congr_left fun i hi => ?_, ?_⟩
  · have : k * P.b + P.b ≤ P.n * P.b := (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ round)
    have := h.cells
    have := List.mem_range.1 hi
    rw [min_eq_left (by omega), bits_of_kept (.inr (by omega)), spread, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg f (by omega)
  · simp only [reply, reads, List.map_append, List.map_map, input]
    refine congrArg _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) ?_) <;> refine List.map_congr_left fun i hi => ?_ <;>
      have := List.mem_range.1 hi
    · rw [min_eq_left (by omega), bits_of_kept (.inl this), spread, ite_eq_left this]
    · exact congrArg _ (min_eq_left (show P.state k + i ≤ _ by omega))

section
variable {S H Y : Type} [Enc S] [Enc Y] {l : List H} {g : S → H → S} {s₀ : S} {result : S → Y}
  {output : Y → List Bool}

private theorem Loops.shows (loops : P.Loops f l g s₀ result output) (h : P.Fits) : ∀ k ≤ P.n,
    (k = 0 ∧ P.held f k = .replicate P.m false ∨ bitsOf ((l.take k).foldl g s₀) <+: P.held f k) ∧
      (k < P.n → Gives P.m (bitsOf ((l.take (k + 1)).foldl g s₀)) (P.reply k (P.bits (P.spread f) k))) := by
  intro k le
  have next {k} (le : k ≤ P.n)
      (shown : k = 0 ∧ P.held f k = .replicate P.m false ∨ bitsOf ((l.take k).foldl g s₀) <+: P.held f k)
      (round : k < P.n) :
      Gives P.m (bitsOf ((l.take (k + 1)).foldl g s₀)) (P.reply k (P.bits (P.spread f) k)) := by
    obtain ⟨c, -, cell, same⟩ := reply_eq (f := f) h le
    rw [same, cell round, code, ite_eq_left round]
    exact loops.round k round _ (by simp) shown
  induction k with
  | zero =>
    have zeros : P.held f 0 = .replicate P.m false :=
      List.eq_replicate_iff.2 ⟨by simp, List.forall_mem_map.2 fun i _ => spread_blank _ (by
        have := state_zero (P := P)
        unfold Kept
        omega)⟩
    exact ⟨.inl ⟨rfl, zeros⟩, next le (.inl ⟨rfl, zeros⟩)⟩
  | succ k ih =>
    obtain ⟨short, gives⟩ := (ih (by omega)).2 le
    have shown : bitsOf ((l.take (k + 1)).foldl g s₀) <+: P.held f (k + 1) :=
      List.prefix_iff_getElem.2 ⟨by simpa using short, fun i hi => by
        simp [bits, writes, show k < P.n from le, hi.trans_le short, gives, hi]⟩
    exact ⟨.inr shown, next le (.inr shown)⟩

private theorem Loops.ends (loops : P.Loops f l g s₀ result output) (h : P.Fits) {y : Y}
    (value : y = result ((l.take P.n).foldl g s₀)) :
    Gives P.m (output y ++ bitsOf y) (P.reply P.n (P.bits (P.spread f) P.n)) := by
  subst value
  obtain ⟨c, length, -, same⟩ := reply_eq (f := f) h le_rfl
  rw [same, code, ite_eq_right (lt_irrefl _)]
  exact loops.last c _ length (by simp) (loops.shows h _ le_rfl).1

end

private theorem tracks_fold {X S H Y : Type} [Enc S] [Enc Y] {f : X → ℕ → Bool} {l : X → List H} {g : X → S → H → S}
    {s₀ : S} {result : X → S → Y} {output : Y → List Bool} (h : P.Fits)
    (apart : ∀ x x', (∀ p, P.Kept p → P.spread (f x) p = P.spread (f x') p) → x = x')
    (loops : ∀ x, P.Loops (f x) (l x) (g x) s₀ (result x) output) :
    Tracks (P.order.flatMap (P.written W)) (fun x => (Trial.fold P.n (l x) (g x) s₀ (result x)).circuit) (fun _ => ())
      (fun x => result x (((l x).take P.n).foldl (g x) s₀)) (fun x => P.word (P.spread (f x)))
      fun x => P.word (P.back (P.spread (f x)) 0) := by
  let state x k := ((l x).take k).foldl (g x) s₀
  let states x k := (List.range k).map fun j => state x (j + 1)
  let round x (k : ℕ) (s : List S) : Staged Unit S :=
    Staged.writes (fun _ => (l x)[k]?.elim (s.getLastD s₀) (g x (s.getLastD s₀))) id
  have last x k : (states x k).getLastD s₀ = state x k := by cases k <;> simp [states, state, List.range_succ]
  have next x k : round x k (states x k) = Staged.writes (fun _ => state x (k + 1)) id := by
    simp only [round, last, state, List.take_add_one, List.foldl_append]
    cases (l x)[k]? <;> rfl
  have more x k : states x (k + 1) = states x k ++ [state x (k + 1)] := by simp [states, List.range_succ]
  have there k := word_injective apart fun x _ => bits_of_kept (f := P.spread (f x)) (k := k)
  have home k := word_injective apart (f := fun x => P.back (P.spread (f x)) k) fun _ _ => bits_of_kept
  have forward k (le : k ≤ P.n) : Tracks ((List.range k).flatMap (P.written W)) (fun x => appending (round x) k)
      (fun _ => ()) (states · k) (fun x => P.word (P.spread (f x))) fun x => P.word (P.bits (P.spread (f x)) k) := by
    induction k with
    | zero => exact .map (there 0)
    | succ k ih =>
      have step := (Tracks.map (f := fun x _ => state x (k + 1)) (a := fun _ => ()) (there _)
        fun x => h.forward W spread_blank (k := k) (by omega)).last
        (.holds (v := fun _ s => enc s) fun x => spelt (v := []) (((loops x).shows h k (by omega)).2 le) fun _ _ => rfl)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, more]
      refine (ih (by omega)).seq (.seq (l := []) (.map (there k)) ?_)
      exact .last (.onSnd (there _) (there _) (by simp only [next]; exact step)) (.map (there _))
  have backward k (le : k ≤ P.n) : Tracks ((List.range k).reverse.flatMap (P.written W))
      (fun x => (appending (round x) k).adj) (states · k) (fun _ => ()) (fun x => P.word (P.back (P.spread (f x)) k))
      fun x => P.word (P.back (P.spread (f x)) 0) := by
    induction k with
    | zero => exact .unmap (a := fun _ => ()) (home 0) fun _ => injective_of_subsingleton _
    | succ k ih =>
      have high : P.writes k = P.state (k + 1) := ite_eq_left le
      have := state_zero (P := P)
      have := state_mono (P := P) (Nat.zero_le (k + 1))
      have step := (Tracks.holds (v := fun _ s => enc s) fun x =>
        spelt (v := []) (((loops x).shows h k (by omega)).2 le) (f' := P.back _ (k + 1))
          fun _ _ => congrArg (P.bits _ · _) (ite_eq_right (by omega))).seq
        (.unmap (f := fun x _ => state x (k + 1)) (a := fun _ => ()) (home _) (fun _ => injective_of_subsingleton _)
          fun x => h.backward W spread_blank le)
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
        List.flatMap_singleton, more]
      refine .seq ?_ (ih (by omega))
      refine .last (.seq (l := [])
        (.unmap (a := fun x => (states x k, state x (k + 1))) (home _) fun _ p q same => ?_)
        (.onSnd_adj (home _) (home _) (by simp only [next]; exact step)))
        (.unmap (a := (states · k)) (home _) fun _ => Prod.mk_left_injective _)
      exact Prod.ext (List.append_inj_left' same rfl) (List.singleton_injective (List.append_inj_right' same rfl))
  have value := (Tracks.map (f := fun x _ => result x (state x P.n)) (a := fun _ => ()) (there _)
    fun x => h.forward W spread_blank le_rfl).last
    (.holds (v := fun _ s => enc s) fun x => (loops x).fills ▸ spelt ((loops x).ends h rfl) fun _ _ => rfl)
  have undo := backward _ le_rfl
  simp only [back_last] at undo
  simp only [order, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  refine .settled (.seq (l := []) (.map (there 0)) (.seq (.onFst (there 0) (there _) (forward _ le_rfl))
    (.seq (.onSnd (there _) (there _) (by simp only [last]; exact value)) ?_)))
  exact .last (.onFst_adj (there _) (home 0) undo) (.unmap (home 0) fun _ => Prod.mk_right_injective _)

/-! ## The whole circuit -/

private theorem word_spread (z : BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits)) :
    P.word (P.spread z.getLsbD) = setBits P.place z 0 := by
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le (P.n + 1))
  refine (eq_setBits_iff P.place_injective ..).2 ⟨fun i off => ?_, BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
  · have blank : P.spread z.getLsbD i = false := spread_blank _ fun kept => kept.elim
      (fun low => off ⟨i, by omega⟩ (Fin.ext (by simp [place, low])))
      fun high => off ⟨i - P.m, by omega⟩ (Fin.ext (by simp only [place]; split <;> omega))
    simp [← BitVec.getLsbD_eq_getElem, getLsbD_word, blank]
  · rw [getLsbD_pick_fin P.place _ ⟨j, hj⟩, getLsbD_word, spread]
    simp only [place, top]
    split
    · simp [*, show j ≤ P.state (P.n + 1) by omega]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_true (by omega), Nat.add_sub_cancel, Bool.true_and]

section
variable {X : Type} {input : X → List Bool}

variable (P input) in
/-- The basis states of the given circuit with the input `input x` lie on the places of its qubits. -/
private noncomputable def placed :
    Layout (BitVec (P.C.inputQubits + P.o + P.rest)) fun _ : X =>
      BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) :=
  fun p => if ∀ i < P.C.inputQubits, p.2.getLsbD i = (input p.1).getD i false then some (setBits P.place p.2 0)
    else none

private theorem input_kept (wf : P.C.WellFormed) {l} (sub : l ⊆ P.C.gates) {z z'}
    (ne : circuitOperator l z' z ≠ 0) {i : ℕ} (hi : i < P.C.inputQubits) : z'.getLsbD i = z.getLsbD i := by
  simpa [← BitVec.getLsbD_eq_getElem] using wf.input_kept sub ne (i := ⟨i, by omega⟩) hi

/-- The qubits outside the input register lie in a row. -/
private theorem holding_placed :
    Holding (fun p : Σ _ : X, BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) =>
    enc (List.ofFn fun i : Fin (P.C.outputQubits + P.C.otherQubits) => p.2.getLsbD (P.C.inputQubits + i))) fun p =>
      (P.placed input p).map id := by
  refine ⟨P.C.inputQubits + P.m, 1, P.C.outputQubits + P.C.otherQubits, some (P.C.outputQubits + P.C.otherQubits),
    one_pos, fun _ _ => trivial, fun p _ e => ?_⟩
  obtain ⟨_, placed, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨-, rfl⟩ := Option.ite_some_none_eq_some.1 placed
  refine congrArg enc (List.ext_getElem (by simp) fun i lt _ => ?_)
  rw [List.length_ofFn] at lt
  have moved := getLsbD_pick_fin P.place (setBits P.place p.2 0) ⟨P.C.inputQubits + i, by omega⟩
  rw [pick_setBits P.place_injective] at moved
  simpa [place, Nat.add_right_comm, lt] using moved

variable (inj : ∀ x x', (∀ i < P.C.inputQubits, (input x).getD i false = (input x').getD i false) → x = x')
include inj

private theorem placed_apart (p p' z) (e : P.placed input p = some z) (e' : P.placed input p' = some z) : p = p' := by
  obtain ⟨given, rfl⟩ := Option.ite_some_none_eq_some.1 e
  obtain ⟨given', same⟩ := Option.ite_some_none_eq_some.1 e'
  have words : p'.2 = p.2 := by simpa [pick_setBits P.place_injective] using congrArg (pick P.place) same
  exact Sigma.ext (inj _ _ fun i hi => by rw [← given i hi, ← given' i hi, words]) (heq_of_eq words.symm)

private theorem applies_moved (wf : P.C.WellFormed) {g} (mem : .inl g ∈ P.C.steps) :
    (Placed.hardware _ _).applies [g.move P.place_injective] (fun _ => circuitOperator [g]) (P.placed input)
      (P.placed input) := by
  refine ⟨placed_apart inj, fun x z _ e => ?_⟩
  obtain ⟨given, rfl⟩ := Option.ite_some_none_eq_some.1 e
  have sub : [g] ⊆ P.C.gates := List.forall_mem_singleton.2 (Common.QuantumCircuit.mem_gates.2 mem)
  refine ⟨Finset.univ.filter (circuitOperator [g] · z ≠ 0), (setBits P.place · 0), by simp,
    fun z' hz => ite_eq_left fun i hi => (input_kept wf sub (Finset.mem_filter.1 hz).2 hi).trans (given i hi), ?_⟩
  have moved : circuitOperator [g.move P.place_injective] = onQubits (circuitOperator [g]) P.place :=
    circuitOp_move P.place_injective [g]
  rw [foldl_op_mulVec, ← funMatrix_mulVec_single (setBits P.place · 0), mulVec_mulVec, moved,
    onQubits_mul_setBits P.place_injective, ← mulVec_mulVec, mulVec_single_one,
    Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul, pi_eq_sum_univ' ((circuitOperator [g]).col _), mulVec_sum]
  simp only [mulVec_smul, funMatrix_mulVec_single]
  rfl

private theorem compiles_operation (wf : P.C.WellFormed) {s} (mem : s ∈ P.C.steps) :
    Compiles (Placed.measuring _ _) [P.copied s] (fun _ => P.C.operation s) (P.placed input) (P.placed input) := by
  obtain g | q := s
  · exact .seq (p := [_]) (q := []) (.step ⟨[_], rfl, applies_moved inj wf mem⟩) (.holds ⟨rfl, rfl, holding_placed⟩)
  · refine .measured ⟨Hardware.applies_inOrder (T := none) (bits := id) (f := fun _ => id)
      (fun _ _ _ _ => by simp [one_apply]) (placed_apart inj) fun _ _ y e => ⟨y, e, rfl⟩,
      [P.place q], rfl, fun p _ e i => ?_⟩
    obtain ⟨-, rfl⟩ := Option.ite_some_none_eq_some.1 e
    have bit : (setBits P.place p.2 0)[P.place q] = p.2[q] :=
      (getElem_pick P.place _ q).symm.trans (congrArg (·[q]) (pick_setBits P.place_injective ..))
    simp only [List.map_singleton, id_eq, bit]
    cases p.2[q] <;> rcases i with _ | _ | _ | _ <;> rfl

/-- The operations of the given circuit are carried out one after the other. -/
private theorem compiles_copied (wf : P.C.WellFormed) {l} (first : l <+: P.C.steps) :
    Compiles (Placed.measuring _ _) (l.map P.copied)
      (fun _ => iter (S := fun _ => BitVec _) (P.C.steps[·]?.elim (map id) P.C.operation) l.length)
      (P.placed input) (P.placed input) := by
  induction l using List.reverseRecOn with
  | nil => exact (compiles_map (placed_apart inj) fun _ _ => rfl).measuring fun _ => trivial
  | append_singleton l s ih =>
    have last := compiles_operation inj wf (first.subset (List.mem_concat_self ..))
    have earlier := ih ((List.prefix_append ..).trans first)
    obtain ⟨rest, all⟩ := first
    have step : P.C.steps[l.length]? = some s := by simp [← all]
    rw [List.map_append, List.length_append, List.length_singleton]
    simp only [iter, step]
    exact earlier.seq last

end

theorem _root_.QL.Common.QuantumCircuit.amp_measured {G : Type} [Gates G] [Gates.Matrices G]
    (C : Common.QuantumCircuit G) (x z) :
    (C.measured x).amp z = circuitOperator C.gates z (C.join x [] 0) := by
  have rounds k : (iter (S := fun _ => BitVec _) (C.steps[·]?.elim (map id) C.operation) k).mat =
      circuitOperator ((C.steps.take k).filterMap Sum.getLeft?) := by
    induction k with
    | zero => exact (mat_map id).trans funMatrix_id
    | succ k ih =>
      rw [iter, mat_seq, ih, List.take_add_one, List.filterMap_append, circuitOp_append]
      rcases C.steps[k]? with _ | g | q
      · exact congrArg (· * _) ((mat_map id).trans funMatrix_id)
      · exact congrArg (· * _) (mat_seq_holds ..)
      · exact congrArg (· * _) (show _ = (1 : Matrix ..) by ext; simp [Common.QuantumCircuit.operation, one_apply])
  exact (congrFun₂ (mat_map_seq ..) _ _).trans (congrFun₂ ((rounds _).trans (by rw [List.take_length]; rfl)) _ _)

private theorem mem_written (h : P.Fits) {g} (mem : g ∈ P.written W k) {q} (hq : q ∈ Set.range g.qubit) :
    (q ∈ target g → P.C.inputQubits ≤ q ∧ (q < P.C.inputQubits + P.m ∨ P.state 0 ≤ q)) ∧
      (q < P.C.inputQubits + P.m + P.C.outputQubits + P.b ∨ k * P.b > P.C.outputQubits ∨ P.state 0 ≤ q) := by
  have := writes_le (P := P) (k := k)
  have := state_zero (P := P)
  have := state_mono (P := P) (Nat.zero_le k)
  have := state_mono (P := P) (Nat.zero_le (k + 1))
  have : P.state 0 ≤ P.top := state_mono (Nat.zero_le _)
  have high : P.C.inputQubits ≤ P.writes k ∧ (P.writes k = P.C.inputQubits ∨ P.state 0 ≤ P.writes k) := by
    unfold writes
    split <;> omega
  obtain lent | ⟨a, spare, rfl⟩ | ⟨i, wire, rfl, changed⟩ :=
    GateSet.Wording.mem_write h.wf (Fin.castAdd_injective _ P.A) mem hq
  · omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 spare
    simp
    omega
  · refine ⟨fun hit => ?_, ?_⟩
    · have := mem_outs.1 (changed hit)
      simp
      omega
    obtain read | written := List.mem_append.1 wire
    · obtain ⟨p, member, rfl⟩ := List.mem_map.1 read
      simp only [reads, List.mem_append, List.mem_map, List.mem_range] at member
      rcases member with (lt | ⟨i, lt, rfl⟩) | ⟨i, lt, rfl⟩ <;> simp [slot] <;> omega
    · have := mem_outs.1 written
      simp
      omega

theorem Fits.wf_circuit (h : P.Fits) (wf : P.C.WellFormed) : (P.circuit W).WellFormed := by
  have later {g}
      (mem : .inl g ∈ (P.order.flatMap (P.written W)).map (Sum.inl (β := Fin (P.C.inputQubits + P.o + P.rest)))) {q}
      (hit : q ∈ target g) : P.C.inputQubits ≤ q ∧ (q < P.C.inputQubits + P.m ∨ P.state 0 ≤ q) := by
    obtain ⟨_, member, ⟨⟩⟩ := List.mem_map.1 mem
    obtain ⟨k, -, written⟩ := List.mem_flatMap.1 member
    exact (mem_written W h written (Set.image_subset_range _ _ hit)).1 hit
  have moved := wf.relabel P.place_injective fun q le => by simp only [place]; split <;> omega
  refine ⟨fun g mem q hit => (List.mem_append.1 mem).elim (moved.input g · q hit) fun written => (later written hit).1,
    List.pairwise_append.2 ⟨moved.measured, List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => nofun), ?_⟩⟩
  rintro _ copied _ written _ g rfl rfl hit
  obtain ⟨_ | q, -, ⟨⟩⟩ := List.mem_map.1 copied
  have := later written hit
  have := state_zero (P := P)
  have := q.2
  simp only [place] at *
  split_ifs at * <;> omega

/-- At the end the qubits hold the result, as `u` and as `u'`, the outcome `z`, or nothing. -/
private theorem only_back {T : Type} {z : T → BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits)}
    {u u' : T → List Bool} {v : T → List Bool × ℕ → Bool} {π₀ π π' : List Bool}
    (outcome : ∀ t i, v t (π₀, i) = (z t).getLsbD i) (result : ∀ t i, v t (π, i) = (u t).getD i false)
    (result' : ∀ t i, v t (π', i) = (u' t).getD i false) {final : T → Option (BitVec (P.C.inputQubits + P.o + P.rest))}
    (ends : ∀ t, ∀ y ∈ final t, y = P.word (P.back (P.spread (z t).getLsbD) 0) ∧ (u t).length = P.o ∧
      P.reply P.n (P.bits (P.spread (z t).getLsbD) P.n) = u t ++ u' t) : Only BitVec.getLsbD v ⊤ final := by
  intro p
  have := state_zero (P := P)
  have : P.state 0 ≤ P.top := state_mono (Nat.zero_le _)
  have last : P.writes P.n = P.C.inputQubits := ite_eq_right (lt_irrefl _)
  by_cases output : P.C.inputQubits ≤ p ∧ p < P.C.inputQubits + P.m
  · refine .inl ⟨if p - P.C.inputQubits < P.o then (π, p - P.C.inputQubits) else (π', p - P.C.inputQubits - P.o),
      fun t y hy => ?_⟩
    split <;> simp [ends t y hy, getLsbD_word, back, bits, show p ≤ P.top by omega, List.getElem?_append, *]
  have other t y (hy : y ∈ final t) : y.getLsbD p = (decide (p ≤ P.top) && P.spread (z t).getLsbD p) := by
    rw [(ends t y hy).1, getLsbD_word, back, ite_eq_right output, bits]
  by_cases kept : P.Kept p
  · refine .inl ⟨(π₀, if p < P.C.inputQubits then p else p - P.m), fun t y hy => ?_⟩
    obtain low | high := kept <;> simp [other t y hy, spread, *] <;> grind
  · exact .inr fun t t' _ y hy y' hy' => by
      rw [other t y hy, other t' y' hy', spread_blank _ kept, spread_blank _ kept]

private theorem eq_of_spread {z z' : BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits)}
    (same : ∀ i, P.Kept i → P.spread z.getLsbD i = P.spread z'.getLsbD i) : z = z' :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have := state_zero (P := P)
    by_cases low : i < P.C.inputQubits
    · simpa [spread, low] using same i (.inl low)
    · simpa [spread, show ¬i + P.m < P.C.inputQubits by omega, show P.C.inputQubits ≤ i by omega,
        show i + P.m < P.state 0 by omega]
        using same (i + P.m) (.inr (by omega))

private theorem join_circuit (x : List Bool) : (P.circuit W).join x [] 0 = setBits P.place (P.C.join x [] 0) 0 := by
  refine (eq_setBits_iff P.place_injective ..).2 ⟨fun i off => ?_, BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
  · have high : ¬i.1 < P.C.inputQubits := fun low => off ⟨i, by omega⟩ (Fin.ext (by simp [place, low]))
    simp [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, high]
  · rw [getLsbD_pick_fin P.place _ ⟨j, hj⟩, Deferred.getLsbD_join _ _ _ hj, Deferred.getLsbD_join _ _ _ (P.place _).2]
    by_cases low : j < P.C.inputQubits <;>
      simp [place, low, show ¬j < P.C.inputQubits → ¬j + P.m < P.C.inputQubits by omega]

private theorem getLsbD_of_amp (wf : P.C.WellFormed) {x z} (occurs : (P.C.measured x).amp z ≠ 0) (i)
    (hi : i < P.C.inputQubits) :
    z.getLsbD i = x.getD i false := by
  simpa [Deferred.getLsbD_join _ _ _ (show i < P.C.inputQubits + P.C.outputQubits + P.C.otherQubits by omega), hi]
    using input_kept wf (List.Subset.refl _) ((P.C.amp_measured ..).symm.trans_ne occurs) hi

open Classical in
variable (P) in
/-- The outcomes of the given circuit that occur lie on the places of its qubits. -/
private noncomputable def after {X : Type} (input : X → List Bool) :
    Layout (BitVec (P.C.inputQubits + P.o + P.rest)) fun _ : X =>
      BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) := fun p =>
  if (P.C.measured (input p.1)).amp p.2 ≠ 0 then some (P.word (P.spread p.2.getLsbD)) else none

private theorem compiles_measured (wf : P.C.WellFormed) {X : Type} {input : X → List Bool}
    (inj : ∀ x x', (∀ i < P.C.inputQubits, (input x).getD i false = (input x').getD i false) → x = x') :
    Compiles (Placed.measuring _ _) (P.C.steps.map P.copied) (fun x => (P.C.measured (input x)).circuit)
      (fun a => some ((P.circuit W).join (input a.1) [] 0)) (P.after input) := by
  refine .settled trivial (.seq (p := []) ((compiles_map (placed_apart inj) fun x _ => ?_).measuring fun _ => trivial)
    (compiles_copied inj wf List.prefix_rfl)) (fun _ => .inl rfl) (fun p => ?_)
    fun x _ z ne _ => Option.isSome_of_mem (ite_eq_left ne)
  · refine (congrArg some (join_circuit W _)).trans (ite_eq_left fun i hi => ?_).symm
    simp [Deferred.getLsbD_join _ _ _ (show i < P.C.inputQubits + P.C.outputQubits + P.C.otherQubits by omega), hi]
  · refine (em ((P.C.measured (input p.1)).amp p.2 ≠ 0)).imp (fun occurs => ?_) (ite_eq_right ·)
    exact (ite_eq_left occurs).trans
      ((congrArg some (word_spread _)).trans (ite_eq_left (getLsbD_of_amp wf occurs)).symm)

private theorem quiet_fold {S H Y : Type} [Enc S] [Enc Y] (n : ℕ) (l : List H) (g : S → H → S) (s₀ : S)
    (result : S → Y) : (Trial.fold n l g s₀ result).circuit.Quiet := by
  have quiet {σ : Type} {round : ℕ → List σ → Staged Unit σ} (h : ∀ k s, (round k s).Quiet) n :
      (Staged.appending round n).Quiet := by induction n <;> simp [Staged.appending, Staged.map, *]
  simp only [Trial.fold, Trial.keeping, Trial.leaving, Trial.born, Staged.givenBy, Staged.Quiet, Staged.quiet_adj,
    Staged.quiet_onFst]
  refine ⟨trivial, fun _ => quiet ?_ _, by simp [Staged.writes, Staged.map], fun _ => quiet ?_ _, trivial⟩ <;>
    exact fun _ _ => ⟨trivial, trivial⟩

/-- At the end the input register holds the input `x`, and the output register the first part `u` of the result. -/
private theorem Fits.back_eq_join (h : P.Fits) {f : ℕ → Bool} {x u u' : List Bool}
    (input : ∀ i < P.C.inputQubits, f i = x.getD i false) (fills : u.length = P.o)
    (result : P.reply P.n (P.bits (P.spread f) P.n) = u ++ u') :
    ∃ v, P.word (P.back (P.spread f) 0) = (P.circuit W).join x u v := by
  have := writes_le (P := P) (k := P.n)
  have := h.output
  have last : P.writes P.n = P.C.inputQubits := ite_eq_right (lt_irrefl _)
  refine ⟨_, eq_join (P.circuit W) _ (fun i (hi : i < P.C.inputQubits) => ?_) fun i (hi : i < P.o) => ?_⟩
  · rw [getLsbD_word, back, bits_of_kept (.inl hi), spread, ite_eq_left hi, input i hi, decide_eq_true (by omega),
      Bool.true_and]
  · simp [getLsbD_word, back, bits, last, show P.C.inputQubits + i ≤ P.top by omega, show i < P.m by omega, result,
      List.getElem?_append_left (fills ▸ hi)]

/-- The given circuit is run; then the loop runs over the list `l x z`, which depends on the outcome `z`. -/
theorem Fits.carriesOut (h : P.Fits) (wf : P.C.WellFormed) {X S H Y : Type} [Enc S] [Enc Y] {input : X → List Bool}
    (short : ∀ x, (input x).length ≤ P.C.inputQubits)
    (inj : ∀ x x', (∀ i < P.C.inputQubits, (input x).getD i false = (input x').getD i false) → x = x')
    {l : X → BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits) → List H} {g : X → S → H → S} {s₀ : S}
    {result : X → S → Y} {output : Y → List Bool} (loops : ∀ x z, (P.C.measured (input x)).amp z ≠ 0 →
      (∀ i < P.C.inputQubits, z.getLsbD i = (input x).getD i false) →
        P.Loops z.getLsbD (l x z) (g x) s₀ (result x) output) :
    (P.circuit W).CarriesOut input
      (fun x => (P.C.measured (input x)).bind fun z => .fold P.n (l x z) (g x) s₀ (result x)) fun _ => output := by
  classical
  let Occurs (p : Σ _ : X, BitVec (P.C.inputQubits + P.C.outputQubits + P.C.otherQubits)) : Prop :=
    (P.C.measured (input p.1)).amp p.2 ≠ 0
  replace loops p (occurs : Occurs p) := loops _ _ occurs (getLsbD_of_amp wf occurs)
  have apart (p p' : Subtype Occurs) (same : ∀ i, P.Kept i → P.spread p.1.2.getLsbD i = P.spread p'.1.2.getLsbD i) :
      p = p' := by
    have words := eq_of_spread same
    refine Subtype.ext (Sigma.ext (inj _ _ fun i hi => ?_) (heq_of_eq words))
    rw [← getLsbD_of_amp wf p.2 i hi, ← getLsbD_of_amp wf p'.2 i hi, words]
  have distinct p p' z (e : P.after input p = some z) (e' : P.after input p' = some z) : p = p' := by
    obtain ⟨occurs, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨occurs', same⟩ := Option.ite_none_right_eq_some.1 e'
    exact congrArg Subtype.val (word_injective apart (fun _ _ _ => rfl) (a₁ := ⟨p, occurs⟩) (a₂ := ⟨p', occurs'⟩)
      (Option.some.inj same).symm)
  have loop := tracks_fold W h (f := fun p : Subtype Occurs => p.1.2.getLsbD) apart fun p => loops _ p.2
  let value (p : Σ _ : X, BitVec _) := result p.1 (((l p.1 p.2).take P.n).foldl (g p.1) s₀)
  refine ⟨h.wf_circuit W wf, short, fun t => if Occurs ⟨t.1, t.2.1⟩ ∧
    t.2.2 = value ⟨t.1, t.2.1⟩ then some (P.word (P.back (P.spread (BitVec.getLsbD t.2.1)) 0)) else none,
    (compiles_measured W wf inj).seq (.measuring ?rounds fun x => ⟨trivial, fun z => quiet_fold ..⟩),
    fun x t _ placed => ?registers,
    only_back (z := (·.2.1)) (u := fun t => output t.2.2) (u' := fun t => bitsOf (α := Y) t.2.2)
      (π₀ := [true, true, true, false]) (π := [true, false]) (π' := [true, true, false]) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun t _ placed => ?rest⟩
  case rounds =>
    refine .seq (p := []) (compiles_map (lay' := fun t => P.after input ⟨t.1, t.2.1⟩) ?_ fun _ _ => rfl)
      (.ctl (.occurring (Subtype.val (p := Occurs)) Subtype.val_injective ?_ ?_ ?_))
    · rintro ⟨x, z, _⟩ ⟨x', z', _⟩ _ e e'
      cases distinct _ _ _ e e'
      rfl
    · have first : sole (A := fun _ : Subtype Occurs => Unit) (fun _ => ())
          (fun p => P.word (P.spread p.1.2.getLsbD)) = fun t => P.after input t.1 :=
        funext fun t => (ite_eq_left rfl).trans (ite_eq_left t.1.2).symm
      have final : sole (A := fun _ : Subtype Occurs => Y) (value ·.1)
          (fun p => P.word (P.back (P.spread p.1.2.getLsbD) 0)) = fun t => if Occurs t.1 ∧ t.2 = value t.1 then
            some (P.word (P.back (P.spread t.1.1.2.getLsbD) 0)) else none :=
        funext fun t => if_congr (and_iff_right t.1.2).symm rfl rfl
      unfold Tracks at loop
      rw [first] at loop
      exact final.subst (motive := Compiles _ _ _ _) loop
    · exact fun a off => ite_eq_right fun occurs => off ⟨⟨_, occurs⟩, rfl⟩
    · exact fun a off => ite_eq_right fun occurs => off ⟨⟨_, occurs.1⟩, rfl⟩
  all_goals
    obtain ⟨⟨occurs, computed⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 placed
    have fills := (congrArg (output · |>.length) computed).trans (loops _ occurs).fills
    have ends := ((loops _ occurs).ends h computed).2
  case registers =>
    obtain ⟨v, joined⟩ := h.back_eq_join W (getLsbD_of_amp wf occurs) fills ends
    exact ⟨output t.2, v, List.prefix_rfl, fills.le, joined⟩
  case rest => exact ⟨rfl, fills, ends⟩

/-! ## Size and space -/

theorem length_steps {B : ℕ} (within : ∀ k, (P.gate k).Within B) :
    (P.circuit W).steps.length ≤ P.C.steps.length + (P.n + 1) * (20 * gateBound B) := by
  have short k : (P.written W k).length ≤ 10 * gateBound B := by
    simpa [written] using
      GateSet.Wording.length_flatMap_write (D := [P.gate k]) (List.forall_mem_singleton.2 (within k))
  have rounds : (P.order.flatMap (P.written W)).length ≤ (P.n + 1) * (20 * gateBound B) := by
    refine (List.length_flatMap_le_mul fun k _ => short k).trans ?_
    simp only [order, List.length_append, List.length_reverse, List.length_range]
    calc _ ≤ (P.n + 1) * 2 * (10 * gateBound B) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact List.length_append.trans_le (Nat.add_le_add (List.length_map _).le ((List.length_map _).trans_le rounds))

theorem Fits.size_circuit (h : P.Fits) {B : ℕ} (within : ∀ k, (P.gate k).Within B) :
    (P.circuit W).size ≤ P.C.size + (P.n + 1) * (20 * gateBound B + P.m) + P.m + P.A + 2 := by
  have all := length_steps W within
  have := h.output
  simp only [Common.QuantumCircuit.size, rest, mul_add] at all ⊢
  omega

theorem Fits.spaceLe (h : P.Fits) {s : ℝ} (space : P.C.SpaceAtMost s) :
    (P.circuit W).SpaceAtMost (s + (P.m + P.C.outputQubits + P.b + ((P.n + 1) * P.m + P.A + 2) : ℕ)) := fun t => by
  have zero := state_zero (P := P)
  have := h.output
  let further : Finset ℕ :=
    .Ico P.C.inputQubits (P.C.inputQubits + P.m + P.C.outputQubits + P.b) ∪
      .Ico (P.state 0) (P.C.inputQubits + P.o + P.rest)
  have touched {q : Fin (P.C.inputQubits + P.o + P.rest)} (far : q.1 ∉ further) (high : P.C.inputQubits ≤ q) {l₀ l}
      (sub : l ⊆ P.order.flatMap (P.written W))
        (touches : Common.QuantumCircuit.Touches (l₀.map P.copied ++ l.map .inl) q) :
      ∃ q₀, P.place q₀ = q ∧ Common.QuantumCircuit.Touches (G := 𝒢.Gate) l₀ q₀ := by
    obtain ⟨_, step, acts⟩ := touches
    have := q.2
    simp only [further, Finset.mem_union, Finset.mem_Ico] at far
    obtain moved | written := List.mem_append.1 step
    · obtain ⟨g | q₀, mem, rfl⟩ := List.mem_map.1 moved
      · obtain ⟨j, rfl⟩ := acts
        exact ⟨g.qubit j, rfl, .inl g, mem, j, rfl⟩
      · exact ⟨q₀, acts, .inr q₀, mem, rfl⟩
    · obtain ⟨g, member, rfl⟩ := List.mem_map.1 written
      obtain ⟨k, round, among⟩ := List.mem_flatMap.1 (sub member)
      have := (mem_written W h among acts).2
      have := (Nat.mul_le_mul_right P.b (show k ≤ P.n by simp [order] at round; omega)).trans h.cells
      omega
  have cover : Fin.val '' (P.circuit W).inUse t ⊆ Fin.val '' (P.place '' P.C.inUse t) ∪ further := by
    rintro _ ⟨q, used, rfl⟩
    refine or_iff_not_imp_right.2 fun far => ⟨q, ?_, rfl⟩
    by_cases low : q.1 < P.C.inputQubits
    · exact ⟨⟨q, by omega⟩, .inl low, Fin.ext (by simp [place, low])⟩
    have late : ¬q.1 < P.C.inputQubits + P.o := fun lt => far (by simp [further]; omega)
    obtain input | ⟨before, after | output⟩ | ⟨-, output⟩ := used
    any_goals contradiction
    simp only [← List.map_take, ← List.map_drop, List.take_append, List.drop_append] at before after
    obtain ⟨q₀, rfl, first⟩ := touched far (not_lt.1 low) (List.take_subset ..) before
    obtain ⟨q₁, same, second⟩ := touched far (not_lt.1 low) (List.drop_subset ..) after
    exact ⟨q₀, .inr (.inl ⟨first, .inl (P.place_injective same ▸ second)⟩), rfl⟩
  have count := (Set.ncard_le_ncard cover (Set.toFinite _)).trans (Set.ncard_union_le ..)
  rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_image_of_injective _ Fin.val_injective,
    Set.ncard_image_of_injective _ P.place_injective, Set.ncard_coe_finset] at count
  have few : further.card ≤ P.m + P.C.outputQubits + P.b + ((P.n + 1) * P.m + P.A + 2) :=
    (Finset.card_union_le ..).trans (by simp only [Nat.card_Ico, rest]; omega)
  grw [count, few, Nat.cast_add, space t]

/-! ## The gates are computed one after the other -/

theorem listed {W : 𝒢.Wording} {table : BinaryTree} (known : W.table = table) {Γ : Ctx} {P : Γ.ι → Chain 𝒢}
    (short : PBd Γ fun i => (Γ.inp i).size) (fits : ∀ i, (P i).Fits) (steps : Streams Γ fun i => (P i).C.steps)
    (ha : PolyU Γ fun i => (P i).C.inputQubits) (ho : Poly Γ fun i => (P i).C.outputQubits)
    (hw : Poly Γ fun i => (P i).C.otherQubits) (hn : Poly Γ fun i => (P i).n) (hb : PolyU Γ fun i => (P i).b)
    (hm : PolyU Γ fun i => (P i).m) (hout : Poly Γ fun i => (P i).o) (hA : PolyU Γ fun i => (P i).A)
    (fuel : PolyU Γ fun i => (P i).fuel) (round : Poly Γ fun i => (P i).round) (last : Poly Γ fun i => (P i).last) :
    Common.QuantumCircuit.Listed Γ fun i => (P i).circuit W := by
  have a := ha.toPoly
  have b := hb.toPoly
  have m := hm.toPoly
  have A := hA.toPoly
  have top : Poly Γ fun i => (P i).top := by poly [Chain.top, state]
  have spare : Poly Γ fun i => List.ofFn (Fin.natAdd (m := (P i).A) ((P i).top + 1)) :=
    .list_ofFn hA (.fin_natAdd (by poly) .var)
  refine ⟨by poly [rest], ?_⟩
  let turn i j := if j ≤ (P i).n then j else 2 * (P i).n - j
  have turns i : (P i).order = (List.range (2 * (P i).n + 1)).map (turn i) :=
    List.ext_getElem (by simp [order]; omega) fun j _ _ => by
      simp only [order, turn, List.getElem_append, List.getElem_range, List.getElem_map, List.getElem_reverse,
        List.length_range]
      split_ifs <;> omega
  simp only [turns, List.flatMap_map, List.map_eq_flatMap (f := Chain.copied _), List.map_eq_flatMap (f := Sum.inl)]
  refine .append (steps.flatMap short ?_ fun _ _ _ => nofun) (.flatMap (.flatMap (.range (by poly) short) short ?_
    fun i k _ => ?_) short (Poly.var.inl.cons .nil) fun _ _ _ => nofun) short
  · have move : Poly (Γ.all fun i => Placed ((P i).C.inputQubits + (P i).C.outputQubits + (P i).C.otherQubits) 𝒢.Gate)
        fun p => p.2.1.move (P p.1).place_injective :=
      Poly.var.placed_move_of (f := fun p q => if q < (P p.1).C.inputQubits then q else q + (P p.1).m)
        (by poly) fun _ _ => rfl
    have place : Poly (Γ.all fun i => Fin ((P i).C.inputQubits + (P i).C.outputQubits + (P i).C.otherQubits)) fun p =>
        (P p.1).place p.2.1 :=
      .fin_mk (by poly)
    exact (Poly.var.sum_elim (move.feed (f := fun i g => Placed.move g (P i).place_injective) Ctx.Le.refl.ext⁺ .var
      fun _ => trivial).inl (place.feed (f := fun i => (P i).place) Ctx.Le.refl.ext⁺ .var
      fun _ => trivial).inr).cons .nil
  · let Δ := Γ.ext (fun _ => ℕ) fun i k => k ∈ List.range (2 * (P i).n + 1)
    have slots {l : Δ.ι → List ℕ} (hl : Poly Δ l) : Poly Δ fun p => (l p).map (P p.1).slot :=
      hl.list_map ((Poly.var.nat_min top.weaken⁺).of_enc fun _ => rfl)
    have span {s k : Δ.ι → ℕ} (hs : Poly Δ s) (hk : PolyU Δ k) : Poly Δ fun p => (List.range (k p)).map (s p + ·) :=
      hk.list_range.list_map (hs.weaken.nat_add .var)
    have reads : Poly Δ fun p => (P p.1).reads (turn p.1 p.2.1) :=
      (ha.weaken.list_range.list_append (span (by poly) hb.weaken)).list_append (span (by poly [state]) hm.weaken)
    have writes := span (s := fun p => (P p.1).writes (turn p.1 p.2.1)) (by poly [Chain.writes, state]) hm.weaken
    exact GateSet.Wording.poly_write known
      (.gate_xor (by poly [code]) fuel.weaken (slots reads) ((slots writes).congr fun _ => List.map_map))
      (fun p => (fits p.1).wf) (fun _ => Fin.castAdd_injective ..) (by poly) (Poly.var.of_enc fun _ => rfl) spare.weaken
      (.mem spare.weaken)
  · exact GateSet.Wording.write_ne_nil (fits i).wf (Fin.castAdd_injective ..)
      (((fits i).anc _).trans_eq List.length_ofFn.symm)

end Chain

end QL
