/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Records
public import QL.Quantum.Listing.Read.Kinds
public import QLStatement.Base.Tie.Given.Copies
import QL.Quantum.Listing.Copies.Template
import QL.Num.Bits.Basic
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Listing.Trusted.Template
public import QL.Ket.Operator.Embeds

/-! # A template with copies of a circuit is a circuit on copies of the advice with the same outcomes -/

public section

namespace QL.Expand

open Crypto Quantum Matrix Common Density
open Template (bit rest getLsbD_rest_place getLsbD_rest_off eq_getLsbD_rest)

/-! ## The gates that stand for a step of a template act as the step -/

/-! ### Circuits without measurements -/

section
variable {n N : ℕ} {G : Type} [Gates G]

/-- The gates on the qubits `e j`, or their inverses in reverse order. -/
@[expose] def copied (inv : Bool) (e : Fin n ↪ Fin N) (C : List (Placed n G)) : Density.StepList N G :=
  (bif inv then Density.StepList.inv (C.map .gate) else C.map .gate).map (.along e)

private theorem matrix_copied [Gates.Matrices G] (inv : Bool) (e : Fin n ↪ Fin N) (C : List (Placed n G)) :
    (copied inv e C).matrix = onQubits (bif inv then (circuitOperator C)ᴴ else circuitOperator C) e := by
  cases inv <;> simp [copied, StepList.matrix_along, StepList.matrix_inv, StepList.matrix_gates, -List.map_map]

private theorem pure_copied (inv : Bool) (e : Fin n ↪ Fin N) (C : List (Placed n G)) :
    ∀ s ∈ copied inv e C, s.Pure := by
  have gates : ∀ s ∈ C.map Step.gate, s.Pure := List.forall_mem_map.2 fun _ _ => trivial
  cases inv
  exacts [StepList.pure_along gates e, StepList.pure_along (StepList.pure_inv gates) e]

variable [Enc G]

private theorem lines_copied (inv : Bool) (e : Fin n ↪ Fin N) (C : List (Placed n G)) :
    (copied inv e C).map stepLine = (bif inv then C.reverse else C).map (gateLine inv fun q => e q) := by
  cases inv <;> simp only [copied, StepList.inv, cond, ← List.map_reverse, List.map_map] <;> rfl

/-! ### NOT, controlled NOT and Toffoli gates on numbered qubits -/

variable [Gates.Matrices G] [Letters G]

variable (G) in
/-- The line of a gate. -/
@[expose] def flipLine (g : RGate ℕ) : List ℕ := 1 :: flipCode G g.1.length :: (g.1 ++ [g.2])

variable (G) in
/-- The gates as steps. -/
@[expose] def flips (N : ℕ) [NeZero N] (l : Toff ℕ) : Density.StepList N G :=
  l.flatMap fun g => (Placed.on (flipLetter G g.1.length) ((g.1 ++ [g.2]).map (.ofNat N))).map .gate

variable [NeZero N] {l : Toff ℕ}

private theorem flips_append (l l' : Toff ℕ) : flips G N (l ++ l') = flips G N l ++ flips G N l' := List.flatMap_append

private theorem pure_flips : ∀ s ∈ flips G N l, s.Pure :=
  List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => trivial

private theorem flips_one {g : RGate ℕ} (h : g.Fits N) : (flips G N [g]).map stepLine = [flipLine G g] ∧
    ∃ π, (flips G N [g]).matrix = funMatrix π ∧ ∀ z, (π z).getLsbD = g.act z.getLsbD := by
  obtain ⟨wires, inj, lt, π, acts, run⟩ := h.acts
  obtain ⟨arity, -, mat⟩ := is_flipLetter (G := G) g.1.length
  have placed : (g.1 ++ [g.2]).map (Fin.ofNat N) = List.ofFn fun j => ⟨g.wire j, lt j⟩ := by
    simp only [← wires, List.map_ofFn, List.ofFn_inj]
    exact funext fun j => Fin.ext (Nat.mod_eq_of_lt (lt j))
  have op {k} (e : Gates.arity (flipLetter G g.1.length) = k) {U} {q : Fin k → Fin N}
      (h : ∀ x y, Gates.Matrices.mat _ x y = U (x.cast e) (y.cast e)) :
      onQubits (Gates.Matrices.mat (flipLetter G g.1.length)) (fun j => q (j.cast e)) = onQubits U q := by
    subst e
    exact congrArg (onQubits · q) (Matrix.ext h)
  rw [flips, List.flatMap_singleton, placed, Placed.on, dite_eq_left
    ⟨List.length_ofFn.trans arity.symm, List.nodup_ofFn.2 fun _ _ e => inj (congrArg Fin.val e)⟩, flipLine, ← wires]
  refine ⟨congrArg (fun l => [1 :: _ :: l]) (List.ext_getElem (by simp [arity]) (by simp)), π,
    (StepList.matrix_gates _).trans ((Matrix.one_mul _).trans (.trans ?_ ((op arity mat).trans acts))), run⟩
  exact congrArg (onQubits _) (funext fun j => List.get_ofFn ..)

private theorem lines_flips (h : ∀ g ∈ l, g.Fits N) : (flips G N l).map stepLine = l.map (flipLine G) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [← List.singleton_append, flips_append, List.map_append, (flips_one (h g (.head _))).1,
      ih fun g hg => h g (.tail _ hg)]
    rfl

private theorem exists_matrix_flips (h : ∀ g ∈ l, g.Fits N) :
    ∃ π, (flips G N l).matrix = funMatrix π ∧ ∀ z, (π z).getLsbD = l.run z.getLsbD := by
  induction l with
  | nil => exact ⟨id, rfl, fun _ => rfl⟩
  | cons g l ih =>
    obtain ⟨π, op, run⟩ := (flips_one (G := G) (h g (.head _))).2
    obtain ⟨π', op', run'⟩ := ih fun g hg => h g (.tail _ hg)
    refine ⟨fun z => π' (π z), ?_, fun z => (run' _).trans (congrArg (Toff.run l) (run z))⟩
    rw [← List.singleton_append, flips_append, StepList.matrix_append, op, op', funMatrix_mul]

/-- The gates map the basis states `f p` to the basis states `f' p`. -/
private theorem matrix_flips {P : Type} (h : ∀ g ∈ l, g.Fits N) {f f' : P → BitVec N}
    (run : ∀ p, l.run (f p).getLsbD = (f' p).getLsbD) : (flips G N l).matrix * funMatrix f = funMatrix f' := by
  obtain ⟨π, op, hπ⟩ := exists_matrix_flips (G := G) h
  rw [op, funMatrix_mul]
  exact congrArg _ (funext fun p => BitVec.eq_of_getLsbD_eq fun i _ => congrFun ((hπ _).trans (run p)) i)

end

/-! ### What the gates do to bits -/

section
variable {y : ℕ → Bool} {cs : List ℕ}

/-- The qubits of each pair are exchanged if all of `cs` hold one. -/
@[expose] def swaps (cs : List ℕ) (l : List (ℕ × ℕ)) : Toff ℕ :=
  l.flatMap fun p => [([p.1], p.2), (cs ++ [p.2], p.1), ([p.1], p.2)]

/-- The bit `c (j + 1)` is flipped if `c j` holds one and `x j` holds zero, for `j` in `l`. -/
@[expose]
def links (x c : ℕ → ℕ) (l : List ℕ) : Toff ℕ := l.flatMap fun j => [([], x j), ([x j, c j], c (j + 1)), ([], x j)]

private theorem run_swaps_of_ne {l : List (ℕ × ℕ)} {x : ℕ} (h : ∀ p ∈ l, p.1 ≠ x ∧ p.2 ≠ x) :
    (swaps cs l).run y x = y x :=
  Toff.run_of_ne (List.forall_mem_flatMap.2 fun p hp => by simp [h p hp])

private theorem run_swaps {l : List (ℕ × ℕ)} (nodup : (l.flatMap fun p => [p.1, p.2]).Nodup)
    (apart : ∀ p ∈ l, p.1 ∉ cs ∧ p.2 ∉ cs) : ∀ p ∈ l,
      (swaps cs l).run y p.1 = (bif cs.all y then y p.2 else y p.1) ∧
      (swaps cs l).run y p.2 = (bif cs.all y then y p.1 else y p.2) := by
  induction l generalizing y with
  | nil => nofun
  | cons p l ih =>
    obtain ⟨h₁, h₂⟩ := apart p (.head _)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false, not_or, not_exists, not_and] at nodup
    obtain ⟨⟨ne, fresh₁⟩, fresh₂, nodup⟩ := nodup
    let y' := Toff.run [([p.1], p.2), (cs ++ [p.2], p.1), ([p.1], p.2)] y
    have off x (e₁ : x ≠ p.1) (e₂ : x ≠ p.2) : y' x = y x := Toff.run_of_ne (by simp [e₁.symm, e₂.symm])
    have all : cs.all y' = cs.all y :=
      List.all_congr_mem fun c hc => off c (ne_of_mem_of_not_mem hc h₁) (ne_of_mem_of_not_mem hc h₂)
    have mid : cs.all (RGate.act ([p.1], p.2) y) = cs.all y := RGate.all_act h₂
    refine List.forall_mem_cons.2 ⟨?_, fun q hq => ?_⟩
    · have keep x (hx : x = p.1 ∨ x = p.2) : (swaps cs (p :: l)).run y x = y' x :=
        (congrFun Toff.run_append x).trans (run_swaps_of_ne fun q hq => by
          have := fresh₁ q hq; have := fresh₂ q hq; grind)
      rw [keep _ (.inl rfl), keep _ (.inr rfl)]
      simp only [y', Toff.run_cons, Toff.run_nil, RGate.act, List.all_append] at mid ⊢
      clear ih apart fresh₁ fresh₂ nodup off all keep
      cases h : cs.all y <;> cases h₁ : y p.1 <;> cases h₂ : y p.2 <;> simp_all [Ne.symm ne]
    · have := ih (y := y') nodup (fun a ha => apart a (.tail _ ha)) q hq
      rw [all, off q.1 (Ne.symm (fresh₁ q hq).1) (Ne.symm (fresh₂ q hq).1),
        off q.2 (Ne.symm (fresh₁ q hq).2) (Ne.symm (fresh₂ q hq).2)] at this
      exact this

/-- The last bit says whether all bits `x i` hold zero. -/
theorem run_links {x c : ℕ → ℕ} (hc : c.Injective) {n : ℕ} (apart : ∀ i < n, ∀ j, x i ≠ c j)
    (first : y (c 0) = true) (rest : ∀ j, 0 < j → j ≤ n → y (c j) = false) :
    (links x c (List.range n)).run y (c n) = decide (∀ i < n, y (x i) = false) := by
  suffices (links x c (List.range n)).run y (c n) = decide (∀ i < n, y (x i) = false) ∧
    ∀ z, (∀ j ≤ n, z ≠ c j) → (links x c (List.range n)).run y z = y z from this.1
  induction n with
  | zero => exact ⟨first.trans (by simp), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨last, keep⟩ := ih (fun i hi => apart i (by omega)) fun j h h' => rest j h (by omega)
    have fresh := (keep (c (n + 1)) fun j hj e => by have := hc e; omega).trans (rest _ n.succ_pos le_rfl)
    have own := keep (x n) fun j _ => apart n n.lt_succ_self j
    have ne j := apart n n.lt_succ_self j
    have e : (links x c (List.range (n + 1))).run y =
        Toff.run [([], x n), ([x n, c n], c (n + 1)), ([], x n)] ((links x c (List.range n)).run y) := by
      simp [links, List.range_succ]
    rw [e]
    generalize (links x c (List.range n)).run y = y' at *
    refine ⟨?_, fun z hz => .trans ?_ (keep z fun j hj => hz j (by omega))⟩
    · simp [RGate.act, (ne _).symm, fresh, own, last, Nat.le_iff_lt_or_eq, or_imp, forall_and, Bool.and_comm]
    · by_cases h : z = x n <;> simp [RGate.act, h, ne, hz (n + 1) le_rfl]

/-- A circuit, a controlled NOT and the inverse of the circuit. -/
private theorem run_conj {l : Toff ℕ} (wf : l.WF) {c t : ℕ} (h : ∀ g ∈ l, t ∉ g.1 ∧ g.2 ≠ t) :
    Toff.run (l ++ ([c], t) :: l.reverse) y = Function.update y t (y t ^^ l.run y c) := by
  have commute {l : Toff ℕ} (h : ∀ g ∈ l, t ∉ g.1 ∧ g.2 ≠ t) (y b) :
      l.run (Function.update y t b) = Function.update (l.run y) t b := by
    induction l generalizing y with
    | nil => rfl
    | cons g l ih =>
      obtain ⟨h₁, h₂⟩ := h g (.head _)
      have all : g.1.all (Function.update y t b) = g.1.all y :=
        List.all_congr_mem fun c hc => Function.update_of_ne (ne_of_mem_of_not_mem hc h₁) ..
      rw [Toff.run_cons, Toff.run_cons, ← ih fun g hg => h g (.tail _ hg), RGate.act, RGate.act, all,
        Function.update_of_ne h₂, Function.update_comm h₂]
  rw [Toff.run_append, Toff.run_cons, RGate.act, commute fun g hg => h g (List.mem_reverse.1 hg), wf.run_reverse_run,
    Toff.run_of_ne fun g hg => (h g hg).2]
  simp

end

/-- The qubits `l` of a template move to places that are free. -/
private theorem run_moves {t r w n : ℕ} {place place' : Fin t ⊕ Fin r × Fin w ↪ Fin n} {l : List _} (nodup : l.Nodup)
    (same : ∀ i ∉ l, place' i = place i) (free : ∀ i ∈ l, ∀ j, place j ≠ place' i) (p) :
    (swaps [] (l.map fun i => ((place i).1, (place' i).1))).run (rest place p).getLsbD = (rest place' p).getLsbD := by
  have apart : ((l.map fun i => ((place i).1, (place' i).1)).flatMap fun p => [p.1, p.2]).Nodup := by
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i hi => by simp [Fin.val_inj, free i hi i], nodup.imp_of_mem fun {i j} hi hj ne => ?_⟩
    simp [Function.onFun, Fin.val_inj, ne.symm, free i hi j, (free j hj i).symm]
  have moved i (hi : i ∈ l) :=
    run_swaps (cs := []) (y := (rest place p).getLsbD) apart (by simp) _ (List.mem_map_of_mem hi)
  refine eq_getLsbD_rest (fun i => ?_) fun x hx => ?_
  · by_cases hi : i ∈ l
    · exact (moved i hi).2.trans (getLsbD_rest_place i)
    · refine (run_swaps_of_ne (List.forall_mem_map.2 fun j hj => ?_)).trans (same i hi ▸ getLsbD_rest_place i)
      simp [Fin.val_inj, same i hi, ne_of_mem_of_not_mem hj hi, (free j hj i).symm]
  by_cases left : ∃ i ∈ l, (place i).1 = x
  · obtain ⟨i, hi, rfl⟩ := left
    exact (moved i hi).1.trans (getLsbD_rest_off fun j => Fin.val_ne_of_ne (free i hi j))
  · refine (run_swaps_of_ne (List.forall_mem_map.2 fun j hj => ⟨fun e => left ⟨j, hj, e⟩, hx j⟩)).trans
      (getLsbD_rest_off fun i e => ?_)
    exact hx i (same i (fun hi => left ⟨i, hi, e⟩) ▸ e)

/-! ### The places of the qubits of a template -/

namespace Frame

variable (F : Frame)

/-- The number of qubits. -/
abbrev all : ℕ := F.w * F.r + F.further

instance : NeZero F.all := ⟨by unfold all further; omega⟩

variable {F} {k k' : Fin F.r} {j j' : ℕ} {l : List (Fin F.t)}

theorem hidden_lt (k : Fin F.r) (hj : j < F.w) : F.hidden k j < F.w * F.r :=
  (Nat.add_lt_add_left hj _).trans_le (Nat.mul_le_mul_left F.w k.2)

theorem hidden_inj (hj : j < F.w) (hj' : j' < F.w) : F.hidden k j = F.hidden k' j' ↔ k = k' ∧ j = j' := by
  refine ⟨fun e => ?_, fun e => e.1 ▸ e.2 ▸ rfl⟩
  have low := congrArg (· % F.w) e
  simp only [hidden, Nat.mul_add_mod, Nat.mod_eq_of_lt, hj, hj'] at low
  subst low
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e)), rfl⟩

variable (F) in
/-- The registers, and the wire `i` on the qubit `port (f i)`. -/
@[expose] def placing (f : Fin F.t → ℕ) (inj : f.Injective) (lt : ∀ i, f i < F.further) :
    Fin F.t ⊕ Fin F.r × Fin F.w ↪ Fin F.all :=
  ⟨Sum.elim (fun i => ⟨F.port (f i), Nat.add_lt_add_left (lt i) _⟩)
    fun q => ⟨F.hidden q.1 q.2, (hidden_lt q.1 q.2.2).trans_le le_self_add⟩, by
    rintro (i | ⟨k, j⟩) (i' | ⟨k', j'⟩) e <;> replace e := congrArg Fin.val e
    · exact congrArg _ (inj (Nat.add_left_cancel e))
    · exact absurd e ((hidden_lt k' j'.2).trans_le le_self_add).ne'
    · exact absurd e ((hidden_lt k j.2).trans_le le_self_add).ne
    · obtain ⟨rfl, same⟩ := (hidden_inj j.2 j'.2).1 e
      rw [Fin.ext same]⟩

variable (F) in
/-- The places between the steps. -/
@[expose] def resting : Fin F.t ⊕ Fin F.r × Fin F.w ↪ Fin F.all :=
  F.placing (F.a + F.o + ·) (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) fun i => by unfold further; omega

@[simp] theorem resting_wire (i) : (F.resting (.inl i)).1 = F.wire i := rfl

@[simp] theorem resting_hidden (k j) : (F.resting (.inr (k, j))).1 = F.hidden k j := rfl

/-- The places during a call: the wires `l` lie on the port. -/
private def calling (len : l.length = F.a + F.o) : Fin F.t ⊕ Fin F.r × Fin F.w ↪ Fin F.all :=
  have inside {i} (hi : i ∈ l) : l.idxOf i < F.a + F.o := len ▸ List.idxOf_lt_length_of_mem hi
  F.placing (fun i => if i ∈ l then l.idxOf i else F.a + F.o + i)
    (fun i j e => by grind [List.idxOf_inj]) fun i => by grind [further]

private theorem calling_getElem {len : l.length = _} (nodup : l.Nodup) {q} (hq : q < l.length) :
    (calling len (.inl l[q])).1 = F.port q :=
  congrArg F.port ((ite_eq_left (List.getElem_mem hq)).trans (nodup.idxOf_getElem ..))

/-! ### The classical parts -/

variable (F)

/-- The gates of `plug`. -/
@[expose] def plugging (l : List ℕ) : Toff ℕ := swaps [] (l.zipIdx.map fun p => (F.wire p.1, F.port p.2))

/-- The conjunctions for the register `k` are computed. -/
@[expose] def testing (k : ℕ) : Toff ℕ := ([], F.conj 0) :: links (F.hidden k) F.conj (List.range F.w)

/-- The gates of an exchange of registers. -/
@[expose]
def swapping (c k k' : ℕ) : Toff ℕ := swaps [F.wire c] ((List.range F.w).map fun j => (F.hidden k' j, F.hidden k j))

variable {F}

private theorem fits_plugging (len : l.length = F.a + F.o) : ∀ g ∈ F.plugging (l.map (·.1)), g.Fits F.all := by
  simp only [plugging, swaps, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_map]
  intro p hp
  obtain ⟨i, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hp)
  have := List.snd_lt_of_mem_zipIdx hp
  simp only [List.length_map, RGate.Fits, RGate.Valid, wire, port, all, further] at *
  simp
  omega

private theorem fits_testing (k : Fin F.r) (t : Fin F.t) :
    ∀ g ∈ F.testing k, g.Fits F.all ∧ F.wire t ∉ g.1 ∧ g.2 ≠ F.wire t := by
  have := t.2
  simp only [testing, links, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range]
  refine ⟨?_, fun j hj => ?_⟩
  on_goal 2 => have := hidden_lt k hj
  all_goals
    simp only [RGate.Fits, RGate.Valid, conj, wire, port, all, further] at *
    simp
    omega

private theorem fits_swapping (c : Fin F.t) (ne : k ≠ k') : ∀ g ∈ F.swapping c k k', g.Fits F.all := by
  simp only [swapping, swaps, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  intro j hj
  have := hidden_lt k hj
  have := hidden_lt k' hj
  have := mt (hidden_inj hj hj).1 fun e => ne e.1
  have := c.2
  simp only [RGate.Fits, RGate.Valid, wire, port, all, further] at *
  simp
  omega

private theorem run_plugging (len : l.length = F.a + F.o) (nodup : l.Nodup) (p) :
    (F.plugging (l.map (·.1))).run (rest F.resting p).getLsbD = (rest (calling len) p).getLsbD := by
  have pairs : ((l.map (·.1)).zipIdx.map fun p => (F.wire p.1, F.port p.2)) =
      (l.map Sum.inl).map fun i => ((F.resting i).1, (calling len i).1) :=
    List.ext_getElem (by simp) fun q hq _ => by simp [calling_getElem nodup]
  rw [plugging, pairs]
  refine run_moves (nodup.map Sum.inl_injective) ?_ (List.forall_mem_map.2 fun i hi j e => ?_) p
  · rintro (i | _) hi
    exacts [Fin.ext (congrArg F.port (ite_eq_right fun mem => hi (List.mem_map_of_mem mem))), rfl]
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hi
    replace e := (congrArg Fin.val e).trans (calling_getElem nodup hq)
    obtain i | ⟨k, j⟩ := j
    · simp only [resting_wire, wire, port] at e
      omega
    · exact absurd e ((hidden_lt k j.2).trans_le le_self_add).ne

private theorem run_testing (k : Fin F.r) (t : Fin F.t) (p) :
    Toff.run (F.testing k ++ ([F.conj F.w], F.wire t) :: (F.testing k).reverse) (rest F.resting p).getLsbD =
      (rest F.resting (if p.2 k = 0 then p.1 ^^^ .twoPow _ t else p.1, p.2)).getLsbD := by
  have apart (k : Fin F.r) i (hi : i < F.w) j : F.hidden k i ≠ F.conj j := by
    have := hidden_lt k hi
    unfold conj wire port
    omega
  have conj_zero j : (rest F.resting p).getLsbD (F.conj j) = false := getLsbD_rest_off <| by
    rintro (i | ⟨k, i⟩)
    exacts [by simp only [resting_wire, conj, wire, port]; omega, apart k i i.2 j]
  have inj : F.conj.Injective := fun i j e => by unfold conj wire port at e; omega
  have register i (hi : i < F.w) : (rest F.resting p).getLsbD (F.hidden k i) = (p.2 k).getLsbD i :=
    (getLsbD_rest_place (.inr (k, ⟨i, hi⟩))).trans (BitVec.getLsbD_eq_getElem hi).symm
  have value : (F.testing k).run (rest F.resting p).getLsbD (F.conj F.w) = decide (p.2 k = 0) := by
    refine (run_links inj (apart k) (by simp [RGate.act, conj_zero]) fun j pos _ => ?_).trans (decide_eq_decide.2 ?_)
    · simp [RGate.act, inj.eq_iff, pos.ne', conj_zero]
    · simp +contextual [RGate.act, apart, register, BitVec.eq_of_getLsbD_eq_iff]
  rw [run_conj (fun g hg => (fits_testing k t g hg).1.1) fun g hg => (fits_testing k t g hg).2, value,
    ← resting_wire]
  refine eq_getLsbD_rest (fun i => ?_) fun x hx => (Function.update_of_ne (hx _).symm ..).trans (getLsbD_rest_off hx)
  simp only [Function.update_apply, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, getLsbD_rest_place]
  obtain i | i := i <;> by_cases h : p.2 k = 0#F.w <;> simp +contextual [bit, h]
  grind

private theorem run_swapping (c : Fin F.t) (ne : k ≠ k') (p) : (F.swapping c k k').run (rest F.resting p).getLsbD =
    (rest F.resting (p.1, if p.1[c] then p.2 ∘ Equiv.swap k k' else p.2)).getLsbD := by
  have nodup : (((List.range F.w).map fun j => (F.hidden k' j, F.hidden k j)).flatMap fun p => [p.1, p.2]).Nodup := by
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j hj => by simp [hidden_inj (List.mem_range.1 hj) (List.mem_range.1 hj), ne.symm],
      List.nodup_range.imp_of_mem fun {i j} hi hj e => ?_⟩
    simp [Function.onFun, hidden_inj (List.mem_range.1 hj) (List.mem_range.1 hi), e.symm]
  have apart (l : Fin F.r) j (hj : j ∈ List.range F.w) i : F.hidden l j ≠ F.wire i :=
    ((hidden_lt l (List.mem_range.1 hj)).trans_le le_self_add).ne
  have run (j : Fin F.w) := run_swaps (cs := [F.wire c]) (y := (rest F.resting p).getLsbD) nodup
    (List.forall_mem_map.2 fun j hj => by simp [apart _ j hj]) _ (List.mem_map_of_mem (List.mem_range.2 j.2))
  simp only [List.all_cons, List.all_nil, Bool.and_true, ← resting_wire, ← resting_hidden, getLsbD_rest_place] at run
  refine eq_getLsbD_rest ?_ fun x hx => (run_swaps_of_ne (List.forall_mem_map.2 fun j hj => ?_)).trans
    (getLsbD_rest_off hx)
  · rintro (i | ⟨l, j⟩)
    · exact (run_swaps_of_ne (List.forall_mem_map.2 fun j hj => ⟨apart _ j hj i, apart _ j hj i⟩)).trans
        (getLsbD_rest_place _)
    by_cases e : l = k
    · exact e ▸ (run j).2.trans (by split <;> simp_all [bit])
    by_cases e' : l = k'
    · exact e' ▸ (run j).1.trans (by split <;> simp_all [bit])
    refine (run_swaps_of_ne (List.forall_mem_map.2 fun i hi => ?_)).trans ((getLsbD_rest_place _).trans ?_)
    · simp [hidden_inj (List.mem_range.1 hi) j.2, Ne.symm e, Ne.symm e']
    · split <;> simp [bit, Equiv.swap_apply_of_ne_of_ne e e']
  · exact ⟨hx (.inr (k', ⟨j, List.mem_range.1 hj⟩)), hx (.inr (k, ⟨j, List.mem_range.1 hj⟩))⟩

/-! ### The steps -/

variable (F)

/-- The qubits of the given circuit in a call on the register `k`. -/
@[expose] def placeAt (k : Fin F.r) : Fin (F.a + F.o + F.w) ↪ Fin F.all :=
  have low (q : Fin (F.a + F.o + F.w)) (h : ¬q < F.a + F.o) := hidden_lt k (show q - (F.a + F.o) < F.w by omega)
  ⟨fun q => ⟨F.place k q, by have := low q; unfold place port all further; split <;> omega⟩, fun p q e => by
    have := low p
    have := low q
    simp only [place, port, hidden, Fin.ext_iff] at *
    split at e <;> split at e <;> omega⟩

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G]

/-- The steps that stand for a step of the template. -/
@[expose] def steps (C : List (Placed (F.a + F.o + F.w) G)) : Template.Step F.t F.r G → Density.StepList F.all G
  | .gate g => copied false (.trans .inl F.resting) [g]
  | .call inv ins outs k => flips G _ (F.plugging ((ins ++ outs).map (·.1))) ++ copied inv (F.placeAt k) C ++
      flips G _ (F.plugging ((ins ++ outs).map (·.1))).reverse
  | .zero k t => flips G _ (F.testing k ++ ([F.conj F.w], F.wire t) :: (F.testing k).reverse)
  | .swap c k k' => flips G _ (F.swapping c k k')

variable {F} {C : List (Placed (F.a + F.o + F.w) G)} {s : Template.Step F.t F.r G}

private theorem fits_zero (k : Fin F.r) (t : Fin F.t) :
    ∀ g ∈ F.testing k ++ ([F.conj F.w], F.wire t) :: (F.testing k).reverse, g.Fits F.all := by
  refine List.forall_mem_append.2 ⟨fun g hg => (fits_testing k t g hg).1, List.forall_mem_cons.2
    ⟨?_, fun g hg => (fits_testing k t g (List.mem_reverse.1 hg)).1⟩⟩
  have := t.2
  simp only [RGate.Fits, RGate.Valid, conj, wire, port, all, further]
  simp
  omega

theorem lines_steps (code : F.code = flipCode G) (h : s.Formed F.a F.o) : (F.steps C s).map stepLine = F.piece C s := by
  have names : F.not₁ = (fun x => flipLine G ([], x)) ∧ F.cnot = (fun c x => flipLine G ([c], x)) ∧
      F.toffoli = fun c d x => flipLine G ([c, d], x) := by
    unfold not₁ cnot toffoli
    rw [code]
    exact ⟨rfl, rfl, rfl⟩
  cases s with
  | gate g => rfl
  | call inv ins outs k =>
    have fit := fits_plugging (List.length_append.trans (congrArg₂ _ h.1 h.2.1))
    have e : (F.plugging ((ins ++ outs).map (·.1))).map (flipLine G) = F.plug ((ins ++ outs).map (·.1)) := by
      simp only [plugging, plug, swaps, List.map_flatMap, List.flatMap_map, names]
      rfl
    simp only [steps, piece, parts]
    generalize (ins ++ outs).map (·.1) = l at fit e ⊢
    simp only [List.map_append, lines_flips (G := G) fit,
      lines_flips (G := G) fun g hg => fit g (List.mem_reverse.1 hg), List.map_reverse, e, lines_copied,
      long, List.append_nil]
    rfl
  | zero k t =>
    rw [steps, lines_flips (fits_zero k t)]
    simp only [testing, links, piece, parts, long, List.map_append, List.map_cons, List.reverse_cons, List.map_flatMap,
      List.reverse_flatMap, Function.comp_def, List.append_assoc]
    unfold link
    simp only [names]
    rfl
  | swap c k k' =>
    rw [steps, lines_flips (fits_swapping c h)]
    simp only [swapping, swaps, piece, parts, long, List.map_flatMap, List.flatMap_map, List.append_nil]
    unfold exchange
    simp only [names]
    rfl

/-- During a call the qubits of the given circuit are the places of the wires `l` and of the register. -/
private theorem ofFn_placeAt (len : l.length = F.a + F.o) (nodup : l.Nodup) (k : Fin F.r) :
    .ofFn (F.placeAt k) = l.map (calling len ∘ .inl) ++ List.ofFn fun i => calling len (.inr (k, i)) := by
  refine List.ext_getElem (by simp [len]) fun q h _ => Fin.ext ?_
  rw [List.getElem_ofFn, List.getElem_append]
  split
  next lt =>
    rw [List.length_map] at lt
    rw [List.getElem_map]
    exact (ite_eq_left (lt.trans_eq len)).trans (calling_getElem nodup lt).symm
  next ge =>
    simp only [List.length_map, len, List.getElem_ofFn] at ge ⊢
    exact ite_eq_right ge

/-- The steps act on the basis states between the steps as the step of the template does. -/
private theorem actedBy_steps [Gates.Lawful G] {l : List (Placed (F.a + F.o + F.w) G ⊕ _)} :
    let D : Common.QuantumCircuit G := ⟨F.a, F.o, F.w, l⟩
    D.WellFormed → s.Formed F.a F.o → s.ActedBy D F.resting (F.steps D.gates s) := by
  intro D hD h
  cases s with
  | gate g =>
    refine ⟨pure_copied _ _ _, ?_⟩
    rw [steps, matrix_copied, Bool.cond_false, circuitOperator, circuitOperator, Matrix.one_mul]
    exact Template.embeds_rest_gate g
  | call inv ins outs k =>
    have len : (ins ++ outs).length = F.a + F.o := List.length_append.trans (congrArg₂ _ h.1 h.2.1)
    have fit := fits_plugging len
    have plug := matrix_flips (G := G) fit (run_plugging len h.2.2)
    have unplug := matrix_flips (G := G) (fun g hg => fit g (List.mem_reverse.1 hg)) fun p =>
      run_plugging len h.2.2 p ▸ Toff.WF.run_reverse_run fun g hg => (fit g hg).1
    refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨pure_flips, pure_copied _ _ _⟩, pure_flips⟩, ?_⟩
    rw [Ket.Embeds, Ket.Intertwines, steps, StepList.matrix_append, StepList.matrix_append, Matrix.mul_assoc,
      Matrix.mul_assoc, plug, matrix_copied,
      (Template.embeds_rest_call (G := G) hD inv k h.1 h.2.1 (ofFn_placeAt len h.2.2 k)).eq, ← Matrix.mul_assoc, unplug]
  | zero k t => exact ⟨pure_flips, (matrix_flips (fits_zero k t) (run_testing k t)).trans (funMatrix_mul ..).symm⟩
  | swap c k k' =>
    exact ⟨pure_flips, (matrix_flips (fits_swapping c h) (run_swapping c h)).trans (funMatrix_mul ..).symm⟩

end Frame

/-! ## The routine -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G] (T : Template G) (D : Common.QuantumCircuit G)

/-- The template with copies of the gates of `D`, as a circuit on copies of the advice. -/
@[expose] def routine : Routine D.otherQubits G where
  copyCount := T.registerCount
  zeroQubits := (frame T D).further
  circuit := T.steps.flatMap ((frame T D).steps D.gates)
  out := List.ofFn ((frame T D).resting ∘ .inl)

theorem k_routine : (routine T D).copyCount = T.registerCount := rfl
theorem b_routine : (routine T D).zeroQubits = (frame T D).further := rfl
theorem length_out : (routine T D).out.length = T.qubits := List.length_ofFn

variable {T D}

theorem lines_circuit (hT : T.WellFormed D.inputQubits D.outputQubits) :
    (routine T D).circuit.map stepLine = T.steps.flatMap ((frame T D).piece D.gates) :=
  List.map_flatMap.trans (List.flatMap_congr fun s hs => (frame T D).lines_steps rfl (hT s hs))

theorem lines_routine (hT : T.WellFormed D.inputQubits D.outputQubits) : (routine T D).lines = lines T D := by
  rw [Routine.lines, lines_circuit hT]
  refine congrArg (fun l => _ :: l ++ _) (List.ext_getElem (by simp [routine, frame]) fun i _ _ => ?_)
  simp only [routine, List.getElem_map, List.getElem_range]
  exact congrArg (fun x : Fin _ => [5, 0, x.1]) (List.getElem_ofFn _)

/-! ## Lengths and numbers -/

section
omit [Gates.Matrices G] [Letters G]

private theorem length_piece {F : Frame} {n : ℕ} (C : List (Placed n G)) {s : Template.Step F.t F.r G}
    (h : s.Formed F.a F.o) : (F.piece C s).length ≤ match s with
      | .gate _ => 1
      | .call .. => 6 * (F.a + F.o) + C.length
      | _ => 6 * F.w + 3 := by
  cases s with
  | call inv =>
    cases inv <;> simp [Frame.piece, Frame.parts, Frame.long, Frame.plug, List.length_flatMap, h.1, h.2.1] <;> omega
  | _ => simp [Frame.piece, Frame.parts, Frame.long, Frame.link, Frame.exchange, List.length_flatMap] <;> omega

variable {x ω : ℕ} (narrow : Narrow G x) (wide : x < ω)
include narrow wide

theorem fit_stepLine {N : ℕ} (small : N + 6 ≤ 2 ^ (64 * ω)) (s : Step N G) :
    (stepLine s).length ≤ 5 + x ∧ ∀ y ∈ stepLine s, y < 2 ^ (64 * ω) := by
  have gate (inv) (g : Placed N G) :
      (gateLine inv Fin.val g).length ≤ 5 + x ∧ ∀ y ∈ gateLine inv Fin.val g, y < 2 ^ (64 * ω) := by
    obtain ⟨arity, number⟩ := narrow g.gate
    simp only [gateLine, List.forall_mem_cons, List.forall_mem_ofFn_iff, List.length_cons, List.length_ofFn]
    exact ⟨by omega, by cases inv <;> simp <;> omega, number.trans_le (Nat.pow_le_pow_right two_pos (by omega)),
      fun j => (g.qubit j).2.trans_le (le_of_add_le_left small)⟩
  cases s with
  | measure i =>
    have := i.2
    simp [stepLine]
    omega
  | _ => exact gate _ _

/-- The lines of a routine fit into records. -/
theorem fit_lines {a : ℕ} (R : Routine a G) (small : a * R.copyCount + R.zeroQubits + R.copyCount + 6 ≤ 2 ^ (64 * ω)) :
    Fit (5 + x) ω R.lines := by
  simp only [Fit, Routine.lines, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  exact ⟨⟨by simp; omega, fun i _ => by have := i.2; simp; omega⟩, fun s _ => fit_stepLine narrow wide (by omega) s⟩

end

theorem length_circuit_le (hT : T.WellFormed D.inputQubits D.outputQubits) : (routine T D).circuit.length ≤
    T.steps.length + T.others * (6 * (D.inputQubits + D.outputQubits + D.otherQubits) + 2) +
      T.calls * D.gates.length := by
  rw [← List.length_map stepLine, lines_circuit hT, Template.others, Template.calls]
  unfold Template.WellFormed at hT
  generalize T.steps = l at hT
  induction l with
  | nil => simp
  | cons s l ih =>
    replace ih := ih fun s hs => hT s (.tail _ hs)
    refine List.length_append.trans_le ((Nat.add_le_add (length_piece _ (hT s (.head _))) ih).trans ?_)
    cases s <;> simp [frame, List.countP_cons, isOther, Nat.add_mul] <;> omega

/-- The size is linear in the size of the template and in that of the circuit. -/
theorem size_routine_le (hT : T.WellFormed D.inputQubits D.outputQubits) :
    (routine T D).size ≤ 10 * (T.size + 1) * (D.size + 1) := by
  have steps := length_circuit_le hT
  have gates : D.gates.length ≤ D.steps.length := List.length_filterMap_le ..
  rw [Routine.size, length_out]
  change D.otherQubits * T.registerCount + (frame T D).further + _ + _ ≤ _
  grw [steps, T.calls_le_others, T.others_le, gates]
  simp only [Frame.further, frame, Template.size, Common.QuantumCircuit.size]
  generalize T.steps.length = n, D.steps.length = g
  have registers :
      D.otherQubits * T.registerCount ≤ T.registerCount * (D.inputQubits + D.outputQubits + D.otherQubits + g + 1) :=
        mul_comm D.otherQubits _ ▸ Nat.mul_le_mul_left _ (by omega)
  have wires : T.qubits ≤ T.qubits * (D.inputQubits + D.outputQubits + D.otherQubits + g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have steps : n + n * (6 * (D.inputQubits + D.outputQubits + D.otherQubits) + 2) + n * g ≤
      n * (6 * (D.inputQubits + D.outputQubits + D.otherQubits + g + 1)) :=
    calc _ = n * (1 + (6 * (D.inputQubits + D.outputQubits + D.otherQubits) + 2) + g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  ring_nf at *
  omega

/-! ## Outcomes -/

/-- The routine has the outcomes of the template. -/
theorem prob_routine [Gates.Lawful G] (hD : D.WellFormed) (hT : T.WellFormed D.inputQubits D.outputQubits) (σ : D.State)
    (y : BitVec T.qubits) :
    (routine T D).prob σ.1 (· = List.ofFn fun i : Fin T.qubits => y[i]) = T.probWithState D σ y := by
  have steps : List.Forall₂ (Template.Step.ActedBy D (frame T D).resting) T.steps
      (T.steps.map ((frame T D).steps D.gates)) := List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun s hs => (frame T D).actedBy_steps hD (hT s hs))
  simpa only [Common.QuantumCircuit.padded_self] using! Template.prob_of_actedBy σ.2 le_rfl (b := (frame T D).further)
    (fun _ _ _ => rfl) steps y

/-! ## The copies -/

/-- The lines around the copies of a circuit with registers of the lengths `a`, `o`, `w`. -/
@[expose] def around (a o w : ℕ) {t r : ℕ} : Template.Step t r G → List (List ℕ) × List (List ℕ)
  | .gate _ => ([], [])
  | s@(.call ..) => (((Frame.mk a o w r t (flipCode G)).parts s).1.1, ((Frame.mk a o w r t (flipCode G)).parts s).2.2)
  | s => ((Frame.mk a o w r t (flipCode G)).piece (n := 0) [] s, [])

theorem copies_routine [Gates.Lawful G] (hD : D.WellFormed) (hT : T.WellFormed D.inputQubits D.outputQubits) :
    Copies T D (around D.inputQubits D.outputQubits D.otherQubits) (routine T D) := by
  refine ⟨rfl, rfl, List.map_ofFn, (lines_circuit hT).trans (List.flatMap_congr fun s _ => ?_), prob_routine hD hT⟩
  cases s with
  | call => simp only [around, Frame.piece, Frame.parts, Frame.long, List.append_nil]; rfl
  | _ => simp [around, Frame.piece, Frame.parts, Frame.long, frame, Frame.wire, Frame.port]

private theorem begins_around (a o w : ℕ) {t r : ℕ} (s : Template.Step t r G) :
    ∀ v ∈ (around a o w s).1 ++ (around a o w s).2, ∃ n, [1, flipCode G n] <+: v := by
  have flip (n) (l : List ℕ) : ∃ m, [1, flipCode G m] <+: 1 :: flipCode G n :: l := ⟨n, l, rfl⟩
  cases s <;> simp only [around, Frame.piece, Frame.parts, Frame.long, Frame.plug, Frame.link, Frame.exchange,
    Frame.not₁, Frame.cnot, Frame.toffoli, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap,
    List.mem_reverse, List.not_mem_nil, flip, implies_true, and_self, false_imp_iff]

private theorem length_around {a o : ℕ} (w : ℕ) {t r : ℕ} {s : Template.Step t r G}
    (wf : (Template.mk t r [(1, [s])]).WellFormed a o) :
    ((around a o w s).1 ++ (around a o w s).2).length ≤ 6 * (a + o + w + 1) := by
  have ports := wf s (by simp [Template.steps])
  cases s <;> simp [around, Frame.piece, Frame.parts, Frame.long, Frame.plug, Frame.link, Frame.exchange,
    List.length_flatMap, Template.Step.Formed] at ports ⊢ <;> omega

variable (G) in
/-- The lines around the copies are NOT, CNOT and Toffoli gates, and they serve for every circuit and template. -/
@[expose] def glue [Gates.Lawful G] : Glue G where
  lines := around
  flips a o w _ _ s v hv := by
    obtain ⟨n, begins⟩ := begins_around a o w s v hv
    obtain ⟨arity, -, matrix⟩ := is_flipLetter (G := G) n
    exact ⟨flipGate n, flipGate_mem n, flipLetter G n, ⟨arity, matrix⟩, begins⟩
  linear _ _ w _ _ _ wf := by exact length_around w wf
  sound D T hD hT := ⟨routine T D, copies_routine hD hT⟩

/-! ## Listings -/

section
omit [Gates.Matrices G] [Letters G]
variable {ρ ω a W : ℕ} {σ : Crypto.QState a}

/-- Two lines at the beginning of a record: one begins with the other. -/
private theorem prefix_or_prefix {r : List Word} {v v' : List ℕ} (h : numbers ω v <+: r) (h' : numbers ω v' <+: r)
    (small : ∀ x ∈ v, x < 2 ^ (64 * ω)) (small' : ∀ x ∈ v', x < 2 ^ (64 * ω)) : v <+: v' ∨ v' <+: v := by
  simp only [numbers_eq] at h h'
  induction v generalizing v' r with
  | nil => exact .inl List.nil_prefix
  | cons x v ih =>
    obtain _ | ⟨x', v'⟩ := v'
    · exact .inr List.nil_prefix
    obtain ⟨s, rfl⟩ := h
    obtain ⟨s', e⟩ := h'
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨first, rest⟩ := List.append_inj e (by simp)
    obtain rfl : x' = x := by
      simpa [Nat.mod_eq_of_lt (small x (.head _)), Nat.mod_eq_of_lt (small' x' (.head _))] using
        congrArg natOfWords (List.ofFn_injective first)
    simpa using ih (fun y hy => small y (.tail _ hy)) (fun y hy => small' y (.tail _ hy)) ⟨s, rfl⟩ ⟨s', rest⟩

private theorem length_le {ws l} (pos : 0 < ρ * ω) (h : Lists ρ ω ws l) : l.length ≤ ws.length := by
  induction h <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- The first record is skipped, or it begins with the first line. -/
private theorem lists_record {r ws : List Word} {l} (pos : 0 < ρ * ω) (len : r.length = ρ * ω)
    (h : Lists ρ ω (r ++ ws) l) : numbers ω [0] <+: r ∧ Lists ρ ω ws l ∨
      ∃ v l', l = v :: l' ∧ numbers ω v <+: r ∧ (∀ x ∈ v, x < 2 ^ (64 * ω)) ∧ Lists ρ ω ws l' := by
  generalize e : r ++ ws = u at h
  cases h with
  | nil => exact absurd len (by rw [(List.append_eq_nil_iff.1 e).1]; exact pos.ne)
  | skip len' pre rest =>
    obtain ⟨rfl, rfl⟩ := List.append_inj e (len.trans len'.symm)
    exact .inl ⟨pre, rest⟩
  | line len' pre small rest =>
    obtain ⟨rfl, rfl⟩ := List.append_inj e (len.trans len'.symm)
    exact .inr ⟨_, _, rfl, pre, small, rest⟩

/-- Lines that do not begin with zero, and none of which begins with another, are determined by the words. -/
private theorem lists_unique {P : List ℕ → Prop} (pos : 0 < ρ * ω) (zero : ∀ v, P v → ¬(v <+: [0] ∨ [0] <+: v))
    (free : ∀ v v', P v → P v' → v <+: v' → v = v') {ws l l'} (h : Lists ρ ω ws l) (h' : Lists ρ ω ws l')
    (hl : ∀ v ∈ l, P v) (hl' : ∀ v ∈ l', P v) : l = l' := by
  induction h generalizing l' with
  | nil => exact (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (length_le pos h'))).symm
  | skip len pre _ ih =>
    obtain ⟨-, rest⟩ | ⟨_, _, rfl, pre', small, -⟩ := lists_record pos len h'
    exacts [ih rest hl hl', (zero _ (hl' _ (.head _)) (prefix_or_prefix pre' pre small (by simp))).elim]
  | line len pre small _ ih =>
    have p := hl _ (.head _)
    obtain ⟨pre', -⟩ | ⟨_, _, rfl, pre', small', rest⟩ := lists_record pos len h'
    · exact (zero _ p (prefix_or_prefix pre pre' small (by simp))).elim
    have p' := hl' _ (.head _)
    rw [ih rest (fun v hv => hl v (.tail _ hv)) fun v hv => hl' v (.tail _ hv),
      (prefix_or_prefix pre pre' small small').elim (free _ _ p p') fun h => (free _ _ p' p h).symm]

variable (G) in
/-- The line begins with `x`, `y` and has the length that belongs to them. -/
private def Shaped (v : List ℕ) : Prop := ∃ x y u, v = x :: y :: u ∧ x ≠ 0 ∧ x < 6 ∧
  if x ≤ 2 then ∃ g : G, y = gateNumber g ∧ u.length = Gates.arity g else u.length = if x = 4 then 2 else 1

private theorem shape_lines (R : Routine a G) : ∀ v ∈ R.lines, Shaped G v := by
  simp only [Routine.lines, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨⟨_, _, _, rfl, by decide, by decide, rfl⟩, fun _ _ => ⟨_, _, _, rfl, by decide, by decide, rfl⟩⟩,
    fun s _ => ?_⟩
  rcases s with g | g | _ <;> refine ⟨_, _, _, rfl, by decide, by decide, ?_⟩
  exacts [⟨_, rfl, List.length_ofFn⟩, ⟨_, rfl, List.length_ofFn⟩, rfl]

private theorem pos_of_lists {ws} {R : Routine a G} (h : Lists ρ ω ws R.lines) : 0 < ρ * ω := by
  generalize e : R.lines = l at h
  induction h with
  | nil => cases e
  | skip _ _ _ ih => exact ih e
  | line len pre small =>
    obtain ⟨rfl, -⟩ := List.cons.inj e
    have four := small 4 (.head _)
    have := pre.length_le
    simp [numbers_eq] at this
    rcases ω with _ | ω
    · simp at four
    · omega

/-- The answer has room for the outcomes. -/
theorem length_out_le {qs : List (BitVec W)} {R : Routine a G} (h : IsListing ρ ω qs R) : R.out.length ≤ W := by
  obtain _ | _ := qs
  exacts [h.elim, h.2.2.2.2]

/-- A query that lists some lines of a circuit is not continued. -/
theorem not_continued {q : BitVec W} {l} {R : Routine a G} (pos : 0 < ω) (h : Lists ρ ω (toWords q) l)
    (sub : l ⊆ R.lines) : ¬continued q := by
  have first {x v r ws} (pre : numbers ω (x :: v) <+: r) (small : x < 6) : (r ++ ws).head? ≠ some 6 := by
    obtain ⟨_, rfl⟩ := pre
    obtain ⟨ω, rfl⟩ : ∃ k, ω = k + 1 := ⟨_, (Nat.sub_add_cancel pos).symm⟩
    interval_cases x <;> simp [numbers_eq, List.ofFn_succ, wordsOfNat, wordBits]
  rw [continued, beq_iff_eq]
  generalize toWords q = ws at h
  cases h with
  | nil => nofun
  | skip _ zero => exact first zero (by decide)
  | line _ pre =>
    obtain ⟨x, _, _, rfl, -, small, -⟩ := shape_lines R _ (sub (.head _))
    exact first pre small

/-- CONSISTENCY of `IsListing`: one query lists a circuit if its words list the lines and the qubits have room. -/
theorem isListing_single {q : BitVec W} {R : Routine a G} :
    IsListing ρ ω [q] R ↔ Lists ρ ω (toWords q) R.lines ∧ a * R.copyCount + R.zeroQubits ≤ words W := by
  refine ⟨fun h => ⟨h.2.2.1, h.2.2.2.1.trans_eq (mul_one _)⟩, fun ⟨lists, room⟩ =>
    ⟨not_continued (Nat.pos_of_mul_pos_left (pos_of_lists lists)) lists fun _ => id, nofun, lists,
      room.trans_eq (mul_one _).symm, ?_⟩⟩
  have := length_le (pos_of_lists lists) lists
  simp only [Routine.lines, List.length_append, List.length_cons, List.length_map, length_toWords, words, wordBits]
    at this
  omega

/-- After complete listings, the parts that wait are those of the listing at hand. -/
theorem waiting_append {q : BitVec W} {sent rest : List (BitVec W × BitVec W)} {R : Routine a G}
    (h : IsListing ρ ω (q :: sent.map (·.1)) R) (closed : ∀ e ∈ rest.head?, ¬continued e.1) :
    waiting (sent ++ rest) = sent.map (·.1) := by
  rw [waiting, List.map_append, List.takeWhile_append_of_pos h.2.1]
  obtain _ | ⟨e, _⟩ := rest
  · simp
  · simp [closed e rfl]

variable [Enc.Injective G]

omit [Gates G] in
theorem gateNumber_injective : (gateNumber (G := G)).Injective := fun g g' e => by
  have prefixed {u v : List Bool} (le : u.length ≤ v.length) (e : u.foldr Nat.bit 0 = v.foldr Nat.bit 0) : u <+: v :=
    List.prefix_iff_getElem.2 ⟨le, fun i hi => by
      simpa [List.testBit_foldr_bit, hi, hi.trans_le le] using congrArg (·.testBit i) e⟩
  obtain le | le := le_total (bitsOf g).length (bitsOf g').length
  exacts [eq_of_bitsOf_prefix (prefixed le e) List.prefix_rfl, eq_of_bitsOf_prefix List.prefix_rfl (prefixed le e.symm)]

private theorem stepLine_injective {N : ℕ} : (stepLine (G := G) (n := N)).Injective := by
  have gate {inv inv'} {g g' : Placed N G} (e : gateLine inv Fin.val g = gateLine inv' Fin.val g') : g = g' := by
    obtain ⟨γ, q, _⟩ := g
    obtain ⟨γ', q', _⟩ := g'
    obtain ⟨-, name, qubits⟩ : _ ∧ gateNumber γ = gateNumber γ' ∧ List.ofFn _ = List.ofFn _ := by
      simpa only [gateLine, List.cons.injEq] using e
    obtain rfl := gateNumber_injective name
    obtain rfl : q = q' := Fin.val_injective.comp_left (List.ofFn_injective qubits)
    rfl
  rintro (g | g | i) (g' | g' | i') e
  any_goals cases (List.cons.inj e).1
  exacts [congrArg _ (gate e), congrArg _ (gate e), congrArg _ (Fin.ext (by simpa [stepLine] using e))]

private theorem lines_injective : (Routine.lines (G := G) (a := a)).Injective := by
  rintro ⟨k, b, C, out⟩ ⟨k', b', C', out'⟩ e
  obtain ⟨head, e⟩ := List.cons.inj e
  obtain ⟨rfl, rfl⟩ : k = k' ∧ b = b' := by simpa using head
  have five (s : Step (a * k + b) G) : (stepLine s).head? ≠ some 5 := by cases s <;> simp [stepLine, gateLine]
  have outs := congrArg (List.filter (·.head? = some 5)) e
  have steps := congrArg (List.filter (·.head? ≠ some 5)) e
  simp [List.filter_map, Function.comp_def, five] at outs steps
  rw [List.map_injective_iff.2 stepLine_injective steps,
    List.map_injective_iff.2 (fun i j e => Fin.ext (by simpa using e)) outs]

/-- Queries list at most one routine. -/
theorem isListing_unique {qs : List (BitVec W)} {R R' : Routine a G} (h : IsListing ρ ω qs R)
    (h' : IsListing ρ ω qs R') : R = R' := by
  obtain _ | _ := qs
  · exact h.elim
  replace h := h.2.2.1
  refine lines_injective (lists_unique (pos_of_lists h) ?_ ?_ h h'.2.2.1 (shape_lines R) (shape_lines R'))
  · rintro _ ⟨x, y, u, rfl, ne, -⟩
    simp [ne, ne.symm]
  · rintro _ _ ⟨x, y, u, rfl, -, -, len⟩ ⟨x', y', u', rfl, -, -, len'⟩ pre
    obtain ⟨rfl, rfl, -⟩ : x = x' ∧ y = y' ∧ _ := by simpa only [List.cons_prefix_cons] using pre
    refine pre.eq_of_length (congrArg (· + 2) ?_)
    split at len
    · obtain ⟨g', e, len'⟩ := (ite_eq_left ‹_›).mp len'
      obtain ⟨g, e', len⟩ := len
      rw [len, len', gateNumber_injective (e'.symm.trans e)]
    · exact len.trans ((ite_eq_right ‹_›).mp len').symm

/-- There is an oracle that runs circuits. -/
theorem exists_runsListed [Gates.Matrices G] [Gates.Lawful G] (h : IsState σ) (ρ ω W : ℕ) :
    ∃ K : AnswerLaw W, RunsListed G ρ ω σ K := by
  classical
  refine ⟨fun t q => if h : ∃ R : Routine a G, IsListing ρ ω (q :: waiting t.base.log) R then
    (h.choose.law σ).map (word W) else .pure 0, fun t q R hR y len => ?_⟩
  have same {y'} (len' : y'.length = R.out.length) :
      (y <+: List.ofFn fun i : Fin W => (word W y').getLsbD i) ↔ y' = y := by
    have pre : y' <+: List.ofFn fun i : Fin W => (word W y').getLsbD i :=
      List.prefix_iff_getElem.2 ⟨by simpa [len'] using length_out_le hR, fun i hi => by simp [word, hi]⟩
    have eq := len'.trans len.symm
    exact ⟨fun h => (List.prefix_of_prefix_length_le pre h eq.le).eq_of_length eq, fun e => e ▸ pre⟩
  dsimp only
  rw [dite_eq_left ⟨R, hR⟩, isListing_unique (Exists.choose_spec ⟨R, hR⟩) hR, PMF.toOuterMeasure_map_apply,
    ← R.law_apply h, ← PMF.toOuterMeasure_apply_singleton]
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (Set.ext fun y' => and_congr_left fun mem => same ?_)
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
  exact List.length_ofFn

end

/-- The outcomes of a template have a law. -/
theorem law_routine_mem [Gates.Lawful G] (hD : D.WellFormed) (σ : D.State) (T : Template G) :
    ((routine T D).law σ.1).map some ∈ D.specWithState σ G T :=
  fun hT y => (lab_apply _ σ.2 _).trans (congrArg _ (prob_routine hD hT σ y))

end QL.Expand
