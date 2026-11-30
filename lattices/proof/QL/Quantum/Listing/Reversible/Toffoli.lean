/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Finite
public import QL.Circuit.Compile.Basic
public import QL.Quantum.Listing.Reversible.Flips
import QL.Comb.List.Blocks
import QL.Poly.Given.Held

/-! # Reversible computation by NOT, controlled-NOT and Toffoli gates (the method of Bennett)

The gates of a Boolean circuit are evaluated into ancilla wires, the outputs are added to the output wires, and the
evaluation is undone. With the circuit `compile` this carries out the gate `Gate.xor` of the library's circuits (P01
Fact A.10 (a)). -/

public section

namespace QL

variable {ι κ : Type}

namespace Toff

/-- The controls that express that a wire of a Boolean circuit is one; `T` holds the values of the gates. -/
@[expose] def ctl (ins T : List ι) : Circuit.Wire → Option (List ι)
  | .input i => ins[i]?.map ([·])
  | .gate j => T[j]?.map ([·])
  | .const b => bif b then some [] else none

/-- The value of `w` is added to `t` if all of `pre` are one. -/
@[expose]
def add (ins T pre : List ι) (w : Circuit.Wire) (t : ι) : Toff ι := (ctl ins T w).toList.map fun cs => (pre ++ cs, t)

/-- A NAND gate with the operands `w`: the first operand is copied to `s`, the value is added to `t`. -/
@[expose] def nand (ins T : List ι) (w : List Circuit.Wire) (s t : ι) : Toff ι :=
  add ins T [] (w.getD 0 (.const false)) s ++ add ins T [s] (w.getD 1 (.const false)) t ++ [([], t)]

/-- The gates in turn, each with its two ancillas. -/
@[expose] def eval (ins : List ι) (Z : List ((BinaryGate × List Circuit.Wire) × ι × ι)) : Toff ι :=
  Z.zipIdx.flatMap fun p => nand ins ((Z.take p.2).map (·.2.2)) p.1.1.2 p.1.2.1 p.1.2.2

/-- The ancillas are handed out to the gates. -/
@[expose] def share (C : BoolCircuit) (A : List ι) : List ((BinaryGate × List Circuit.Wire) × ι × ι) :=
  C.gates.zip ((A.take C.gates.length).zip (A.drop C.gates.length))

/-- `outs := outs ⊕ C ins` for a NAND circuit `C`, with the ancillas `A`. -/
@[expose] def circuit (C : BoolCircuit) (ins outs A : List ι) : Toff ι :=
  eval ins (share C A) ++ (C.outputs.zip outs).flatMap (fun p => add ins ((share C A).map (·.2.2)) [] p.1 p.2) ++
    (eval ins (share C A)).reverse

variable {ins outs T pre A : List ι} {w : Circuit.Wire} {t : ι} {g : RGate ι}
  {Z : List ((BinaryGate × List Circuit.Wire) × ι × ι)} {C : BoolCircuit} {y : ι → Bool}

private theorem mem_add (h : g ∈ add ins T pre w t) :
    g.2 = t ∧ (g.1 = pre ∨ ∃ c, (c ∈ ins ∨ c ∈ T) ∧ g.1 = pre ++ [c]) := by
  obtain ⟨cs, h', rfl⟩ := List.mem_map.1 h
  rcases w with i | i | _ | _ <;> simp [ctl] at h' <;> grind [List.mem_of_getElem?]

private theorem length_add : (add ins T pre w t).length ≤ 1 := by
  rw [add, List.length_map]; cases ctl ins T w <;> simp

private theorem eval_concat (z) : eval ins (Z ++ [z]) = eval ins Z ++ nand ins (Z.map (·.2.2)) z.1.2 z.2.1 z.2.2 := by
  simp only [eval, List.zipIdx_append, List.flatMap_append, List.zipIdx_singleton, List.flatMap_singleton, zero_add,
    List.take_left]
  refine congrArg (· ++ _) (List.flatMap_congr fun p hp => ?_)
  rw [List.take_append_of_le_length (List.snd_lt_of_mem_zipIdx hp).le]

private theorem mem_eval (h : g ∈ eval ins Z) :
    g.2 ∈ Z.map (·.2.1) ++ Z.map (·.2.2) ∧ (∀ c ∈ g.1, c ∈ ins ∨ c ∈ Z.map (·.2.1) ++ Z.map (·.2.2)) ∧
      g.1.length ≤ 2 := by
  induction Z using List.reverseRecOn with
  | nil => cases h
  | append_singleton Z z ih =>
    simp only [eval_concat, nand, List.mem_append, List.map_append] at *
    rcases h with h | (h | h) | h
    · grind
    · have := mem_add h; grind
    · have := mem_add h; grind
    · grind

private theorem wf_eval (h : (Z.map (·.2.1) ++ Z.map (·.2.2)).Nodup)
    (h' : ins.Disjoint (Z.map (·.2.1) ++ Z.map (·.2.2))) :
    (eval ins Z).WF := by
  induction Z using List.reverseRecOn with
  | nil => nofun
  | append_singleton Z z ih =>
    intro g hg
    simp only [eval_concat, nand, List.mem_append, List.map_append, List.nodup_append, List.disjoint_left,
      RGate.Valid] at *
    rcases hg with hg | (hg | hg) | hg
    · exact ih (by grind) (by grind) g hg
    · have := mem_add hg; grind
    · have := mem_add hg; grind
    · grind

private theorem length_eval : (eval ins Z).length ≤ 3 * Z.length := by
  refine (List.length_flatMap_le_mul (k := 3) fun _ _ => ?_).trans_eq (by simp [mul_comm])
  simp only [nand, List.length_append, List.length_singleton]
  grw [length_add, length_add]

private theorem share_sublist : ((share C A).map (·.2.1) ++ (share C A).map (·.2.2)).Sublist A := by
  have fst {α β : Type} (u : List α) (v : List β) : ((u.zip v).map (·.1)).Sublist u := by
    induction u generalizing v <;> cases v <;> simp [*]
  have snd {α β : Type} (u : List α) (v : List β) : ((u.zip v).map (·.2)).Sublist v := by
    induction u generalizing v <;> cases v <;> simp [*]
  conv_rhs => rw [← A.take_append_drop C.gates.length]
  exact .append (by simpa [share, Function.comp_def] using ((snd C.gates _).map Prod.fst).trans (fst ..))
    (by simpa [share, Function.comp_def] using ((snd C.gates _).map Prod.snd).trans (snd ..))

private theorem mem_copy {ws : List Circuit.Wire} (h : g ∈ (ws.zip outs).flatMap fun p => add ins T [] p.1 p.2) :
    g.2 ∈ outs ∧ (g.1 = [] ∨ ∃ c, (c ∈ ins ∨ c ∈ T) ∧ g.1 = [c]) := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  exact ⟨(mem_add h).1 ▸ (List.of_mem_zip hp).2, (mem_add h).2⟩

theorem mem_circuit (h : g ∈ circuit C ins outs A) : (g.2 ∈ outs ∨ g.2 ∈ A) ∧ ∀ c ∈ g.1, c ∈ ins ∨ c ∈ A := by
  have sub := (share_sublist (C := C) (A := A)).subset
  simp only [circuit, List.mem_append, List.mem_reverse] at h
  rcases h with (h | h) | h
  · have := mem_eval h; grind
  · have := mem_copy h; grind
  · have := mem_eval h; grind

theorem controls_circuit (h : g ∈ circuit C ins outs A) : g.1.length ≤ 2 := by
  simp only [circuit, List.mem_append, List.mem_reverse] at h
  rcases h with (h | h) | h
  exacts [(mem_eval h).2.2, by have := mem_copy h; grind, (mem_eval h).2.2]

theorem wf_circuit (hA : A.Nodup) (hi : ins.Disjoint A) (ho : outs.Disjoint A) (h : ins.Disjoint outs) :
    (circuit C ins outs A).WF := by
  have sub := share_sublist (C := C) (A := A)
  have E := wf_eval (hA.sublist sub) fun _ h h' => hi h (sub.subset h')
  intro g hg
  simp only [circuit, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact E g hg
  · have := mem_copy hg
    have := sub.subset
    grind [List.disjoint_left, RGate.Valid]
  · exact E g hg

theorem length_circuit : (circuit C ins outs A).length ≤ 6 * C.gates.length + outs.length := by
  have : (eval ins (share C A)).length ≤ 3 * C.gates.length := length_eval.trans (by simp [share])
  have {ws : List Circuit.Wire} : ((ws.zip outs).flatMap fun p => add ins ((share C A).map (·.2.2)) [] p.1 p.2).length ≤
      outs.length := (List.length_flatMap_le_mul fun _ _ => length_add).trans (by simp)
  have := this (ws := C.outputs)
  simp only [circuit, List.length_append, List.length_reverse]; omega

/-- The evaluation of a NAND gate ends with a NOT gate. -/
theorem exists_not_mem (pos : 0 < C.gates.length) (len : 2 * C.gates.length ≤ A.length) :
    ∃ t, ([], t) ∈ circuit C ins outs A := by
  have : share C A ≠ [] := List.length_pos_iff.1 (by simp [share]; omega)
  obtain ⟨Z, z, eq⟩ := (List.eq_nil_or_concat' (share C A)).resolve_left this
  exact ⟨z.2.2, by simp [circuit, eq, eval_concat, nand]⟩

private theorem add_on (e : ι → κ) : (add ins T pre w t).on e = add (ins.map e) (T.map e) (pre.map e) w (e t) := by
  rcases w with i | i | _ | _ <;> simp [add, on, ctl, Function.comp_def, Option.toList_map]

theorem circuit_on (e : ι → κ) : (circuit C ins outs A).on e = circuit C (ins.map e) (outs.map e) (A.map e) := by
  have sh : share C (A.map e) = (share C A).map (Prod.map id (Prod.map e e)) := by
    rw [share, ← List.map_take, ← List.map_drop, List.zip_map, List.zip_map_right, share]
  have ev (Z : List ((BinaryGate × List Circuit.Wire) × ι × ι)) :
      (eval ins Z).on e = eval (ins.map e) (Z.map (Prod.map id (Prod.map e e))) := by
    induction Z using List.reverseRecOn with
    | nil => rfl
    | append_singleton Z z ih =>
      simp only [eval_concat, List.map_append, List.map_singleton, nand, ← ih, on_append, add_on]
      simp [on, Function.comp_def]
  have rev (l : Toff ι) : on l.reverse e = (l.on e).reverse := List.map_reverse
  simp only [circuit, on_append, rev, ev, sh, List.zip_map_right, List.flatMap_map]
  congr 2
  rw [on, List.map_flatMap]
  exact List.flatMap_congr fun p _ => add_on e |>.trans (by simp [Function.comp_def])

variable [DecidableEq ι]

private theorem map_update {u : List ι} (h : t ∉ u) (b) : u.map (Function.update y t b) = u.map y :=
  List.map_congr_left fun _ hc => Function.update_of_ne (ne_of_mem_of_not_mem hc h) ..

private theorem run_add : run (add ins T pre w t) y =
    Function.update y t (y t ^^ (pre.all y && w.value id (ins.map y) (T.map y))) := by
  rcases w with i | i | _ | _
  · cases h : ins[i]? <;> simp [add, ctl, RGate.act, Circuit.Wire.value, h]
  · cases h : T[i]? <;> simp [add, ctl, RGate.act, Circuit.Wire.value, h]
  all_goals simp [add, ctl, RGate.act, Circuit.Wire.value]

/-- The second ancilla of each gate gets the value of the gate. -/
private theorem run_eval (h : (Z.map (·.2.1) ++ Z.map (·.2.2)).Nodup)
    (h' : ins.Disjoint (Z.map (·.2.1) ++ Z.map (·.2.2))) (hZ : ∀ z ∈ Z, z.1.1 = .nand)
    (hy : ∀ a ∈ Z.map (·.2.1) ++ Z.map (·.2.2), y a = false) (n o) :
    (Z.map (·.2.2)).map (run (eval ins Z) y) =
      Circuit.values ⟨n, Z.map Prod.fst, o⟩ (Circuit.binary false BinaryGate.value) id (ins.map y) := by
  induction Z using List.reverseRecOn with
  | nil => rfl
  | append_singleton Z z ih =>
    simp only [List.map_append, List.map_singleton, List.nodup_append, List.disjoint_left, List.mem_append,
      List.mem_singleton] at h h' hZ hy ih
    have ih := ih (by grind) (by grind) (by grind) (by grind)
    have un {j} (hj : j ∉ Z.map (·.2.1) ++ Z.map (·.2.2)) : run (eval ins Z) y j = y j :=
      run_of_ne fun g hg => ne_of_mem_of_not_mem (mem_eval hg).1 hj
    have hi : ins.map (run (eval ins Z) y) = ins.map y := List.map_congr_left fun j hj => un (by grind)
    have hs : run (eval ins Z) y z.2.1 = false := (un (by grind)).trans (by grind)
    have ht : run (eval ins Z) y z.2.2 = false := (un (by grind)).trans (by grind)
    have no_input : z.2.1 ∉ ins := by grind
    have new_first : z.2.1 ∉ Z.map (·.2.2) := by grind
    have new_second : z.2.2 ∉ Z.map (·.2.2) := by grind
    have apart : z.2.2 ≠ z.2.1 := by grind
    have val (x v) (u : List Circuit.Wire) (k) : (u.map (Circuit.Wire.value id x v)).getD k false =
        (u.getD k (.const false)).value id x v := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases u[k]? <;> rfl
    rw [eval_concat, run_append, nand, run_append, run_append, run_add, run_add, Circuit.values,
      List.map_append (f := Prod.fst), List.foldl_append]
    generalize run (eval ins Z) y = u at *
    simp only [run, RGate.act, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton,
      map_update no_input, map_update new_first, map_update new_second, Circuit.binary, val, hZ z (.inr rfl), hi, ih,
      Circuit.values]
    simp only [hs, ht, apart, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, List.all_cons,
      List.all_nil]
    generalize Circuit.Wire.value _ _ _ _ = p, Circuit.Wire.value _ _ _ (List.getD _ 1 _) = q
    cases p <;> cases q <;> rfl

/-- The values of the wires `ws` are added to the output wires. -/
private theorem run_copy {ws : List Circuit.Wire} (h : outs.Nodup) (hi : ins.Disjoint outs) (hT : T.Disjoint outs) (j) :
    run ((ws.zip outs).flatMap fun p => add ins T [] p.1 p.2) y j =
      (y j ^^ (decide (j ∈ outs) && (ws.map (Circuit.Wire.value id (ins.map y) (T.map y))).getD (outs.idxOf j)
        false)) := by
  induction outs generalizing ws y with
  | nil => simp [run]
  | cons o outs ih => cases ws with
    | nil => simp [run]
    | cons w ws =>
      simp only [List.disjoint_cons_right, List.nodup_cons] at h hi hT
      rw [List.zip_cons_cons, List.flatMap_cons, run_append, run_add, ih h.2 hi.2 hT.2, map_update hi.1,
        map_update hT.1]
      by_cases e : j = o
      · simp [e, h.1]
      · simp [e, Ne.symm e]

/-- The values are computed, copied and uncomputed: only the output wires change. -/
private theorem run_uncomputed (hA : A.Nodup) (hi : ins.Disjoint A) (ho : outs.Disjoint A) (h : ins.Disjoint outs)
    (h' : outs.Nodup) (j) : run (circuit C ins outs A) y j = (y j ^^ (decide (j ∈ outs) &&
      (C.outputs.map
        (Circuit.Wire.value id (ins.map y) (((share C A).map (·.2.2)).map (run (eval ins (share C A)) y)))).getD
        (outs.idxOf j) false)) := by
  have sub := share_sublist (C := C) (A := A)
  have un {j} (hj : j ∉ A) (y) : run (eval ins (share C A)) y j = y j :=
    run_of_ne fun g hg => ne_of_mem_of_not_mem (sub.subset (mem_eval hg).1) hj
  have hT : ((share C A).map (·.2.2)).Disjoint outs := fun _ h h' => ho h' (sub.subset (List.mem_append_right _ h))
  rw [circuit, run_append, run_append]
  by_cases hj : j ∈ outs
  · rw [run_of_ne fun g hg => ne_of_mem_of_not_mem (sub.subset (mem_eval (List.mem_reverse.1 hg)).1) (ho hj),
      run_copy h' h hT, un (ho hj), List.map_congr_left fun c hc => un (hi hc) y]
  · rw [run_congr (S := (· ∉ outs)) (y' := run (eval ins (share C A)) y) (fun g hg c hc => ?_) (fun c hc => ?_) j hj,
      (wf_eval (hA.sublist sub) fun _ h h' => hi h (sub.subset h')).run_reverse_run]
    · simp [hj]
    · exact ((mem_eval (List.mem_reverse.1 hg)).2.1 c hc).elim (h ·) fun a b => ho b (sub.subset a)
    · simp [run_copy h' h hT, hc]

/-- If the ancillas hold zero, the output of the circuit is added to the output wires. -/
theorem run_circuit (hC : C.IsNand) (len : 2 * C.gates.length ≤ A.length) (hA : A.Nodup) (hi : ins.Disjoint A)
    (ho : outs.Disjoint A) (h : ins.Disjoint outs) (h' : outs.Nodup) (hy : ∀ a ∈ A, y a = false) (j) :
    run (circuit C ins outs A) y j =
      (y j ^^ (decide (j ∈ outs) && (C.eval (ins.map y)).getD (outs.idxOf j) false)) := by
  have sub := share_sublist (C := C) (A := A)
  rw [run_uncomputed hA hi ho h h', run_eval (hA.sublist sub) (fun _ h h' => hi h (sub.subset h'))
    (fun z hz => hC _ (List.of_mem_zip hz).1) (fun a ha => hy a (sub.subset ha)) C.inputs C.outputs, share,
    List.map_fst_zip (by simp; omega)]
  rfl

end Toff

/-- A gate names at most three wires. -/
theorem Toff.leafCount_circuit_le {ι : Type} [Enc ι] {C : BoolCircuit} {ins outs A : List ι} {k : ℕ}
    (h : ∀ w, w ∈ ins ∨ w ∈ outs ∨ w ∈ A → leafCount w ≤ k) :
    leafCount (circuit C ins outs A) ≤ (6 * C.gates.length + outs.length) * (3 * k + 1) + 1 := by
  refine (leafCount_le_mul (k := 3 * k + 1) fun g hg => ?_).trans (by gcongr; exact length_circuit)
  obtain ⟨target, controls⟩ := mem_circuit hg
  have := (leafCount_le_mul fun c hc => h c ((controls c hc).imp_right .inr)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right k (controls_circuit hg)) 1)
  exact (Nat.add_le_add this (h _ (.inr target))).trans (by omega)

/-- At most one gate adds the value of a wire. -/
private theorem Toff.leafCount_add_le {ι : Type} [Enc ι] {ins T pre : List ι} {w : Circuit.Wire} {t : ι} :
    leafCount (add ins T pre w t) ≤ leafCount pre + leafCount ins + leafCount T + leafCount t + 1 := by
  refine (leafCount_le_mul (k := leafCount pre + leafCount ins + leafCount T + leafCount t) fun g hg => ?_).trans
    (Nat.add_le_add_right ((Nat.mul_le_mul_right _ length_add).trans_eq (one_mul _)) 1)
  obtain ⟨target, controls⟩ := mem_add hg
  suffices leafCount g.1 ≤ leafCount pre + leafCount ins + leafCount T from
      Nat.add_le_add this (congrArg leafCount target).le
  obtain same | ⟨c, hc, more⟩ := controls
  · rw [same]; omega
  · have : leafCount c ≤ leafCount ins + leafCount T :=
      hc.elim (fun h => (leafCount_le_of_mem h).trans (by omega)) fun h => (leafCount_le_of_mem h).trans (by omega)
    simp only [more, leafCount_list, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this ⊢
    omega

namespace Poly

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {ins outs T pre A : ∀ i, List (ι i)}

private theorem toff_add {w : Γ.ι → Circuit.Wire} {t : ∀ i, ι i} (hi : Poly Γ ins) (hT : Poly Γ T) (hp : Poly Γ pre)
    (hw : Poly Γ w) (ht : Poly Γ t) : Poly Γ fun i => Toff.add (ins i) (T i) (pre i) (w i) (t i) := by
  have view : Poly Γ fun i =>
      (match w i with | .input i => .inl i | .gate j => .inr (.inl j) | .const b => .inr (.inr b) :
      ℕ ⊕ ℕ ⊕ Bool) := hw
  have : Poly Γ fun i => Sum.elim (fun k : ℕ => (ins i)[k]?.map ([·])) (Sum.elim (fun k : ℕ => (T i)[k]?.map ([·]))
      fun b => bif b then .some [] else .none)
      (match w i with | .input i => .inl i | .gate j => .inr (.inl j) | .const b => .inr (.inr b) : ℕ ⊕ ℕ ⊕ Bool) := by
        poly
  have : Poly Γ fun i => Toff.ctl (ins i) (T i) (w i) := this.congr fun i => by cases w i <;> rfl
  have size := (((hp.leafCount.add hi.leafCount).add hT.leafCount).add ht.leafCount).add (.const 1)
  exact resize (by poly [Toff.add]) (size.of_le fun _ => Toff.leafCount_add_le)

attribute [local poly] toff_add

private theorem toff_eval {Z : ∀ i, List ((BinaryGate × List Circuit.Wire) × ι i × ι i)} (hi : Poly Γ ins)
    (hZ : Poly Γ Z) :
    Poly Γ fun i => Toff.eval (ins i) (Z i) := by
  have members : Small Γ _ fun i p => p ∈ (Z i).zipIdx :=
    ((Small.mem hZ).prod (.nat_le hZ.list_length)).mono fun _ _ hp =>
      ⟨List.fst_mem_of_mem_zipIdx hp, by simpa using (List.snd_lt_of_mem_zipIdx hp).le⟩
  refine ((hZ.list_zipIdx (const 0)).list_map_small (f := fun i p =>
    Toff.nand (ins i) (((Z i).take p.2).map (·.2.2)) p.1.1.2 p.1.2.1 p.1.2.2)
      ((PBd.length hZ).of_le fun _ => List.length_zipIdx.le) members (by poly [Toff.nand])).list_flatten.congr
    fun _ => List.flatMap_def.symm

@[poly] theorem toff_circuit {C : Γ.ι → BoolCircuit} (hC : Poly Γ C) (hi : Poly Γ ins) (ho : Poly Γ outs)
    (hA : Poly Γ A) :
    Poly Γ fun i => Toff.circuit (C i) (ins i) (outs i) (A i) := by
  have hg : Poly Γ fun i => (C i).gates := PolyT.hd (PolyT.tl hC)
  have ho' : Poly Γ fun i => (C i).outputs := PolyT.tl (PolyT.tl hC)
  have shared : Poly Γ fun i => Toff.share (C i) (A i) := by poly [Toff.share]
  have evaluation := toff_eval hi shared
  poly [Toff.circuit]

end Poly

/-! ## The gate `xor` -/

attribute [local irreducible] compile

/-- P02 (Reversible computation); P03 (Reversible computation), for the program `c` with the time `fuel`: the numbers of
gates and of ancillas `A` are polynomial, and the circuit maps `|x⟩|y⟩|0⟩` to `|x⟩|y ⊕ v⟩|0⟩`, as the gate `xor` does.
The trusted statements are `Common.ReversibleCircuit` and `P02.reversible_computation`. -/
theorem Toff.reversible_computation (c : BinaryTree) (fuel : ℕ) (ins outs A : List ι) :
    let C := compile c fuel ins.length outs.length
    let size := 2 ^ 27 * (c.size + fuel + ins.length + outs.length + 2) ^ 3
    (circuit C ins outs A).length ≤ size ∧ 3 * (2 * C.card) ≤ size ∧
      ∀ [Phase] [DecidableEq ι], (Gate.xor c fuel ins outs).WF → 2 * C.card ≤ A.length → A.Nodup → ins.Disjoint A →
        outs.Disjoint A → (circuit C ins outs A).WF ∧ ∀ y : ι → Bool, (∀ a ∈ A, y a = false) →
          run (circuit C ins outs A) y = Gate.flip c fuel ins outs y := by
  intro C size
  have nands : C.card ≤ _ := card_compile_le c fuel ins.length outs.length
  have copies := Nat.le_self_pow three_ne_zero (c.size + fuel + ins.length + outs.length + 2)
  have gates : (circuit C ins outs A).length ≤ 6 * C.card + outs.length := length_circuit
  refine ⟨by omega, by omega, fun wf len hA hi ho => ⟨wf_circuit hA hi ho wf.2, fun y hy => funext fun j => ?_⟩⟩
  rw [run_circuit (compile_isNand _ _ _ _) len hA hi ho wf.2 wf.1 hy, eval_compile _ _ _ (List.length_map _), Gate.flip]
  by_cases hj : j ∈ outs <;> simp [hj, List.idxOf_lt_length_of_mem]

/-- The gates that carry out `xor c fuel ins outs` with the ancillas `a 0, a 1, …` -/
@[expose] def xorGates (a : ℕ → ι) (c : BinaryTree) (fuel : ℕ) (ins outs : List ι) : Toff ι :=
  .circuit (compile c fuel ins.length outs.length) ins outs
    ((List.range (2 * (compile c fuel ins.length outs.length).card)).map a)

@[poly] theorem Poly.xorGates {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {a : ∀ i, ℕ → ι i} {c : Γ.ι → BinaryTree}
    {fuel : Γ.ι → ℕ} {ins outs : ∀ i, List (ι i)} (ha : Poly (Γ.all fun _ => ℕ) fun p => a p.1 p.2.1) (hc : Poly Γ c)
    (hf : PolyU Γ fuel) (hi : Poly Γ ins) (ho : Poly Γ outs) :
    Poly Γ fun i => xorGates (a i) (c i) (fuel i) (ins i) (outs i) := by
  have circuit := Poly.compile hc hf hi.un_length ho.un_length
  have gates : Poly Γ fun i => (QL.compile (c i) (fuel i) (ins i).length (outs i).length).gates :=
    PolyT.hd (PolyT.tl circuit)
  have card : PBd Γ fun i => (QL.compile (c i) (fuel i) (ins i).length (outs i).length).card :=
    (PBd.size_compile (c := c) hc.2 hf.bd (.length hi) (.length ho)).of_le fun i => by rw [(compile_has ..).size]; omega
  have count : PolyU Γ fun i => 2 * (QL.compile (c i) (fuel i) (ins i).length (outs i).length).card :=
    (const (UnaryNumber.mk 2)).un_mul
      (gates.un_length.resize ((card.add (.const 1)).of_le fun _ => (BinaryTree.size_ofUnary _).le))
  obtain ⟨m, hm, short⟩ := ha.extMono (P' := fun i k => k ≤ 2 ^ (2 * (QL.compile (c i) (fuel i)
    (ins i).length (outs i).length).card).size) (fun _ _ _ => trivial) |>.leafCount.of_ext (.nat_le_two_pow count.bd.lg)
  have ancilla i k (hk : k < 2 * (QL.compile (c i) (fuel i) (ins i).length (outs i).length).card) :
      QL.leafCount (a i k) ≤ m i := short i k (hk.trans (Nat.lt_size_self _)).le
  have ancillas := map_range count ((ha.feed (f := a) Ctx.Le.refl.ext var.un_n.toPoly fun _ => trivial).resize
    (hm.weaken.of_le fun p => ancilla _ _ p.2.2))
  refine (toff_circuit circuit hi ho ancillas).resize ((((((PBd.const 6).mul card).add (.length ho)).mul
    (((PBd.const 3).mul ((hi.leafCount.add ho.leafCount).add hm)).add (.const 1))).add (.const 1)).of_le
      fun i => Toff.leafCount_circuit_le ?_)
  rintro w (h | h | h)
  · exact (leafCount_le_of_mem h).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · exact (leafCount_le_of_mem h).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact (ancilla i k (List.mem_range.1 hk)).trans (Nat.le_add_left ..)

variable {a : ℕ → ι} {c : BinaryTree} {fuel B : ℕ} {ins outs : List ι}

private theorem card_le (h : (Gate.xor c fuel ins outs).Within B) :
    (compile c fuel ins.length outs.length).card ≤ 2 ^ 28 * (B + 1) ^ 3 := by
  obtain ⟨hc, hf, hi, ho⟩ := h
  calc _ = ((2 * c.size + 1 + ins.length + fuel + outs.length) * 79) ^ 3 * 3 := card_compile ..
    _ ≤ (5 * (B + 1) * 79) ^ 3 * 3 := by gcongr; omega
    _ = 3 * 395 ^ 3 * (B + 1) ^ 3 := by ring
    _ ≤ 2 ^ 28 * (B + 1) ^ 3 := by gcongr; norm_num

theorem two_mul_card_compile_le (h : (Gate.xor c fuel ins outs).Within B) :
    2 * (compile c fuel ins.length outs.length).card ≤ ancBound B := by
  have := card_le h
  rw [ancBound]
  omega

theorem Toff.length_compile_le (h : (Gate.xor c fuel ins outs).Within B) (A : List ι) :
    (circuit (compile c fuel ins.length outs.length) ins outs A).length ≤ gateBound B := by
  have ⟨_, _, _, few⟩ := h
  have outs_le : outs.length ≤ (B + 1) ^ 3 := few.trans ((Nat.le_succ B).trans (Nat.le_self_pow three_ne_zero _))
  calc _ ≤ 6 * (compile c fuel ins.length outs.length).card + outs.length := length_circuit
    _ ≤ 6 * (2 ^ 28 * (B + 1) ^ 3) + (B + 1) ^ 3 := by gcongr; exact card_le h
    _ ≤ gateBound B := by rw [gateBound]; omega

theorem length_xorGates_le (h : (Gate.xor c fuel ins outs).Within B) :
    (xorGates a c fuel ins outs).length ≤ gateBound B :=
  Toff.length_compile_le h _

private theorem mem_ancillas (h : (Gate.xor c fuel ins outs).Within B) {w : ι}
    (hw : w ∈ (List.range (2 * (compile c fuel ins.length outs.length).card)).map a) : ∃ j < ancBound B, a j = w := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
  exact ⟨j, (List.mem_range.1 hj).trans_le (two_mul_card_compile_le h), rfl⟩

/-- Only the output wires and the ancillas are written. -/
theorem target_xorGates (h : (Gate.xor c fuel ins outs).Within B) {g : RGate ι} (hg : g ∈ xorGates a c fuel ins outs) :
    g.2 ∈ outs ∨ ∃ j < ancBound B, a j = g.2 :=
  (Toff.mem_circuit hg).1.imp_right (mem_ancillas h)

/-- The gate `xor` is carried out by NOT, controlled-NOT and Toffoli gates with ancillas that hold zero. -/
theorem xorGates_spec [Phase] [DecidableEq ι] (wf : (Gate.xor c fuel ins outs).WF)
    (h : (Gate.xor c fuel ins outs).Within B)
    (spare : FreeAnc B a fun w => w ∈ ins ∨ w ∈ outs) : (xorGates a c fuel ins outs).WF ∧
      ∀ x : ι → Bool, (∀ j < ancBound B, x (a j) = false) →
        (xorGates a c fuel ins outs).run x = Gate.flip c fuel ins outs x := by
  have few := two_mul_card_compile_le h
  let A := (List.range (2 * (compile c fuel ins.length outs.length).card)).map a
  have nodup : A.Nodup := List.nodup_range.map_on fun i hi j hj =>
    spare.inj i ((List.mem_range.1 hi).trans_le few) j ((List.mem_range.1 hj).trans_le few)
  have free {w} (hw : w ∈ ins ∨ w ∈ outs) : w ∉ A := fun anc => by
    obtain ⟨j, hj, rfl⟩ := mem_ancillas h anc
    exact spare.free j hj hw
  have not_ins : ins.Disjoint A := fun _ hw => free (.inl hw)
  have not_outs : outs.Disjoint A := fun _ hw => free (.inr hw)
  obtain ⟨-, -, computes⟩ := Toff.reversible_computation c fuel ins outs A
  obtain ⟨valid, run⟩ := computes wf (by simp [A]) nodup not_ins not_outs
  refine ⟨valid, fun x zero => run x fun w hw => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_ancillas h hw
  exact zero j hj

end QL
