/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Comb.List.Basic
public import QL.Quantum.Ops.Calls.Law

/-! # A chain of runs of a box as one circuit without measurements (proof of P02 Lemma 19.4)

Each run has a copy of the box and a result register. Its input is computed from the input wires and the earlier
result registers, the box is applied, and its output is copied to the result register. A classical computation writes
on scratch wires, its value is copied, and the scratch wires are cleared. -/

public section

namespace QL

/-- A classical reversible gate. -/
@[expose] def HGate.Classical {ι ρ : Type} : HGate ι ρ → Prop
  | .gate (.xor ..) | .ccx .. => True
  | _ => False

/-- The unit has `j` registers and applies the box (never its inverse) once to each of them, in their order; all other
gates are classical reversible gates. -/
structure HUnit.Chain {a' o' : ℕ} (T : HUnit a' o') (j : ℕ) : Prop where
  regs : T.r = j
  flags : T.gates.flags = .replicate j false
  order : T.gates.unroll.flatMap HGate.regs = .finRange T.r
  classical : T.gates.All fun g => g.Classical ∨ g.flag = some false ∧ !g.second

/-- A chain touches the registers through calls only. -/
theorem HUnit.Chain.plain [HMode] [Phase] {a o a' o' j : ℕ} {T : HUnit a' o'} (h : T.Chain j) (wf : T.WF a o) :
    T.WF (mode := .plain) a o := by
  refine .mk (mode := .plain) (fun b hb g hg => ?_) wf.reads
  have formed := wf.wf b hb g hg
  have kind := h.classical b hb g hg
  rcases g with (_ | _ | _) | ⟨_, _, _, _, _ | _⟩ | _ <;> first
    | exact formed | exact ⟨Bool.noConfusion, formed.2⟩ | simp
    [HGate.Classical, HGate.flag, HGate.second] at kind

/-- The answers to `n` runs; the input of a run depends on the earlier answers. -/
@[expose]
noncomputable def HBox.runs {a o : ℕ} (β : HBox a o) (nx : List (List Bool) → Fin a → Bool) : ℕ → PMF (List (List Bool))
  | 0 => .pure []
  | n + 1 => (β.runs nx n).bind fun u => (β.law (nx u)).map fun y => u ++ [.ofFn y]

theorem HBox.mem_runs {a o j : ℕ} {β : HBox a o} {nx u} (h : u ∈ (β.runs nx j).support) :
    u.length = j ∧ ∀ y ∈ u, y.length = o := by
  induction j generalizing u with
  | zero =>
    obtain rfl : u = [] := by simpa [HBox.runs] using h
    simp
  | succ j ih =>
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simpa [or_imp, forall_and, (ih hu).1] using (ih hu).2

/-- Controlled NOT gates from the wires `ins` to the wires `outs`. -/
@[expose]
def HGate.copy {ι ρ : Type} (ins outs : List ι) : List (HGate ι ρ) := (ins.zip outs).map fun p => .ccx [p.1] p.2

theorem HCirc.flips_copy [Phase] {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] {ins outs : List ι}
    (h : (Gate.xor .id 1 ins outs).WF) : (of (HGate.copy ins outs) : HCirc ι ρ).Flips (Gate.flip .id 1 ins outs) := by
  refine ⟨Gate.flip_flip h, fun β ψ p => ?_⟩
  have same (l : List Bool) : answer .id 1 l = l := Eval.id.answer_eq.trans (BinaryTree.unbits_bits l)
  obtain ⟨nodup, apart⟩ := h
  induction outs generalizing ins ψ with
  | nil =>
    rw [HGate.copy, List.zip_nil_right]
    exact congrArg (fun y => ψ (y, p.2)) (funext fun j => by simp [Gate.flip])
  | cons t outs ih =>
    rcases ins with _ | ⟨c, ins⟩
    · exact congrArg (fun y => ψ (y, p.2)) (funext fun j => by simp [Gate.flip, same])
    simp only [List.nodup_cons, List.disjoint_cons_left, List.disjoint_cons_right, List.mem_cons, not_or] at nodup apart
    rw [HGate.copy, List.zip_cons_cons, List.map_cons, act_of_cons]
    refine (ih _ nodup.2 apart.2.2).trans (congrArg (fun y => ψ (y, p.2)) (funext fun j => ?_))
    by_cases e : j = t
    · simp [Gate.flip, same, e, nodup.1, apart.2.1]
    · simp [Gate.flip, same, e, Ne.symm e]

namespace Hole.Chain

/-- The wires of one run: its input, its output, and the result register. -/
abbrev Blk (a o : ℕ) : Type := Fin a ⊕ Fin o ⊕ Fin o

variable {a o a' o' j ρ w m : ℕ} (a' o') (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w)

/-- The wire `k` of the run `l`. -/
@[expose] def wire (l : Fin j) (k : Blk a o) : Fin a' ⊕ Fin o' ⊕ Fin w := .inr (.inr (ν (.inl (l, k))))

/-- The scratch wire `k`. -/
@[expose] def scratch (k : Fin ρ) : Fin a' ⊕ Fin o' ⊕ Fin w := .inr (.inr (ν (.inr k)))

/-- The scratch wires follow each other, and so do the wires of the input and of the result of each run. -/
@[expose] def InRow : Prop := (∃ s, ∀ k : Fin ρ, (ν (.inr k)).1 = s + k) ∧ ∀ l,
  (∃ s, ∀ k : Fin a, (ν (.inl (l, .inl k))).1 = s + k) ∧ ∃ s, ∀ k : Fin o, (ν (.inl (l, .inr (.inr k)))).1 = s + k

/-- The input wires and the first `n` result registers. -/
@[expose] def ins (n : ℕ) : List (Fin a' ⊕ Fin o' ⊕ Fin w) :=
  .ofFn .inl ++ ((List.ofFn fun l => List.ofFn fun k => wire a' o' ν l (.inr (.inr k))).take n).flatten

/-- The program `c` reads the input and the first `n` result registers, and writes on the scratch wires. -/
abbrev compute (c : BinaryTree) (f n : ℕ) : Gate (Fin a' ⊕ Fin o' ⊕ Fin w) :=
  .xor c f (ins a' o' ν n) (.ofFn (scratch a' o' ν))

/-- Compute, copy to the wires `e k`, uncompute. -/
@[expose]
def block (c : BinaryTree) (f n : ℕ) (e : Fin m → Fin a' ⊕ Fin o' ⊕ Fin w) :
    List (HGate (Fin a' ⊕ Fin o' ⊕ Fin w) (Fin j)) :=
  [.gate (compute a' o' ν c f n)] ++ HGate.copy (.ofFn (scratch a' o' ν)) (.ofFn e) ++ [.gate (compute a' o' ν c f n)]

/-- The input of the run `l` is computed, the box is applied, and its output is copied. -/
@[expose] def link (c : BinaryTree) (f : ℕ) (l : Fin j) : List (HGate (Fin a' ⊕ Fin o' ⊕ Fin w) (Fin j)) :=
  block a' o' ν c f l (fun k => wire a' o' ν l (.inl k)) ++
    [.call false (.ofFn fun k => wire a' o' ν l (.inl k)) (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) l] ++
    HGate.copy (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) (.ofFn fun k => wire a' o' ν l (.inr (.inr k)))

/-- The programs `c l` compute the inputs of the runs, and `c j` computes the output. -/
@[expose, reducible] def unit (c : ℕ → BinaryTree) (f : ℕ) : HUnit a' o' :=
  ⟨w, j, .of ((List.finRange j).flatMap (fun l : Fin j => link a' o' ν (c l) f l) ++
    block a' o' ν (c j) f j fun k => .inr (.inl k))⟩

variable {a' o' ν} {c : ℕ → BinaryTree} {d : BinaryTree} {f n : ℕ} {l l' : Fin j} {e : Fin m → Fin a' ⊕ Fin o' ⊕ Fin w}

@[simp] theorem wire_inj {k k'} : wire a' o' ν l k = wire a' o' ν l' k' ↔ l = l' ∧ k = k' := by simp [wire]

@[simp] theorem wire_ne_inl {k i} : wire a' o' ν l k ≠ .inl i := nofun

@[simp] theorem wire_ne_out {k i} : wire a' o' ν l k ≠ .inr (.inl i) := nofun

@[simp] theorem scratch_ne_inl {k i} : scratch a' o' ν k ≠ .inl i := nofun

@[simp] theorem scratch_ne_out {k i} : scratch a' o' ν k ≠ .inr (.inl i) := nofun

@[simp] theorem scratch_ne_wire {k i} : scratch a' o' ν k ≠ wire a' o' ν l i := by simp [wire, scratch]

@[simp] theorem wire_ne_scratch {k i} : wire a' o' ν l i ≠ scratch a' o' ν k := scratch_ne_wire.symm

theorem inj_scratch : (scratch a' o' ν).Injective := fun _ _ => by simp [scratch]

theorem inj_wire : (wire a' o' ν l).Injective := fun _ _ e => (wire_inj.1 e).2

/-- A wire is an input wire, an output wire, a scratch wire, or one of a run. -/
theorem wire_cases (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w) (i : Fin a' ⊕ Fin o' ⊕ Fin w) :
    (∃ k, i = .inl k) ∨ (∃ k, i = .inr (.inl k)) ∨ (∃ k, i = scratch a' o' ν k) ∨ ∃ l k, i = wire a' o' ν l k := by
  rcases i with i | i | i
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  obtain ⟨⟨l, k⟩ | k, rfl⟩ := ν.surjective i
  exacts [.inr (.inr (.inr ⟨l, k, rfl⟩)), .inr (.inr (.inl ⟨k, rfl⟩))]

theorem mem_ins {i} (h : i ∈ ins a' o' ν n) :
    (∃ k, i = .inl k) ∨ ∃ l k, l.1 < n ∧ i = wire a' o' ν l (.inr (.inr k)) := by
  refine (List.mem_append.1 h).imp (fun h => (List.mem_ofFn.1 h).imp fun _ => .symm) fun h => ?_
  obtain ⟨u, hu, h⟩ := List.mem_flatten.1 h
  obtain ⟨l, hl, rfl⟩ := List.mem_take_iff_getElem.1 hu
  rw [List.getElem_ofFn] at h
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
  exact ⟨_, k, (lt_min_iff.1 hl).1, rfl⟩

/-- The wires `e k` can take the value of the computation after `n` runs. -/
structure Target (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w) (n : ℕ) (e : Fin m → Fin a' ⊕ Fin o' ⊕ Fin w) : Prop where
  inj : e.Injective
  unread k : e k ∉ ins a' o' ν n
  apart k k' : scratch a' o' ν k ≠ e k'

theorem target_query : Target ν l fun k => wire a' o' ν l (.inl k) :=
  ⟨inj_wire.comp Sum.inl_injective, fun _ h => by simpa using mem_ins h, by simp⟩

theorem target_out : Target (a' := a') ν n fun k : Fin o' => .inr (.inl k) :=
  ⟨Sum.inr_injective.comp Sum.inl_injective, fun _ h => by simpa [wire] using mem_ins h, by simp⟩

theorem wf_compute [Phase] : (compute a' o' ν d f n).WF := by
  refine ⟨List.nodup_ofFn.2 inj_scratch, fun i h h' => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h'
  simpa using mem_ins h

theorem Target.wf [Phase] (h : Target ν n e) : (Gate.xor .id 1 (.ofFn (scratch a' o' ν)) (.ofFn e)).WF :=
  ⟨List.nodup_ofFn.2 h.inj, by simpa [List.disjoint_left] using fun k k' => (h.apart k k').symm⟩

theorem wf_result [Phase] : (Gate.xor .id 1 (.ofFn fun k => wire a' o' ν l (.inr (.inl k)))
    (.ofFn fun k => wire a' o' ν l (.inr (.inr k)))).WF := by
  constructor <;> simp [List.nodup_ofFn, Function.Injective, List.disjoint_left]

theorem wf_call [HMode] [Phase] : (HGate.call false (.ofFn fun k => wire a' o' ν l (.inl k))
    (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) l).WF a o := by
  simp [HGate.WF, List.nodup_ofFn, Function.Injective, List.disjoint_left]

/-- A property of all gates of a copy. -/
private theorem all_copy {ι σ : Type} {ins outs : List ι} {P : HGate ι σ → Prop}
    (h : ∀ i ∈ ins, ∀ k ∈ outs, P (.ccx [i] k)) : ∀ g ∈ HGate.copy ins outs, P g :=
  List.forall_mem_map.2 fun _ mem => h _ (List.of_mem_zip mem).1 _ (List.of_mem_zip mem).2

private theorem all_block {P : HGate _ (Fin j) → Prop} (computes : P (.gate (compute a' o' ν d f n)))
    (copies : ∀ k k', P (.ccx [scratch a' o' ν k] (e k'))) : ∀ g ∈ block a' o' ν d f n e, P g := by
  have copy := all_copy (ins := .ofFn (scratch a' o' ν)) (outs := .ofFn e) (P := P) (by simpa)
  simpa [block, or_imp, forall_and, computes] using copy

private theorem all_link {P : HGate _ (Fin j) → Prop} (computes : P (.gate (compute a' o' ν d f l)))
    (query : ∀ k k', P (.ccx [scratch a' o' ν k] (wire a' o' ν l (.inl k'))))
    (call : P (.call false (.ofFn fun k => wire a' o' ν l (.inl k)) (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) l))
    (result : ∀ k k', P (.ccx [wire a' o' ν l (.inr (.inl k))] (wire a' o' ν l (.inr (.inr k'))))) :
    ∀ g ∈ link a' o' ν d f l, P g :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_block computes query, List.forall_mem_singleton.2 call⟩,
    all_copy (by simpa)⟩

theorem Target.wf_block [HMode] [Phase] (h : Target ν n e) : ∀ g ∈ block a' o' ν d f n e, g.WF a o :=
  all_block (wf_compute (d := d) (f := f)) fun k k' => by simpa [HGate.WF] using (h.apart k k').symm

theorem wf_link [HMode] [Phase] (l : Fin j) : ∀ g ∈ link a' o' ν d f l, g.WF a o :=
  all_link (wf_compute (d := d) (f := f)) (by simp [HGate.WF]) wf_call (by simp [HGate.WF])

private theorem all_unit {P} (links : ∀ l : Fin j, ∀ g ∈ link a' o' ν (c l) f l, P g)
    (last : ∀ g ∈ block a' o' ν (c j) f j fun k => .inr (.inl k), P g) : (unit a' o' ν c f).gates.All P :=
  HCirc.all_of.2 (List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun l _ => links l, last⟩)

theorem wf_unit [HMode] [Phase] : (unit a' o' ν c f).WF a o :=
  ⟨all_unit (fun _ => wf_link _) target_out.wf_block,
    all_unit (fun _ => by apply all_link <;> simp [HGate.targets, wire, scratch])
      (by apply all_block <;> simp [HGate.targets, scratch])⟩

theorem chain_unit : (unit a' o' ν c f).Chain j := by
  have none {α : Type} (l : List α) : l.flatMap (fun _ => ([] : List (Fin j))) = [] := by simp
  refine ⟨rfl, ?_, ?_, all_unit (fun _ => ?_) ?_⟩
  · simp [HCirc.flags, link, block, HGate.copy, List.filterMap_cons, HGate.flag, List.filterMap_flatMap,
      List.filterMap_map, Function.comp_def, ← List.map_eq_flatMap]
  · simp [link, block, HGate.copy, HGate.regs, List.flatMap_assoc, List.flatMap_map, none]
  · apply all_link <;> simp [HGate.flag, HGate.second, HGate.Classical]
  · apply all_block <;> simp [HGate.Classical]

/-- What the program writes on the scratch wires, given the input and the answers so far. -/
@[expose] def work (ρ : ℕ) (c : ℕ → BinaryTree) (f : ℕ) (x : Fin a' → Bool) (u : List (List Bool)) : Fin ρ → Bool :=
  fun k => (answer (c u.length) f (.ofFn x ++ u.flatten)).getD k false

/-- The first `n` of these bits. -/
@[expose] def value (n ρ : ℕ) (c : ℕ → BinaryTree) (f : ℕ) (x : Fin a' → Bool) (u : List (List Bool)) : Fin n → Bool :=
  fun k => (List.ofFn (work ρ c f x u)).getD k false

variable {β : HBox a o} {x : Fin a' → Bool} {u : List (List Bool)}

variable (ν d f n e) in
/-- The first bits that the program writes on the scratch wires are added to the wires `e k`. -/
private noncomputable def added (y : Fin a' ⊕ Fin o' ⊕ Fin w → Bool) : Fin a' ⊕ Fin o' ⊕ Fin w → Bool :=
  Function.extend e (fun k => y (e k) ^^
    (List.ofFn fun k : Fin ρ => (answer d f ((ins a' o' ν n).map y)).getD k false).getD k false) y

/-- Scratch wires that hold zero do so afterward. -/
private theorem Target.law_block [HMode] [Phase] (h : Target ν n e) {C : HCirc _ (Fin j)} (wf : C.WF a o) {y}
    {μ : PMF (List (List Bool))} {g : List (List Bool) → _} (law : C.law β y = μ.map g)
    (blank : ∀ u k, g u (scratch a' o' ν k) = false) :
    (C ++ .of (block a' o' ν d f n e)).law β y = μ.map fun u => added ν d f n e (g u) := by
  let copy : HCirc _ (Fin j) := .of (HGate.copy (.ofFn (scratch a' o' ν)) (.ofFn e))
  have wf₁ : (C ++ .small [compute a' o' ν d f n]).WF a o :=
    HCirc.all_append.2 ⟨wf, HCirc.WF.small (List.forall_mem_singleton.2 wf_compute)⟩
  have wf₂ : (C ++ .small [compute a' o' ν d f n] ++ copy).WF a o := HCirc.all_append.2
    ⟨wf₁, HCirc.all_of.2 fun g hg => h.wf_block (d := d) (f := f) g (by simp [block, hg])⟩
  have split : (C ++ .of (block a' o' ν d f n e)).unroll =
      (C ++ .small [compute a' o' ν d f n] ++ copy ++ .small [compute a' o' ν d f n]).unroll := by
    simp [block, copy, HCirc.small]
  rw [HCirc.law_congr split, (HCirc.flips_xor wf_compute).law_right wf₂, (HCirc.flips_copy h.wf).law_right wf₁,
    (HCirc.flips_xor wf_compute).law_right wf, law]
  simp only [PMF.map_comp]
  refine congrArg μ.map (funext fun u => ?_)
  let y₁ := Gate.flip d f (ins a' o' ν n) (.ofFn (scratch a' o' ν)) (g u)
  let y₂ := Gate.flip .id 1 (.ofFn (scratch a' o' ν)) (.ofFn e) y₁
  have unread : (ins a' o' ν n).map y₂ = (ins a' o' ν n).map (g u) := List.map_congr_left fun i hi => by
    have copied : ¬∃ k, e k = i := fun ⟨k, same⟩ => h.unread k (same ▸ hi)
    have computed : i ∉ List.ofFn (scratch a' o' ν) := (wf_compute (d := d) (f := f)).2 hi
    simp_all [y₂, y₁, Gate.flip]
  change Gate.flip _ _ _ _ y₂ = _
  rw [Gate.flip_ofFn inj_scratch, unread, added]
  funext i
  by_cases spare : ∃ k, scratch a' o' ν k = i
  · obtain ⟨k, rfl⟩ := spare
    simp [y₂, y₁, Gate.flip_ofFn inj_scratch, Gate.flip_ofFn h.inj, inj_scratch.extend_apply, (h.apart _ _).symm]
  by_cases hit : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := hit
    simp [y₂, y₁, Gate.flip_ofFn inj_scratch, Gate.flip_ofFn h.inj, inj_scratch.extend_apply, h.inj.extend_apply,
      h.apart, blank, Eval.id.answer_eq, Function.comp_def]
  · simp [y₂, y₁, Gate.flip_ofFn inj_scratch, Gate.flip_ofFn h.inj, spare, hit]

/-- The content of the wires of the run `l` after the runs that gave the answers `u`. -/
private def blk (ρ : ℕ) (c : ℕ → BinaryTree) (f : ℕ) (x : Fin a' → Bool) (u : List (List Bool)) (l : ℕ) : Blk a o → Bool
  | .inl k => decide (l < u.length) && value a ρ c f x (u.take l) k
  | .inr (.inl k) | .inr (.inr k) => (u.getD l []).getD k false

/-- The content of all wires after these runs. -/
private def laid (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w) (c : ℕ → BinaryTree) (f : ℕ) (x : Fin a' → Bool)
    (u : List (List Bool)) : Fin a' ⊕ Fin o' ⊕ Fin w → Bool :=
  Sum.elim x (Sum.elim (fun _ => false) fun i => (ν.symm i).elim (fun p => blk ρ c f x u p.1 p.2) fun _ => false)

@[simp] private theorem laid_scratch (k) : laid ν c f x u (scratch a' o' ν k) = false := by simp [laid, scratch]

@[simp] private theorem laid_wire (k) : laid ν c f x u (wire a' o' ν l k) = blk ρ c f x u l k := by simp [laid, wire]

private theorem laid_nil : laid (o' := o') ν c f x [] = Sum.elim x fun _ => false := by
  funext i
  rcases i with i | i | i
  iterate 2 rfl
  obtain ⟨⟨m, k | k | k⟩ | k, rfl⟩ := ν.surjective i <;> simp [laid, blk]

private theorem blk_concat_of_ne (ne : m ≠ u.length) (z) :
    blk (a := a) (o := o) ρ c f x (u ++ [z]) m = blk ρ c f x u m := by
  rcases ne.lt_or_gt with lt | lt <;> funext k <;> rcases k with k | k | k <;>
    simp [blk, List.take_append_of_le_length, lt, lt.le, lt.not_gt, lt.trans, lt.not_ge]

private theorem map_ins (hn : u.length ≤ j) (len : ∀ y ∈ u, y.length = o) :
    (ins a' o' ν u.length).map (laid ν c f x u) = .ofFn x ++ u.flatten := by
  simp only [ins, List.map_append, List.map_flatten, List.map_take, List.map_ofFn, Function.comp_def, laid_wire]
  refine congrArg₂ (· ++ List.flatten ·) rfl (List.ext_getElem (by simpa) fun l _ hl => ?_)
  exact List.ext_getElem (by simp [len _ (List.getElem_mem hl)]) fun k _ hk => by simp [blk, hl, hk]

/-- What the gates of the run `l` do to the bits on the wires. -/
private theorem link_laid (hl : u.length = l) (len : ∀ y ∈ u, y.length = o) {y}
    (hy : y = added ν (c l) f l (fun k => wire a' o' ν l (.inl k)) (laid ν c f x u)) :
    Gate.read a (.ofFn fun k => wire a' o' ν l (.inl k)) y = value a ρ c f x u ∧ ∀ z : Fin o → Bool,
      Gate.flip .id 1 (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) (.ofFn fun k => wire a' o' ν l (.inr (.inr k)))
        (Gate.put (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) z y) = laid ν c f x (u ++ [.ofFn z]) := by
  have query : Function.Injective fun k => wire a' o' ν l (.inl k) := inj_wire.comp Sum.inl_injective
  have out : Function.Injective fun k => wire a' o' ν l (.inr (.inl k)) :=
    inj_wire.comp (Sum.inr_injective.comp Sum.inl_injective)
  have res : Function.Injective fun k => wire a' o' ν l (.inr (.inr k)) :=
    inj_wire.comp (Sum.inr_injective.comp Sum.inr_injective)
  rw [added, ← hl, map_ins (hl.trans_le l.2.le) len] at hy
  subst hy
  refine ⟨funext fun k => by simp [Gate.read_ofFn, query.extend_apply, blk, hl, value, work],
    fun z => funext fun i => ?_⟩
  rw [Gate.flip_ofFn res, Gate.put_ofFn out]
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i
  iterate 2 simp [laid]
  · simp
  · by_cases e : l = m
    · subst e
      rcases k with k | k | k <;> simp [query.extend_apply, out.extend_apply, res.extend_apply, blk, ← hl, value, work,
        Eval.id.answer_eq]
    · simp [e, blk_concat_of_ne (show m.1 ≠ u.length from fun e' => e (Fin.ext (hl.symm.trans e'.symm)))]

/-- The first `n` runs. -/
@[expose] def runs (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w) (c : ℕ → BinaryTree) (f n : ℕ) :
    HCirc (Fin a' ⊕ Fin o' ⊕ Fin w) (Fin j) :=
  .of (((List.finRange j).take n).flatMap fun l : Fin j => link a' o' ν (c l) f l)

private theorem all_runs {P} (h : ∀ l : Fin j, l < n → ∀ g ∈ link a' o' ν (c l) f l, P g) : (runs ν c f n).All P := by
  refine HCirc.all_of.2 (List.forall_mem_flatMap.2 fun l hl => h l ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hl
  simpa using (lt_min_iff.1 hi).1

private theorem law_runs [HMode] [Phase] (hn : n ≤ j) : (runs ν c f n).law β (Sum.elim x fun _ => false) =
    (β.runs (value a ρ c f x) n).map (laid (o' := o') ν c f x) := by
  induction n with
  | zero => rw [HBox.runs, PMF.pure_map, laid_nil]; exact HCirc.law_nil ..
  | succ n ih =>
    let l : Fin j := ⟨n, hn⟩
    let reg {m : ℕ} (e : Fin m → Blk a o) := List.ofFn fun k => wire a' o' ν l (e k)
    let ask : HCirc _ (Fin j) := .of (block a' o' ν (c l) f l fun k => wire a' o' ν l (.inl k))
    let call : HGate _ (Fin j) := .call false (reg .inl) (reg fun k => .inr (.inl k)) l
    let copy : HCirc _ (Fin j) := .of (HGate.copy (reg fun k => .inr (.inl k)) (reg fun k => .inr (.inr k)))
    have wf₀ : (runs (a' := a') (o' := o') ν c f n).WF a o := all_runs fun m _ => wf_link m
    have wf₁ : (runs ν c f n ++ ask).WF a o := HCirc.all_append.2 ⟨wf₀, HCirc.all_of.2 target_query.wf_block⟩
    have wf₂ : (runs ν c f n ++ ask ++ HCirc.of [call]).WF a o :=
      HCirc.all_append.2 ⟨wf₁, HCirc.all_of.2 (List.forall_mem_singleton.2 wf_call)⟩
    have ne (m : Fin j) (lt : m < n) : l ≠ m := fun e => lt.ne' (congrArg Fin.val e)
    have fresh : (runs ν c f n ++ ask).All (l ∉ ·.regs) := HCirc.all_append.2
      ⟨all_runs fun m lt => by apply all_link <;> simp [HGate.regs, ne m lt],
        HCirc.all_of.2 (by apply all_block <;> simp [HGate.regs])⟩
    have reads : (runs ν c f n ++ ask).Reads (· ∈ reg fun k => .inr (.inl k)) := HCirc.all_append.2
      ⟨all_runs fun m lt => by apply all_link <;> simp [HGate.targets, reg, ne m lt, -Sum.forall],
        HCirc.all_of.2 (by apply all_block <;> simp [HGate.targets, reg, -Sum.forall])⟩
    have split : (runs ν c f (n + 1)).unroll = (runs ν c f n ++ ask ++ HCirc.of [call] ++ copy).unroll := by
      simp [runs, List.take_succ_eq_append_getElem (show n < (List.finRange j).length by simpa using hn), link,
        ask, call, copy, reg, l]
    rw [HCirc.law_congr split, (HCirc.flips_copy wf_result).law_right wf₂,
      wf₁.law_append_call (wf_call.2 :) fresh reads β (by simp [wire]),
      target_query.law_block wf₀ (ih (by omega)) fun _ => laid_scratch, HBox.runs]
    same_draws with u
    obtain ⟨query, answer⟩ := link_laid (a' := a') (o' := o') (ν := ν) (c := c) (f := f) (x := x) (l := l)
      (HBox.mem_runs hu).1 (HBox.mem_runs hu).2 rfl
    simp only [query, answer]

/-- The distribution of the output is that of the value computed from the answers to `j` runs. -/
theorem law_unit [HMode] [Phase] (wf) (β : HBox a o) (x : Fin a' → Bool) :
    ((unit a' o' ν c f).box wf β).law x = (β.runs (value a ρ c f x) j).map (value o' ρ c f x) := by
  have split : (unit a' o' ν c f).gates.unroll =
      (runs ν c f j ++ HCirc.of (block a' o' ν (c j) f j fun k => .inr (.inl k))).unroll := by
    simp [runs, List.take_of_length_le]
  same_draws [HUnit.law_box, HCirc.law_congr split,
    target_out.law_block (all_runs fun m _ => wf_link m) (law_runs le_rfl) fun _ => laid_scratch] with u k
  obtain ⟨rfl, len⟩ := HBox.mem_runs hu
  simp only [added, (target_out (ν := ν) (n := 0)).inj.extend_apply, map_ins le_rfl len]
  exact Bool.false_xor _

end Hole.Chain

end QL
