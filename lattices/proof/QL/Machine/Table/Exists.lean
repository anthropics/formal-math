/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Machine.Time
import Crypto.Machine.CallCost

/-! # Every program stands in a table -/

public section

namespace QL.ProgramTable

open Crypto Prog

mutual
/-- The names that a program may call: in its instructions, and for the names that its texts may call. -/
@[expose] def calls {Ω Ξ : Type} : Prog Ω Ξ → List (Ω ⊕ Ξ)
  | .nil => []
  | .cons i P => callsI i ++ calls P
termination_by structural P => P
@[expose, inherit_doc calls]
def callsI {Ω Ξ : Type} : Instr Ω Ξ → List (Ω ⊕ Ξ)
  | .call c _ => callsC c
  | .qcall o _ => [.inr o]
  | _ => []
termination_by structural i => i
@[expose, inherit_doc calls]
def callsC {Ω Ξ : Type} : Callee Ω Ξ → List (Ω ⊕ Ξ)
  | .name o => [.inl o]
  | .text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h hq _ =>
    (calls A).dedup.flatMap (Sum.elim (fun o => callsB (h o) .inl) fun o => callsB (hq o) .inr)
termination_by structural c => c
@[expose, inherit_doc calls]
def callsB {Ω Ξ N : Type} : Binding Ω Ξ N → (tag : N → Ω ⊕ Ξ) → List (Ω ⊕ Ξ)
  | .code P, _ => calls P
  | .same o, tag => [tag o]
termination_by structural b => b
end

/-- The number of a name in a list of names. -/
@[expose] def numberIn {α : Type} [DecidableEq α] (os : List α) (o : α) : Option ℕ := os.idxOf? o

/-- A text is put at the end of the table. -/
@[expose] def push (x : Table × List Instruction) : Table × ℕ := (x.1 ++ [x.2], x.1.length)

/-- The table grows by `f` along a list. -/
@[expose] def along {β γ : Type} (f : β → Table → Table × γ) : List β → Table → Table × List γ
  | [], T => (T, [])
  | o :: os, T => let x := f o T; let y := along f os x.1; (y.1, x.2 :: y.2)

/-- The registers that hold the widths of the names. -/
@[expose] def widthRegs {Ω : Type} [Fintype Ω] (wid : Ω → ℕ × ℕ) : List ℕ :=
  (Finset.univ.val.bind fun o => ({(wid o).1, (wid o).2} : Multiset ℕ)).sort (· ≤ ·)

/-- A line of the table that is never run: it lists registers. -/
abbrev listing (rs : List ℕ) : List Instruction := [{ kind := .jmp, registers := rs }]

mutual
/-- The table with the texts that `P` calls, and the instructions of `P`. -/
@[expose] def lay {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) : Prog Ω Ξ → Table → Table × List Instruction
  | .nil, T => (T, [])
  | .cons i P, T => let x := layI num i T; let y := lay num P x.1; (y.1, instructionOf num x.2.1 x.2.2 i :: y.2)
termination_by structural P => P
/-- The table with the text that an instruction calls, its number and its names. -/
@[expose] def layI {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) : Instr Ω Ξ → Table → Table × ℕ × List Port
  | .call c _, T => layC num c T
  | _, T => (T, 0, [])
termination_by structural i => i
/-- The names of a called text are numbered in the order of `calls`. The text is followed by the list of the registers
for the widths of all its names, for which the machine charges at the call. -/
@[expose] def layC {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) : Callee Ω Ξ → Table → Table × ℕ × List Port
  | .name _, T => (T, 0, [])
  | .text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _, T =>
    let os := (calls A).dedup
    let x := push (lay (numberIn os) A T)
    let bound := Sum.elim (fun o => layB num (h o) .inl) fun o => layB num (hq o) .inr
    let y := along (fun o T => (bound o T).map id fun x => .of wid emb o x.1 x.2) os (x.1 ++ [listing (widthRegs wid)])
    (y.1, x.2, y.2)
termination_by structural c => c
/-- The table with the handler, if there is one, and the two numbers for the port. -/
@[expose] def layB {Ω Ξ N : Type} (num : Ω ⊕ Ξ → Option ℕ) :
    Binding Ω Ξ N → (tag : N → Ω ⊕ Ξ) → Table → Table × ℕ × ℕ
  | .code P, _, T => (push (lay num P T)).map id (·, 0)
  | .same o, tag, T => (T, 0, (num (tag o)).getD 0 + 1)
termination_by structural b => b
end

/-- A table for `P`, and the number of `P` in it. -/
@[expose] def table {Ω : Type} (num : Ω → ℕ) (P : Prog Ω Empty) : Table × ℕ := push (lay (numbers num) P [])

section
variable {T T' : Table} {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ}

theorem get_of_prefix {α : Type} {T T' : List α} {k : ℕ} {l} (p : T <+: T') (h : T[k]? = some l) :
    T'[k]? = some l := by
  obtain ⟨t, rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

mutual
theorem Describes.mono (p : T <+: T') {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} :
    (P : Prog Ω Ξ) → {l : List Instruction} → Describes T num P l → Describes T' num P l
  | .nil, _, h => by simpa only [Describes] using h
  | .cons i P, _, h => by
    rw [Describes] at h ⊢
    obtain ⟨k, hs, l', e, h₁, h₂⟩ := h
    exact ⟨k, hs, l', e, DescribesInstruction.mono p i h₁, Describes.mono p P h₂⟩
theorem DescribesInstruction.mono (p : T <+: T') {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} {k hs} :
    (i : Instr Ω Ξ) → DescribesInstruction T num k hs i → DescribesInstruction T' num k hs i
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _) _, H => by
    rw [DescribesInstruction] at H ⊢
    obtain ⟨num', ⟨l, e, hA⟩, hh⟩ := H
    refine ⟨num', ⟨l, get_of_prefix p e, Describes.mono p A hA⟩, fun o n hn => ?_⟩
    obtain ⟨j, entry, port, bound⟩ := hh o n hn
    refine ⟨j, entry, port, ?_⟩
    cases o
    exacts [DescribesBinding.mono p (h _) bound, DescribesBinding.mono p (hq _) bound]
  | .call (.name _) _, H | .qcall .., H => by simpa only [DescribesInstruction] using H
  | .atom _, _ | .aje .., _ | .qgate .., _ | .measure .., _ | .jmp _, _ | .jz .., _ => by
    simp only [DescribesInstruction]
theorem DescribesBinding.mono (p : T <+: T') {Ω Ξ N : Type} {num : Ω ⊕ Ξ → Option ℕ} {tag : N → Ω ⊕ Ξ} {j e} :
    (b : Binding Ω Ξ N) → DescribesBinding T num tag j e b → DescribesBinding T' num tag j e b
  | .code P, H => by
    rw [DescribesBinding] at H ⊢
    obtain ⟨zero, l, text, laid⟩ := H
    exact ⟨zero, l, get_of_prefix p text, Describes.mono p P laid⟩
  | .same _, H => by simpa only [DescribesBinding] using H
end

theorem IsListed.mono {P : Prog Ω Ξ} {k} (p : T <+: T') : IsListed T num P k → IsListed T' num P k :=
  fun ⟨l, e, h⟩ => ⟨l, get_of_prefix p e, h.mono p P⟩

private theorem stands_push {P : Prog Ω Ξ} {x : Table × List Instruction} (h : T <+: x.1 ∧ Describes x.1 num P x.2) :
    T <+: (push x).1 ∧ IsListed (push x).1 num P (push x).2 :=
  ⟨h.1.trans (List.prefix_append ..), x.2, by simp [push], h.2.mono (List.prefix_append ..) P⟩

theorem along_spec {β γ : Type} {f : β → Table → Table × γ} {Q : Table → β → γ → Prop}
    (mono : ∀ {T T' o c}, T <+: T' → Q T o c → Q T' o c) (os : List β)
    (h : ∀ o ∈ os, ∀ T, T <+: (f o T).1 ∧ Q (f o T).1 o (f o T).2) (T) :
    T <+: (along f os T).1 ∧ ∀ (n : ℕ) o,
      os[n]? = some o → ∃ c, (along f os T).2[n]? = some c ∧ Q (along f os T).1 o c := by
  induction os generalizing T with
  | nil => exact ⟨List.prefix_rfl, by simp⟩
  | cons o os ih =>
    have ⟨p₁, h₁⟩ := h o (.head _) T
    have ⟨p₂, h₂⟩ := ih (fun o ho => h o (.tail _ ho)) (f o T).1
    refine ⟨p₁.trans p₂, ?_⟩
    rintro (_ | n) o' e
    · obtain rfl : o = o' := Option.some.inj e
      exact ⟨_, rfl, mono p₂ h₁⟩
    · exact h₂ n o' e

theorem getElem?_of_numberIn {α : Type} [DecidableEq α] {os : List α} {o n} (h : numberIn os o = some n) :
    os[n]? = some o :=
  have ⟨lt, e, _⟩ := List.idxOf?_eq_some_iff.1 h
  List.getElem?_eq_some_iff.2 ⟨lt, e⟩

/-- The ports of the names `os`, each of which extends the table and is told of in it. -/
theorem along_ports {α : Type} [DecidableEq α] {os : List α} {bound : α → Table → Table × ℕ × ℕ}
    (port : α → ℕ → ℕ → Port) {Told : Table → α → ℕ → ℕ → Prop}
    (grow : ∀ {T T' o j e}, T <+: T' → Told T o j e → Told T' o j e)
    (laid : ∀ o ∈ os, ∀ T, T <+: (bound o T).1 ∧ Told (bound o T).1 o (bound o T).2.1 (bound o T).2.2) (T) :
    let y := along (fun o T => (bound o T).map id fun x => port o x.1 x.2) os T
    T <+: y.1 ∧ ∀ o n, numberIn os o = some n → ∃ j e, y.2[n]? = some (port o j e) ∧ Told y.1 o j e :=
  have ⟨p, h⟩ := along_spec (f := fun o T => (bound o T).map id fun x => port o x.1 x.2)
    (Q := fun T o c => ∃ j e, c = port o j e ∧ Told T o j e) (fun p ⟨j, e, c, told⟩ => ⟨j, e, c, grow p told⟩) os
    (fun o ho T => ⟨(laid o ho T).1, _, _, rfl, (laid o ho T).2⟩) T
  ⟨p, fun o n hn => have ⟨_, listed, j, e, c, told⟩ := h n o (getElem?_of_numberIn hn); ⟨j, e, c ▸ listed, told⟩⟩

mutual
theorem lays_lay {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} :
    (P : Prog Ω Ξ) → (∀ o ∈ calls P, ∃ n, num o = some n) → ∀ T,
      T <+: (lay num P T).1 ∧ Describes (lay num P T).1 num P (lay num P T).2
  | .nil, _, T => ⟨List.prefix_rfl, by simp only [Describes, lay]⟩
  | .cons i P, H, T =>
    have ⟨p₁, h₁⟩ := laysI_layI i (fun o ho => H o (List.mem_append_left _ ho)) T
    have ⟨p₂, h₂⟩ := lays_lay P (fun o ho => H o (List.mem_append_right _ ho)) (layI num i T).1
    ⟨p₁.trans p₂, by rw [Describes]; exact ⟨_, _, _, rfl, h₁.mono p₂ i, h₂⟩⟩
private theorem laysI_layI {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} :
    (i : Instr Ω Ξ) → (∀ o ∈ callsI i, ∃ n, num o = some n) → ∀ T,
      T <+: (layI num i T).1 ∧ DescribesInstruction (layI num i T).1 num (layI num i T).2.1 (layI num i T).2.2 i
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _) _, H, T => by
    have ⟨p₁, h₁⟩ := stands_push (lays_lay (num := numberIn (calls A).dedup) A
      (fun o ho => Option.isSome_iff_exists.1 (by simpa [numberIn] using ho)) T)
    let bound := Sum.elim (fun o => layB num (h o) .inl) fun o => layB num (hq o) .inr
    let Told (T o j e) :=
      Sum.elim (fun o => DescribesBinding T num .inl j e (h o)) (fun o => DescribesBinding T num .inr j e (hq o)) o
    have laid (o) (ho : o ∈ (calls A).dedup) (T) :
        T <+: (bound o T).1 ∧ Told (bound o T).1 o (bound o T).2.1 (bound o T).2.2 := by
      have named (o') (ho') : ∃ n, num o' = some n := H o' (List.mem_flatMap.2 ⟨o, ho, ho'⟩)
      cases o
      exacts [laysB_layB (h _) named T, laysB_layB (hq _) named T]
    have ⟨p₂, h₂⟩ := along_ports (fun o j e => .of wid emb o j e) (Told := Told)
      (fun {_ _ o _ _} p told => by cases o <;> exact DescribesBinding.mono p _ told) laid
      ((push (lay (numberIn (calls A).dedup) A T)).1 ++ [listing (widthRegs wid)])
    replace p₂ := (List.prefix_append ..).trans p₂
    refine ⟨p₁.trans p₂, ?_⟩
    rw [DescribesInstruction]
    exact ⟨_, h₁.mono p₂, h₂⟩
  | .call (.name o) _, H, T | .qcall o _, H, T => ⟨List.prefix_rfl, by rw [DescribesInstruction]; exact H _ (.head _)⟩
  | .atom _, _, T | .aje .., _, T | .qgate .., _, T | .measure .., _, T | .jmp _, _, T
  | .jz .., _, T => ⟨List.prefix_rfl, by simp only [DescribesInstruction]⟩
private theorem laysB_layB {Ω Ξ N : Type} {num : Ω ⊕ Ξ → Option ℕ} {tag : N → Ω ⊕ Ξ} :
    (b : Binding Ω Ξ N) → (∀ o ∈ callsB b tag, ∃ n, num o = some n) → ∀ T,
      T <+: (layB num b tag T).1 ∧ DescribesBinding (layB num b tag T).1 num tag (layB num b tag T).2.1
        (layB num b tag T).2.2 b
  | .code P, H, T => have ⟨p, h⟩ := stands_push (lays_lay P H T); ⟨p, by rw [DescribesBinding]; exact ⟨rfl, h⟩⟩
  | .same o, H,
    T => have ⟨m, hm⟩ := H _ (.head _); ⟨List.prefix_rfl, by rw [DescribesBinding]; exact ⟨m, hm, by simp [layB, hm]⟩⟩
end

theorem at_table (num : Ω → ℕ) (P : Prog Ω Empty) : DescribesAt (table num P).1 num P (table num P).2 :=
  (stands_push (lays_lay P (fun | .inl _, _ => ⟨_, rfl⟩) [])).2

/-- Every program stands in a table. -/
theorem exists_at (num : Ω → ℕ) (P : Prog Ω Empty) : ∃ T k, DescribesAt T num P k := ⟨_, _, at_table num P⟩

theorem Describes.get : (P : Prog Ω Ξ) → {l : List Instruction} → Describes T num P l → l.length = P.size ∧
    ∀ j, (P.at? j).elim (l[j]? = none) fun i => ∃ k hs, l[j]? = some (instructionOf num k hs i) ∧
      DescribesInstruction T num k hs i
  | .nil, _, h => by rw [Describes] at h; simp [h, at?, size]
  | .cons i P, _, h => by
    rw [Describes] at h
    obtain ⟨k, hs, l', rfl, h₁, h₂⟩ := h
    refine ⟨congrArg (· + 1) (h₂.get P).1, fun j => ?_⟩
    cases j with
    | zero => exact ⟨k, hs, rfl, h₁⟩
    | succ j => exact (h₂.get P).2 j

theorem IsListed.get {P : Prog Ω Ξ} {k : ℕ} (h : IsListed T num P k) (pc : ℕ) : (P.at? pc).elim
    ((T.getD k [])[pc]? = none) fun i => ∃ j hs, (T.getD k [])[pc]? = some (instructionOf num j hs i) ∧
      DescribesInstruction T num j hs i := by
  obtain ⟨l, e, h⟩ := h
  simpa only [List.getD_eq_getElem?_getD, e, Option.getD_some] using (h.get P).2 pc

theorem IsListed.line {P : Prog Ω Ξ} {k pc i} (h : IsListed T num P k) (e : P.at? pc = some i) :
    ∃ j hs, (T.getD k [])[pc]? = some (instructionOf num j hs i) ∧ DescribesInstruction T num j hs i := by
  simpa only [e, Option.elim] using h.get pc

end

end QL.ProgramTable
