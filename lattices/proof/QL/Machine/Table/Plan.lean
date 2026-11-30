/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Exists

/-! # Families of texts that stand in a table -/

public section

namespace QL.ProgramTable

open Crypto Prog

/-- The handler is text `j` of the family `mem`, or `e` is one more than the number of the name handed on. -/
@[expose] def BoundTo {Ω Ξ N : Type} (mem : Prog Ω Ξ → ℕ → Prop) (num : N → Option ℕ) (j e : ℕ) : Binding Ω Ξ N → Prop
  | .code P => e = 0 ∧ mem P j
  | .same o => ∃ m, num o = some m ∧ e = m + 1

/-- The text `A` that the instruction `i` calls and the handlers of its names stand in the family `mem`. -/
@[expose] def Served (mem : ∀ {Ω Ξ : Type}, (Ω ⊕ Ξ → Option ℕ) → Prog Ω Ξ → ℕ → Prop) {Ω Ξ Ω' Ξ' : Type}
    (num : Ω ⊕ Ξ → Option ℕ) (wid : Ω' → ℕ × ℕ) (emb : Ξ' → Ω') (A : Prog Ω' Ξ') (h : Ω' → Binding Ω Ξ Ω)
    (hq : Ξ' → Binding Ω Ξ Ξ) (i : Instruction) : Prop :=
  ∃ num', mem num' A i.e ∧ ∀ o n, num' o = some n → ∃ j e, i.ports[n]? = some (.of wid emb o j e) ∧
    o.elim (fun o => BoundTo (mem num) (num ∘ .inl) j e (h o)) fun o => BoundTo (mem num) (num ∘ .inr) j e (hq o)

/-- Texts that stand in the table; with a text, those that it calls. -/
structure Plan (T : Table) : Type 1 where
  mem : ∀ {Ω Ξ : Type}, (Ω ⊕ Ξ → Option ℕ) → Prog Ω Ξ → ℕ → Prop
  stands {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} {P k} : mem num P k → IsListed T num P k
  call {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {num : Ω ⊕ Ξ → Option ℕ} {P k pc}
    {wid} {emb : Ξ' → Ω'} {A h hq fr r i} : mem num P k → P.at? pc = some (.call (.text wid emb A h hq fr) r) →
      (T.getD k [])[pc]? = some i → Served mem num wid emb A h hq i

private theorem DescribesBinding.bound {T : Table} {Ω Ξ N : Type} {num : Ω ⊕ Ξ → Option ℕ} {tag : N → Ω ⊕ Ξ} {j e}
    {b : Binding Ω Ξ N} (h : DescribesBinding T num tag j e b) : BoundTo (IsListed T num) (num ∘ tag) j e b := by
  cases b <;> rw [DescribesBinding] at h <;> exact h

/-- All texts. -/
@[expose] def Plan.all (T : Table) : Plan T where
  mem := IsListed T
  stands := id
  call stands e ins := by
    obtain ⟨j, hs, ins', laid⟩ := stands.line e
    obtain rfl := Option.some.inj (ins.symm.trans ins')
    rw [DescribesInstruction] at laid
    obtain ⟨num', guest, ports⟩ := laid
    refine ⟨num', guest, fun o n hn => ?_⟩
    obtain ⟨j, entry, port, told⟩ := ports o n hn
    exact ⟨j, entry, port, by cases o <;> exact told.bound⟩

section
variable {T T' : Table} {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ}

variable (T num) in
/-- Text `k` of the table has been written by `lay`. -/
@[expose] def Laid (P : Prog Ω Ξ) (k : ℕ) : Prop :=
  (∀ o ∈ calls P, ∃ n, num o = some n) ∧ ∃ T₀, (lay num P T₀).1 <+: T ∧ T[k]? = some (lay num P T₀).2

private theorem Laid.mono {P : Prog Ω Ξ} {k} (p : T <+: T') : Laid T num P k → Laid T' num P k :=
  fun ⟨named, T₀, p', e⟩ => ⟨named, T₀, p'.trans p, get_of_prefix p e⟩

private theorem laid_push {P : Prog Ω Ξ} (named : ∀ o ∈ calls P, ∃ n, num o = some n) (T) :
    T <+: (push (lay num P T)).1 ∧ Laid (push (lay num P T)).1 num P (push (lay num P T)).2 :=
  ⟨(lays_lay P named T).1.trans (List.prefix_append ..), named, T, List.prefix_append .., by simp [push]⟩

private theorem lay_at : (P : Prog Ω Ξ) → (∀ o ∈ calls P, ∃ n, num o = some n) → ∀ T pc i, P.at? pc = some i →
    (∀ o ∈ callsI i, ∃ n, num o = some n) ∧ ∃ T₀, (layI num i T₀).1 <+: (lay num P T).1 ∧
      (lay num P T).2[pc]? = some (instructionOf num (layI num i T₀).2.1 (layI num i T₀).2.2 i)
  | .cons _ P, named, T, 0, _, e => by
    cases e
    exact ⟨fun o ho => named o (List.mem_append_left _ ho), T,
      (lays_lay P (fun o ho => named o (List.mem_append_right _ ho)) _).1, rfl⟩
  | .cons _ P, named, _, pc + 1, i, e => lay_at P (fun o ho => named o (List.mem_append_right _ ho)) _ pc i e

private theorem BoundTo.mono {N : Type} {num' : N → Option ℕ} {j e} {b : Binding Ω Ξ N} (p : T <+: T')
    (h : BoundTo (Laid T num) num' j e b) : BoundTo (Laid T' num) num' j e b := by
  cases b
  exacts [⟨h.1, h.2.mono p⟩, h]

private theorem bound_layB {N : Type} {tag : N → Ω ⊕ Ξ} {b : Binding Ω Ξ N}
    (named : ∀ o ∈ callsB b tag, ∃ n, num o = some n) (T) : T <+: (layB num b tag T).1 ∧
      BoundTo (Laid (layB num b tag T).1 num) (num ∘ tag) (layB num b tag T).2.1 (layB num b tag T).2.2 b := by
  cases b
  · exact ⟨(laid_push named T).1, rfl, (laid_push named T).2⟩
  · obtain ⟨m, hm⟩ := named _ (.head _)
    exact ⟨List.prefix_rfl, m, hm, by simp [layB, hm]⟩

/-- The texts that are called have been written by `lay`, and the registers for the widths are listed. -/
theorem Laid.call {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {P : Prog Ω Ξ} {k pc wid}
    {emb : Ξ' → Ω'} {A h hq fr r i} (laid : Laid T num P k)
    (e : P.at? pc = some (.call (.text wid emb A h hq fr) r)) (ins : (T.getD k [])[pc]? = some i) :
    Served (Laid T) num wid emb A h hq i ∧ T[i.e + 1]? = some (listing (widthRegs wid)) := by
  obtain ⟨named, T₀, p, text⟩ := laid
  obtain ⟨named, T₁, p₁, ins'⟩ := lay_at P named T₀ pc _ e
  rw [List.getD_eq_getElem?_getD, text, Option.getD_some, ins'] at ins
  obtain rfl := Option.some.inj ins
  have ⟨_, guest⟩ := laid_push (num := numberIn (calls A).dedup) (P := A)
    (fun o ho => Option.isSome_iff_exists.1 (by simpa [numberIn] using ho)) T₁
  let bound := Sum.elim (fun o => layB num (h o) .inl) fun o => layB num (hq o) .inr
  let Told (T o j e) := Sum.elim (fun o => BoundTo (Laid T num) (num ∘ .inl) j e (h o))
    (fun o => BoundTo (Laid T num) (num ∘ .inr) j e (hq o)) o
  have grow {T T' o j e} (p : T <+: T') (told : Told T o j e) : Told T' o j e := by
    cases o <;> exact BoundTo.mono p told
  have served (o) (ho : o ∈ (calls A).dedup) (T) :
      T <+: (bound o T).1 ∧ Told (bound o T).1 o (bound o T).2.1 (bound o T).2.2 := by
    have named (o') (ho') : ∃ n, num o' = some n := named o' (List.mem_flatMap.2 ⟨o, ho, ho'⟩)
    cases o <;> exact bound_layB named T
  have ⟨p₂, ports⟩ := along_ports (fun o j e => .of wid emb o j e) (Told := Told) grow served
    ((push (lay (numberIn (calls A).dedup) A T₁)).1 ++ [listing (widthRegs wid)])
  have whole := p₂.trans (p₁.trans p)
  refine ⟨⟨_, guest.mono ((List.prefix_append ..).trans whole), fun o n hn => ?_⟩, get_of_prefix whole ?_⟩
  · obtain ⟨j, e, port, told⟩ := ports o n hn
    exact ⟨j, e, port, grow (p₁.trans p) told⟩
  · simp [instructionOf, layI, layC, push]

/-- The texts that `lay` has written. -/
@[expose] def Plan.laid (T : Table) : Plan T where
  mem := Laid T
  stands := fun ⟨named, T₀, p, e⟩ => ⟨_, e, by exact (lays_lay _ named T₀).2.mono p _⟩
  call laid e ins := (laid.call e ins).1

theorem laid_table (num : Ω → ℕ) (P : Prog Ω Empty) : Laid (table num P).1 (numbers num) P (table num P).2 :=
  (laid_push (fun | .inl _, _ => ⟨_, rfl⟩) []).2

end

end QL.ProgramTable
