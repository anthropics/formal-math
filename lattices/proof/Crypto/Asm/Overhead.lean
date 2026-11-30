/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.HostText
public import Crypto.Asm.Lower
public import Crypto.Asm.Macro

/-! # The overhead of a code

It is the length and twice the number of instructions that load the literals; this number grows with the set of
literals and is subadditive. -/

namespace Crypto.Asm

variable {p q r : Pool}

public theorem Pool.length_le_add (h : p ⊆ q ∪ r) : p.length ≤ q.length + r.length := by
  have data (v) (hv : v ∈ p.data) : v ∈ q.data ∨ v ∈ r.data := NatSet.mem_union.1 (h.1 v hv)
  have addr (v) (hv : v ∈ p.addr) : v ∈ q.addr ∨ v ∈ r.addr := NatSet.mem_union.1 (h.2 v hv)
  have words : p.words.toList.length ≤ (q.words.toList ++ r.words.toList).length :=
    NatSet.length_toList_le fun v hv => by
      simp only [List.mem_append, NatSet.mem_toList, mem_words_iff] at hv ⊢
      grind
  obtain ⟨l, perm, sub⟩ : p.addr.toList.Subperm (q.addr.toList ++ r.addr.toList) :=
    p.addr.nodup_toList.subperm fun v hv => List.mem_append.2 (addr v hv)
  have addrs (f : ℕ → ℕ) : (p.addr.toList.map f).sum ≤ ((q.addr.toList ++ r.addr.toList).map f).sum :=
    (perm.map f).sum_eq.symm.trans_le ((sub.map f).sum_le_sum fun _ _ => Nat.zero_le _)
  replace addrs := addrs fun v => 1 + v / maxWord
  simp only [length, List.length_append, List.map_append, List.sum_append] at words addrs ⊢
  omega

public theorem Pool.length_mono (h : p ⊆ q) : p.length ≤ q.length :=
  length_le_add (r := ∅) (subset_trans h subset_union_left)

public theorem Pool.length_union_le (p q : Pool) : (p ∪ q).length ≤ p.length + q.length :=
  length_le_add (subset_refl _)

variable {Ω Ξ Ω' Ξ' : Type}

/-- Other names of the oracles leave the overhead as it is. -/
public theorem Code.overhead_mapNames (f : Ω → Ω') (g : Ξ → Ξ') (c : Code Ω Ξ) :
    (c.mapNames f g).overhead = c.overhead := by
  rw [overhead, pool_mapNames, length_mapNames, overhead]

/-- A hosted program adds its length. -/
public theorem Code.overhead_host [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (A : Prog Ω' Ξ')
    {wid emb h hq fr b} :
    (host wid emb A h hq fr b : Code Ω Ξ).overhead = (host wid emb .nil h hq fr b).overhead + A.length := by
  simp only [overhead, length, pool, Prog.length]; omega

public theorem Code.overhead_seq_le (c d : Code Ω Ξ) : (c.seq d).overhead ≤ c.overhead + d.overhead := by
  have := c.pool.length_union_le d.pool
  simp only [overhead, length, pool]
  omega

/-! ## A body with a marker -/

/-- How often the marker is called in the text. -/
@[expose, simp] public def Code.marks {Ω Ξ : Type} : {r : Role} → Code (Ω ⊕ Fin 1) Ξ r → ℕ
  | _, .call o _ => o.elim 0 1
  | _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _ _ => (∑ o, (h o).marks) + ∑ o, (hq o).marks
  | _, .seq c₁ c₂ | _, .ite _ c₁ c₂ => c₁.marks + c₂.marks
  | _, .loop _ c _ | _, .code c => c.marks
  | _, .skip | _, .atom _ | _, .qcall .. | _, .gate .. | _, .measure .. | _, .same _ | _, .qsame _ => 0

@[simp] public theorem Code.marks_mapNames {Ω Ξ : Type} {r} (c : Code Ω Ξ r) : (c.mapNames Sum.inl id).marks = 0 := by
  induction c <;> simp_all [mapNames, subst]

@[simp] public theorem Code.marks_lift {Ω Ξ : Type} (c : Code Empty Empty) : (c.lift : Code (Ω ⊕ Fin 1) Ξ).marks = 0 :=
  (congrArg _ (subst_lift ..).symm).trans (marks_mapNames c.lift)

@[simp] public theorem Block.marks_andThen {Ω Ξ : Type} (b : Block) (c : Code (Ω ⊕ Fin 1) Ξ) :
    (b.andThen c).marks = c.marks := by
  induction b with
  | nil => rfl
  | cons m b ih => exact (congrArg₂ (· + ·) (Code.marks_lift _) ih).trans (Nat.zero_add _)

/-- Each call of the marker adds the length of the program. -/
public theorem Code.overhead_plug {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ']
    (body : Code (Ω ⊕ Fin 1) Ξ) (s : Site Ω Ξ Ω' Ξ') (A : Prog Ω' Ξ') :
    (body.plug s A).overhead = (body.plug s .nil).overhead + body.marks * A.length := by
  suffices ∀ {r} (c : Code _ Ξ r), (c.plug s A).length = (c.plug s .nil).length + c.marks * A.length by
    rw [overhead, overhead, pool_plug, this, Nat.add_right_comm]
  intro _ c
  unfold plug
  induction c with
  | call o => cases o <;> simp [subst, length, Prog.length]; omega
  | same o => cases o <;> simp [subst, length]
  | _ =>
    simp only [subst, length, marks, Nat.add_mul, Nat.zero_mul, Finset.sum_mul, Finset.sum_add_distrib, *] <;> omega

end Crypto.Asm
