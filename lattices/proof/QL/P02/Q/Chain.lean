/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.Unit
import QL.Quantum.Built.Chain
public import QL.Quantum.Built.Copies
public import QL.Quantum.Texts.Calls.Serves
public import QLStatement.P02.Text.Three.Algorithms
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Listing.Units.Stepwise
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Listing.Once.Basic

/-! # Paper 2, Lemma 19.4 as printed -/

public section

namespace QL.P02

/-! ## The unit carries out the printed circuit -/

namespace Chain

open Hole.Chain hiding link block compute
open Function Staged
open Hole.Chain renaming link → gates

variable {a o a' o' j ρ w : ℕ} (ν : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin w) (𝓑 : Plug)

/-- The bits on the wires of the runs and on the scratch wires. -/
@[expose] def cells (spare : Fin ρ → Bool) (z : Wires j a o) (i : Fin w) : Bool :=
  (ν.symm i).elim (fun p => Sum.elim (z.1 p.1).1 (Sum.elim (z.2 p.1) (z.1 p.1).2) p.2) spare

/-- How the work register of the decoder lies on the wires and registers. -/
@[expose] def placed : (Fin ρ → Bool) × Wires j a o × (Fin j → 𝓑.T) ↪ (Fin w → Bool) × (Fin j → 𝓑.W) where
  toFun s := (cells ν s.1 s.2.1, 𝓑.emb ∘ s.2.2)
  inj' s s' e := by
    have bit p := congrFun (congrArg Prod.fst e) (ν p)
    simp only [cells, Equiv.symm_apply_apply] at bit
    have inputs l : (s.2.1.1 l).1 = (s'.2.1.1 l).1 := funext fun k => bit (.inl (l, .inl k))
    have results l : (s.2.1.1 l).2 = (s'.2.1.1 l).2 := funext fun k => bit (.inl (l, .inr (.inr k)))
    exact Prod.ext (funext fun k => bit (.inr k)) (Prod.ext (Prod.ext (funext fun l => Prod.ext (inputs l) (results l))
      (funext₂ fun l k => bit (.inl (l, .inr (.inl k))))) (𝓑.emb.injective.comp_left (congrArg Prod.snd e)))

variable (a o o' ρ j) in
/-- The states of the circuit. -/
abbrev Now : Type := State (𝓑.socket a o) o' ρ j

variable {ν 𝓑} {c : ℕ → BinaryTree} {f : ℕ} {x : Fin a' → Bool} {s : Now a o o' j ρ 𝓑}

variable (ν x s) in
private def bits : Fin a' ⊕ Fin o' ⊕ Fin w → Bool := Sum.elim x (Sum.elim s.1.1 (cells ν s.1.2 s.2.1))

@[simp] private theorem bits_inl (k) : bits ν x s (.inl k) = x k := rfl
@[simp] private theorem bits_out (k) : bits ν x s (.inr (.inl k)) = s.1.1 k := rfl
@[simp] private theorem bits_scratch (k) : bits ν x s (scratch a' o' ν k) = s.1.2 k := by simp [bits, scratch, cells]

@[simp] private theorem bits_wire (l k) :
    bits ν x s (wire a' o' ν l k) = Sum.elim (s.2.1.1 l).1 (Sum.elim (s.2.1.2 l) (s.2.1.1 l).2) k := by
  simp [bits, wire, cells]

variable (ν 𝓑 a' o') in
private abbrev lay : Layout (𝓑.Place Unit (Fin a' ⊕ Fin o' ⊕ Fin w) (Fin j))
    fun _ : Fin a' → Bool => Now a o o' j ρ 𝓑 := fun p => some ((), bits ν p.1 p.2, 𝓑.emb ∘ p.2.2.2)

private theorem apart_lay : Apart (lay a' o' ν 𝓑) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ _ ⟨⟩ e
  obtain ⟨wires, regs⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2
  obtain rfl : x' = x := funext fun i => congrFun wires (.inl i)
  have work := (placed ν 𝓑).injective (a₁ := (s'.1.2, s'.2)) (a₂ := (s.1.2, s.2))
    (Prod.ext (funext fun i => congrFun wires (.inr (.inr i))) regs)
  exact congrArg _ (Prod.ext (Prod.ext (funext fun i => congrFun wires (.inr (.inl i))) (congrArg Prod.fst work))
    (Prod.mk.inj work).2).symm

private theorem answer_ins {n : ℕ} (hn : n ≤ j) (k : Fin ρ) :
    (answer (c n) f ((ins a' o' ν n).map (bits ν x s))).getD k false = work ρ c f x (results s.2.1 n) k := by
  simp only [work, results, ins, List.map_append, List.map_flatten, List.map_take, List.map_ofFn, comp_def,
    bits_wire, List.length_take, List.length_ofFn, min_eq_left hn]
  rfl

private theorem next {l l' C C'} (h : 𝓑.Carries a o True (.of l) C (lay a' o' ν 𝓑) (lay a' o' ν 𝓑))
    (h' : 𝓑.Carries a o True (.of l') C' (lay a' o' ν 𝓑) (lay a' o' ν 𝓑)) :
    𝓑.Carries a o True (.of (l ++ l')) (fun x => C x ⨾ C' x) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  simpa [Plug.Carries, Plug.list, Acts.hardware] using Compiles.seq h h'

private theorem next_idle {l C C'} (h : 𝓑.Carries a o True (.of l) C (lay a' o' ν 𝓑) (lay a' o' ν 𝓑))
    (h' : 𝓑.Carries a o True (.of []) C' (lay a' o' ν 𝓑) (lay a' o' ν 𝓑)) :
    𝓑.Carries a o True (.of l) (fun x => C x ⨾ C' x) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := l.append_nil ▸ next h h'

/-- Bits that lie on the work wires `e k`, which follow each other, are held. -/
private theorem carries_held {n : ℕ} {e : Fin n → Fin w} (row : ∃ s, ∀ k, (e k).1 = s + k)
    {v : Now a o o' j ρ 𝓑 → Fin n → Bool} (lies : ∀ (x : Fin a' → Bool) s k, bits ν x s (.inr (.inr (e k))) = v s k) :
    𝓑.Carries a o True (.of []) (fun _ => holdsBits v) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  obtain ⟨start, row⟩ := row
  have keeps : Lined.Keeps e := .of fun d k k' (step : k'.1 = k.1 + d) => show (e k').1 = (e k).1 + d by grind
  have inj : e.Injective := fun k k' same => Fin.ext (by grind)
  refine Acts.holds_firstOf (Sum.inl_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp inj)))
    (Lined.keeps_inl.comp (Lined.keeps_work.comp keeps)).straight_firstOf apart_lay ?_
  rintro ⟨x, s⟩ _ ⟨⟩
  exact lies x s

/-- The scratch wires after the first `n` hold the tree that they spell. -/
private theorem carries_log (row : InRow ν) (n : ℕ) : 𝓑.Carries a o True (.of [])
    (fun _ => .holds fun s => .spelt ((List.ofFn s.1.2).drop n)) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  obtain ⟨⟨start, row⟩, -⟩ := row
  refine .holds ⟨rfl, apart_lay, fun i => if h : n + i < ρ then some (.inl (scratch a' o' ν ⟨n + i, h⟩)) else none,
    none, ⟨⟨1, one_pos, fun i _ next => ?_⟩, nofun⟩, fun i i' _ => by aesop (add simp scratch), ?_⟩
  · obtain ⟨lt, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 next
    exact ⟨_, dite_eq_left (by omega), .inl ⟨_, _, rfl, rfl, (row _).trans (by rw [row]; rfl)⟩⟩
  rintro ⟨x, s⟩ _ ⟨⟩
  refine fun i lt => .trans ?_ (BinaryTree.spelt_spec _ i lt).symm
  by_cases inside : n + i < ρ <;> simp [inside, Plug.acts]

/-- The wires hold the input and the bits of the state. -/
private theorem carries_only : 𝓑.Carries a o True (.of [])
    (fun _ => .cleanBut (fun s => (s.1, s.2.1)) (·.2.2)) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  have entry {n} {g : Now a o o' j ρ 𝓑 → Fin n → Bool} (path) (part : ∀ s, (enc (s.1, s.2.1)).subtree path = enc (g s))
      (k) : ∃ p, ∀ s, g s k = (enc (s.1, s.2.1)).bitAt p := by
    obtain ⟨last, h⟩ := BinaryTree.exists_path (β := fun _ => Bool) k
    exact ⟨(path ++ last, 0),
      fun s => by rw [BinaryTree.bitAt, BinaryTree.subtree_append, part, h]; cases g s k <;> rfl⟩
  have wires (i : Fin a' ⊕ Fin o' ⊕ Fin w) :
      (∃ p, ∀ x (s : Now a o o' j ρ 𝓑), bits ν x s i = (enc (s.1, s.2.1)).bitAt p) ∨
        ∀ x (s s' : Now a o o' j ρ 𝓑), bits ν x s i = bits ν x s' i := by
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i
    · exact .inr fun _ _ _ => rfl
    · exact .inl ((entry (g := (·.1.1)) [false, false] (fun _ => rfl) k).imp fun _ h _ => h)
    · exact .inl ((entry (g := (·.1.2)) [false, true] (fun _ => rfl) k).imp fun _ h _ s => (bits_scratch k).trans (h s))
    obtain ⟨pair, first⟩ := BinaryTree.exists_path (β := fun _ => (Fin a → Bool) × (Fin o → Bool)) m
    obtain ⟨out, second⟩ := BinaryTree.exists_path (β := fun _ => Fin o → Bool) m
    simp only [bits_wire]
    refine .inl (Exists.imp (fun _ h _ => h) ?_)
    obtain k | k | k := k
    · exact entry (g := fun s => (s.2.1.1 m).1) ([true, false] ++ pair ++ [false])
        (fun s => (BinaryTree.subtree_append ..).trans (congrArg (·.subtree [false]) (first _))) k
    · exact entry (g := fun s => s.2.1.2 m) ([true, true] ++ out) (fun s => second _) k
    · exact entry (g := fun s => (s.2.1.1 m).2) ([true, false] ++ pair ++ [true])
        (fun s => (BinaryTree.subtree_append ..).trans (congrArg (·.subtree [true]) (first _))) k
  refine .only ⟨rfl, apart_lay, ?_, ?_⟩
  · rintro (i | k)
    · refine (wires i).imp (.imp fun p h => ?_) fun h => ?_
      · rintro ⟨x, s⟩ _ ⟨⟩
        exact h x s
      · rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨s, s'⟩) _ ⟨⟩ _ ⟨⟩
        exact h _ s s'
    · refine .inr ?_
      rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨_, _, same⟩) _ ⟨⟩ _ ⟨⟩
      exact congrArg (fun g => 𝓑.see (𝓑.emb (g k.1)) k.2) same
  · rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨s, s', same⟩) _ ⟨⟩ _ ⟨⟩
    exact ⟨rfl, fun k => (show s.2.2 = s'.2.2 from same) ▸ 𝓑.unseen_refl _⟩

/-- A gate that writes on the wires `part k` of the run `l` is known by what it does to the wires of that run. -/
private theorem bits_eq_extend (l : Fin j) {n : ℕ} {part : Fin n → Blk a o} {v : Fin n → Bool}
    {s' : Now a o o' j ρ 𝓑} (last : s'.1 = s.1) (others : ∀ m ≠ l, s'.2.1.1 m = s.2.1.1 m)
    (outputs : s'.2.1.2 = s.2.1.2)
    (own : ∀ k, bits ν x s' (wire a' o' ν l k) =
      Function.extend (fun k => wire a' o' ν l (part k)) v (bits ν x s) (wire a' o' ν l k)) :
    bits ν x s' = Function.extend (fun k => wire a' o' ν l (part k)) v (bits ν x s) := by
  funext i
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i
  iterate 3 simp [last]
  by_cases e : m = l
  · exact e ▸ own k
  · simp [Ne.symm e, others m e, outputs]

variable [HMode] [Phase]

/-- Classical gates that act on the states as `F`. -/
private theorem carries_flips {l π} (flips : (HCirc.of l).Flips π) (wf : (HCirc.of l).WF a o)
    {F : (Fin a' → Bool) → Now a o o' j ρ 𝓑 → Now a o o' j ρ 𝓑}
    (wires : ∀ x s, bits ν x (F x s) = π (bits ν x s)) (regs : ∀ x s, (F x s).2.2 = s.2.2) :
    𝓑.Carries a o True (.of l) (fun x => .map (F x)) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) :=
  .flips flips wf (place := fun x s => (bits ν x s, 𝓑.emb ∘ s.2.2)) apart_lay fun x s => by rw [wires, regs]

private theorem carries_compute (row : InRow ν) {n : ℕ} (hn : n ≤ j) :
    𝓑.Carries a o True (.of [.gate (Hole.Chain.compute a' o' ν (c n) f n)])
      (fun x => compute (𝓑.socket a o) (work ρ c f x) n) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  have wf := wf_compute (a' := a') (o' := o') (ν := ν) (d := c n) (f := f) (n := n)
  refine next (l := [_]) (l' := []) (carries_flips (HCirc.flips_xor wf)
    (HCirc.all_of.2 (List.forall_mem_singleton.2 wf)) (fun x s => funext fun i => ?_) fun _ _ => rfl)
    (carries_held row.1 fun _ _ => bits_scratch)
  rw [Gate.flip_ofFn inj_scratch]
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i
  iterate 2 simp
  · rw [inj_scratch.extend_apply, answer_ins hn, bits_scratch, bits_scratch]
    rfl
  · simp

/-- Compute, copy to the wires `e k`, uncompute. -/
private theorem carries_block (row : InRow ν) {n m : ℕ} (hn : n ≤ j) {e : Fin m → Fin a' ⊕ Fin o' ⊕ Fin w}
    (h : Target ν n e) {copy : Now a o o' j ρ 𝓑 → _} {target : Now a o o' j ρ 𝓑 → Fin m → Bool}
    {D} (seen : ∀ {l}, 𝓑.Carries a o True (.of l) (fun _ => .map copy) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) →
      𝓑.Carries a o True (.of l) (fun _ => D) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑))
    (lies : ∀ x s k, bits ν x s (e k) = target s k)
    (wires : ∀ x s, bits ν x (copy s) = Function.extend e (xorBits (target s) (first m s.1.2)) (bits ν x s))
    (regs : ∀ s, (copy s).2.2 = s.2.2) : 𝓑.Carries a o True (.of (Hole.Chain.block a' o' ν (c n) f n e))
      (fun x => block (𝓑.socket a o) (work ρ c f x) n m D) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  have copied : 𝓑.Carries a o True (.of (HGate.copy (.ofFn (scratch a' o' ν)) (.ofFn e))) (fun _ => .map copy)
      (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
    refine carries_flips (HCirc.flips_copy h.wf) (HCirc.all_of.2 fun g hg =>
      h.wf_block (d := .nil) (f := 0) g (by simp [Hole.Chain.block, hg])) (fun x s => ?_) fun _ => regs
    rw [wires, Gate.flip_ofFn h.inj]
    exact congrArg (Function.extend e · _) (funext fun k => by simp [xorBits, first, lies, Eval.id.answer_eq, comp_def])
  simpa only [Hole.Chain.block, List.append_assoc, List.append_nil] using! next (l := []) carries_only
    (next (carries_compute row hn) (next (l := []) (carries_log row m) (next (seen copied)
      (next (carries_compute row hn) carries_only))))

variable (good : 𝓑.Good a o) (l : Fin j)
include good

private theorem carries_call : 𝓑.Carries a o True (.of [.call false (.ofFn fun k => wire a' o' ν l (.inl k))
    (.ofFn fun k => wire a' o' ν l (.inr (.inl k))) l]) (fun _ => .map (apart _ l) ⨾
      (.onSnd fun r => (𝓑.socket a o).circuit (r.2.1 l).1) ⨾ .map (apart _ l).symm) (lay a' o' ν 𝓑)
      (lay a' o' ν 𝓑) := by
  have out : Injective fun k => wire a' o' ν l (.inr (.inl k)) :=
    inj_wire.comp (Sum.inr_injective.comp Sum.inl_injective)
  have renamed {B : Type} (e : Now a o o' j ρ 𝓑 ≃ B) :
      Apart fun u : Σ _ : Fin a' → Bool, B => lay a' o' ν 𝓑 ⟨u.1, e.symm u.2⟩ := fun _ _ _ p q =>
    (Equiv.sigmaCongrRight fun _ => e.symm).injective (apart_lay _ _ _ p q)
  refine Compiles.renamed (fun _ => apart _ l) (fun _ => (apart _ l).symm) apart_lay apart_lay (Compiles.renamed
    (fun _ => (Equiv.sigmaEquivProd ..).symm) (fun _ => .sigmaEquivProd ..) (renamed _) (renamed _) (.ctl ?_))
  let rest (u : Σ _ : Fin a' → Bool, _) : Now a o o' j ρ 𝓑 :=
    (apart (𝓑.socket a o) l).symm (u.2, fun _ => false, 𝓑.blank)
  have place (p : Σ _ : Σ _ : Fin a' → Bool, _, (Fin o → Bool) × 𝓑.T) :
      lay a' o' ν 𝓑 ⟨p.1.1, (apart (𝓑.socket a o) l).symm (p.1.2, p.2)⟩ = some ((), Gate.put (.ofFn fun k =>
        wire a' o' ν l (.inr (.inl k))) p.2.1 (bits ν p.1.1 (rest p.1)),
          update (𝓑.emb ∘ (rest p.1).2.2) l (𝓑.emb p.2.2)) := by
    refine congrArg (fun z => some ((), z)) (Prod.ext (funext fun i => ?_) (funext fun m => ?_))
    · rw [Gate.put_ofFn out]
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i
      iterate 3 simp [rest, apart]
      by_cases e : m = l
      · rcases k with k | k | k <;> simp [e, out.extend_apply, rest, apart]
      · rcases k with k | k | k <;> simp [e, Ne.symm e, rest, apart]
    · by_cases e : m = l <;> simp [e, rest, apart]
  have determined u u' (wires : ∀ i ∉ List.ofFn fun k => wire a' o' ν l (.inr (.inl k)),
      bits ν u.1 (rest u) i = bits ν u'.1 (rest u') i)
      (regs : ∀ m ≠ l, (𝓑.emb ∘ (rest u).2.2) m = (𝓑.emb ∘ (rest u').2.2) m) : u = u' := by
    have all_wires : bits ν u'.1 (rest u') = bits ν u.1 (rest u) := funext fun i => by
      by_cases output : i ∈ List.ofFn fun k => wire a' o' ν l (.inr (.inl k))
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 output
        simp [rest, apart]
      · exact (wires i output).symm
    have all_regs : 𝓑.emb ∘ (rest u').2.2 = 𝓑.emb ∘ (rest u).2.2 := funext fun m => by
      by_cases e : m = l
      · simp [e, rest, apart]
      · exact (regs m e).symm
    have same := apart_lay (ν := ν) ⟨u.1, rest u⟩ ⟨u'.1, rest u'⟩ _ rfl
      (congrArg (fun z => some ((), z)) (Prod.ext all_wires all_regs))
    obtain ⟨⟨x, r⟩, x', r'⟩ := u, u'
    obtain ⟨rfl, e⟩ := Sigma.mk.inj same
    exact congrArg _ (congrArg Prod.fst ((apart _ l).symm.injective (eq_of_heq e)))
  have call := good.call (wf_call (ν := ν) (l := l)).2 (fun _ => ())
    (fun u => bits ν u.1 (rest u)) (fun u => 𝓑.emb ∘ (rest u).2.2) fun u u' wires regs _ => determined u u' wires regs
  simp only [Gate.read_ofFn, bits_wire, ← place] at call
  exact call

private theorem carries_link (row : InRow ν) : 𝓑.Carries a o True (.of (gates a' o' ν (c l) f l))
    (fun x => link (𝓑.socket a o) (work ρ c f x) l) (lay a' o' ν 𝓑) (lay a' o' ν 𝓑) := by
  have query := target_query (a' := a') (o' := o') (ν := ν) (l := l)
  have result : Injective fun k => wire a' o' ν l (.inr (.inr k)) :=
    inj_wire.comp (Sum.inr_injective.comp Sum.inr_injective)
  rw [gates, List.append_assoc, ← List.append_nil (HGate.copy ..)]
  unfold link
  refine next (carries_block row l.2.le query
      (fun copied => next_idle copied (carries_held (row.2 l).1 fun x s k => bits_wire l (.inl k)))
      (fun x s k => bits_wire l (.inl k)) (fun x s => ?ask) fun _ => rfl)
    (next (carries_call good l) (next (carries_flips (HCirc.flips_copy wf_result)
      (HCirc.all_of.2 fun g hg => wf_link (d := .nil) (f := 0) l g (List.mem_append_right _ hg)) (fun x s => ?copy)
      fun _ _ => rfl) (carries_held (row.2 l).2 fun x s k => bits_wire l (.inr (.inr k)))))
  case ask =>
    refine bits_eq_extend l (by rfl) (fun m e => by simp [e]) (by rfl) ?_
    rintro (k | k | k) <;> simp [query.inj.extend_apply]
  case copy =>
    rw [Gate.flip_ofFn result]
    refine bits_eq_extend l (by rfl) (fun m e => by simp [e]) (by rfl) ?_
    rintro (k | k | k) <;> simp [result.extend_apply, xorBits, Eval.id.answer_eq]

/-- The unit of Lemma 19.4 carries out the printed circuit. -/
theorem carries (row : InRow ν) :
    (unit a' o' ν c f).Carries 𝓑 a o (chain (𝓑.socket a o) j o' (work ρ c f)) (placed ν 𝓑) := by
  have part n (hn : n ≤ j) :
      𝓑.Carries a o True (Hole.Chain.runs ν c f n) (fun x => .iter (S := fun _ => Now a o o' j ρ 𝓑) (fun l =>
      if h : l < j then link (𝓑.socket a o) (work ρ c f x) ⟨l, h⟩ else .map id) n) (lay a' o' ν 𝓑)
        (lay a' o' ν 𝓑) := by
    induction n with
    | zero => exact Compiles.relabel (fun _ => .refl _) apart_lay fun _ _ => rfl
    | succ n ih =>
      simpa [Hole.Chain.runs, Staged.iter, show n < j from hn,
        List.take_succ_eq_append_getElem (show n < (List.finRange j).length by simpa using hn)] using!
        next (ih (by omega)) (carries_link (ν := ν) (c := c) (f := f) good ⟨n, hn⟩ row)
  have out := target_out (a' := a') (o' := o') (ν := ν) (n := j)
  have last := carries_block (𝓑 := 𝓑) (c := c) (f := f) row le_rfl out (target := (·.1.1)) id (fun _ _ _ => rfl)
    (copy := fun s => ((xorBits s.1.1 (first o' s.1.2), s.1.2), s.2)) (fun x s => funext fun i => by
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨m, k, rfl⟩ := wire_cases ν i <;>
        simp [out.inj.extend_apply, scratch_ne_out.symm, wire_ne_out.symm])
    fun _ => rfl
  have whole := next (part j le_rfl) last
  rw [List.take_of_length_le (by simp)] at whole
  have apart : Apart fun p : Σ _ : Fin a' → Bool, _ => lay a' o' ν 𝓑 ⟨p.1, (Equiv.prodAssoc ..).symm p.2⟩ :=
    fun _ _ _ p q => (Equiv.sigmaCongrRight fun _ => (Equiv.prodAssoc ..).symm).injective (apart_lay _ _ _ p q)
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun _ => 𝓑.emb_blank),
    Compiles.renamed (fun _ => (Equiv.prodAssoc ..).symm) (fun _ => .prodAssoc ..) apart apart whole⟩
  change cells ν _ _ i = false
  unfold cells
  rcases ν.symm i with ⟨_, _ | _ | _⟩ | _ <;> rfl

end Chain

/-- Whatever stands in the calls, the unit carries out the circuit of Lemma 19.4 with `j` runs for the algorithm `t`. -/
@[expose]
def _root_.QL.HUnit.Simulates {a' o' : ℕ} {X α : Type} (U : HUnit a' o') (a o j : ℕ) (code : X → Fin a' → Bool)
    (read : (Fin o' → Bool) → α) (t : X → Alg runsSig α) : Prop :=
  ∃ ρ, ∃ work : _ → _ → Fin ρ → Bool,
    (∀ 𝓑 : Plug, 𝓑.Good a o → ∃ e, U.Carries 𝓑 a o (chain (𝓑.socket a o) j o' work) e) ∧
      ∀ x, Chain.Replays (t x) j a o read (work (code x))

/-- Whatever stands in the calls, the unit carries out this circuit of Lemma 19.4; the copy `i` lies in the register
`i`. -/
@[expose] def _root_.QL.HUnit.CarriesChain {a' o' ρ : ℕ} (U : HUnit a' o') (a o j : ℕ)
    (work : (Fin a' → Bool) → List (List Bool) → Fin ρ → Bool) : Prop :=
  ∀ 𝓑 : Plug, 𝓑.Good a o → let 𝓤 := chain (𝓑.socket a o) j o' work
    ∃ e, U.Carries 𝓑 a o 𝓤 e ∧ ∀ g, let y := e (𝓤.zero.1, 𝓤.zero.2.1, g)
      y.1 = (fun _ => false) ∧ List.ofFn y.2 = .ofFn (𝓑.emb ∘ g)

section
open Common
variable {G : Type} [Gates G] {a' o' j : ℕ} {T : HUnit a' o'}

theorem gate_of_mem_on {n} {g : G} {l : List (Fin n)} {p} (hp : p ∈ Placed.on g l) : p.gate = g := by
  unfold Placed.on at hp
  split at hp
  exacts [by rw [List.mem_singleton.1 hp], nomatch hp]

/-- The template of a chain, over gates in which the classical gates are spelled by NOT, CNOT and Toffoli gates. -/
theorem chained_of_spelt [Gates.Matrices G] [Spelling G] (h : T.Chain j)
    (spelt : ∀ {n r} cs t, ∀ p ∈ (HGate.ccx cs t : HGate (Fin n) (Fin r)).placed G,
      Equals p.gate .x ∨ Equals p.gate .cnot ∨ Equals p.gate .ccx) : Chained (T.template G) j := by
  refine ⟨HUnit.r_template.trans h.regs, ?_, h.single.once.template, fun s hs => ?_⟩
  · rw [Template.directions]
    refine (HJob.filterMap_written (q := HGate.flag) fun g => ?_).trans ?_
    · cases g <;> first | rfl | exact List.filterMap_map.trans (List.filterMap_eq_nil_iff.2 fun _ _ => rfl)
    exact (HCirc.flags_on ..).trans (HUnit.flags_expand.trans h.flags)
  · obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 (HJob.steps_written (G := G) ▸ hs)
    obtain ⟨g, hg₀, rfl⟩ := List.mem_map.1 ((congrArg (g ∈ ·) (HCirc.unroll_on ..)).mp hg)
    obtain ⟨cs, t, rfl⟩ | ⟨g', hg', elem, e, f, rfl⟩ := HUnit.mem_expand hg₀
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      exact spelt _ _ p hp
    have := h.classical.unroll g' hg'
    rcases g' with (_ | _ | _) | _ | _ | _ | _ <;> simp only [HGate.Classical, HGate.flag, reduceCtorEq,
      false_and, or_self] at this
    · exact elem.elim
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      exact spelt _ _ p hp
    all_goals
      obtain rfl := List.mem_singleton.1 hs
      trivial

/-- The template of a chain over the gates of the machine. -/
theorem chained_machine (h : T.Chain j) : Chained T.template j := by
  refine chained_of_spelt h fun cs t p hp => ?_
  have same {γ l} (hp : p ∈ Placed.on γ l) : Equals p.gate γ := gate_of_mem_on hp ▸ ⟨rfl, fun _ _ => rfl⟩
  simp only [HGate.placed, Gate.placed_machine, Gate.native, List.mem_append, or_assoc] at hp
  exact hp.imp same (.imp same same)

end

section
variable [HMode] [Phase] {k l w a o j : ℕ} {U : HUnit (k * l) (k * w)} {t : Coset k l → Alg runsSig (Coefficients k)}
  (h : U.Simulates a o j (vecBits _) (coefOf k w) t)
include h

omit [HMode] [Phase] in
theorem _root_.QL.HUnit.Simulates.builds : Builds a o (decoderOf j t) U := fun 𝓑 ready =>
  have ⟨ρ, work, carries, replays⟩ := h
  have ⟨e, carries⟩ := carries 𝓑 ready.good
  ⟨_, e, carries, w, rfl, rfl, _, .rfl, ρ, work, rfl, replays⟩

/-- The unit in the trusted format is a written form of the decoder, and its elementary gates are the written steps. -/
theorem _root_.QL.HUnit.Simulates.builds_written (wf : U.WF a o) (chain : U.Chain j) :
    Builds a o (decoderIn (enc (U.template, UnaryNumber.mk w)) t) U.expand := fun 𝓑 ready => by
  obtain ⟨ρ, work, carries, replays⟩ := h
  have stepwise := HUnit.carries_socket ready.good
    (fun g ψ y h => by simpa [circuitOperator] using applies_native _ [g] ψ y h) wf.expand
    (chain.plain wf).hgates_template
  have native := wf.mono (ph' := .all) .refl fun _ => trivial
  let _ := Phase.all
  refine ⟨_, _, stepwise, j, w, ρ, _, _, work, U.template.blocks, rfl, rfl, rfl, chained_machine chain,
    native.template, native.reads_template, rfl, replays, ?_⟩
  rintro C hC rfl rfl
  obtain ⟨_, single⟩ := carries (.single (C.box hC C.blank .trivial)) Plug.good_single
  exact Plug.socket_single hC C.blank .trivial ▸ single.template native

end

variable [HMode] [Phase] {Γ : Ctx} {k l w a o j c : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok) (hk : PolyU Γ k) (hl : PolyU Γ l)
  (hw : PolyU Γ w) (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j)
include hΓ hk hl hw ha ho hj

/-- P02 Lemma 19.4; P03 Lemma 2.4, for a family of algorithms that read `c` coins and run a circuit with `a` input and
`o` output bits. The circuit of the decoder applies the given circuit `j` times, once to each copy of the advice, and
all its other gates are classical reversible gates (`HUnit.Chain`); its vector consists of a qubit in the state
`(|0⟩ + |1⟩)/√2` for each coin, qubits in the state `|0⟩` and the copies of the advice (`HUnit.plusBox`). It has the law
of the algorithm if there are at most `j` runs and the coefficients of the outputs have at most `w` bits. -/
theorem exists_chain_decoder (hc : PolyU Γ c)
    {t : ∀ x : (Γ.all fun i => Coset (k i) (l i) × (Fin (c i) → Bool)).ι, Alg runsSig (Coefficients (k x.1))}
    (fast : Brisk (Γ.all fun i => Coset (k i) (l i) × (Fin (c i) → Bool)) (fun x => runsAns (o x.1)) t) :
    ∃ T : ∀ i, HUnit (k i * l i + c i) (k i * w i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧ ∀ i,
      (T i).WF (a i) (o i) ∧ (T i).Chain (j i) ∧ (∃ ρ, ∃ work : _ → _ → Fin ρ → Bool,
        (T i).CarriesChain (a i) (o i) (j i) work ∧ ∀ z, let t := t ⟨i, z, trivial⟩
          t.total (runsAns (o i)) 1 ≤ j i → (t.Sure (runsAns (o i)) fun v => ∀ b, 2 * |v b| < 2 ^ w i) →
          Chain.Replays t (j i) (a i) (o i) (coefOf (k i) (w i)) (work (Fin.append (vecBits _ z.1) z.2))) ∧
      ∀ wf (β : HBox (a i) (o i)) x μ,
        (∀ r, let t := t ⟨i, (x, r), trivial⟩
          t.total (runsAns (o i)) 1 ≤ j i ∧ t.Sure (runsAns (o i)) (fun v => ∀ b, 2 * |v b| < 2 ^ w i) ∧
            t.Dist (runsLaws β) (μ r)) →
        (boxDecoder ((T i).plusBox wf β)).law x = (PMF.uniformOfFintype _).bind μ := by
  have hkl := hk.un_mul hl
  have h₂ : Small Γ (fun i => Fin (c i) → Bool) fun _ _ => True :=
    (Small.pi (.fin hc) .all_bool).mono fun _ _ _ _ => trivial
  have split : Poly (Γ.all fun i => Fin (k i * l i + c i) → Bool) fun x =>
      (vecOfBits (k x.1) (l x.1) _ fun b => x.2.1 (.castAdd _ b), fun b => x.2.1 (.natAdd _ b)) :=
    (poly_coset hk.weaken hl.weaken (by poly)).mk (by poly)
  obtain ⟨T, hT, cost, e⟩ := fast.exists_chainUnit (code := fun _ z => Fin.append (vecBits _ z.1) z.2)
    (post := fun i => coefBits (w i)) hΓ (((small_cos hk hl).prod h₂).mono fun _ _ _ => ⟨trivial, trivial⟩) ha ho hj
    (hkl.un_add hc) (hk.un_mul hw) (fun le _ bits => (split.le (le.cut bits fun _ => trivial)).congr fun _ => by
      simp [vecOfBits_vecBits le_rfl]) (poly_coefBits hk.weaken hw.weaken .var)
  refine ⟨T, hT, cost, fun i => ⟨(e i).wf, (e i).chain, ?_, fun wf β x μ h => ?_⟩⟩
  · obtain ⟨_, _, ν, code, fuel, same, row, replays⟩ := (e i).replays
    refine ⟨_, _, fun 𝓑 good => ?_, fun z runs small => replays z _ runs fun v hv => coefOf_coefBits (small v hv)⟩
    have carries := Chain.carries (a' := k i * l i + c i) (o' := k i * w i) (c := code) (f := fuel) good row
    exact same ▸ ⟨_, carries, fun _ => ⟨congrArg Prod.fst carries.1, rfl⟩⟩
  same_draws [law_boxDecoder, HUnit.law_plusBox] with r
  obtain ⟨runs, small, hμ⟩ := h r
  rw [(e i).law wf β (x, r) (μ r) runs hμ, PMF.map_comp]
  refine (PMF.bind_congr_support fun v hv => congrArg PMF.pure ?_).trans (PMF.map_id _)
  exact coefOf_coefBits (small v ((hμ.out hv).mono (StandsFor.hole_once (β := β)).laws))

/-- The case of an algorithm without coins. -/
theorem exists_chain_decoder₀ {t : ∀ x : (Γ.all fun i => Coset (k i) (l i)).ι, Alg runsSig (Coefficients (k x.1))}
    (fast : Brisk (Γ.all fun i => Coset (k i) (l i)) (fun x => runsAns (o x.1)) t)
    (runs : ∀ x, (t x).total (runsAns (o x.1)) 1 ≤ j x.1)
    (small : ∀ x, (t x).Sure (runsAns (o x.1)) fun v => ∀ b, 2 * |v b| < 2 ^ w x.1) :
    ∃ T : ∀ i, HUnit (k i * l i) (k i * w i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧ ∀ i, (T i).WF (a i) (o i) ∧
      (T i).Chain (j i) ∧ (T i).Simulates (a i) (o i) (j i) (vecBits _) (coefOf _ _) (fun x => t ⟨i, x, trivial⟩) ∧
      ∀ wf (β : HBox (a i) (o i)) x μ, (t ⟨i, x, trivial⟩).Dist (runsLaws β) μ →
        (boxDecoder ((T i).box wf β)).law x = μ := by
  let Δ := Γ.all fun i => Coset (k i) (l i) × (Fin 0 → Bool)
  let φ (x : Δ.ι) : (Γ.all fun i => Coset (k i) (l i)).ι := ⟨x.1, x.2.1.1, trivial⟩
  have hφ : Δ.Le (Γ.all fun i => Coset (k i) (l i)) φ := Ctx.Le.refl.ext.cut Poly.var.fst fun _ => trivial
  have fast' : Brisk Δ (fun x => runsAns (o x.1)) fun x => t (φ x) := fast.le hφ
  obtain ⟨T, hT, cost, e⟩ := exists_chain_decoder (c := fun _ => 0) (t := fun x => t (φ x)) hΓ hk hl hw ha ho hj
    (.un_const 0) fast'
  refine ⟨T, hT, cost, fun i => ?_⟩
  obtain ⟨wf, chained, ⟨ρ, work, carries, replays⟩, law⟩ := e i
  refine ⟨wf, chained, ⟨ρ, work, fun 𝓑 good => (carries 𝓑 good).imp fun _ h => h.1, fun x => ?_⟩,
    fun wf β x μ hμ => ?_⟩
  · simpa only [Fin.append_right_nil _ _ rfl] using!
      replays (x, Fin.elim0) (runs ⟨i, x, trivial⟩) (small ⟨i, x, trivial⟩)
  have no_coin := law wf β x (fun _ => μ) fun _ => ⟨runs ⟨i, x, trivial⟩, small ⟨i, x, trivial⟩, hμ⟩
  simp only [law_boxDecoder, HUnit.law_plusBox, Fin.append_right_nil _ _ rfl, PMF.bind_const] at no_coin
  exact (law_boxDecoder ..).trans no_coin

end QL.P02
