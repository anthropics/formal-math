/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Basic
import QL.Comb.Fun
import QL.Comb.List.Basic
import Crypto.Util.List

/-! # The action of templates -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket

variable {ι κ ρ σ : Type} {a o a' o' : ℕ} {β : HBox a o}

theorem HBox.isUnitary_dir (β : HBox a o) (b x) : IsUnitary (β.dir b x) := by
  cases b
  exacts [β.unitary x, (β.unitary x).adj]

theorem HBox.dir_not (β : HBox a o) (b x) : β.dir (!b) x = (β.dir b x)ᴴ := by cases b <;> simp [HBox.dir]

/-- A basis state. -/
noncomputable abbrev HAmp.ket {W : Type} (x : (ι → Bool) × (ρ → W)) : HAmp ι ρ W := Amp.ket x

theorem Hole.flatten_replicate_flatMap {α β : Type} (k : ℕ) (l : List α) (f : α → List β) :
    (List.replicate k (l.flatMap f)).flatten = (List.replicate k l).flatten.flatMap f := by
  induction k <;> simp [List.replicate_succ, *]

namespace HGate

open Gate (read put part read_put_of_disjoint put_read read_map put_map)

theorem map_map {μ τ : Type} (g : HGate ι ρ) (e : ι → κ) (f : ρ → σ) (e' : κ → μ) (f' : σ → τ) :
    (g.map e f).map e' f' = g.map (fun i => e' (e i)) fun k => f' (f k) := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> simp [map, Gate.map, Function.comp_def]

theorem targets_map (g : HGate ι ρ) (e : ι → κ) (f : ρ → σ) : (g.map e f).targets = g.targets.map e := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> rfl

theorem cost_pos (g : HGate ι ρ) : 0 < g.cost := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> simp [cost, Gate.cost, xorCost]

theorem named_map (g : HGate ι ρ) (e : ι → κ) (f : ρ → σ) : (g.map e f).named = g.named.map e := by
  cases g <;> simp [map, named, Gate.wires_map]

theorem Elem.map {g : HGate ι ρ} (h : g.Elem) (e : ι → κ) (f : ρ → σ) : (g.map e f).Elem := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> exact h

variable [DecidableEq ι] [DecidableEq ρ] {y : ι → Bool}

theorem extend_swap {α : Type} [DecidableEq κ] {e : ι → κ} (he : e.Injective) (u : ι → α) (y : κ → α) (i i') :
    Function.extend e u y ∘ Equiv.swap (e i) (e i') = Function.extend e (u ∘ Equiv.swap i i') y :=
  (he.extend_eq (fun k => by simp [he.extend_apply, he.swap_apply]) fun j hj => (congrArg _
    (Equiv.swap_apply_of_ne_of_ne (hj i).symm (hj i').symm)).trans
      (Function.extend_apply' _ _ _ (not_exists.2 hj))).symm

theorem act_gate (g : Gate ι) (ψ : HAmp ι ρ β.W) (p) :
    (gate g).act β ψ p = g.act (ex := β.env) (fun z => ψ (z, p.2)) p.1 := rfl

theorem act_named (b ins outs r k) (ψ : HAmp ι ρ β.W) (p) : (call b ins outs r k).act β ψ p =
    ((β.named k).dir b (read a ins p.1) *ᵥ fun u => ψ (put outs u.1 p.1, Function.update p.2 r u.2))
      (read o outs p.1, p.2 r) := by
  simp [act, mulVec, dotProduct]

theorem act_call (b ins outs r) (ψ : HAmp ι ρ β.W) (p) : (call b ins outs r).act β ψ p =
    (β.dir b (read a ins p.1) *ᵥ fun u => ψ (put outs u.1 p.1, Function.update p.2 r u.2)) (read o outs p.1, p.2 r) :=
  act_named ..

theorem act_ext (f b ins outs) (ψ : HAmp ι ρ β.W) (p) : (gate (.ext f b ins outs)).act β ψ p =
    (β.env.dir f b (read f.a ins p.1) *ᵥ fun u => ψ (put outs u p.1, p.2)) (read f.o outs p.1) :=
  Gate.act_ext (ex := β.env) ..

theorem act_call_ket {b ins outs} {k : ρ} (wf : Gate.Ports a o ins outs) (y : ι → Bool)
    (h : ρ → β.W) : (call b ins outs k).act β (.ket (y, h)) =
      ∑ p, β.dir b (read a ins y) p (read o outs y, h k) • .ket (put outs p.1 y, Function.update h k p.2) := by
  classical
  obtain ⟨-, len, -, nd, dis⟩ := wf
  simp only [Amp.ket_eq]
  exact (funext (act_call _ _ _ _ _)).trans (((part len nd).prod (.coord k)).steer_single
    (U := fun p => β.dir b (read a ins p.1)) (fun _ _ => congrArg _ (read_put_of_disjoint dis _)) _)

/-- A gate sees the foreign gates of its mode only. -/
theorem WF.act_over [mode : HMode] [ph : Phase] {g : HGate ι ρ} (hg : g.WF a' o') {E : HEnv}
    (hE : ∀ f, mode.ext f → E.V f = β.env.V f) : g.act (β.over E) = g.act β := by
  cases g with
  | gate g => simp only [act, Gate.WF.act_congr hg (ex := E) (ex' := β.env) fun f _ => hE f]
  | _ => rfl

theorem act_map [DecidableEq κ] [DecidableEq σ] (g : HGate ι ρ) {e : ι → κ} {f : ρ → σ} (he : e.Injective)
    (hf : f.Injective) (ψ : HAmp κ σ β.W) (u : ι → Bool) (v : ρ → β.W) (y : κ → Bool) (h : σ → β.W) :
    (g.map e f).act β ψ (Function.extend e u y, Function.extend f v h) =
      g.act β (fun p => ψ (Function.extend e p.1 y, Function.extend f p.2 h)) (u, v) := by
  cases g with
  | gate g => exact Gate.act_map (ex := β.env) g he ..
  | call => simp only [map, act_named, read_map he, put_map he, hf.update_extend, hf.extend_apply]
  | swap c => cases hc : u c <;> simp [map, act, he.extend_apply, hc, extend_swap hf]
  | zero => simp [map, act, he.extend_apply, hf.extend_apply, he.update_extend]

/-- The gate applies a unitary operator to a part of the state, and its inverse the inverse operator. -/
private def Steers (β : HBox a o) (g : HGate ι ρ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (L : Lens _ B) (U : _ → Matrix B B ℂ) (g' : HGate ι ρ),
    g.inv = [g'] ∧ (∀ x, IsUnitary (U x)) ∧ (∀ x u, U (L.put x u) = U x) ∧ (∀ ψ, g.act β ψ = L.steer U ψ) ∧
      (∀ ψ, g'.act β ψ = L.steer (fun x => (U x)ᴴ) ψ) ∧ ∀ p u, ∀ i ∉ g.targets, (L.put p u).1 i = p.1 i

private theorem steers_call {b} {ins outs : List ι} {r : ρ} {k} (hg : Gate.Ports a o ins outs) (β : HBox a o) :
    (call b ins outs r k).Steers β :=
  have ⟨_, len, _, nodup, apart⟩ := hg
  ⟨_, _, inferInstance, (part len nodup).prod (.coord r), fun p => (β.named k).dir b (read a ins p.1), _, rfl,
    fun _ => (β.named k).isUnitary_dir .., fun _ _ => congrArg _ (read_put_of_disjoint apart _),
    fun _ => funext (act_named _ _ _ _ _ _), fun _ => funext fun _ => by rw [act_named, HBox.dir_not]; rfl,
    fun _ _ _ hi => ite_eq_right hi⟩

/-- The gates that permute the basis states do so by an involution that keeps the wires other than the targets. -/
private theorem exists_perm [HMode] [Phase] {g : HGate ι ρ} (hg : g.WF a o) (β : HBox a o) :
    (∃ g', g = gate g') ∨ g.Steers β ∨
      g.inv = [g] ∧ ∃ f, g.act β = .funLeft ℂ ℂ f ∧ f.Involutive ∧ ∀ p, ∀ i ∉ g.targets, (f p).1 i = p.1 i := by
  cases g with
  | gate g => exact .inl ⟨_, rfl⟩
  | call => exact .inr (.inl (steers_call hg.2 β))
  | zero r t =>
    exact .inr (.inr ⟨rfl, _, rfl, fun p => by simp,
      fun p i hi => Function.update_of_ne (by simpa [targets] using hi) ..⟩)
  | swap c r r' =>
    refine .inr (.inr ⟨rfl, _, rfl, fun p => ?_, fun _ _ _ => rfl⟩)
    cases hc : p.1 c <;> simp [hc, Function.comp_def]

private theorem braket_act [HMode] [Phase] [Fintype ι] [Fintype ρ] {g : HGate ι ρ} (hg : g.WF a o)
    (φ ψ : HAmp ι ρ β.W) :
    braket (g.act β φ) (g.act β ψ) = braket φ ψ := by
  obtain ⟨g, rfl⟩ | ⟨_, _, _, L, U, -, -, unitary, rest, e, -⟩ | ⟨-, f, e, hf, -⟩ := exists_perm hg β
  · let _ := β.env
    have := fun h => braket_unitary (Gate.WF.isUnitary hg) (fun z => φ (z, h)) fun z => ψ (z, h)
    simp only [Gate.op_mulVec hg] at this
    simp only [braket, dotProduct, Fintype.sum_prod_type_right] at this ⊢
    exact Finset.sum_congr rfl fun h _ => this h
  · rw [e, e, L.braket_steer rest, L.steer_steer rest unitary]
  · rw [e]; exact Equiv.sum_comp hf.toPerm fun p => star (φ p) * ψ p

private theorem act_ne_zero [HMode] [Phase] {g : HGate ι ρ} (hg : g.WF a o) {ψ : HAmp ι ρ β.W} {p}
    (h : g.act β ψ p ≠ 0) :
    ∃ q, ψ q ≠ 0 ∧ ∀ i ∉ g.targets, q.1 i = p.1 i := by
  obtain ⟨g, rfl⟩ | ⟨_, _, _, L, U, -, -, -, -, e, -, keeps⟩ | ⟨-, f, e, -, hf⟩ := exists_perm hg β
  · by_contra! H
    have z (y : ι → Bool) (hy : ∀ i ∉ (gate g : HGate ι ρ).targets, y i = p.1 i) : ψ (y, p.2) = 0 :=
      by_contra fun h => let ⟨i, hi, ne⟩ := H _ h; ne (hy i hi)
    refine h ?_
    cases g with
    | h i =>
      have e (b) := z (Function.update p.1 i b) fun j hj => Function.update_of_ne (List.ne_of_not_mem_cons hj) ..
      simp [act_gate, Gate.act_h, e]
    | t i => simp [act_gate, Gate.act_t, z p.1 fun _ _ => rfl]
    | xor _ _ _ outs => exact z _ fun j hj => by simp [Gate.flip, show j ∉ outs from hj]
    | ccx => exact z _ fun j hj => Function.update_of_ne (List.ne_of_not_mem_cons hj) ..
    | ext =>
      obtain ⟨u, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((act_ext ..).symm.trans_ne h)
      exact (right_ne_zero_of_mul h (z _ fun _ hi => ite_eq_right hi)).elim
  · obtain ⟨u, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ψ ▸ h)
    exact ⟨_, right_ne_zero_of_mul h, keeps p u⟩
  · exact ⟨f p, by rwa [e] at h, hf p⟩

end HGate

/-- On the basis states `G s` the map `L'` does what `L` does on the basis states `s`. -/
@[expose] def Pulls {S S' : Type} (L' : (S' → ℂ) →ₗ[ℂ] S' → ℂ) (G : S → S') (L : (S → ℂ) →ₗ[ℂ] S → ℂ) : Prop :=
  ∀ χ, L' χ ∘ G = L (χ ∘ G)

theorem Pulls.trans {S S' S'' : Type} {L'' L' L} {G' : S' → S''} {G : S → S'} (h' : Pulls L'' G' L')
    (h : Pulls L' G L) :
    Pulls L'' (G' ∘ G) L := fun χ => (congrArg (· ∘ G) (h' χ)).trans (h _)

namespace HCirc

variable {C D : HCirc ι ρ} {l : List (HGate ι ρ)} {P : HGate ι ρ → Prop}

@[simp] theorem unroll_nil : unroll ([] : HCirc ι ρ) = [] := rfl

@[simp] theorem unroll_append : (C ++ D).unroll = C.unroll ++ D.unroll := by simp [unroll]

@[simp] theorem unroll_of : (of l).unroll = l := by simp [unroll, of]

theorem unroll_rep (k : ℕ) : (C.rep k).unroll = (List.replicate k C.unroll).flatten := by simp [unroll, rep]

theorem unroll_on (e : ι → κ) (f : ρ → σ) : (C.on e f).unroll = C.unroll.map (HGate.map e f) := by
  simp [unroll, on, List.flatMap_map, List.map_flatMap]

theorem unroll_adj : C.adj.unroll = C.unroll.reverse.flatMap HGate.inv := by
  have e (k : ℕ) (l : List (HGate ι ρ)) : (List.replicate k (l.reverse.flatMap HGate.inv)).flatten =
      (List.replicate k l).flatten.reverse.flatMap HGate.inv := by
    simp [List.reverse_flatten, List.flatMap_def, List.map_flatten, List.flatten_flatten]
  simp only [unroll, adj, List.flatMap_map, e, List.reverse_flatMap, List.flatMap_assoc, Function.comp_def]

theorem unroll_flatMap {X : Type} {l : List X} {F : X → HCirc ι ρ} :
    unroll (l.flatMap F) = l.flatMap fun x => (F x).unroll := List.flatMap_assoc

theorem on_on {μ τ : Type} (C : HCirc ι ρ) (e : ι → κ) (f : ρ → σ) (e' : κ → μ) (f' : σ → τ) :
    (C.on e f).on e' f' = C.on (fun i => e' (e i)) fun k => f' (f k) := by
  simp [on, HGate.map_map, Function.comp_def]

theorem on_id (C : HCirc ι ρ) : (C.on (fun i => i) fun k => k) = C := by
  have same (g : HGate ι ρ) : (g.map (fun i => i) fun k => k) = g := by
    rcases g with (_ | _ | _) | _ | _ | _ <;> simp [HGate.map, Gate.map]
  simp [on, funext same]

theorem on_append (C D : HCirc ι ρ) (e : ι → κ) (f : ρ → σ) : (C ++ D).on e f = C.on e f ++ D.on e f := List.map_append

theorem small_on (C : Circ ι) (e : ι → κ) (f : ρ → σ) : (small C).on e f = small (C.on e) := by
  simp [small, of, on, Circ.on, HGate.map, Function.comp_def]

/-- Each gate is replaced by a list, block by block. -/
theorem flatMap_blocks {α : Type} (C : HCirc ι ρ) (p : HGate ι ρ → List α) :
    ((C.map fun b => (b.1, b.2.flatMap p)).flatMap fun b => (List.replicate b.1 b.2).flatten) = C.unroll.flatMap p := by
  simp only [unroll, List.flatMap_map, List.flatMap_assoc, Hole.flatten_replicate_flatMap]

theorem All.unroll (h : C.All P) : ∀ g ∈ C.unroll, P g := by
  intro g hg
  simp only [HCirc.unroll, List.mem_flatMap, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨b, hb, _, ⟨-, rfl⟩, hg⟩ := hg
  exact h b hb g hg

@[simp] theorem all_nil : All ([] : HCirc ι ρ) P := nofun

@[simp] theorem all_append : (C ++ D).All P ↔ C.All P ∧ D.All P := List.forall_mem_append

@[simp] theorem all_of : (of l).All P ↔ ∀ g ∈ l, P g := by simp [All, of]

theorem All.rep (h : C.All P) (k : ℕ) : (C.rep k).All P := by
  simpa [All, HCirc.rep] using h.unroll

theorem All.flatMap {α : Type} {u : List α} {f : α → HCirc ι ρ} (h : ∀ x ∈ u, (f x).All P) : All (u.flatMap f) P :=
  fun b hb =>
  let ⟨x, hx, hb⟩ := List.mem_flatMap.1 hb; h x hx b hb

theorem All.adj (h : C.All P) (H : ∀ g, P g → ∀ g' ∈ g.inv, P g') : C.adj.All P :=
  List.forall_mem_map.2 fun b hb g hg =>
    let ⟨g', h', hg⟩ := List.mem_flatMap.1 hg; H g' (h b (List.mem_reverse.1 hb) g' (List.mem_reverse.1 h')) g hg

theorem All.on {Q} (h : C.All P) {e : ι → κ} {f : ρ → σ} (H : ∀ g, P g → Q (g.map e f)) : (C.on e f).All Q :=
  List.forall_mem_map.2 fun b hb => List.forall_mem_map.2 fun g hg => H g (h b hb g hg)

theorem elem_on (h : C.All HGate.Elem) (e : ι → κ) (f : ρ → σ) : (C.on e f).All HGate.Elem :=
  h.on fun _ hg => hg.map e f

theorem WF.small [mode : HMode] [Phase] {_ : Extra} {C : Circ ι} (h : C.WF)
    (le : ∀ {f}, Extra.allows f → mode.ext f := by nofun) : (small C : HCirc ι ρ).WF a o :=
  all_of.2 (List.forall_mem_map.2 (h.le fun _ _ => le))

theorem wf_nots [HMode] [Phase] (l : List ι) : (of (l.map (.ccx [])) : HCirc ι ρ).WF a o :=
  all_of.2 (List.forall_mem_map.2 fun _ _ => ⟨zero_le_two, .nil, nofun⟩)

theorem WF.adj [HMode] [Phase] (h : C.WF a o) : C.adj.WF a o := All.adj h fun g hg => by
  rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, HGate.WF, Gate.WF, Allowed.ok]

theorem WF.on [HMode] [Phase] (h : C.WF a o) {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective) :
    (C.on e f).WF a o := All.on h fun g this => by
  cases g with
  | gate g => exact Gate.WF.map this he
  | call => exact this.imp_right (·.map he)
  | zero => exact this
  | swap => exact ⟨this.1, hf.ne this.2⟩

/-- What is well formed in some mode is well formed when more gates are allowed. -/
theorem WF.mono {m m' : HMode} {ph ph' : Phase} (h : C.WF (mode := m) (ph := ph) a o) (le : m.Le m')
    (phase : ph.allow → ph'.allow := by exact id) : C.WF (mode := m') (ph := ph') a o := fun b hb g hg => by
  have := h b hb g hg
  cases g with
  | gate => exact Gate.WF.le this phase fun f _ => le.ext f
  | zero => exact le.allow this
  | swap => exact ⟨le.allow this.1, this.2⟩
  | call => exact this.imp_left fun two k => ⟨le.allow (two k).1, le.two (two k).1 (two k).2⟩

theorem Reads.adj {S} (h : C.Reads S) : C.adj.Reads S := All.adj h fun g hg => by
  rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, HGate.targets, Gate.targets]

theorem Reads.on {S S'} (h : C.Reads S) {e : ι → κ} (f : ρ → σ) (H : ∀ i, S' (e i) → S i) : (C.on e f).Reads S' :=
  All.on h fun g hg => by rw [g.targets_map, List.forall_mem_map]; exact fun i hi hS => hg i hi (H i hS)

theorem countP_on {p q} (e : ι → κ) (f : ρ → σ) (h : ∀ g, p (HGate.map e f g) = q g) :
    (C.on e f).unroll.countP p = C.unroll.countP q := by
  rw [unroll_on, List.countP_map]
  exact congrArg (List.countP · _) (funext h)

theorem countP_adj {p} (h : ∀ g : HGate ι ρ, g.inv.countP p = [g].countP p) :
    C.adj.unroll.countP p = C.unroll.countP p := by
  rw [unroll_adj, List.countP_flatMap, Function.comp_def, funext h, ← Function.comp_def, ← List.countP_flatMap,
    List.flatMap_singleton', List.countP_reverse]

theorem uses_on (e : ι → κ) (f : ρ → σ) : (C.on e f).uses = C.uses.map (Prod.map id f) := by
  have (g : HGate ι ρ) : (g.map e f).use = g.use.map (Prod.map id f) := by cases g <;> rfl
  simp [uses, unroll_on, List.filterMap_map, List.map_filterMap, this]

theorem uses_adj : C.adj.uses = C.uses.reverse.map (Prod.map not id) := by
  simp only [uses, unroll_adj]
  induction C.unroll with
  | nil => rfl
  | cons g l ih =>
    rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, HGate.use, List.filterMap_cons]

theorem map_fst_uses : C.uses.map Prod.fst = C.flags := by
  have (g : HGate ι ρ) : g.use.map Prod.fst = g.flag := by cases g <;> rfl
  simp [uses, flags, List.map_filterMap, this]

theorem length_uses : C.uses.length = C.calls := by rw [calls, ← map_fst_uses, List.length_map]

theorem flags_on (e : ι → κ) (f : ρ → σ) : (C.on e f).flags = C.flags := by
  rw [← map_fst_uses, uses_on, List.map_map, ← map_fst_uses]; rfl

@[simp] theorem calls_append : (C ++ D).calls = C.calls + D.calls := by simp [calls, flags]

@[simp] theorem calls_small (C : Circ ι) : (small C : HCirc ι ρ).calls = 0 := by
  simp [calls, flags, small, HGate.flag]

@[simp] theorem calls_rep (k : ℕ) : (C.rep k).calls = k * C.calls := by
  simp [calls, flags, unroll_rep, List.filterMap_flatten]

@[simp] theorem calls_on (e : ι → κ) (f : ρ → σ) : (C.on e f).calls = C.calls := congrArg List.length (flags_on e f)

@[simp] theorem calls_adj : C.adj.calls = C.calls := by simp [← length_uses, uses_adj]

@[simp] theorem cost_append : (C ++ D).cost = C.cost + D.cost := by simp [cost]

@[simp] theorem cost_rep (k : ℕ) : (C.rep k).cost = k * C.cost := by
  simp [cost, unroll_rep, List.map_flatten, List.sum_flatten]

@[simp] theorem cost_on (e : ι → κ) (f : ρ → σ) : (C.on e f).cost = C.cost := by
  have (g : HGate ι ρ) : (g.map e f).cost = g.cost := by
    rcases g with (_ | _ | _) | _ | _ | _ <;> simp [HGate.map, HGate.cost, Gate.map, Gate.cost]
  simp [cost, unroll_on, Function.comp_def, this]

/-- A weight that the inverse of a gate has at most seven times. -/
theorem sum_inv_le {w : HGate ι ρ → ℕ} (h : ∀ g : HGate ι ρ, (g.inv.map w).sum ≤ 7 * w g) (l : List (HGate ι ρ)) :
    ((l.reverse.flatMap HGate.inv).map w).sum ≤ 7 * (l.map w).sum := by
  rw [sum_map_flatMap, List.map_reverse, List.sum_reverse, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun g _ => h g

theorem cost_adj_le : C.adj.cost ≤ 7 * C.cost := by
  rw [cost, unroll_adj]
  refine sum_inv_le (fun g => ?_) _
  rcases g with (_ | _ | _) | _ | _ | _ <;> simp [HGate.inv, Gate.inv, HGate.cost, Gate.cost]
  omega

theorem length_unroll_le : C.unroll.length ≤ C.cost :=
  (List.length_map _).ge.trans (List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun g _ => g.cost_pos))

theorem calls_le_cost : C.calls ≤ C.cost := (List.length_filterMap_le ..).trans length_unroll_le

/-- Each gate `g` is replaced by the gates `R g`. -/
@[expose]
def replace (R : HGate ι ρ → List (HGate ι ρ)) (C : HCirc ι ρ) : HCirc ι ρ := C.map fun b => (b.1, b.2.flatMap R)

section
variable {R : HGate ι ρ → List (HGate ι ρ)}

theorem unroll_replace : (C.replace R).unroll = C.unroll.flatMap R := flatMap_blocks ..

theorem All.replace {Q} (h : C.All P) (hR : ∀ g, P g → ∀ g' ∈ R g, Q g') : (C.replace R).All Q :=
  List.forall_mem_map.2 fun b hb => List.forall_mem_flatMap.2 fun g hg => hR g (h b hb g hg)

theorem uses_replace (hR : ∀ g, (of (R g)).uses = (of [g]).uses) : (C.replace R).uses = C.uses := by
  simp only [uses, unroll_of] at hR
  rw [uses, unroll_replace, List.filterMap_flatMap, funext hR, ← List.filterMap_flatMap, List.flatMap_singleton', uses]

theorem countP_replace {p} (hR : ∀ g, (R g).countP p = [g].countP p) :
    (C.replace R).unroll.countP p = C.unroll.countP p := by
  rw [unroll_replace, List.countP_flatMap, Function.comp_def, funext hR, ← Function.comp_def, ← List.countP_flatMap,
    List.flatMap_singleton']

theorem cost_replace_le {m : ℕ} (hR : ∀ g ∈ C.unroll, (of (R g)).cost ≤ m * g.cost) :
    (C.replace R).cost ≤ m * C.cost := by
  simp only [cost, unroll_of, unroll_replace, sum_map_flatMap, ← List.sum_map_mul_left] at hR ⊢
  exact List.sum_le_sum hR

end

@[simp] theorem cost_small (C : Circ ι) : (small C : HCirc ι ρ).cost = C.cost := by
  simp [cost, small, Circ.cost, HGate.cost, Function.comp_def]

/-- The gates on the visible wires are replaced by circuits. -/
@[expose] def _root_.QL.HGate.lift (f : Gate ι → Circ ι) : HGate ι ρ → List (HGate ι ρ)
  | .gate γ => (f γ).map .gate
  | g => [g]

section
variable {f : Gate ι → Circ ι}

theorem _root_.QL.HGate.forall_lift {g : HGate ι ρ} (gates : ∀ γ, g = .gate γ → ∀ γ' ∈ f γ, P (.gate γ'))
    (other : g.regs ≠ [] → P g) : ∀ g' ∈ g.lift f, P g' := by
  cases g
  · exact List.forall_mem_map.2 (gates _ rfl)
  all_goals exact List.forall_mem_singleton.2 (other nofun)

theorem uses_lift : (C.replace (HGate.lift f)).uses = C.uses := uses_replace fun g => by
  cases g <;> simp [uses, HGate.lift, HGate.use, Function.comp_def, List.filterMap_cons]

theorem calls_lift : (C.replace (HGate.lift f)).calls = C.calls := by rw [← length_uses, uses_lift, length_uses]

theorem countP_lift {p} (h : ∀ γ, p (.gate γ) = false) :
    (C.replace (HGate.lift f)).unroll.countP p = C.unroll.countP p := countP_replace fun g => by
  cases g <;> simp [HGate.lift, h]

theorem cost_lift_le {m : ℕ} (pos : 1 ≤ m) (h : ∀ γ, (f γ).cost ≤ m * γ.cost) :
    (C.replace (HGate.lift f)).cost ≤ m * C.cost := cost_replace_le fun g _ => by
  cases g
  · exact (cost_small _).trans_le (h _)
  all_goals simpa [cost, HGate.lift] using Nat.le_mul_of_pos_left _ pos

/-- The gates that name registers are kept, so the new mode must allow them. -/
theorem WF.lift {m m' : HMode} {ph ph' : Phase} (h : C.WF (mode := m) (ph := ph) a o) (kept : C.All P)
    (le : (m.over m'.ext).Le m') (gates : ∀ γ, γ.WF (al := .both m.ext) (ph := ph) → P (.gate γ) →
      (f γ).WF (al := .both m'.ext) (ph := ph')) : (C.replace (HGate.lift f)).WF (mode := m') (ph := ph') a o :=
  All.replace (P := fun g => g.WF (mode := m) (ph := ph) a o ∧ P g) (fun b hb g hg => ⟨h b hb g hg, kept b hb g hg⟩)
    fun g ⟨wf, hg⟩ => HGate.forall_lift (by rintro γ rfl; exact gates γ wf hg) fun named => by
      cases g
      exacts [(named rfl).elim, wf.imp_left fun two k => ⟨le.allow (two k).1, le.two (two k).1 (two k).2⟩,
        le.allow wf, wf.imp_left le.allow]

end

variable [DecidableEq ι] [DecidableEq ρ]

theorem act_congr (β : HBox a o) (h : C.unroll = D.unroll) : C.act β = D.act β := by rw [act, act, h]

@[simp] theorem act_append (ψ : HAmp ι ρ β.W) : act β (C ++ D) ψ = D.act β (C.act β ψ) := by
  simp only [act, unroll_append]
  induction C.unroll generalizing ψ with
  | nil => rfl
  | cons g l ih => exact ih _

theorem act_of_cons (g : HGate ι ρ) (ψ : HAmp ι ρ β.W) : act β (of (g :: l)) ψ = (of l).act β (g.act β ψ) := by
  simp only [act, unroll_of]; rfl

theorem act_gates (C : Circ ι) (ψ : HAmp ι ρ β.W) (y h) :
    (small C).act β ψ (y, h) = C.act (ex := β.env) (fun z => ψ (z, h)) y := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => exact (congrFun (act_of_cons ..) _).trans (ih _)

section
variable {C : Circ ι} (same : C.act (ex := β.env) = C.act)
include same

theorem act_small (ψ : HAmp ι ρ β.W) (y h) : (small C).act β ψ (y, h) = C.act (fun z => ψ (z, h)) y := by
  rw [act_gates, same]

/-- What a circuit does to a basis state it does whatever the registers hold. -/
theorem act_small_sum {B : Type} [Fintype B] {y : ι → Bool} {t : B → ι → Bool} {c : B → ℂ}
    (e : C.act (.ket y) = ∑ b, c b • .ket (t b)) (h : ρ → β.W) :
    (small C).act β (.ket (y, h)) = ∑ b, c b • .ket (t b, h) :=
  Lens.whole.fst.map_ket (fun _ _ _ => act_small same ..) e (y, h)

theorem act_small_ket {y z : ι → Bool} (e : C.act (.ket y) = .ket z) (h : ρ → β.W) :
    (small C).act β (.ket (y, h)) = .ket (z, h) := by
  simpa using act_small_sum same (B := Unit) (t := fun _ => z) (c := fun _ => 1) (by simpa using e) h

end

private theorem act_inv [HMode] [Phase] {g : HGate ι ρ} (hg : g.WF a o) (ψ : HAmp ι ρ β.W) :
    (of g.inv).act β (g.act β ψ) = ψ ∧ g.act β ((of g.inv).act β ψ) = ψ := by
  obtain ⟨g, rfl⟩ | ⟨_, _, _, L, U, g', e', unitary, rest, e, adj, -⟩ | ⟨e', f, e, hf, -⟩ := HGate.exists_perm hg β
  · let _ := β.env
    have wf : Circ.WF (al := .both HMode.ext) [g] := List.forall_mem_singleton.2 hg
    have e : Circ.adj [g] = g.inv := by simp [Circ.adj]
    refine ⟨funext fun p => (act_gates g.inv _ p.1 p.2).trans ?_, funext fun p => ?_⟩
    · exact e ▸ congrFun (wf.act_adj_act fun z => ψ (z, p.2)) p.1
    · exact (congrArg (g.act · p.1) (funext fun z => act_gates g.inv ψ z p.2)).trans
        (e ▸ congrFun (wf.act_act_adj fun z => ψ (z, p.2)) p.1)
  · rw [e']
    change g'.act β _ = ψ ∧ g.act β (g'.act β ψ) = ψ
    simp only [e, adj]
    exact ⟨L.steer_steer rest unitary ψ,
      L.steer_steer (fun x u => congrArg conjTranspose (rest x u)) (fun x => mul_eq_one_comm.1 (unitary x)) ψ⟩
  · rw [e']
    refine and_self_iff.2 (?_ : g.act β (g.act β ψ) = ψ)
    rw [e]; exact funext fun p => congrArg ψ (hf p)

private theorem act_eq (ψ : HAmp ι ρ β.W) : C.act β ψ = (of C.unroll).act β ψ := by simp only [act, unroll_of]

theorem act_of_append {l' : List (HGate ι ρ)} (ψ : HAmp ι ρ β.W) :
    (of (l ++ l')).act β ψ = (of l').act β ((of l).act β ψ) := by
  rw [← act_append, act_eq (C := _ ++ _), unroll_append, unroll_of, unroll_of]

/-- The substitution lemma: each gate `g` is replaced by the gates `p g`, which simulate it. -/
theorem pulls_of_unroll {β' : HBox a' o'} [DecidableEq κ] [DecidableEq σ] {D : HCirc κ σ} {G}
    {p : HGate ι ρ → List (HGate κ σ)}
    (e : D.unroll = C.unroll.flatMap p) (h : ∀ g ∈ C.unroll, Pulls ((of (p g)).act β') G (g.act β)) :
    Pulls (D.act β') G (C.act β) := by
  rw [act_congr β' (e.trans unroll_of.symm), act_congr (C := C) β unroll_of.symm]
  generalize C.unroll = l at h
  induction l with
  | nil => exact fun _ => rfl
  | cons g l ih =>
    intro χ
    rw [List.flatMap_cons, act_of_append, ih (fun g hg => h g (.tail _ hg)), h g (.head _), act_of_cons]

/-- Each gate simulates itself with another box. -/
theorem pulls_of_gates {β' : HBox a' o'} {G} (h : ∀ g ∈ C.unroll, Pulls (g.act β') G (g.act β)) :
    Pulls (C.act β') G (C.act β) :=
  pulls_of_unroll (List.flatMap_singleton' _).symm h

/-- Each gate `g` is replaced by the gates `p g`, which act as it does. -/
theorem act_eq_of_unroll {p : HGate ι ρ → List (HGate ι ρ)} (e : D.unroll = C.unroll.flatMap p)
    (h : ∀ g ∈ C.unroll, (of (p g)).act β = g.act β) : D.act β = C.act β :=
  LinearMap.ext (pulls_of_unroll (G := id) e fun g hg χ => congrArg (· χ) (h g hg))

/-- A template sees the foreign gates of its mode only. -/
theorem WF.act_over [mode : HMode] [ph : Phase] (h : C.WF a' o') {E : HEnv} (hE : ∀ f, mode.ext f → E.V f = β.env.V f) :
    C.act (β.over E) = C.act β :=
  LinearMap.ext (pulls_of_gates (β := β) (β' := β.over E) (G := id) fun g hg χ =>
    LinearMap.congr_fun ((h.unroll g hg).act_over hE) χ)

private theorem WF.act_adj [HMode] [Phase] (h : C.WF a o) :
    (∀ ψ, C.adj.act β (C.act β ψ) = ψ) ∧ ∀ ψ, C.act β (C.adj.act β ψ) = ψ := by
  have h := h.unroll
  simp only [act_eq (C := C), act_eq (C := C.adj), unroll_adj]
  generalize C.unroll = l at h
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons g l ih =>
    have ⟨hg, hl⟩ := List.forall_mem_cons.1 h
    simp [act_of_append, act_of_cons, ih hl, act_inv hg]

theorem WF.act_adj_act [HMode] [Phase] (h : C.WF a o) (ψ : HAmp ι ρ β.W) : C.adj.act β (C.act β ψ) = ψ := h.act_adj.1 ψ

theorem WF.act_act_adj [HMode] [Phase] (h : C.WF a o) (ψ : HAmp ι ρ β.W) : C.act β (C.adj.act β ψ) = ψ := h.act_adj.2 ψ

/-- A template on some of the wires and registers acts on these, whatever the others hold. -/
theorem pulls_on [DecidableEq κ] [DecidableEq σ] {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective)
    (y : κ → Bool) (h : σ → β.W) :
    Pulls ((C.on e f).act β) (fun p => (Function.extend e p.1 y, Function.extend f p.2 h)) (C.act β) :=
  pulls_of_unroll ((unroll_on e f).trans List.map_eq_flatMap) fun g _ χ =>
    funext fun p => g.act_map he hf χ p.1 p.2 y h

theorem act_on_extend [DecidableEq κ] [DecidableEq σ] {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective)
    (ψ : HAmp κ σ β.W) (u : ι → Bool) (v : ρ → β.W) (y : κ → Bool) (h : σ → β.W) :
    (C.on e f).act β ψ (Function.extend e u y, Function.extend f v h) =
      C.act β (fun p => ψ (Function.extend e p.1 y, Function.extend f p.2 h)) (u, v) :=
  congrFun (pulls_on he hf y h ψ) (u, v)

theorem act_on_congr [DecidableEq κ] [DecidableEq σ] {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective)
    (h : C.act β = D.act β) : (C.on e f).act β = (D.on e f).act β := by
  ext1 ψ
  funext ⟨y, v⟩
  rw [← Function.extend_comp_self e y, ← Function.extend_comp_self f v, act_on_extend he hf, act_on_extend he hf, h]

private theorem act_induction {P : HAmp ι ρ β.W → Prop} (H : ∀ g ∈ C.unroll, ∀ ψ, P ψ → P (g.act β ψ)) {ψ}
    (h : P ψ) : P (C.act β ψ) := by
  rw [act_eq]
  generalize C.unroll = l at H
  induction l generalizing ψ with
  | nil => exact h
  | cons g l ih => rw [act_of_cons]; exact ih (H g (.head _) _ h) fun g hg => H g (.tail _ hg)

/-- A property of the wires that are only used as controls is kept. -/
theorem Reads.act_ne_zero [HMode] [Phase] {S} (h : C.Reads S) (wf : C.WF a o) {R : (ι → Bool) → Prop}
    (hR : ∀ y y', (∀ i, S i → y i = y' i) → R y → R y') {ψ : HAmp ι ρ β.W} (hψ : ∀ p, ψ p ≠ 0 → R p.1) :
    ∀ p, C.act β ψ p ≠ 0 → R p.1 := by
  refine act_induction (P := fun ψ => ∀ p, ψ p ≠ 0 → R p.1) (fun g hg ψ hψ p hp => ?_) hψ
  obtain ⟨q, hq, e⟩ := HGate.act_ne_zero (wf.unroll g hg) hp
  exact hR _ _ (fun i hi => e i fun h' => h.unroll g hg i h' hi) (hψ q hq)

/-- Wires that are only used as controls keep their contents. -/
theorem Reads.act_eq_zero [HMode] [Phase] {S} (h : C.Reads S) (wf : C.WF a o) {ψ : HAmp ι ρ β.W} {x : ι → Bool}
    (hψ : ∀ p, ψ p ≠ 0 → ∀ i, S i → p.1 i = x i) : ∀ p, C.act β ψ p ≠ 0 → ∀ i, S i → p.1 i = x i :=
  h.act_ne_zero wf (R := fun y => ∀ i, S i → y i = x i) (fun _ _ e H i hi => (e i hi).symm.trans (H i hi)) hψ

theorem WF.braket_act [HMode] [Phase] [Fintype ι] [Fintype ρ] (h : C.WF a o) (φ ψ : HAmp ι ρ β.W) :
    braket (C.act β φ) (C.act β ψ) = braket φ ψ := by
  have h := h.unroll
  simp only [act_eq (C := C)]
  generalize C.unroll = l at h
  induction l generalizing φ ψ with
  | nil => rfl
  | cons g l ih =>
    have ⟨hg, hl⟩ := List.forall_mem_cons.1 h
    rw [act_of_cons, act_of_cons, ih _ _ hl, HGate.braket_act hg]

theorem WF.nsq_act [HMode] [Phase] [Fintype ι] [Fintype ρ] (h : C.WF a o) (ψ : HAmp ι ρ β.W) :
    nsq (C.act β ψ) = nsq ψ := by
  exact_mod_cast (braket_self _).symm.trans ((h.braket_act ψ ψ).trans (braket_self ψ))

end HCirc

end QL
