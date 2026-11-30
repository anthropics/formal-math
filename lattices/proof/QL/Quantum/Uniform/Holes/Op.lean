/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Poly
public import QL.Quantum.Uniform.Op
import QL.Comb.Fun
import QL.Poly.Tactic.Enc.Derive
import QL.Quantum.Uniform.Rules

/-! # Uniform templates; operators on hidden registers, and the gates of a template on basis states -/

public section

namespace QL

open QL.BinaryTree Matrix Ket Crypto

/-! ## Uniform families of templates with bounds for their steps, calls and registers -/

/-- The wires of the templates lie on few tapes, at few positions. -/
@[expose] def HBoxed (Γ : Ctx) {ρ : Type} (C : Γ.ι → HCirc Wire ρ) : Prop :=
  ∃ T P, PBd Γ T ∧ PBd Γ P ∧ ∀ i, (C i).All fun g => ∀ w ∈ g.named, w.tape ≤ T i ∧ w.pos ≤ P i

namespace HBoxed

variable {Γ : Ctx} {ρ σ : Type} {C D : Γ.ι → HCirc Wire ρ}

theorem of_poly [Enc ρ] (h : Poly Γ C) : HBoxed Γ C := by
  refine ⟨_, _, h.leafCount, h.leafCount, fun i b hb g hg w hw => ?_⟩
  have := HGate.leafCount_named hw
  have := leafCount_le_of_mem hg
  have : leafCount b.1 + leafCount b.2 ≤ _ := leafCount_le_of_mem hb
  have : leafCount w = w.tape + 1 + (w.pos + 1) := congrArg₂ _ (BinaryTree.size_ofUnary _) (BinaryTree.size_ofUnary _)
  omega

theorem small {G : Γ.ι → Circ Wire} (h : Wired Γ G) : HBoxed Γ fun i => (.small (G i) : HCirc Wire ρ) :=
  have ⟨_, _, _, hT, hP, _, box⟩ := h.box
  ⟨_, _, hT, hP, fun i => HCirc.all_of.2 (List.forall_mem_map.2 fun g hg w hw =>
    ((box i).1 w (List.mem_flatMap.2 ⟨g, hg, hw⟩)).imp le_of_lt le_of_lt)⟩

theorem append (h : HBoxed Γ C) (h' : HBoxed Γ D) : HBoxed Γ fun i => C i ++ D i :=
  have ⟨_, _, hT, hP, box⟩ := h; have ⟨_, _, hT', hP', box'⟩ := h'
  ⟨_, _, hT.max hT', hP.max hP', fun i => HCirc.all_append.2
    ⟨fun b hb g hg w hw => (box i b hb g hg w hw).imp le_max_of_le_left le_max_of_le_left,
      fun b hb g hg w hw => (box' i b hb g hg w hw).imp le_max_of_le_right le_max_of_le_right⟩⟩

theorem adj (h : HBoxed Γ C) : HBoxed Γ fun i => (C i).adj :=
  have ⟨_, _, hT, hP, box⟩ := h
  ⟨_, _, hT, hP, fun i => (box i).adj fun g hg => by
    rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, HGate.named, Gate.wires]⟩

/-- The new names lie at most `k` tapes further than the old ones. -/
theorem on (h : HBoxed Γ C) {e : Γ.ι → Wire → Wire} {f : Γ.ι → ρ → σ} (k : ℕ)
    (near : ∀ i w, (e i w).tape ≤ w.tape + k ∧ (e i w).pos ≤ w.pos) :
    HBoxed Γ fun i => (C i).on (e i) (f i) :=
  have ⟨_, _, hT, hP, box⟩ := h
  ⟨_, _, hT.add (.const k), hP, fun i => (box i).on fun g hg w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (HGate.named_map g _ _ ▸ hw)
    have := hg v hv; have := near i v
    omega⟩

local_rules [le] HBoxed

end HBoxed

/-- Templates that are computed in `Γ`, with `c` calls, on `r` registers, and with `N · m` steps, where `m` is
polynomial in the size of the situation `μ i` of `M`. -/
structure HFits (Γ : Ctx) [mode : HMode] [ph : Phase] (M : Ctx) (μ : Γ.ι → M.ι) (a o N c r : Γ.ι → ℕ)
    (C : Γ.ι → HCirc Wire UnaryNumber) : Prop where
  poly : Poly Γ C
  cost : ∃ m, PBd M m ∧ ∀ i, (C i).cost ≤ N i * m (μ i)
  wf : ∀ i, (C i).WF (a i) (o i)
  calls : ∀ i, (C i).calls ≤ c i
  regs : ∀ i, (C i).All fun g => ∀ k ∈ g.regs, k.n < r i
  box : HBoxed Γ C

namespace HFits

variable [HMode] [Phase] {Γ M M' : Ctx} {μ : Γ.ι → M.ι} {a o N N' c c' r r' : Γ.ι → ℕ}
  {C D : Γ.ι → HCirc Wire UnaryNumber}

theorem mono (h : HFits Γ M μ a o N c r C) {m : M.ι → ℕ} (hm : PBd M m) (hN : ∀ i, N i ≤ N' i * m (μ i))
    (hc : ∀ i, c i ≤ c' i) : HFits Γ M μ a o N' c' r C :=
  have ⟨_, hm', le⟩ := h.cost
  ⟨h.poly, ⟨_, hm.mul hm', fun i => (le i).trans ((Nat.mul_le_mul_right _ (hN i)).trans_eq (mul_assoc ..))⟩, h.wf,
    fun i => (h.calls i).trans (hc i), h.regs, h.box⟩

/-- The steps are measured in other situations. -/
theorem measure (h : HFits Γ M μ a o N c r C) {μ' : Γ.ι → M'.ι}
    (H : ∀ m, PBd M m → ∃ m', PBd M' m' ∧ ∀ i, m (μ i) ≤ m' (μ' i)) : HFits Γ M' μ' a o N c r C :=
  have ⟨_, hm, le⟩ := h.cost; have ⟨_, hm', le'⟩ := H _ hm
  ⟨h.poly, ⟨_, hm', fun i => (le i).trans (Nat.mul_le_mul_left _ (le' i))⟩, h.wf, h.calls, h.regs, h.box⟩

/-- A circuit takes polynomially many steps. -/
theorem short {_ : Extra} {G : Γ.ι → Circ Wire} (hG : Poly Γ G) (wf : ∀ i, (G i).WF)
    (box : HBoxed Γ fun i => (.small (G i) : HCirc Wire UnaryNumber) := .of_poly hG.hcirc_small)
    (le : ∀ {f}, Extra.allows f → HMode.ext f := by nofun) :
    HFits Γ Γ (fun i => i) a o (fun _ => 1) (fun _ => 0) r fun i => .small (G i) :=
  ⟨hG.hcirc_small, ⟨_, hG.cost_small, fun _ => (one_mul _).ge⟩, fun i => .small (wf i) le,
    fun _ => (HCirc.calls_small _).le, fun _ => HCirc.all_of.2 (List.forall_mem_map.2 fun _ _ => nofun), box⟩

theorem append (h : HFits Γ M μ a o N c r C) (h' : HFits Γ M μ a o N' c' r D) :
    HFits Γ M μ a o (fun i => N' i + N i) (fun i => c' i + c i) r fun i => C i ++ D i :=
  have ⟨_, hm, le⟩ := h.cost; have ⟨_, hm', le'⟩ := h'.cost
  ⟨h.poly.list_append h'.poly, ⟨_, hm.add hm', fun i => by
    have := le i; have := le' i; simp only [HCirc.cost_append, mul_add, add_mul]; omega⟩,
    fun i => HCirc.all_append.2 ⟨h.wf i, h'.wf i⟩,
    fun i => by have := h.calls i; have := h'.calls i; rw [HCirc.calls_append]; omega,
    fun i => HCirc.all_append.2 ⟨h.regs i, h'.regs i⟩, h.box.append h'.box⟩

/-- Circuits before and after. -/
theorem wrap (h : HFits Γ Γ (fun i => i) a o N c r C) {G G' : Γ.ι → Circ Wire}
    (hG : Wired Γ G) (wf : ∀ i, (G i).WF) (hG' : Wired Γ G') (wf' : ∀ i, (G' i).WF) :
    HFits Γ Γ (fun i => i) a o (fun i => N i + 1) c r fun i => .small (G i) ++ C i ++ .small (G' i) :=
  (((short hG.poly wf (.small hG)).append h).append (short hG'.poly wf' (.small hG'))).mono (.const 2)
    (fun _ => by omega) fun _ => by omega

theorem adj (h : HFits Γ M μ a o N c r C) : HFits Γ M μ a o N c r fun i => (C i).adj :=
  have ⟨_, hm, le⟩ := h.cost
  ⟨h.poly.hcirc_adj, ⟨_, (PBd.const 7).mul hm, fun i => HCirc.cost_adj_le.trans
    ((Nat.mul_le_mul_left 7 (le i)).trans_eq (mul_left_comm ..))⟩, fun i => (h.wf i).adj,
    fun i => HCirc.calls_adj.trans_le (h.calls i), fun i => (h.regs i).adj fun g hg => by
      rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, HGate.regs], h.box.adj⟩

theorem on (h : HFits Γ M μ a o N c r C) {e : Γ.ι → Wire → Wire} {f : Γ.ι → UnaryNumber → UnaryNumber}
    (he : Poly (Γ.ext (fun _ => Wire) fun i w => leafCount w ≤ leafCount (C i)) fun p => e p.1 p.2.1)
    (hf : Poly (Γ.ext (fun _ => UnaryNumber) fun i w => leafCount w ≤ leafCount (C i)) fun p => f p.1 p.2.1)
    (inj : ∀ i, (e i).Injective) (inj' : ∀ i, (f i).Injective) (lt : ∀ i k, k.n < r i → (f i k).n < r' i)
    (box : HBoxed Γ fun i => (C i).on (e i) (f i) := .of_poly (h.poly.hcirc_on he hf)) :
    HFits Γ M μ a o N c r' fun i => (C i).on (e i) (f i) :=
  have ⟨_, hm, le⟩ := h.cost
  ⟨h.poly.hcirc_on he hf, ⟨_, hm, fun i => (HCirc.cost_on ..).trans_le (le i)⟩, fun i => (h.wf i).on (inj i) (inj' i),
    fun i => (HCirc.calls_on ..).trans_le (h.calls i), fun i => (h.regs i).on fun g hg => by
      cases g <;> simp_all [HGate.map, HGate.regs], box⟩

local_rules [le] HFits

theorem rep (h : HFits Γ Γ (fun i => i) a o N c r C) (hN : PBd Γ N) {n : Γ.ι → ℕ} (hn : Poly Γ n) :
    HFits Γ Γ (fun i => i) a o (fun i => n i * N i) (fun i => n i * c i) r fun i => (C i).rep (n i) :=
  have ⟨_, hm, le⟩ := h.cost
  ⟨hn.hcirc_rep h.poly ((hN.mul hm).of_le fun i => HCirc.length_unroll_le.trans (le i)), ⟨_, hm, fun i =>
    (HCirc.cost_rep _).trans_le ((Nat.mul_le_mul_left _ (le i)).trans_eq (mul_assoc ..).symm)⟩, fun i => (h.wf i).rep _,
    fun i => (HCirc.calls_rep _).trans_le (Nat.mul_le_mul_left _ (h.calls i)), fun i => (h.regs i).rep _,
    h.box.imp fun _ => .imp fun _ box => ⟨box.1, box.2.1, fun i => (box.2.2 i).rep _⟩⟩

omit [HMode] [Phase] in
private theorem sum_le {f : HCirc Wire UnaryNumber → ℕ} (nil : f [] = 0) (app : ∀ C D, f (C ++ D) = f C + f D)
    {E : ℕ → HCirc Wire UnaryNumber} {g : ℕ → ℕ} {n : ℕ} (h : ∀ l < n, f (E l) ≤ g l) :
    f ((List.range n).flatMap E) ≤ ∑ l ∈ Finset.range n, g l := by
  induction n with
  | zero => exact nil.le
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, app, Finset.sum_range_succ]
    exact Nat.add_le_add (ih fun l hl => h l (by omega)) (h n n.lt_succ_self)

/-- One template after the other. -/
theorem iter {n : Γ.ι → ℕ} (hn : PolyU Γ n) {L d : Γ.ι → ℕ → ℕ}
    {E : (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < n i).ι → HCirc Wire UnaryNumber}
    (h : HFits (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < n i) M (fun p => μ p.1) (fun p => a p.1) (fun p => o p.1)
      (fun p => L p.1 p.2.1.n) (fun p => d p.1 p.2.1.n) (fun p => r p.1) E) :
    HFits Γ M μ a o (fun i => ∑ l ∈ Finset.range (n i), L i l) (fun i => ∑ l ∈ Finset.range (n i), d i l) r fun i =>
      (List.range (n i)).flatMap fun l => if h : l < n i then E ⟨i, ⟨l⟩, h⟩ else [] := by
  have ⟨_, hm, le⟩ := h.cost
  have all {P : Γ.ι → HGate Wire UnaryNumber → Prop} (h : ∀ p, (E p).All (P p.1)) (i) :
      HCirc.All ((List.range (n i)).flatMap fun l => if h : l < n i then E ⟨i, ⟨l⟩, h⟩ else []) (P i) :=
    .flatMap fun l _ => by split; exacts [h _, HCirc.all_nil]
  obtain ⟨_, _, hT, hP, box⟩ := h.box
  have round : Small Γ (fun _ => UnaryNumber) fun i l => l.n < n i := (Small.un hn.bd).mono fun _ _ => le_of_lt
  obtain ⟨T, hT, rows⟩ := hT.of_ext round
  obtain ⟨P, hP, cols⟩ := hP.of_ext round
  refine ⟨(Poly.map_range (f := fun i l => if h : l < n i then E ⟨i, ⟨l⟩, h⟩ else []) hn
    (h.poly.congr fun p => ?_)).list_flatten.congr fun _ => List.flatMap_def.symm, ⟨_, hm, fun i => ?_⟩, all h.wf,
    fun i => sum_le rfl (fun _ _ => HCirc.calls_append) fun l hl => ?_, all h.regs, T, P, hT, hP,
    all fun p b hb g hg w hw => (box p b hb g hg w hw).imp (·.trans (rows _ _ p.2.2)) (·.trans (cols _ _ p.2.2))⟩
  · simp only [show p.2.1.n < n p.1 from p.2.2, dite_true]
  · rw [Finset.sum_mul]
    refine sum_le rfl (fun _ _ => HCirc.cost_append) fun l hl => ?_
    rw [dite_eq_left hl]; exact le _
  · rw [dite_eq_left hl]; exact h.calls _

/-- One gate. -/
theorem single {g : Γ.ι → HGate Wire UnaryNumber} (hg : Poly Γ g) (cost : PBd Γ fun i => (g i).cost)
    (wf : ∀ i, (g i).WF (a i) (o i)) (calls : ∀ i, (g i).flag.toList.length ≤ c i)
    (regs : ∀ i, ∀ k ∈ (g i).regs, k.n < r i)
    (box : HBoxed Γ fun i => .of [g i] := .of_poly (hg.cons .nil).hcirc_of) :
    HFits Γ Γ (fun i => i) a o (fun _ => 1) c r fun i => .of [g i] :=
  ⟨(hg.cons .nil).hcirc_of, ⟨_, cost, fun i => by simp [HCirc.cost]⟩, fun i => HCirc.all_of.2 (by simpa using wf i),
    fun i => le_trans (by cases e : (g i).flag <;> simp [HCirc.calls, HCirc.flags, e]) (calls i),
    fun i => HCirc.all_of.2 (by simpa using regs i), box⟩

end HFits

/-! ## The gates that cannot be controlled exactly (proof of P02 Fact 19.2; P03, proof of Lemma 18.8, first step)
A Hadamard gate, a phase gate or a foreign gate that is part of the input is applied on fixed wires, with which its own
wires are exchanged before and afterward. A slot is the kind of such a gate. -/

/-- The kinds of gates on visible wires that do not permute the basis states. -/
inductive HSlot : Type
  | h
  | t
  | ext (f : Foreign) (inv : Bool)
  deriving @[expose] DecidableEq, Enc

namespace HSlot

/-- The number of controls. -/
@[expose] def a : HSlot → ℕ
  | ext f _ => f.a
  | _ => 0

/-- The number of other wires. -/
@[expose] def o : HSlot → ℕ
  | ext f _ => f.o
  | _ => 1

/-- The operator on the other wires, for each content of the controls. -/
@[expose] noncomputable def mat (E : HEnv) : (s : HSlot) → (Fin s.a → Bool) → Matrix (Fin s.o → Bool) (Fin s.o → Bool) ℂ
  | h, _ => (Gate.h (0 : Fin 1)).op
  | t, _ => (Gate.t (0 : Fin 1)).op
  | ext f b, x => E.dir f b x

theorem isUnitary_mat (E : HEnv) (s : HSlot) (x) : IsUnitary (s.mat E x) := by
  cases s
  exacts [(show (Gate.h (0 : Fin 1)).WF from trivial).isUnitary,
    (show (Gate.t (0 : Fin 1)).WF from trivial).isUnitary, E.isUnitary_dir ..]

/-- The mode allows the gates of this kind. -/
@[expose] def Allowed [mode : HMode] [ph : Phase] : HSlot → Prop
  | h => True
  | t => ph.allow
  | ext f _ => mode.ext f

/-- The gate of this kind; a gate on one wire is put on `i`. -/
@[expose] def gate {ι ρ : Type} (i : ι) (ins outs : List ι) : HSlot → HGate ι ρ
  | h => .gate (.h i)
  | t => .gate (.t i)
  | ext f b => .gate (.ext f b ins outs)

theorem Allowed.wf_gate [HMode] [Phase] {ι ρ : Type} {a o : ℕ} {s : HSlot} (h : s.Allowed) (i : ι) {ins outs}
    (wires : Gate.Ports s.a s.o ins outs) : (s.gate i ins outs : HGate ι ρ).WF a o := by
  cases s
  exacts [trivial, h, ⟨h, wires⟩]

end HSlot

/-- The list of the kinds of gates that the mode allows is known. -/
structure HSlot.Lists [mode : HMode] [ph : Phase] (l : List HSlot) : Prop where
  mem : ∀ s, s ∈ l ↔ s.Allowed
  poly : Poly.Constant l
  bd : PBd.Constant (l.map fun s => s.a + s.o).sum

@[inherit_doc HSlot.Lists] class HSlot.Listed [mode : HMode] [ph : Phase] : Prop where
  known : ∃ l, HSlot.Lists l
  /-- there is one subroutine -/
  single : ¬mode.two

section
attribute [local instance] HMode.plain

instance : HSlot.Listed (mode := .plain) (ph := .all) :=
  ⟨⟨[.h, .t], fun s => by cases s <;> simp [HSlot.Allowed, HMode.ext], .const _, .const _⟩, id⟩

attribute [local instance] Phase.none in
instance : HSlot.Listed (mode := .plain) (ph := .none) :=
  ⟨⟨[.h], fun s => by cases s <;> simp [HSlot.Allowed, HMode.ext, Phase.allow], .const _, .const _⟩, id⟩

end

/-- The gates of the machine, and the foreign gates in `fs` with their inverses. -/
theorem HSlot.Listed.foreign [mode : HMode] [Phase] [native : HSlot.Listed (mode := .plain)] {fs : List Foreign}
    (mem : ∀ f, mode.ext f ↔ f ∈ fs) (poly : Poly.Constant fs)
    (bd : PBd.Constant (fs.map fun f => f.a + f.o).sum) (single : ¬mode.two := by exact id) :
    HSlot.Listed := by
  obtain ⟨⟨l, mem', poly', bd'⟩, -⟩ := native
  refine ⟨⟨l ++ (fs.map (ext · false) ++ fs.map (ext · true)), fun s => ?_, fun {Γ} => ?_, fun {Γ} => ?_⟩, single⟩
  · rcases s with _ | _ | ⟨f, _ | _⟩ <;> simp [mem', Allowed, show ∀ f, ¬HMode.plain.ext f from fun _ => id, mem]
  · exact poly'.list_append ((poly.list_map (HSlot.poly_ext .var (.const false))).list_append
      (poly.list_map (HSlot.poly_ext .var (.const true))))
  · exact (bd'.add (bd.add bd)).of_le fun _ => by simp [Function.comp_def, a, o]

theorem HSlot.Listed.native [mode : HMode] [Phase] [HSlot.Listed (mode := .plain)] (h : ∀ f, ¬mode.ext f)
    (single : ¬mode.two := by exact id) :
    HSlot.Listed := .foreign (fs := []) (by simpa using h) .nil (.const 0) single

instance [Phase] [HSlot.Listed (mode := .plain)] : HSlot.Listed (mode := .all) := .native (fun _ => id)

namespace HGate

open Gate (read put put_read)

variable {ι ρ : Type} {a o : ℕ} {g : HGate ι ρ} {s : HSlot}

/-- The kind of the gate, its controls and its other wires. -/
@[expose] def slot : HGate ι ρ → Option (HSlot × List ι × List ι)
  | gate (.h i) => some (.h, [], [i])
  | gate (.t i) => some (.t, [], [i])
  | gate (.ext f b ins outs) => some (.ext f b, ins, outs)
  | _ => none

variable {ins outs : List ι}

theorem WF.slot [HMode] [Phase] (h : g.WF a o) (e : g.slot = some (s, ins, outs)) :
    s.Allowed ∧ ins.length = s.a ∧ outs.length = s.o ∧ outs.Nodup ∧ ins.Disjoint outs := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> cases e
  · exact ⟨trivial, rfl, rfl, List.nodup_singleton _, nofun⟩
  · exact ⟨h, rfl, rfl, List.nodup_singleton _, nofun⟩
  · obtain ⟨allowed, len, len', -, apart⟩ := h
    exact ⟨allowed, len, len', apart⟩

theorem act_slot [DecidableEq ι] [DecidableEq ρ] {β : HBox a o} (e : g.slot = some (s, ins, outs))
    (ψ : HAmp ι ρ β.W) (p) :
    g.act β ψ p = (s.mat β.env (read s.a ins p.1) *ᵥ fun u => ψ (put outs u p.1, p.2)) (read s.o outs p.1) := by
  let _ := β.env
  have one (G : Gate (Fin 1)) (wf : G.WF) (i : ι) : (gate (G.map fun _ => i)).act β ψ p =
      (G.op *ᵥ fun u : Fin 1 → Bool => ψ (put [i] u p.1, p.2)) (read 1 [i] p.1) := by
    have inj : Function.Injective fun _ : Fin 1 => i := Function.injective_of_subsingleton _
    have wire (u : Fin 1 → Bool) : Function.extend (fun _ => i) u p.1 = put [i] u p.1 :=
      inj.extend_eq (fun k => by simp [put, Fin.eq_zero k]) fun j hj => by simp [put, (hj 0).symm]
    have := G.act_map inj (fun z => ψ (z, p.2)) (read 1 [i] p.1) p.1
    simp only [wire, put_read (l := [i]) (n := 1) rfl] at this
    rw [Gate.op_mulVec wf]
    exact this
  rcases g with (i | i | _) | _ | _ | _ <;> cases e
  exacts [one (.h 0) trivial i, one (.t 0) trivial i, act_ext ..]

end HGate

section
variable {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)]

theorem Poly.hgate_slot {g : ∀ i, HGate (ι i) (ρ i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).slot := by
  refine HGate.polySplit (F := fun _ => HGate.slot) hg ?_ .none .none .none
  have view {i} (g : Gate (ι i)) : g.view.elim (fun w => .some (HSlot.h, [], [w]))
      (Sum.elim (fun w => .some (HSlot.t, [], [w])) (Sum.elim (fun _ => .none) (Sum.elim (fun x =>
        .some (.ext x.1 x.2.1, x.2.2.1, x.2.2.2)) fun _ => .none))) = (HGate.gate g : HGate _ (ρ i)).slot := by
    cases g <;> rfl
  exact Poly.congr (by poly) fun p => view p.2.1

theorem Poly.slot_gate {s : Γ.ι → HSlot} {w : ∀ i, ι i} {ins outs : ∀ i, List (ι i)} (hs : Poly Γ s) (hw : Poly Γ w)
    (hi : Poly Γ ins) (ho : Poly Γ outs) : Poly Γ fun i => ((s i).gate (w i) (ins i) (outs i) : HGate _ (ρ i)) := by
  poly [HSlot.gate, gate_h, gate_t, gate_ext]

derive_poly HSlot.a HSlot.o

end

/-! ## Operators on hidden registers -/

deriving instance @[expose] DecidableEq for UnaryNumber

namespace Hole

variable {A B C H W ρ ρ' : Type}

open Classical in
/-- The operator on the registers `e k`; the others are idle. -/
@[expose] noncomputable def onRegs (e : ρ → ρ') (U : Matrix (B × (ρ → W)) (A × (ρ → W)) ℂ) :
    Matrix (B × (ρ' → W)) (A × (ρ' → W)) ℂ :=
  .of fun p q => if ∀ k ∉ Set.range e, p.2 k = q.2 k then U (p.1, p.2 ∘ e) (q.1, q.2 ∘ e) else 0

open Classical in
/-- The operator on the register `k`. -/
@[expose] noncomputable def atReg (k : ρ) (U : Matrix (B × W) (A × W) ℂ) : Matrix (B × (ρ → W)) (A × (ρ → W)) ℂ :=
  .of fun p q => if ∀ k' ≠ k, p.2 k' = q.2 k' then U (p.1, p.2 k) (q.1, q.2 k) else 0

theorem atReg_zero (U : Matrix (B × W) (A × W) ℂ) : atReg (0 : Fin 1) U =
    U.submatrix ((Equiv.refl B).prodCongr (.funUnique ..)) ((Equiv.refl A).prodCongr (.funUnique ..)) := by
  ext
  simp [atReg, Fin.eq_zero, Prod.map]

/-- The first part of the register is a control; the type of the second part may depend on it. -/
@[expose] def sigma [DecidableEq C] {A B : C → Type} (U : ∀ c, Matrix (B c × H) (A c × H) ℂ) :
    Matrix ((Σ c, B c) × H) ((Σ c, A c) × H) ℂ :=
  (blockDiagonal' U).submatrix (fun p => ⟨p.1.1, p.1.2, p.2⟩) fun p => ⟨p.1.1, p.1.2, p.2⟩

/-- The first part of the register is a control. -/
@[expose] def ctl [DecidableEq C] (U : C → Matrix (B × H) (A × H) ℂ) : Matrix ((C × B) × H) ((C × A) × H) ℂ :=
  (Ket.ctl U).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

theorem ctl_mulVec_apply [Fintype A] [Fintype H] [Fintype C] [DecidableEq C] (U : C → Matrix (B × H) (A × H) ℂ)
    (v : (C × A) × H → ℂ) (p) : (ctl U *ᵥ v) p = (U p.1.1 *ᵥ fun q => v ((p.1.1, q.1), q.2)) (p.1.2, p.2) := by
  rw [ctl, submatrix_mulVec_equiv, Ket.ctl_mulVec]; rfl

/-- Fresh registers. -/
@[expose]
def fresh {a o : ℕ} (β : HBox a o) (ρ : Type) [Fintype ρ] : Unit × (ρ → β.W) → ℂ :=
  fun p => tensorOfFamily (fun _ => β.adv) p.2

end Hole

/-- The contents of `r` hidden registers. -/
abbrev HBox.Regs {a o : ℕ} (β : HBox a o) (r : ℕ) : Type := Fin r → β.W

/-- The boxes for the input `j`. -/
abbrev QCtx.Box (Q : QCtx) (a o : Q.par.ι → ℕ) (j : Q.all.ι) : Type 1 := QL.HBox (a (Q.π j)) (o (Q.π j))

/-! ### The gates on basis states -/

section Gates

open Function Hole

variable {a o : ℕ} {β : HBox a o}

theorem UnaryNumber.mk_fin_injective {r : ℕ} : Injective fun k : Fin r => UnaryNumber.mk k :=
  fun _ _ e => Fin.ext (congrArg UnaryNumber.n e)

theorem Hole.act_single (g : HGate Wire UnaryNumber) (ψ : HAmp Wire UnaryNumber β.W) :
    (HCirc.of [g]).act β ψ = g.act β ψ := by
  simp [HCirc.act]

theorem Hole.funLeft_ket {W : Type} {f : (Wire → Bool) × (UnaryNumber → W) → (Wire → Bool) × (UnaryNumber → W)}
    (hf : Involutive f) (x) :
    LinearMap.funLeft ℂ ℂ f (HAmp.ket x) = HAmp.ket (f x) := by
  classical
  funext y
  simp only [LinearMap.funLeft_apply, Amp.ket_apply, hf.eq_iff]

theorem Hole.slot_ket {g : HGate Wire UnaryNumber} {s ins outs} (e : g.slot = some (s, ins, outs))
    (len : outs.length = s.o) (nd : outs.Nodup) (dis : ins.Disjoint outs) (y : Wire → Bool) (h : UnaryNumber → β.W) :
    g.act β (.ket (y, h)) =
      ∑ u, s.mat β.env (Gate.read s.a ins y) u (Gate.read s.o outs y) • .ket (Gate.put outs u y, h) := by
  classical
  simp only [Amp.ket_eq]
  exact (funext (HGate.act_slot e _)).trans ((Gate.part len nd).fst.steer_single
    (U := fun p => s.mat β.env (Gate.read s.a ins p.1)) (fun _ _ => congrArg _ (Gate.read_put_of_disjoint dis _)) _)

/-- The basis state in which the tape `t` holds the string `T t`. -/
@[expose] def Hole.raw (T : ℕ → List Bool) : Wire → Bool := fun w => (T w.tape).getD w.pos false

theorem Hole.read_raw {n t : ℕ} {T : ℕ → List Bool} {u : Fin n → Bool} (e : T t = .ofFn u) :
    Gate.read n (tapeRow t n) (raw T) = u := by
  funext k; simp [Gate.read, tapeRow, raw, e]

theorem Hole.put_raw {n t : ℕ} {T : ℕ → List Bool} {u : Fin n → Bool} (e : T t = .ofFn u) (v : Fin n → Bool) :
    Gate.put (tapeRow t n) v (raw T) = raw (update T t (.ofFn v)) := by
  funext ⟨s, k⟩
  by_cases hk : s = t ∧ k < n
  · obtain ⟨rfl, hk⟩ := hk
    have : (tapeRow s n).idxOf ⟨s, k⟩ = k := by
      simpa [tapeRow] using (wf_tapeRow (c := nil) (fuel := 0) (L := 0) s.succ_ne_self).1.idxOf_getElem k
        (by simpa [tapeRow])
    rw [Gate.put, this]; simp [tapeRow, raw, hk]
  · have : Wire.mk s k ∉ tapeRow t n := by simp [tapeRow]; grind
    by_cases hs : s = t
    · subst hs; simp [Gate.put, this, raw, e, show ¬k < n by omega]
    · simp [Gate.put, this, raw, hs]

/-- The bits that are encoded on the tape `s` are spread over the tape `t`. -/
theorem Hole.exists_spread [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {s t : ℕ} (hst : s ≠ t) :
    ∃ G : Γ.ι → Circ Wire, Wired Γ G ∧ (∀ i, (G i).WF) ∧ ∀ i (u : Fin (n i) → Bool) (T : ℕ → List Bool),
      T s = (enc u).prefixCode → T t = [] →
        (G i).act (.ket (raw T)) = .ket (raw (update (update T t (.ofFn u)) s [])) :=
  exists_unpack hn (PolyEnum.fin hn).leafCount hst (e := .refl Bool) 2 (by decide) ⟨.inp, .sz⟩ ⟨.inp, .sz⟩

theorem Hole.ports : Gate.Ports a o (tapeRow 4 a) (tapeRow 2 o) :=
  have w {s t L L'} (h : s ≠ t) := wf_tapeRow (c := nil) (fuel := 0) (L := L) (L' := L') h
  ⟨by simp [tapeRow], by simp [tapeRow], (w (s := 2) (L := 0) (by decide)).1, (w (s := 4) (L := 0) (by decide)).1,
    fun _ h h' => (w (by decide)).2 h' h⟩

theorem Hole.slot_gate (s : HSlot) : (s.gate ⟨2, 0⟩ (tapeRow 4 s.a) (tapeRow 2 s.o) : HGate Wire UnaryNumber).slot =
    some (s, tapeRow 4 s.a, tapeRow 2 s.o) := by cases s <;> rfl

end Gates

theorem HFits.shift [HMode] [Phase] {Γ : Ctx} {a o N c r : Γ.ι → ℕ} {C : Γ.ι → HCirc Wire UnaryNumber}
    (h : HFits Γ Γ (fun i => i) a o N c r C) {s t : ℕ} (hst : s ≠ t ∧ s < 4 ∧ t < 4) :
    HFits Γ Γ (fun i => i) a o N c r fun i => (C i).on (Wire.tapes (retape s t)) id := by
  have w := Wire.polyU_tape (Poly.var (Γ := Γ) (P := fun i (w : Wire) => leafCount w ≤ leafCount (C i)))
  refine h.on (.wire_mk ((w.enc.val_eq_nil.ite' (.const (ofUnary s)) (w.enc.val_tl.val_eq_nil.ite' (.const (ofUnary t))
    ((Poly.const (List.replicate 2 ())).list_append w.un_units).enc)).of_enc fun p => ?_) (Wire.polyU_pos Poly.var))
      .var
    (fun _ => Wire.tapes_injective (retape_injective hst)) (fun _ => Function.injective_id) (fun _ _ => id)
    (h.box.on 4 fun _ w => ⟨by change ite .. ≤ w.tape + 4; split_ifs <;> omega, le_rfl⟩)
  rw [← List.replicate_add, enc_replicate_unit, add_comm 2]
  beta_reduce
  rcases p.2.1.tape with _ | _ | _ <;> rfl

variable {Q : QCtx} {a o : Q.par.ι → ℕ}

/-- The input `x j` is spread over the fifth tape and the register over the third. -/
theorem QCtx.Ok.exists_spread [Phase] (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    {x : ∀ j, Fin (a (Q.π j)) → Bool} (hx : Poly Q.all x) :
    ∃ M : Q.par.ι → Circ Wire, Wired Q.par M ∧ (∀ i, (M i).WF) ∧
      ∀ j (u : Fin (o (Q.π j)) → Bool), (M (Q.π j)).act (.ket (lay (tapes [Q.all.inp j, enc u]))) =
        .ket (Hole.raw ([(Q.all.inp j).prefixCode, [], .ofFn u, [], .ofFn (x j)].getD · [])) := by
  obtain ⟨M, p, w, m⟩ := Moves.input hQ hx
  obtain ⟨G, pG, wG, eG⟩ := Hole.exists_spread ha (s := 3) (t := 4) nofun
  obtain ⟨G', pG', wG', eG'⟩ := Hole.exists_spread ho (s := 1) (t := 2) nofun
  refine ⟨_, (p.append pG).append pG', fun i => Circ.wf_append.2 ⟨Circ.wf_append.2 ⟨w i, wG i⟩, wG' i⟩,
    fun j u => ?_⟩
  have e : lay (tapes [Q.all.inp j, enc u, nil, enc (x j)]) =
      Hole.raw ([(Q.all.inp j).prefixCode, (enc u).prefixCode, [], (enc (x j)).prefixCode].getD · []) := by
    funext ⟨t, k⟩
    rcases t with _ | _ | _ | _ | t <;> cases k <;> rfl
  rw [Circ.act_append, Circ.act_append, m (j, enc u), e, eG _ (x j) _ rfl rfl, eG' _ u _ rfl rfl]
  exact congrArg (fun T => Amp.ket (Hole.raw T)) (by tapes_rfl)

theorem HBoxed.rows {g : Q.par.ι → HGate Wire UnaryNumber} (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    (named : ∀ i, ∀ w ∈ (g i).named, w = ⟨2, 0⟩ ∨ w ∈ tapeRow 4 (a i) ∨ w ∈ tapeRow 2 (o i)) :
    HBoxed Q.par fun i => .of [g i] :=
  ⟨_, _, .const 4, ha.bd.add ho.bd, fun i => HCirc.all_of.2 (List.forall_mem_singleton.2 fun w hw => by
    obtain rfl | h | h := named i w hw
    · simp
    all_goals obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h; have := List.mem_range.1 hk; dsimp only; omega)⟩

theorem HFits.onRegs [HMode] [Phase] {Γ : Ctx} {a o N c r r' : Γ.ι → ℕ} {D : Γ.ι → HCirc Wire UnaryNumber}
    (h : HFits Γ Γ (fun i => i) a o N c r D) (hr : PolyU Γ r) (hr' : PolyU Γ r') {e : ∀ i, Fin (r i) → Fin (r' i)}
    (inj : ∀ i, (e i).Injective) (he : PolyU (Γ.ext (fun i => Fin (r i)) fun _ _ => True) fun p => e p.1 p.2.1) :
    ∃ g : Γ.ι → UnaryNumber → UnaryNumber, (∀ i, (g i).Injective) ∧ (∀ i (k : Fin (r i)), g i ⟨k⟩ = ⟨e i k⟩) ∧
      (∀ i k, r i ≤ k.n → r' i ≤ (g i k).n) ∧ HFits Γ Γ (fun i => i) a o N c r' fun i => (D i).on id (g i) := by
  let g (i) (k : UnaryNumber) : UnaryNumber := if h : k.n + 1 ≤ r i then ⟨e i ⟨k.n, h⟩⟩ else ⟨r' i + k.n⟩
  have gi (i) : (g i).Injective := fun ⟨k⟩ ⟨l⟩ h => by
    unfold g at h
    split_ifs at h with h₁ h₂ h₂ <;> replace h := congrArg UnaryNumber.n h <;> dsimp only at h
    · exact congrArg UnaryNumber.mk (congrArg Fin.val (inj i (Fin.ext h)))
    · have := (e i ⟨k, h₁⟩).2; omega
    · have := (e i ⟨l, h₂⟩).2; omega
    · exact congrArg UnaryNumber.mk (by omega)
  refine ⟨g, gi, fun _ k => dite_eq_left k.2, fun i k hk => ?_, h.on (e := fun _ => id) (f := g) .var
    (.dite (.un_le (.un_succ .var) hr.weaken) (he.feed (f := fun i k => UnaryNumber.mk (e i k)) Ctx.Le.refl.ext⁺
        Poly.var.weakenSub.nat_of_un.fin_mk fun _ => trivial)
      (Poly.un_add hr'.weaken⁺ Poly.var.weakenSub))
    (fun _ => Function.injective_id) gi (fun i k hk => ?_) (h.box.on 0 fun _ _ => ⟨le_rfl, le_rfl⟩)⟩
  · simp only [g, show ¬k.n + 1 ≤ r i by omega, dite_false]; exact Nat.le_add_right ..
  · simp only [g, show k.n + 1 ≤ r i from hk, dite_true]; exact Fin.is_lt _

end QL
