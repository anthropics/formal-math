/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Law
public import QL.Quantum.Listing.Reversible.Lower

/-! # The programs of the tree machine in a template are replaced by NOT, controlled NOT and Toffoli gates -/

public section

namespace QL

variable {ι κ ρ σ : Type} {a o : ℕ}

namespace HGate

/-- The number of ancillas that the replacement of a gate needs. -/
@[expose] def anc : HGate ι ρ → ℕ
  | gate g => g.anc
  | _ => 0

/-- The elementary gates that replace a gate, with the ancillas `A`. -/
abbrev expand (A : List ι) : HGate ι ρ → List (HGate ι ρ) := lift (Gate.lower A)

variable {A : List ι} {g g' : HGate ι ρ}

theorem expand_cases (g : HGate ι ρ) : (∃ γ, g = gate γ) ∨ g.Elem ∧ g.anc = 0 ∧ ∀ A, g.expand A = [g] := by
  cases g <;> simp [Elem, anc, lift]

theorem Elem.expand_eq (h : g.Elem) (A : List ι) : g.expand A = [g] := by
  rcases g with (_ | _ | _) | _ <;> first | exact h.elim | rfl

theorem anc_le : 3 * g.anc ≤ g.cost := by
  obtain ⟨γ, rfl⟩ | h := g.expand_cases
  exacts [γ.anc_le_cost, by simp [h]]

theorem elem_expand (h : g' ∈ g.expand A) : g'.Elem :=
  forall_lift (fun _ _ _ => Gate.elem_lower) (fun _ => by cases g <;> trivial) _ h

theorem targets_expand (h : g' ∈ g.expand A) : ∀ i ∈ g'.targets, i ∈ g.targets ∨ i ∈ A :=
  forall_lift (P := fun g' => ∀ i ∈ g'.targets, i ∈ g.targets ∨ i ∈ A) (fun _ e _ => e ▸ Gate.targets_lower)
    (fun _ _ => .inl) _ h

@[simp] theorem anc_map (e : ι → κ) (f : ρ → σ) : (g.map e f).anc = g.anc := by cases g <;> simp [anc, map]

theorem map_expand (e : ι → κ) (f : ρ → σ) : (g.expand A).map (map e f) = (g.map e f).expand (A.map e) := by
  cases g <;> try rfl
  simp only [lift, map, ← Gate.lower_on, Circ.on, List.map_map]; rfl

theorem disjoint_named_map {A : List κ} {e : ι → κ} (h : ∀ i, e i ∉ A) (f : ρ → σ) : (g.map e f).named.Disjoint A :=
  fun _ hw => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 (named_map .. ▸ hw); exact h i

/-- Where the ancillas hold zero the elementary gates act as the gate does. -/
private theorem act_expand [DecidableEq ι] [DecidableEq ρ] {β : HBox a o} [HMode] [Phase] (wf : g.WF a o) (hA : A.Nodup)
    (fr : g.named.Disjoint A) (len : g.anc ≤ A.length) (ψ : HAmp ι ρ β.W) {y : ι → Bool} (hy : ∀ i ∈ A, y i = false)
    (h) : (HCirc.of (g.expand A)).act β ψ (y, h) = g.act β ψ (y, h) := by
  obtain ⟨γ, rfl⟩ | h' := g.expand_cases
  exacts [(HCirc.act_gates ..).trans (@Gate.WF.act_lower _ _ _ _ _ β.env _ wf hA fr len _ _ hy),
    by rw [h'.2.2]; rfl]

end HGate

namespace HCirc

/-- The blocks that are carried out. -/
@[expose] def live (C : HCirc ι ρ) : HCirc ι ρ := C.filter (·.1 ≠ 0)

/-- The number of ancillas, which all gates share. -/
@[expose] def anc (C : HCirc ι ρ) : ℕ := ((C.live.flatMap (·.2)).map HGate.anc).foldr max 0

/-- The programs of the tree machine are replaced by NOT, controlled NOT and Toffoli gates, with the ancillas `A`. -/
@[expose] def expand (A : List ι) (C : HCirc ι ρ) : HCirc ι ρ := C.live.replace (HGate.expand A)

variable {A : List ι} {C : HCirc ι ρ}

private theorem unroll_live : C.live.unroll = C.unroll := by
  induction C with
  | nil => rfl
  | cons b C ih => by_cases h : b.1 = 0 <;> simpa [live, unroll, h] using ih

theorem unroll_expand : (C.expand A).unroll = C.unroll.flatMap (HGate.expand A) :=
  unroll_replace.trans (by rw [unroll_live])

private theorem mem_live {g} : g ∈ C.live.flatMap (·.2) ↔ g ∈ C.unroll := by
  simp [live, unroll]; grind

theorem anc_le_of_mem {g} (hg : g ∈ C.unroll) : g.anc ≤ C.anc :=
  List.le_max_of_le' 0 (List.mem_map_of_mem (mem_live.2 hg)) le_rfl

private theorem All.expand {P Q : HGate ι ρ → Prop} (h : C.All P) (h' : ∀ g, P g → ∀ g' ∈ g.expand A, Q g') :
    (C.expand A).All Q :=
  All.replace (fun b hb => h b (List.mem_of_mem_filter hb)) h'

theorem elem_expand : (C.expand A).All HGate.Elem :=
  All.expand (P := fun _ => True) (fun _ _ _ _ => trivial) fun _ _ _ => HGate.elem_expand

theorem WF.expand [HMode] [Phase] (h : C.WF a o) (hA : A.Nodup) (fr : C.All (·.named.Disjoint A)) :
    (C.expand A).WF a o :=
  WF.lift (fun b hb => h b (List.mem_of_mem_filter hb)) (fun b hb => fr b (List.mem_of_mem_filter hb))
    .refl fun _ wf => wf.lower hA

theorem Reads.expand {S} (h : C.Reads S) (hA : ∀ i ∈ A, ¬S i) : (C.expand A).Reads S :=
  All.expand h fun _ h _ hg i hi => (HGate.targets_expand hg i hi).elim (h i) (hA i)

theorem uses_expand : (C.expand A).uses = C.uses := uses_lift.trans (congrArg (List.filterMap _) unroll_live)

theorem countP_expand {p} (h : ∀ g, p (.gate g) = false) : (C.expand A).unroll.countP p = C.unroll.countP p :=
  (countP_lift h).trans (congrArg _ unroll_live)

@[simp] theorem calls_expand : (C.expand A).calls = C.calls := by rw [← length_uses, uses_expand, length_uses]

theorem cost_expand_le : (C.expand A).cost ≤ C.cost :=
  (cost_lift_le le_rfl fun γ => γ.cost_lower_le.trans_eq (one_mul _).symm).trans_eq
    ((one_mul _).trans (by rw [cost, unroll_live, cost]))

theorem anc_le : 3 * C.anc ≤ C.cost := by
  have (l : List (HGate ι ρ)) (h : ∀ g ∈ l, 3 * g.anc ≤ C.cost) : 3 * (l.map HGate.anc).foldr max 0 ≤ C.cost := by
    induction l <;> grind
  exact this _ fun g hg => HGate.anc_le.trans (List.le_sum_of_mem (List.mem_map_of_mem (mem_live.1 hg)))

theorem anc_le_of_forall {k : ℕ} (h : ∀ g ∈ C.unroll, g.anc ≤ k) : C.anc ≤ k :=
  List.max_le_of_forall_le _ _ (List.forall_mem_map.2 fun g hg => h g (mem_live.1 hg))

private theorem live_on (e : ι → κ) (f : ρ → σ) : (C.on e f).live = C.live.on e f := List.filter_map

@[simp] theorem anc_on (e : ι → κ) (f : ρ → σ) : (C.on e f).anc = C.anc := by
  rw [anc, live_on]; simp [anc, on, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem expand_on (e : ι → κ) (f : ρ → σ) : (C.expand A).on e f = (C.on e f).expand (A.map e) := by
  rw [expand, expand, live_on]; simp [replace, on, List.map_flatMap, List.flatMap_map, HGate.map_expand]

theorem fresh_on {A : List κ} {e : ι → κ} (h : ∀ i, e i ∉ A) (f : ρ → σ) : (C.on e f).All (·.named.Disjoint A) :=
  All.on (P := fun _ => True) (fun _ _ _ _ => trivial) fun _ _ => HGate.disjoint_named_map h f

/-- The expansion with new wires `A` as ancillas, which start and end in the state zero. -/
theorem WF.pulls_expand [HMode] [Phase] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] (wf : C.WF a o) {e : ι → κ}
    (he : e.Injective) {A : List κ} (hA : A.Nodup) (h : ∀ i, e i ∉ A) (len : C.anc ≤ A.length) (β : HBox a o) :
    Pulls (((C.on e id).expand A).act β) (pad e) (C.act β) := by
  refine pulls_of_unroll (p := fun g => (g.map e id).expand A) (by rw [unroll_expand, unroll_on, List.flatMap_map])
    fun g hg χ => funext fun p => ?_
  have wf' := (wf.on he Function.injective_id).unroll _ (unroll_on e id ▸ List.mem_map_of_mem hg)
  have anc : g.anc ≤ C.anc := anc_le_of_mem hg
  refine (HGate.act_expand wf' hA (HGate.disjoint_named_map h _) (by simpa using anc.trans len) χ
    (fun i hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h j (hj ▸ hi)) p.2).trans ?_
  have := g.act_map he Function.injective_id χ p.1 p.2 (fun _ => false) p.2
  simp only [Function.extend_id] at this
  exact this

end HCirc

namespace Poly

variable {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {A : ∀ i, List (ι i)}

theorem hgate_expand {g : ∀ i, HGate (ι i) (ρ i)} (hA : Poly Γ A) (hg : Poly Γ g)
    (spare : Small Γ ι fun i a => a ∈ A i) : Poly Γ fun i => (g i).expand (A i) :=
  hg.hgate_lift (gate_lower hA.weaken var spare.weaken)

private derive_poly HCirc.live

theorem hgate_anc {g : ∀ i, HGate (ι i) (ρ i)} (hg : Poly Γ g) : PolyU Γ fun i => (g i).anc :=
  (sum_elim (f := fun _ γ => UnaryNumber.mk γ.anc) (g := fun _ _ => ⟨0⟩) hg.hgate_view (gate_anc var)
    (const _)).congr fun i => by beta_reduce; cases g i <;> rfl

theorem hcirc_anc {C : ∀ i, HCirc (ι i) (ρ i)} (hC : Poly Γ C) : PolyU Γ fun i => (C i).anc :=
  foldr_max ((HCirc.live.poly hC).list_flatMap (f := fun _ b => b.2) var.snd) (hgate_anc var)

theorem hcirc_expand {C : ∀ i, HCirc (ι i) (ρ i)} (hA : Poly Γ A) (hC : Poly Γ C)
    (spare : Small Γ ι fun i a => a ∈ A i := .mem hA) : Poly Γ fun i => (C i).expand (A i) :=
  hA.once fun hA => (HCirc.live.poly hC.weaken).list_map
    (var.fst.mk (var.snd.list_flatMap (hgate_expand hA.weaken⁺ var spare.weaken⁺)))

theorem hcirc_erase {C : ∀ i, HCirc (ι i) (ρ i)} (hC : Poly Γ C) (mass : PBd Γ fun i => (C i).mass) :
    Poly Γ fun i => (C i).on (fun _ => ()) fun _ => () := (hcirc_on hC unit unit).resize mass

theorem mass_expand {C : ∀ i, HCirc (ι i) (ρ i)} (hA : PolyU Γ fun i => (A i).length) (hC : Poly Γ C)
    (mass : PBd Γ fun i => (C i).mass) : PBd Γ fun i => ((C i).expand (A i)).mass :=
  (hcirc_expand (list_replicate hA unit) (hcirc_erase hC mass) .unit).leafCount.of_le
    fun _ => by rw [HCirc.mass, HCirc.expand_on, List.map_const']

end Poly

end QL
