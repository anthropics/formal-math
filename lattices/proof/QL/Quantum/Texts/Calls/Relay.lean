/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Comb.Fun
import QL.Poly.Tactic.Size.Search
public import QL.Quantum.Texts.Calls.Serves

/-! # The gates of a given circuit on a row of further wires, where all its qubits are seen after each gate -/

public section

namespace QL

open Crypto Matrix Common Function Ket Staged

variable {a o a' o' w r n : ℕ}

/-! ## Words -/

section
variable {𝓑 : Plug} {X : Type}

/-- The gates of the machine carry out the words on the wires `e k`, if these are seen; `rest x` lies on the others. -/
private theorem carries_words [HMode] {ι : Type} [DecidableEq ι] [Lined ι] {e : Fin n → ι} (he : e.Injective)
    {rest : X → ι → Bool} (apart : ∀ x x', (∀ k ∉ Set.range e, rest x k = rest x' k) → x = x') {lay}
    (lies : lay = fun p : Σ _ : X, BitVec n => some ((), Function.extend e (p.2[·]) (rest p.1), nofun))
    (seen : 𝓑.Carries a o True (.of []) (fun _ => holdsBits fun y (i : Fin n) => y[i]) lay lay)
    (idle : Apart lay) (l : List (List (Placed n))) :
    𝓑.Carries a o True ((HCirc.of (l.flatten.flatMap Placed.hgates)).on e (id : Fin 0 → _)) (fun _ => wordwise l)
      lay lay := by
  induction l with
  | nil => exact Compiles.relabel (fun _ => .refl _) idle fun _ _ => rfl
  | cons u l ih =>
    have wf : (HCirc.of (u.flatMap Placed.hgates) : HCirc _ (Fin 0)).WF a o :=
      HCirc.all_of.2 (List.forall_mem_flatMap.2 fun _ _ _ => Hosts.wf)
    let _ := Lined.apart (Fin n)
    have word : 𝓑.Carries a o True (.of (u.flatMap Placed.hgates)) (fun _ : X => step (circuitOperator u)) _ _ :=
      Compiles.repeated (C := fun _ : Unit => step (circuitOperator u))
        (.step (Plug.applies_words wf (applies_native _ u)
        (circuitOp_isUnitary u) (.refl _) (fun _ => rfl) (g := fun _ => nofun) (injective_of_subsingleton _)))
        (φ := fun _ => ()) (τ := id) fun _ _ => congrArg Prod.snd
    have placed := word.among (lined := .apart _) he ⟨Nat.one_pos, nofun⟩ injective_id rest (fun _ => nofun)
      (fun _ => ()) fun x x' same _ _ => apart x x' same
    simp only [Option.map_some, extend_id, Equiv.refl_apply, id, ← lies] at placed
    have same : 𝓑.list ((HCirc.of ((u :: l).flatten.flatMap Placed.hgates)).on e (id : Fin 0 → _)) =
        𝓑.list ((HCirc.of (u.flatMap Placed.hgates)).on e id) ++
          ([] ++ 𝓑.list ((HCirc.of (l.flatten.flatMap Placed.hgates)).on e id)) := by simp [Plug.list, HCirc.unroll_on]
    rw [Plug.Carries, same]
    exact placed.seq (seen.seq ih)

end

/-! ## The relay -/

namespace Hole

section
variable {ι : Type} [DecidableEq ι] {l : List (List ι × ι)}

/-- For each pair `(cs, t)`, the wire `t` is flipped if the wires `cs` hold ones. -/
private def adds (l : List (List ι × ι)) (r : ℕ) : HCirc ι (Fin r) := .of (l.map fun g => .ccx g.1 g.2)

@[inherit_doc adds] private def flip (l : List (List ι × ι)) (y : ι → Bool) (k : ι) : Bool :=
  y k ^^ decide (∃ g ∈ l, g.2 = k ∧ g.1.all y)

/-- No wire is flipped twice, and none of them is a control. -/
private def Once (l : List (List ι × ι)) : Prop := (l.map (·.2)).Nodup ∧ ∀ g ∈ l, ∀ g' ∈ l, g.2 ∉ g'.1

private theorem flip_other {k} (free : ∀ g ∈ l, g.2 ≠ k) (y) : flip l y k = y k := by
  rw [flip, decide_eq_false fun ⟨g, hg, e, _⟩ => free g hg e, Bool.xor_false]

private theorem all_flip {cs : List ι} (free : ∀ g ∈ l, g.2 ∉ cs) (y) : cs.all (flip l y) = cs.all y :=
  List.all_congr_mem fun _ hk => flip_other (fun g hg e => free g hg (e ▸ hk)) y

private theorem Once.target (h : Once l) {cs t} (mem : (cs, t) ∈ l) (y) : flip l y t = (y t ^^ cs.all y) := by
  refine congrArg _ (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨?_, fun all => ⟨_, mem, rfl, all⟩⟩))
  rintro ⟨g, hg, e, all⟩
  rwa [List.inj_on_of_nodup_map h.1 hg mem e] at all

private theorem Once.involutive (h : Once l) : (flip l).Involutive := fun y => funext fun k => by
  by_cases hit : ∃ g ∈ l, g.2 = k
  · obtain ⟨g, hg, rfl⟩ := hit
    rw [h.target hg, h.target hg, all_flip fun g' hg' => h.2 g' hg' g hg, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [flip_other fun g hg e => hit ⟨g, hg, e⟩, flip_other fun g hg e => hit ⟨g, hg, e⟩]

private theorem Once.act (h : Once l) (β : HBox a' o') (ψ) (y v) : (adds l r).act β ψ (y, v) = ψ (flip l y, v) :=
  HCirc.act_ccxs β h.1 (fun g hg g' hg' => h.2 g' hg' g hg) ψ v (fun _ hg => h.target hg y)
    fun _ free => flip_other free y

end

/-- The wires of the relay: input, output, and a row for the qubits of the given unit. -/
abbrev Wide (a o w : ℕ) : Type := Fin a ⊕ Fin o ⊕ Fin (a + o + w)

private def seat (i : Fin (a + o + w)) : Wide a o w := .inr (.inr i)

/-- The place of a wire of the given unit in the row. -/
def inner (s : Fin a ⊕ Fin o ⊕ Fin w) : Wide a o w := seat (wires a o w s)

private theorem seat_injective : (seat (a := a) (o := o) (w := w)).Injective :=
  Sum.inr_injective.comp Sum.inr_injective

theorem inner_injective : (inner (a := a) (o := o) (w := w)).Injective :=
  seat_injective.comp (Equiv.injective _)

/-- Inputs and outputs are added to the row. -/
private def load (a o w : ℕ) : List (List (Wide a o w) × Wide a o w) :=
  (List.finRange a).map (fun i => ([.inl i], inner (.inl i))) ++
    (List.finRange o).map fun j => ([.inr (.inl j)], inner (.inr (.inl j)))

/-- The outputs are erased. -/
private def clear (a o w : ℕ) : List (List (Wide a o w) × Wide a o w) :=
  (List.finRange o).map fun j => ([inner (.inr (.inl j))], .inr (.inl j))

private theorem once_load : Once (load a o w) := by
  refine ⟨?_, by simp [load, or_imp, forall_and, inner, seat]⟩
  simp only [load, List.map_append, List.map_map, comp_def, List.nodup_append]
  exact ⟨(List.nodup_finRange _).map (inner_injective.comp Sum.inl_injective), (List.nodup_finRange _).map
    (inner_injective.comp (Sum.inr_injective.comp Sum.inl_injective)), by simp [inner_injective.eq_iff]⟩

private theorem once_clear : Once (clear a o w) :=
  ⟨by simpa [clear, comp_def] using (List.nodup_finRange o).map (Sum.inr_injective.comp Sum.inl_injective),
    by simp [clear, inner, seat]⟩

/-- The input and the output are brought into the row. -/
def prepare (a o w r : ℕ) : HCirc (Wide a o w) (Fin r) := adds (load a o w) r ++ adds (clear a o w) r

variable (a o w) in
/-- What the preparation does to a basis state. -/
private def enter : Equiv.Perm (Wide a o w → Bool) := once_load.involutive.toPerm.trans once_clear.involutive.toPerm

/-- The row is prepared, `D` is applied to it, and the preparation is undone. -/
@[expose, reducible] def relay (D : HCirc (Fin a ⊕ Fin o ⊕ Fin w) (Fin r)) : HUnit a o :=
  ⟨_, r, prepare a o w r ++ D.on inner id ++ (prepare a o w r).adj⟩

theorem wf_prepare [HMode] [Phase] : (prepare a o w r).WF a' o' :=
  HCirc.all_append.2 ⟨HCirc.all_of.2 (by simp [load, or_imp, forall_and, HGate.WF, inner, seat]),
    HCirc.all_of.2 (by simp [clear, HGate.WF, inner, seat])⟩

theorem wf_relay [HMode] [Phase] {D : HCirc (Fin a ⊕ Fin o ⊕ Fin w) (Fin r)} (h : D.WF a' o') :
    (relay D).WF a' o' := by
  have reads : (prepare a o w r).Reads (·.isLeft) :=
    HCirc.all_append.2 ⟨HCirc.all_of.2 (by simp [load, or_imp, forall_and, HGate.targets, inner, seat]),
      HCirc.all_of.2 (by simp [clear, HGate.targets])⟩
  have moved : (D.on inner id).Reads (·.isLeft) := HCirc.Reads.on (S := ⊥) (fun _ _ _ _ _ _ => id) id nofun
  exact ⟨HCirc.all_append.2 ⟨HCirc.all_append.2 ⟨wf_prepare, h.on inner_injective injective_id⟩, wf_prepare.adj⟩,
    HCirc.all_append.2 ⟨HCirc.all_append.2 ⟨reads, moved⟩, reads.adj⟩⟩

private theorem act_prepare (β : HBox a' o') (ψ) :
    (prepare a o w r).act β ψ = ψ ∘ ((enter a o w).prodCongr (.refl _)).symm := funext fun ⟨_, _⟩ => by
  rw [prepare, HCirc.act_append, once_clear.act, once_load.act]
  rfl

private theorem act_prepare_adj [HMode] [Phase] (β : HBox a' o') (ψ) :
    (prepare a o w r).adj.act β ψ = ψ ∘ (enter a o w).prodCongr (.refl _) := by
  rw [← (wf_prepare (a' := a') (o' := o')).act_adj_act (β := β) (ψ ∘ _), act_prepare, comp_assoc, Equiv.self_comp_symm,
    comp_id]

/-- The further wires before the preparation: `c` in the places of the inputs, `h` in those of the other qubits. -/
private def before (o : ℕ) (c : Fin a → Bool) (h : Fin w → Bool) : Fin (a + o + w) → Bool :=
  Sum.elim c (Sum.elim (fun _ => false) h) ∘ (wires a o w).symm

/-- The wires outside the row after the preparation. -/
private def rest (o w : ℕ) (x : Fin a → Bool) : Wide a o w → Bool :=
  Sum.elim x fun _ => false

private theorem before_row (c : Fin a → Bool) (h : Fin w → Bool) (s) :
    before o c h (wires a o w s) = Sum.elim c (Sum.elim (fun _ => false) h) s := by
  rw [before, Function.comp_apply, Equiv.symm_apply_apply]

private theorem enter_before (x c : Fin a → Bool) (y : Fin o → Bool) (h : Fin w → Bool) :
    enter a o w (Sum.elim x (Sum.elim y (before o c h))) =
      Function.extend inner (Sum.elim (fun i => x i ^^ c i) (Sum.elim y h)) (rest o w x) := by
  have loaded s : flip (load a o w) (Sum.elim x (Sum.elim y (before o c h))) (inner s) =
      Sum.elim (fun i => x i ^^ c i) (Sum.elim y h) s := by
    have own : Sum.elim x (Sum.elim y (before o c h)) (inner s) = _ := before_row c h s
    rcases s with i | j | k
    · rw [once_load.target (cs := [.inl i]) (by simp [load]), own]
      simp [Bool.xor_comm]
    · rw [once_load.target (cs := [.inr (.inl j)]) (by simp [load]), own]
      simp
    · rw [flip_other (by simp [load, or_imp, forall_and, inner_injective.eq_iff]), own]
      rfl
  have outside {k} (h : ∀ i, .inr (.inr i) ≠ k) : ∀ g ∈ load a o w, g.2 ≠ k := by
    simp [load, or_imp, forall_and, inner, seat, h]
  funext k
  change flip (clear a o w) (flip (load a o w) _) k = _
  rcases k with i | j | k
  · rw [extend_apply' _ _ _ (by simp [inner, seat]), flip_other (by simp [clear]), flip_other (outside (by simp))]
    rfl
  · rw [extend_apply' _ _ _ (by simp [inner, seat]),
      once_clear.target (cs := [inner (.inr (.inl j))]) (by simp [clear]), flip_other (outside (by simp))]
    simp [loaded, rest]
  · rw [flip_other (by simp [clear])]
    obtain ⟨s, rfl⟩ := (wires a o w).surjective k
    exact (loaded s).trans (inner_injective.extend_apply ..).symm

private theorem emb_relay [HMode] [Phase] {D : HCirc (Fin a ⊕ Fin o ⊕ Fin w) (Fin r)}
    (h : (HUnit.mk w r D : HUnit a o).WF a' o') (β : HBox a' o') :
    ∃ e, (HUnit.box _ h β).Emb ((relay D).box (wf_relay h.wf) β) e := by
  let far (k : Fin w) : Fin (a + o + w) := wires a o w (.inr (.inr k))
  have inj : far.Injective := (Equiv.injective _).comp (Sum.inr_injective.comp Sum.inr_injective)
  refine ⟨_, h.emb_pad (wf_relay h.wf) inj β fun χ => funext fun ⟨y, v⟩ => ?_⟩
  let pad (z : Fin a ⊕ Fin o ⊕ Fin w → Bool) := Function.extend (Sum.map id (Sum.map id far)) z fun _ => false
  let x (i : Fin a) := y (.inl i)
  have entered (p : (Fin o → Bool) × (Fin w → Bool)) : enter a o w (pad (Sum.elim x (Sum.elim p.1 p.2))) =
      Function.extend inner (Sum.elim x (Sum.elim p.1 p.2)) (rest o w x) := by
    refine .trans (congrArg _ ((injective_id.sumMap (injective_id.sumMap inj)).extend_eq ?_ ?_))
      ((enter_before x (fun _ => false) p.1 p.2).trans (by simp))
    · rintro (i | j | k)
      exacts [rfl, rfl, before_row ..]
    · rintro (i | j | k) off
      exacts [(off (.inl i) rfl).elim, (off (.inr (.inl j)) rfl).elim, by
        obtain ⟨i | j | k, rfl⟩ := (wires a o w).surjective k
        exacts [before_row .., before_row .., (off (.inr (.inr k)) rfl).elim]]
  have here : y = Sum.elim x (Sum.elim (fun j => y (.inr (.inl j))) fun j => y (.inr (.inr j))) :=
    funext (by rintro (i | i | i) <;> rfl)
  have moved ψ := HCirc.act_on_extend (C := D) (β := β) inner_injective injective_id ψ y v (rest o w x) v
  simp only [extend_id] at moved
  change (relay D).gates.act β χ (pad y, v) = D.act β _ (y, v)
  rw [HCirc.act_append, HCirc.act_append, act_prepare_adj]
  change (D.on inner id).act β _ (enter a o w (pad y), v) = _
  rw [here, entered (_, _), ← here, moved, here]
  refine (congrFun (h.act_at β x _) (_, _, v)).trans (.trans ?_ (congrFun (h.act_at β x _) (_, _, v)).symm)
  refine congrFun (congrArg _ (funext fun p => ?_)) _
  rw [act_prepare]
  exact congrArg (fun z => χ (z, p.2.2)) ((enter a o w).symm_apply_eq.2 (entered (p.1, p.2.1)).symm)

/-- A template without registers sees only the foreign gates of the box. -/
private theorem pulls_idle {ι : Type} [DecidableEq ι] {a₁ o₁ a₂ o₂ : ℕ} {β₁ : HBox a₁ o₁} {β₂ : HBox a₂ o₂}
    (env : β₂.env = β₁.env) (D : HCirc ι (Fin 0)) : Pulls (D.act β₂) (fun p => (p.1, nofun)) (D.act β₁) := by
  refine HCirc.pulls_of_gates fun g _ χ => funext fun p => ?_
  cases g with
  | call _ _ _ k | zero k | swap _ k => exact k.elim0
  | gate => exact (HGate.act_gate ..).trans (env ▸ rfl)

variable {G : Type} [Gates G] {C : QuantumCircuit G} {𝓑 : Plug}

/-- The register of the circuit lies on the further wires of the relay. -/
private def spare (𝓑 : Plug) (a o w : ℕ) :
    BitVec w × (Fin a → Bool) ↪ (Fin (a + o + w) → Bool) × (Fin 0 → 𝓑.W) :=
  ⟨fun p => (before o p.2 (p.1[·]), nofun), fun p q e => by
    have e s := (before_row ..).symm.trans ((congrFun (congrArg Prod.fst e) (wires a o w s)).trans (before_row ..))
    exact Prod.ext ((bitsEquiv w).injective (funext fun i => e (.inr (.inr i)))) (funext fun i => e (.inl i))⟩

/-- The relay carries out the words on the row. -/
theorem carries_relay [HMode] {D : HCirc (Fin C.inputQubits ⊕ Fin C.outputQubits ⊕ Fin C.otherQubits) (Fin 0)}
    {l : List (List (Placed (C.inputQubits + C.outputQubits + C.otherQubits)))}
    (spelt : D.unroll =
      (l.flatten.flatMap Placed.hgates).map (HGate.map (wires C.inputQubits C.outputQubits C.otherQubits).symm id)) :
    ∃ e, (relay D).Carries 𝓑 a o (C.byWords l) e := by
  let n := C.inputQubits + C.outputQubits + C.otherQubits
  let within :
      Layout (𝓑.Place Unit (Wide C.inputQubits C.outputQubits C.otherQubits) (Fin 0))
        fun _ : Fin C.inputQubits → Bool => BitVec n :=
    fun p => some ((), Function.extend seat (p.2[·]) (rest C.outputQubits C.otherQubits p.1), nofun)
  have input x (y : BitVec n) i : Function.extend seat (y[·]) (rest C.outputQubits C.otherQubits x) (.inl i) = x i :=
    extend_apply' _ _ _ (by simp [seat])
  have apart : Apart within := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ _ ⟨⟩ same
    have same := congrFun (congrArg (·.2.1) (Option.some.inj same))
    obtain rfl : x' = x := funext fun i => by simpa only [input] using same (.inl i)
    exact congrArg _ ((bitsEquiv n).injective
      (funext fun i => by simpa only [seat_injective.extend_apply] using! (same (seat i)).symm))
  have seen : 𝓑.Carries a o True (.of []) (fun _ => holdsBits fun y (i : Fin n) => y[i]) within within := by
    refine Acts.holds_firstOf (Sum.inl_injective.comp (Sum.inr_injective.comp Sum.inr_injective))
      (Lined.keeps_inl.comp Lined.keeps_work).straight_firstOf apart ?_
    rintro ⟨x, y⟩ _ ⟨⟩ k
    exact seat_injective.extend_apply (y[·]) (rest C.outputQubits C.otherQubits x) k
  have middle := carries_words seat_injective (fun x x' same => funext fun i => same (.inl i) (by simp [seat])) rfl seen
    apart l
  let place (x : Fin C.inputQubits → Bool) :
      (Fin C.outputQubits → Bool) × BitVec C.otherQubits × (Fin C.inputQubits → Bool) ≃ BitVec n :=
    .trans ⟨fun p => (fun i => x i ^^ p.2.2 i, p.1, p.2.1), fun p => (p.2.1, p.2.2, fun i => x i ^^ p.1 i),
      fun _ => by simp, fun _ => by simp⟩ C.registers
  have moved x p : Function.extend seat ((place x p)[·]) (rest C.outputQubits C.otherQubits x) =
      enter C.inputQubits C.outputQubits C.otherQubits
        ((relay D).at' x (p.1, spare 𝓑 C.inputQubits C.outputQubits C.otherQubits p.2)).1 := by
    refine .trans ?_ (enter_before ..).symm
    change Function.extend seat ((C.join (.ofFn fun i => x i ^^ p.2.2 i) (.ofFn p.1) p.2.1)[·])
      (rest C.outputQubits C.otherQubits x) = _
    refine (inner_injective.extend_eq (fun s => ?_) fun k off => ?_).symm
    · exact (seat_injective.extend_apply _ _ _).trans (QuantumCircuit.join_wires (C := C) _ _ _ s)
    · exact extend_apply' _ _ _ fun ⟨i, e⟩ =>
        off ((wires ..).symm i) ((congrArg seat (Equiv.apply_symm_apply ..)).trans e)
  have first := Plug.Carries.moves (𝓑 := 𝓑) (a := a) (o := o) (ρ := Fin 0) wf_prepare (fun x => (place x).bijective)
    (place := fun x p => (relay D).at' x (p.1, spare 𝓑 C.inputQubits C.outputQubits C.otherQubits p.2))
    (place' := fun x y => (Function.extend seat (y[·]) (rest C.outputQubits C.otherQubits x), nofun))
    (HUnit.apart_at (T := relay D) (injective_id.prodMap (spare 𝓑 ..).injective)) apart fun x p => funext fun z => by
      rw [moved]
      simp [act_prepare, Amp.ket, Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq, funext_iff (f := z.2)]
  have list : 𝓑.list (relay D).gates = 𝓑.list (prepare C.inputQubits C.outputQubits C.otherQubits 0) ++
      (𝓑.list ((HCirc.of
      (l.flatten.flatMap Placed.hgates)).on seat id) ++
        𝓑.list (prepare C.inputQubits C.outputQubits C.otherQubits 0).adj) := by
    simp [Plug.list, HCirc.unroll_on, spelt, HGate.map_map, inner, comp_def, Function.id_def]
  refine ⟨spare 𝓑 C.inputQubits C.outputQubits C.otherQubits, Prod.ext (funext fun i => ?_) (funext nofun), ?_⟩
  · change before C.outputQubits (fun _ => false) ((0#C.otherQubits)[·]) i = false
    obtain ⟨s, rfl⟩ := (wires ..).surjective i
    rcases s with _ | _ | _ <;> simp [before_row]
  · rw [Plug.Carries, list]
    exact first.seq (middle.seq first.adj)

end Hole

theorem Hole.poly_relay {Γ : Ctx} {a o w : Γ.ι → ℕ} (ha : PolyU Γ a) (ho : PolyU Γ o) (hw : PolyU Γ w)
    {D : ∀ i, HCirc (Fin (a i) ⊕ Fin (o i) ⊕ Fin (w i)) (Fin 0)} (hD : Poly Γ D) (cost : PBd Γ fun i => (D i).cost) :
    Poly Γ (fun i => Hole.relay (D i)) ∧ PBd Γ fun i => (Hole.relay (D i)).cost := by
  have hn := (ha.un_add ho).un_add hw
  have inner {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) {k} (hk : Poly Δ k) :
      Poly Δ fun j => Hole.inner (a := a (φ j)) (o := o (φ j)) (w := w (φ j)) (k j) :=
    (Poly.hole_wires (ha.toPoly.le le) (ho.toPoly.le le) hk).inr.inr
  have adds {l : ∀ i, List (List (Hole.Wide (a i) (o i) (w i)) × _)} (hl : Poly Γ l) :
      Poly Γ fun i => Hole.adds (l i) 0 := .hcirc_of (hl.list_map (HGate.poly_ccx Poly.var.fst Poly.var.snd))
  have load : Poly Γ fun i => Hole.load (a i) (o i) (w i) :=
    (Poly.list_map (PolyEnum.fin ha) ((Poly.var.inl.cons .nil).mk (inner Ctx.Le.refl.ext Poly.var.inl))).list_append
      (.list_map (PolyEnum.fin ho) ((Poly.var.inl.inr.cons .nil).mk (inner Ctx.Le.refl.ext Poly.var.inl.inr)))
  have clear : Poly Γ fun i => Hole.clear (a i) (o i) (w i) :=
    .list_map (PolyEnum.fin ho) (((inner Ctx.Le.refl.ext Poly.var.inl.inr).cons .nil).mk Poly.var.inl.inr)
  have prepare : Poly Γ fun i => Hole.prepare (a i) (o i) (w i) 0 := (adds load).list_append (adds clear)
  have moved : Poly Γ fun i => (D i).on Hole.inner id := hD.hcirc_on (inner Ctx.Le.refl.ext .var) .var
  refine ⟨.hunit_mk ha ho hn (.const _)
      (prepare.once fun prepare => (prepare.list_append moved.weaken).list_append prepare.hcirc_adj),
    .of_le (show PBd Γ fun i => 27 * (a i + o i + w i) + (D i).cost by size) fun i => ?_⟩
  have short : (Hole.prepare (a i) (o i) (w i) 0).cost ≤ 3 * (a i + o i + w i) := by
    simp [Hole.prepare, Hole.adds, Hole.load, Hole.clear, HCirc.cost, HGate.cost, Function.comp_def]
    omega
  have back := HCirc.cost_adj_le (C := Hole.prepare (a i) (o i) (w i) 0)
  simp only [HUnit.cost, HCirc.cost_append, HCirc.cost_on]
  omega

/-! ## The given circuit gate by gate -/

/-- The relay around the gates of the circuit acts as the circuit. -/
theorem Common.QuantumCircuit.emb_relay [HMode] [Phase] {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]
    [Spelling G] {E : HEnv} [Spelling.Sound G E] [Hosts G] {C : Common.QuantumCircuit G} (wf : C.WellFormed)
    {β : HBox 0 0} (env : β.env = E) :
    ∃ e, (C.box wf C.blank E).Emb ((Hole.relay C.unit.gates).box (Hole.wf_relay (wf.unit 0 0).wf) β) e := by
  have unit := wf.unit 0 0
  have idle : (C.unit.box unit (.empty E)).Emb (C.unit.box unit β) fun p => (p.1, nofun) :=
    unit.emb unit (fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext nofun))
      (fun _ _ => Prod.ext rfl (funext nofun)) (Hole.pulls_idle (β₁ := .empty E) (β₂ := β) env C.unit.gates)
      (Prod.ext rfl (funext nofun)) (funext fun _ => rfl) env
  exact (Hole.emb_relay unit _).elim fun _ relayed => ⟨_, ((QuantumCircuit.emb_unit wf).trans idle).trans relayed⟩

/-- The algorithm `T` has the gates of `C` in the place of the calls. -/
theorem HFast.exists_relay [HMode] {Γ : Ctx} {N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} {C : Γ.ι → Common.QuantumCircuit}
    (h : HFast Γ (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
    (hC : Poly Γ C) (wf : ∀ i, (C i).WellFormed) :
    ∃ (c' : Γ.ι → ℕ) (T : ∀ i, Alg holeSig (γ i)), HFast Γ (fun _ => 0) (fun _ => 0) N c' T ∧ ∀ i,
      (∀ μ, Alg.Below (T i) (holeLaws (QuantumCircuit.empty.box QuantumCircuit.wf_empty QuantumCircuit.empty.blank)) μ →
        Alg.Below (t i) (holeLaws ((C i).box (wf i) (C i).blank)) μ) ∧
      ∀ A, Follows (C i).inputQubits (C i).outputQubits A (t i) →
        Follows 0 0 (fun _ _ _ => A ((C i).byWords ((C i).gates.map ([·])))) (T i) := by
  have relay {Δ : Ctx} {C : Δ.ι → Common.QuantumCircuit} (hC : Poly Δ C) := Hole.poly_relay hC.circuit_a hC.circuit_o
    hC.circuit_w (hC.circuit_unit.hunit_gates hC.circuit_unit_mass)
      (hC.cost_circuit_unit.of_le fun _ => Nat.le_add_left ..)
  have hU : Poly Γ fun i => Hole.relay (C i).unit.gates := .share hC fun kept => (relay kept).1
  have small := (relay hC).2
  have unit i := Hole.wf_relay ((wf i).unit 0 0).wf
  refine ⟨_, _, h.fill hU small unit, fun i => ⟨fun μ below => below.of_wp_le fun f => ?_, fun A follows 𝓑 ready => ?_⟩⟩
  · obtain ⟨_, emb⟩ := QuantumCircuit.emb_relay (E := .trivial) (wf i)
      (β := QuantumCircuit.empty.box QuantumCircuit.wf_empty QuantumCircuit.empty.blank) rfl
    refine ((StandsFor.hole_fill (unit i) _).wp_subst (h.wf i) f).trans_eq ?_
    refine Alg.wp_congr_fn ((Laws.good ..).mono holeAns_of_laws) (fun J asked => funext fun g => ?_) f
    simp [Laws.fn, holeLaws, emb.job_law (h.wf i J asked)]
  · refine (Hole.carries_relay ?_).elim fun _ => follows.seen ready (unit i)
    rw [← List.flatMap_def, List.flatMap_singleton']
    exact (HCirc.unroll_on ..).trans (congrArg _ HCirc.unroll_of)

end QL
