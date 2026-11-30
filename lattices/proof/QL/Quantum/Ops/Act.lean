/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Gate
import QL.Comb.Fun
import QL.Comb.List.Basic

/-! # Circuits on any set of wires (P01 Definition A.8)

A unitary circuit is a list of gates. It acts on the amplitudes `(ι → Bool) → ℂ` for any type `ι` of wires; for finitely
many wires the action is the matrix `gatesOp`. -/

public section

namespace QL

open Crypto Matrix

variable {ι κ : Type}

/-- Unitary circuits on the wires `ι`, the first gate first. -/
abbrev Circ (ι : Type) : Type := List (Gate ι)

/-- The amplitudes of the basis states of the wires `ι`. -/
abbrev Amp (ι : Type) : Type := (ι → Bool) → ℂ

open Classical in
/-- The basis state `|x⟩`. -/
@[expose] noncomputable def Amp.ket {Λ : Type} (x : Λ) : Λ → ℂ := Pi.single x 1

theorem Amp.ket_eq {Λ : Type} [DecidableEq Λ] (x : Λ) : Amp.ket x = Ket.ket x := by
  unfold Amp.ket
  congr!

theorem Amp.ket_apply {Λ : Type} (x y : Λ) [Decidable (y = x)] : Amp.ket x y = if y = x then 1 else 0 := by
  classical
  exact (Pi.single_apply ..).trans (by congr)

/-- A basis state, seen on some of the wires. -/
theorem Amp.ket_extend {e : ι → κ} (he : e.Injective) (u : ι → Bool) (y : κ → Bool) :
    (fun v => Amp.ket (Function.extend e u y) (Function.extend e v y)) = Amp.ket u := by
  classical
  funext v
  simp only [Amp.ket_apply, (Function.extend_injective he y).eq_iff]

end QL

open QL in
/-- An operator that acts through a part, on basis states. -/
theorem Crypto.Lens.map_ket {A B : Type} (P : Lens A B) {L : (B → ℂ) →ₗ[ℂ] B → ℂ} {L' : (A → ℂ) →ₗ[ℂ] A → ℂ}
    (hL : ∀ ψ z u, L' ψ (P.put z u) = L (fun v => ψ (P.put z v)) u) {I : Type} [Fintype I] {u : B} {c : I → ℂ}
    {v : I → B} (h : L (Amp.ket u) = ∑ i, c i • Amp.ket (v i)) (y : A) :
    L' (Amp.ket (P.put y u)) = ∑ i, c i • Amp.ket (P.put y (v i)) := by
  classical
  funext z
  have part (w) : (fun v => Amp.ket (P.put y w) (P.put z v)) =
      (if z = P.put y (P.get z) then 1 else 0 : ℂ) • Amp.ket w := by
    funext v
    have same : P.put z v = P.put y w ↔ z = P.put y (P.get z) ∧ v = w :=
      ⟨fun e => ⟨by simpa using congrArg (P.put · (P.get z)) e, by simpa using congrArg P.get e⟩,
        fun e => by rw [e.1, e.2, P.put_put]⟩
    simp only [Amp.ket_apply, same, ite_and, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  have at_z (w) := congrFun (part w) (P.get z)
  rw [P.put_get] at at_z
  rw [← P.put_get z, hL, P.put_get]
  simp only [part, map_smul, h, Finset.sum_apply, Pi.smul_apply, at_z, smul_eq_mul, Finset.mul_sum, mul_left_comm]

namespace QL

open Crypto Matrix

variable {ι κ : Type}

namespace Gate

/-- The wires that a gate reads or writes. -/
@[expose] def wires : Gate ι → List ι
  | h i | t i => [i]
  | xor _ _ ins outs | ext _ _ ins outs => ins ++ outs
  | ccx cs i => cs ++ [i]

/-- The inverse of a gate. -/
@[expose] def inv : Gate ι → Circ ι
  | t i => .replicate 7 (t i)
  | ext f b ins outs => [ext f (!b) ins outs]
  | g => [g]

/-- The wires whose bits a gate may change. -/
@[expose] def targets : Gate ι → List ι
  | h i | ccx _ i => [i]
  | t _ => []
  | xor _ _ _ outs | ext _ _ _ outs => outs

@[simp] theorem targets_ccx (cs : List ι) (i : ι) : (ccx cs i).targets = [i] := rfl

@[simp] theorem targets_xor (c fuel) (ins outs : List ι) : (xor c fuel ins outs).targets = outs := rfl

theorem wires_map (e : ι → κ) (g : Gate ι) : (g.map e).wires = g.wires.map e := by cases g <;> simp [map, wires]

theorem targets_map (e : ι → κ) (g : Gate ι) : (g.map e).targets = g.targets.map e := by
  cases g <;> rfl

variable {al : Allowed} {ph : Phase}

theorem Ports.map {a o : ℕ} {ins outs : List ι} (h : Ports a o ins outs) {e : ι → κ} (he : e.Injective) :
    Ports a o (ins.map e) (outs.map e) :=
  have ⟨ha, ho, distinct, distinct', apart⟩ := h
  ⟨(List.length_map e).trans ha, (List.length_map e).trans ho, distinct.map he, distinct'.map he,
    List.disjoint_map he apart⟩

theorem WF.map {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) {e : ι → κ} (he : e.Injective) :
    (g.map e).WF (al := al) (ph := ph) := by
  cases g with
  | xor => exact ⟨hg.1.map he, List.disjoint_map he hg.2⟩
  | ext => exact hg.imp_right (·.map he)
  | ccx => exact ⟨by simpa using hg.1, hg.2.1.map he, by simpa [he.eq_iff] using hg.2.2⟩
  | _ => exact hg

theorem read_map {n : ℕ} {l : List ι} {y : ι → Bool} {e : ι → κ} (he : e.Injective) (z : κ → Bool) :
    read n (l.map e) (Function.extend e y z) = read n l y := by
  funext k
  simp only [read, List.map_map, Function.extend_comp he]

variable [DecidableEq ι]

theorem put_map [DecidableEq κ] {n : ℕ} {l : List ι} {y : ι → Bool} {e : ι → κ} (he : e.Injective) (u : Fin n → Bool)
    (z : κ → Bool) : put (l.map e) u (Function.extend e y z) = Function.extend e (put l u y) z := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [put, he.extend_apply, he.eq_iff, List.idxOf_map he]
  · have : j ∉ l.map e := fun h => hj ((List.mem_map.1 h).imp fun _ => And.right)
    simp only [put, this, Function.extend_apply' _ _ _ hj, ite_false]

theorem flip_map [DecidableEq κ] {e : ι → κ} (he : e.Injective) (c fuel) (ins outs : List ι) (u : ι → Bool)
    (y : κ → Bool) : flip c fuel (ins.map e) (outs.map e) (Function.extend e u y) =
      Function.extend e (flip c fuel ins outs u) y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [flip, he.extend_apply, he.eq_iff, List.idxOf_map he, Function.extend_comp he]
  · have : j ∉ outs.map e := fun h => hj ((List.mem_map.1 h).imp fun _ => And.right)
    simp only [flip, Function.extend_apply' _ _ _ hj, this, decide_false, Bool.false_and, Bool.xor_false]

variable [ex : HEnv]

/-- The action of a gate. -/
@[expose] noncomputable def act : Gate ι → Amp ι →ₗ[ℂ] Amp ι
  | h i => .pi fun y => (√2 : ℂ)⁻¹ • (.proj (Function.update y i false) +
      (bif y i then -1 else 1 : ℂ) • .proj (Function.update y i true))
  | t i => .pi fun y => (bif y i then Lang.ω₈ else 1 : ℂ) • .proj y
  | xor c fuel ins outs => .funLeft ℂ ℂ (flip c fuel ins outs)
  | ext f b ins outs => .pi fun y => ∑ u : Fin f.o → Bool,
      ex.dir f b (read f.a ins y) (read f.o outs y) u • .proj (put outs u y)
  | ccx cs i => .funLeft ℂ ℂ fun y => Function.update y i (y i ^^ cs.all y)

theorem act_h (i : ι) (ψ : Amp ι) (y : ι → Bool) : (h i).act ψ y =
    (√2 : ℂ)⁻¹ * (ψ (Function.update y i false) + (bif y i then -1 else 1) * ψ (Function.update y i true)) := rfl

theorem act_t (i : ι) (ψ : Amp ι) (y : ι → Bool) : (t i).act ψ y = (bif y i then Lang.ω₈ else 1) * ψ y := rfl

theorem act_xor (c fuel) (ins outs : List ι) (ψ : Amp ι) (y : ι → Bool) :
    (xor c fuel ins outs).act ψ y = ψ (flip c fuel ins outs y) := rfl

theorem act_ccx (cs : List ι) (t : ι) (ψ : Amp ι) (y : ι → Bool) :
    (ccx cs t).act ψ y = ψ (Function.update y t (y t ^^ cs.all y)) := rfl

theorem act_ext (f b) (ins outs : List ι) (ψ : Amp ι) (y : ι → Bool) : (ext f b ins outs).act ψ y =
    (ex.dir f b (read f.a ins y) *ᵥ fun u => ψ (put outs u y)) (read f.o outs y) := by
  simp [act, mulVec, dotProduct]

omit ex in
/-- A gate sees the meaning of the allowed foreign gates only. -/
theorem WF.act_congr {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) {ex ex' : HEnv}
    (same : ∀ f b, al.ok f b → ex.V f = ex'.V f) : g.act (ex := ex) = g.act (ex := ex') := by
  cases g with
  | ext f b => simp only [act, HEnv.dir, same f b hg.1]
  | _ => rfl

theorem act_xor_ket [Phase] {c fuel} {ins outs : List ι} (h : (xor c fuel ins outs).WF (al := al))
    (x : ι → Bool) : (xor c fuel ins outs).act (.ket x) = .ket (flip c fuel ins outs x) := by
  classical
  funext y
  simp only [act_xor, Amp.ket, Pi.single_apply]
  exact if_congr ⟨fun e => by rw [← e, flip_flip h], fun e => by rw [e, flip_flip h]⟩ rfl rfl

theorem act_h_ket (i : ι) (x : ι → Bool) : (h i).act (.ket x) = (√2 : ℂ)⁻¹ • (.ket (Function.update x i false) +
    (bif x i then -1 else 1 : ℂ) • .ket (Function.update x i true)) := by
  classical
  funext y
  simp only [act_h, Amp.ket, Pi.smul_apply, Pi.add_apply, Pi.single_apply, Function.update_eq_iff,
    Function.eq_update_iff]
  cases x i <;> cases y i <;> simp

theorem act_t_ket (i : ι) (x : ι → Bool) : (t i).act (.ket x) = (bif x i then Lang.ω₈ else 1 : ℂ) • .ket x := by
  funext y
  by_cases e : y = x <;> simp [act_t, Amp.ket, e]

theorem op_mulVec [Fintype ι] {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) (ψ : Amp ι) : g.op *ᵥ ψ = g.act ψ := by
  funext y
  cases g with
  | h i => exact op_h_mulVec ..
  | t i => exact mulVec_diagonal ..
  | xor => exact congrFun (funMatrix_mulVec (flip_flip hg) (flip_flip hg) ψ) y
  | ccx => exact congrFun (funMatrix_mulVec (toggle_toggle hg.2.2).leftInverse (toggle_toggle hg.2.2).leftInverse ψ) y
  | ext =>
    obtain ⟨-, -, len, -, nodup, -⟩ := hg
    rw [op_ext len nodup, Lens.steering_mulVec, act_ext]; rfl

theorem act_map [DecidableEq κ] (g : Gate ι) {e : ι → κ} (he : e.Injective) (ψ : Amp κ) (u : ι → Bool)
    (y : κ → Bool) : (g.map e).act ψ (Function.extend e u y) = g.act (fun v => ψ (Function.extend e v y)) u := by
  cases g with
  | h i => simp only [map, act_h, he.update_extend, he.extend_apply]
  | t i => simp only [map, act_t, he.extend_apply]
  | xor => simp only [map, act_xor, flip_map he]
  | ext => simp only [map, act_ext, read_map he, put_map he]
  | ccx => simp only [map, act_ccx, he.update_extend, he.extend_apply, List.all_map, Function.extend_comp he]

end Gate

namespace Circ

/-- The circuit on other wires. -/
@[expose] def on (C : Circ ι) (e : ι → κ) : Circ κ := C.map (Gate.map e)

/-- The inverse circuit. -/
@[expose] def adj (C : Circ ι) : Circ ι := C.reverse.flatMap Gate.inv

/-- The wires that the circuit uses. -/
@[expose] def wires (C : Circ ι) : List ι := C.flatMap Gate.wires

variable {C D : Circ ι}

@[simp] theorem adj_nil : adj ([] : Circ ι) = [] := rfl

theorem adj_cons (g : Gate ι) : adj (g :: C) = C.adj ++ g.inv := by simp [adj]

theorem wires_on (e : ι → κ) : (C.on e).wires = C.wires.map e := by
  simp only [wires, on, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => by cases g <;> simp [Gate.map, Gate.wires]

theorem on_on {μ : Type} (C : Circ ι) (r : ι → κ) (e : κ → μ) : (C.on r).on e = C.on fun i => e (r i) :=
  (List.map_map ..).trans (List.map_congr_left fun g _ => by cases g <;> simp [Gate.map, Function.comp_def])

theorem on_congr {e e' : ι → κ} (h : ∀ w ∈ C.wires, e w = e' w) : C.on e = C.on e' :=
  List.map_congr_left fun g hg => by
    have hg : ∀ i ∈ g.wires, e i = e' i := fun i hi => h i (List.mem_flatMap.2 ⟨g, hg, hi⟩)
    cases g with
    | xor | ext =>
      simp only [Gate.wires, List.forall_mem_append] at hg
      simp [Gate.map, List.map_congr_left hg.1, List.map_congr_left hg.2]
    | _ => simpa [Gate.map, Gate.wires, or_imp, forall_and] using hg

theorem on_on_of_wires {e : κ → ι} {r : ι → κ} (h : ∀ i ∈ C.wires, e (r i) = i) : (C.on r).on e = C :=
  (on_on ..).trans ((on_congr h).trans (List.map_id'' (fun g => by cases g <;> simp [Gate.map]) C))

/-- A circuit whose wires lie in the range of `e` comes from a circuit on the domain of `e`. -/
theorem exists_on {e : κ → ι} (h : ∀ w ∈ C.wires, w ∈ Set.range e) : ∃ D : Circ κ, D.on e = C := by
  refine List.exists_map_eq fun g hg => ?_
  replace h : ∀ w ∈ g.wires, w ∈ Set.range e := fun w hw => h w (List.mem_flatMap.2 ⟨g, hg, hw⟩)
  cases g with
  | h i => exact (h i (.head _)).elim fun j same => ⟨.h j, congrArg _ same⟩
  | t i => exact (h i (.head _)).elim fun j same => ⟨.t j, congrArg _ same⟩
  | ccx cs i =>
    obtain ⟨a, rfl⟩ := List.exists_map_eq (List.forall_mem_append.1 h).1
    exact (h i (List.mem_concat_self ..)).elim fun j same => ⟨.ccx a j, congrArg _ same⟩
  | xor c fuel ins outs | ext c fuel ins outs =>
    obtain ⟨read, written⟩ := List.forall_mem_append.1 h
    obtain ⟨a, rfl⟩ := List.exists_map_eq read
    obtain ⟨b, rfl⟩ := List.exists_map_eq written
    first | exact ⟨.xor c fuel a b, rfl⟩ | exact ⟨.ext c fuel a b, rfl⟩

/-- All gates are well formed. -/
@[expose] def WF [al : Allowed] [ph : Phase] (C : Circ ι) : Prop := ∀ g ∈ C, g.WF

section
variable [al : Allowed] [ph : Phase]

@[simp] theorem wf_nil : WF ([] : Circ ι) := nofun
@[simp] theorem wf_cons {g : Gate ι} : WF (g :: C) ↔ g.WF ∧ C.WF := List.forall_mem_cons
@[simp] theorem wf_append : WF (C ++ D) ↔ C.WF ∧ D.WF := List.forall_mem_append
theorem WF.flatMap {α : Type} {l : List α} {f : α → Circ ι} (h : ∀ a ∈ l, (f a).WF) : WF (l.flatMap f) :=
  fun g hg => let ⟨a, ha, hg⟩ := List.mem_flatMap.1 hg; h a ha g hg

end

variable {al al' : Allowed} {ph : Phase}

theorem WF.mono {ph'} (h : C.WF (al := al) (ph := ph)) (le : ph.allow → ph'.allow) : C.WF (al := al) (ph := ph') :=
  fun g hg => (h g hg).mono le

theorem WF.le (h : C.WF (al := al) (ph := ph)) (le : ∀ f b, al.ok f b → al'.ok f b) : C.WF (al := al') (ph := ph) :=
  fun g hg => (h g hg).le id le

/-- The inverse circuit has the inverses of the foreign gates. -/
theorem WF.adj_of (h : C.WF (al := al) (ph := ph)) (back : ∀ f b, al.ok f b → al'.ok f (!b)) :
    C.adj.WF (al := al') (ph := ph) :=
  .flatMap fun g hg => by
    have := h g (List.mem_reverse.1 hg)
    cases g with
    | ext => exact List.forall_mem_singleton.2 (this.imp_left (back _ _))
    | _ => simp_all [Gate.inv, Gate.WF, List.replicate]

theorem WF.adj {S} (h : C.WF (al := .both S) (ph := ph)) : C.adj.WF (al := .both S) (ph := ph) :=
  h.adj_of fun _ _ => id

theorem WF.adj_adj (h : C.WF (al := al) (ph := ph)) : C.adj.adj.WF (al := al) (ph := ph) :=
  (h.adj_of (al' := ⟨fun f b => al.ok f (!b)⟩) (by simp)).adj_of fun _ _ => id

theorem WF.on (h : C.WF (al := al) (ph := ph)) {e : ι → κ} (he : e.Injective) : (C.on e).WF (al := al) (ph := ph) :=
  List.forall_mem_map.2 fun g hg => (h g hg).map he

theorem WF.of_on {e : ι → κ} (h : (C.on e).WF (al := al) (ph := ph)) : C.WF (al := al) (ph := ph) := fun g hg => by
  have wf := h _ (List.mem_map_of_mem hg)
  cases g with
  | xor => exact ⟨.of_map e wf.1, fun _ hi ho => wf.2 (List.mem_map_of_mem hi) (List.mem_map_of_mem ho)⟩
  | ext =>
    obtain ⟨ok, ha, ho, distinct, distinct', apart⟩ := wf
    exact ⟨ok, List.length_map e ▸ ha, List.length_map e ▸ ho, .of_map e distinct, .of_map e distinct',
      fun _ hi ho => apart (List.mem_map_of_mem hi) (List.mem_map_of_mem ho)⟩
  | ccx => exact ⟨by simpa using wf.1, .of_map e wf.2.1, mt List.mem_map_of_mem wf.2.2⟩
  | _ => exact wf

theorem WF.on_of_wires (hC : C.WF (al := al) (ph := ph)) {e : κ → ι} {r : ι → κ} (h : ∀ i ∈ C.wires, e (r i) = i) :
    (C.on r).WF (al := al) (ph := ph) := of_on (e := e) ((on_on_of_wires h).symm ▸ hC)

variable [ex : HEnv] [DecidableEq ι]

/-- The action of a circuit. -/
@[expose] noncomputable def act : Circ ι → Amp ι →ₗ[ℂ] Amp ι
  | [] => .id
  | g :: C => act C ∘ₗ g.act

@[simp] theorem act_nil (ψ : Amp ι) : act [] ψ = ψ := rfl
@[simp] theorem act_cons (g : Gate ι) (ψ : Amp ι) : act (g :: C) ψ = C.act (g.act ψ) := rfl
@[simp] theorem act_append (ψ : Amp ι) : act (C ++ D) ψ = D.act (C.act ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => exact ih _

theorem act_replicate_t (n : ℕ) (i : ι) (ψ : Amp ι) :
    act (.replicate n (.t i)) ψ = fun y => (bif y i then Lang.ω₈ ^ n else 1) * ψ y := by
  funext y
  induction n generalizing ψ with
  | zero => simp
  | succ n ih => cases h : y i <;> simp [List.replicate, ih, Gate.act_t, h, pow_succ, mul_assoc]

private theorem act_inv {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) (ψ : Amp ι) :
    g.inv.act (g.act ψ) = ψ ∧ g.act (g.inv.act ψ) = ψ := by
  cases g with
  | h i =>
    have half := Crypto.inv_sqrt_two_mul_self
    refine and_self_iff.2 (funext fun y => ?_)
    rw [← Function.update_eq_self i y]
    cases y i <;> simp [Gate.inv, Gate.act_h] <;> grind
  | t i =>
    have key : act (.replicate 8 (.t i)) ψ = ψ := funext fun y => by
      rw [act_replicate_t, show 8 = 4 * 2 from rfl, pow_mul]; simp
    exact ⟨key, key⟩
  | ccx => exact and_self_iff.2 (funext fun y => congrArg ψ (Gate.toggle_toggle hg.2.2 y))
  | xor => exact and_self_iff.2 (funext fun y => congrArg ψ (Gate.flip_flip hg y))
  | ext f b ins outs =>
    obtain ⟨-, -, len, -, nodup, apart⟩ := hg
    have undo (b) : (Gate.ext f (!b) ins outs).act ((Gate.ext f b ins outs).act ψ) = ψ :=
      (funext (Gate.act_ext f (!b) ins outs _)).trans (funext (Gate.act_ext f b ins outs ψ) ▸
        (Gate.part len nodup).steer_steer
        (U := fun y => ex.dir f b (Gate.read f.a ins y))
        (fun _ _ => congrArg _ (Gate.read_put_of_disjoint apart _))
        (fun _ => by rw [HEnv.dir_not]; exact HEnv.isUnitary_dir ..) ψ)
    exact ⟨undo b, by simpa [Gate.inv] using undo (!b)⟩

theorem WF.act_adj_act (h : C.WF (al := al) (ph := ph)) (ψ : Amp ι) : C.adj.act (C.act ψ) = ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => rw [adj_cons, act_append, act_cons, ih (wf_cons.1 h).2, (act_inv (wf_cons.1 h).1 ψ).1]

theorem WF.act_act_adj (h : C.WF (al := al) (ph := ph)) (ψ : Amp ι) : C.act (C.adj.act ψ) = ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => rw [adj_cons, act_append, act_cons, (act_inv (wf_cons.1 h).1 _).2, ih (wf_cons.1 h).2]

omit ex in
theorem WF.act_congr (h : C.WF (al := al) (ph := ph)) {ex ex' : HEnv}
    (same : ∀ f b, al.ok f b → ex.V f = ex'.V f) : C.act (ex := ex) = C.act (ex := ex') := by
  induction C with
  | nil => rfl
  | cons g C ih => exact congrArg₂ (· ∘ₗ ·) (ih (wf_cons.1 h).2) ((wf_cons.1 h).1.act_congr same)

omit ex in
/-- A circuit without foreign gates does not see their meaning. -/
theorem WF.act_own (h : C.WF (al := Extra.none.allowed) (ph := ph)) {ex : HEnv} :
    C.act (ex := ex) = C.act (ex := .trivial) :=
  h.act_congr nofun

theorem act_on_extend [DecidableEq κ] {e : ι → κ} (he : e.Injective) (ψ : Amp κ) (u : ι → Bool) (y : κ → Bool) :
    (C.on e).act ψ (Function.extend e u y) = C.act (fun v => ψ (Function.extend e v y)) u := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => exact (ih _).trans (by simp only [Gate.act_map g he, act_cons])

/-- A circuit on some of the wires acts on these, whatever the others hold. -/
theorem act_on [DecidableEq κ] {e : ι → κ} (he : e.Injective) (ψ : Amp κ) (y : κ → Bool) :
    (C.on e).act ψ y = C.act (fun u => ψ (Function.extend e u y)) (y ∘ e) := by
  rw [← act_on_extend he, Function.extend_comp_self]

/-- A circuit on some of the wires, on basis states. -/
theorem act_on_ket [DecidableEq κ] {e : ι → κ} (he : e.Injective) {B : Type} [Fintype B] {u : ι → Bool}
    {c : B → ℂ} {v : B → ι → Bool} (h : C.act (.ket u) = ∑ b, c b • .ket (v b)) (y : κ → Bool) :
    (C.on e).act (.ket (Function.extend e u y)) = ∑ b, c b • .ket (Function.extend e (v b) y) :=
  (Lens.along he).map_ket (fun _ _ _ => act_on_extend he ..) h y

variable [Fintype ι]

theorem WF.gatesOp_mulVec (h : C.WF (al := al) (ph := ph)) (ψ : Amp ι) : gatesOp C *ᵥ ψ = C.act ψ := by
  induction C generalizing ψ with
  | nil => exact one_mulVec ψ
  | cons g C ih => rw [act_cons, ← ih (wf_cons.1 h).2, ← Gate.op_mulVec (wf_cons.1 h).1, mulVec_mulVec, gatesOp_cons]

theorem WF.isUnitary (h : C.WF (al := al) (ph := ph)) : Ket.IsUnitary (gatesOp C) :=
  .wordProd fun g hg => (h g hg).isUnitary

theorem WF.gatesOp_on [Fintype κ] [DecidableEq κ] (h : C.WF (al := al) (ph := ph)) {e : ι → κ} (he : e.Injective) :
    gatesOp (C.on e) = (Lens.along he).lift (gatesOp C) := ext_iff_mulVec.2 fun ψ => funext fun y => by
  simp only [Lens.lift_mulVec, h.gatesOp_mulVec, (h.on he).gatesOp_mulVec]
  exact (congrArg _ ((Lens.along he).put_get y).symm).trans (act_on_extend he ..)

theorem _root_.QL.Gate.WF.op_map [Fintype κ] [DecidableEq κ] {g : Gate ι} (h : g.WF (al := al) (ph := ph)) {e : ι → κ}
    (he : e.Injective) : (g.map e).op = (Lens.along he).lift g.op := by
  simpa [gatesOp, wordProd, Circ.on] using WF.gatesOp_on (C := [g]) (List.forall_mem_singleton.2 h) he

theorem WF.gatesOp_adj (h : C.WF (al := al) (ph := ph)) : gatesOp C.adj = (gatesOp C)ᴴ := by
  have back := h.adj_of (al' := ⟨fun _ _ => True⟩) fun _ _ _ => trivial
  have inverse : gatesOp C.adj * gatesOp C = 1 := ext_iff_mulVec.2 fun ψ => by
    rw [← mulVec_mulVec, h.gatesOp_mulVec, back.gatesOp_mulVec, h.act_adj_act, one_mulVec]
  rw [← Matrix.mul_one (gatesOp C.adj), ← mul_eq_one_comm.1 h.isUnitary, ← Matrix.mul_assoc, inverse, Matrix.one_mul]

omit ex in
theorem WF.gatesOp_own (h : C.WF (al := Extra.none.allowed) (ph := ph)) {ex : HEnv} :
    @gatesOp ex _ _ _ C = @gatesOp .trivial _ _ _ C := ext_iff_mulVec.2 fun ψ => by
  rw [h.gatesOp_mulVec (ex := _), h.act_own, h.gatesOp_mulVec (ex := _)]

/-- A circuit on finitely many of the wires applies its matrix to them. -/
theorem WF.act_on_ket [DecidableEq κ] (h : C.WF (al := al) (ph := ph)) {e : ι → κ} (he : e.Injective) (u : ι → Bool)
    (y : κ → Bool) :
    (C.on e).act (.ket (Function.extend e u y)) = ∑ v, gatesOp C v u • .ket (Function.extend e v y) := by
  refine Circ.act_on_ket he (funext fun z => ?_) y
  simp [← h.gatesOp_mulVec, Amp.ket_eq, Pi.single_apply]

end Circ

open Real in
theorem exp_eighth : Complex.exp (π / 4 * .I) = Crypto.Lang.ω₈ := by
  rw [show (π / 4 : ℂ) = (π / 4 : ℝ) by simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_pi_div_four, sin_pi_div_four]
  simp [Crypto.Lang.ω₈, Complex.ext_iff]

section
variable {ι : Type} {n : ℕ} {e : Fin n → ι} (he : e.Injective) (y : ι → Bool)

theorem Gate.read_ofFn : Gate.read n (.ofFn e) y = fun k => y (e k) := funext fun k => by simp [Gate.read]

include he

theorem Gate.put_ofFn [DecidableEq ι] (u : Fin n → Bool) : Gate.put (.ofFn e) u y = Function.extend e u y :=
  (he.extend_eq (fun k => by simp [Gate.put, List.idxOf_ofFn he]) fun i hi => by simp [Gate.put, hi]).symm

theorem Gate.flip_ofFn [DecidableEq ι] (c f) (ins : List ι) : Gate.flip c f ins (.ofFn e) y =
    Function.extend e (fun k => y (e k) ^^ (answer c f (ins.map y)).getD k false) y :=
  (he.extend_eq (fun k => by simp [Gate.flip, List.idxOf_ofFn he]) fun i hi => by simp [Gate.flip, hi]).symm

end

end QL
