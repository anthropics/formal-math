/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Templates.Placed
public import QL.Quantum.Ops.Slice
public import QL.Data.Read.Reads
public import QL.Data.Matrix.Linear
public import QLStatement.Base.Machine.Moved
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Ops.Calls.Poly
import QL.Data.Index.Words

/-! # A set of gates with Hadamard, NOT, controlled-NOT and Toffoli gates and with inverses, in templates

The gates of the set that are not gates of the machine are foreign gates of templates. -/

public section

namespace QL

open Crypto Matrix Common Hole

variable {G : Type} [Gates G] {n a o : ℕ} {ι ρ : Type}

namespace Gates

/-- The gate `g` has the controls `c` and the matrix `U`. -/
@[expose] def Is [Matrices G] (g : G) {k : ℕ} (c : Fin k → Bool) (U : Matrix (BitVec k) (BitVec k) ℂ) : Prop :=
  ∃ e : arity g = k, (∀ j, control g j = c (j.cast e)) ∧ ∀ x y, Matrices.mat g x y = U (x.cast e) (y.cast e)

/-- For the qubits of the gate, whether they are controls. -/
@[expose] def mask (g : G) : List Bool := .ofFn (control g)

/-- The gate as a foreign gate. -/
@[expose] def foreign [Enc G] (g : G) : Foreign := ⟨enc g, (controls (control g)).length, (others (control g)).length⟩

/-- The operators of the foreign gate. -/
@[expose] def slices [Enc G] [Matrices G] (g : G) {f : Foreign} (e : foreign g = f) :
    (Fin f.a → Bool) → Matrix (Fin f.o → Bool) (Fin f.o → Bool) ℂ := e ▸ slice (control g) (Matrices.mat g)

end Gates

/-- The names of the gates are recognized, and the numbers of their qubits computed, in polynomial time. -/
class Gates.Readable (G : Type) [Gates G] [Enc G] : Prop where
  reads (Γ : Ctx) : Reads Γ fun _ => G
  arity {Γ : Ctx} {g : Γ.ι → G} : Poly Γ g → Poly Γ fun i => Gates.arity (g i)

theorem Gates.Readable.placed [Enc G] [Gates.Readable G] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : Poly Γ n) :
    Reads Γ fun i => Placed (n i) G := by
  have := (reads (G := G) Γ).inj
  refine ((reads (G := G) Γ).prod (Reads.fin hn).list).of_codes
    (P := fun _ x => x.2.length = Gates.arity x.1 ∧ x.2.Nodup)
    ((Poly.var.snd.list_length.eq (arity Poly.var.fst)).and' Poly.var.snd.list_nodup)
    (fun i ⟨g, l⟩ ⟨len, nodup⟩ => ?_)
    fun i p => ⟨(p.gate, .ofFn p.qubit), ⟨List.length_ofFn, List.nodup_ofFn.2 p.distinct⟩, rfl⟩
  have wires : List.ofFn (fun j : Fin (Gates.arity g) => l.get (j.cast len.symm)) = l :=
    List.ext_getElem (List.length_ofFn.trans len.symm) (by simp)
  exact ⟨⟨g, _, (List.nodup_iff_injective_get.1 nodup).comp (Fin.cast_injective len.symm)⟩,
    congrArg (fun l => enc (g, l)) wires⟩

instance : Gates.Readable Crypto.Gate where
  reads _ := ⟨inferInstance, (Reads.nat.test (P := fun _ k => k < 6) (by poly)).congr_iff fun _ => by
    refine ⟨fun ⟨k, e, lt⟩ => ?_, fun ⟨g, e, _⟩ => by cases g <;> exact ⟨_, e, by decide⟩⟩
    interval_cases k
    exacts [⟨.x, e, trivial⟩, ⟨.h, e, trivial⟩, ⟨.s, e, trivial⟩, ⟨.t, e, trivial⟩, ⟨.cnot, e, trivial⟩,
      ⟨.ccx, e, trivial⟩]⟩
  arity {_ g} h :=
    ((h.eq (.const .cnot)).ite' (.const 2) ((h.eq (.const .ccx)).ite' (.const 3) (.const 1))).congr fun i => by
      cases g i <;> rfl

/-- The gate `g` on the qubits `q`. -/
private def recast (g : G) {k : ℕ} (e : Gates.arity g = k) {q : Fin k → Fin n} (hq : q.Injective) : Placed n G :=
  ⟨g, q ∘ Fin.cast e, hq.comp (Fin.cast_injective e)⟩

namespace Poly

variable {Γ : Ctx} {n m : Γ.ι → ℕ} {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)]

theorem placed_of {g : ∀ i, Placed (n i) (G i)} (gate : Poly Γ fun i => (g i).gate)
    (qubits : Poly Γ fun i => List.ofFn (g i).qubit) : Poly Γ g := gate.mk qubits

theorem placed_move {g : ∀ i, Placed (n i) (G i)} {e : ∀ i, Fin (n i) → Fin (m i)} {he : ∀ i, (e i).Injective}
    (h : Poly Γ g) (map : Poly (Γ.all fun i => Fin (n i)) fun p => e p.1 p.2.1) :
    Poly Γ fun i => (g i).move (he i) :=
  placed_of h.placed_gate ((h.placed_qubits.list_map (.ofAll map)).congr fun _ => List.map_ofFn)

/-- The same, if the numbers of the new wires are computed from those of the old ones. -/
theorem placed_move_of {g : ∀ i, Placed (n i) (G i)} {e : ∀ i, Fin (n i) → Fin (m i)} {he : ∀ i, (e i).Injective}
    {f : Γ.ι → ℕ → ℕ} (h : Poly Γ g) (hf : Poly (Γ.all fun _ => ℕ) fun p => f p.1 p.2.1)
    (numbers : ∀ i q, (e i q : ℕ) = f i q) : Poly Γ fun i => (g i).move (he i) :=
  h.placed_move ((hf.feed (f := f) Ctx.Le.refl.ext Poly.var.fin_val fun _ => trivial).of_enc fun p =>
    congrArg enc (numbers p.1 p.2.1).symm)

end Poly

theorem Placed.on_map {m : ℕ} {e : Fin n → Fin m} (he : e.Injective) (g : G) (l : List (Fin n)) :
    on g (l.map e) = (on g l).map (·.move he) := by
  simp only [on, List.length_map, List.nodup_map_iff he]
  split
  · exact congrArg ([·]) (by congr 1; funext j; simp)
  · rfl

private theorem on_ofFn {g : G} {k : ℕ} (e : Gates.arity g = k) {q : Fin k → Fin n} (hq : q.Injective) :
    Placed.on g (.ofFn q) = [recast g e hq] := by
  rw [Placed.on, dite_eq_left ⟨by simp [e], List.nodup_ofFn.2 hq⟩]
  exact congrArg ([·]) (by congr 1; funext j; simp; rfl)

theorem Placed.on_self (p : Placed n G) : on p.gate (.ofFn p.qubit) = [p] := on_ofFn rfl p.distinct

theorem Placed.listed_on {g : G} {k : ℕ} (e : Gates.arity g = k) {q : Fin k → Fin n} (hq : q.Injective) :
    (on g (.ofFn q)).map (fun p => (p.gate, List.ofFn p.qubit)) = [(g, .ofFn q)] := by
  subst e
  exact congrArg (List.map _) (on_ofFn rfl hq)

section
variable [Gates.Matrices G] {g : G} {k : ℕ} {c : Fin k → Bool} {U : Matrix (BitVec k) (BitVec k) ℂ}

theorem Gates.Is.op (h : Gates.Is g c U) {q : Fin k → Fin n} (hq : q.Injective) :
    circuitOperator (Placed.on g (.ofFn q)) = onQubits U q := by
  obtain ⟨rfl, -, mat⟩ := h
  rw [on_ofFn rfl hq, circuitOperator, circuitOperator, Matrix.one_mul]
  exact congrArg (onQubits · q) (Matrix.ext mat)

theorem Gates.Is.target (h : Gates.Is g c U) {l : List (Fin n)} {p} (hp : p ∈ Placed.on g l) {i}
    (hi : i ∈ target p) : ∃ j : Fin k, c j = false ∧ l[j]? = some i := by
  obtain ⟨rfl, control, -⟩ := h
  unfold Placed.on at hp
  split at hp
  · obtain rfl := List.mem_singleton.1 hp
    obtain ⟨j, hj, rfl⟩ := hi
    exact ⟨j, (control j).symm.trans hj, List.getElem?_eq_getElem _⟩
  · cases hp

end

/-- The wires of a gate with the controls `c`, in the order of its qubits. -/
@[expose] def Hole.weave {k : ℕ} (c : Fin k → Bool) (ins outs : List ι) : List ι :=
  (List.finRange k).filterMap fun j => bif c j then ins[(controls c).idxOf j]? else outs[(others c).idxOf j]?

private theorem exists_weave {k : ℕ} {c : Fin k → Bool} {ins outs : List ι} (hi : ins.length = (controls c).length)
    (ho : outs.length = (others c).length) :
    ∃ q : Fin k → ι, weave c ins outs = .ofFn q ∧ (controls c).map q = ins ∧ (others c).map q = outs := by
  have lt j (e : c j = true) : (controls c).idxOf j < ins.length := hi ▸ List.idxOf_lt_length_of_mem (by simpa)
  have lt' j (e : ¬c j = true) : (others c).idxOf j < outs.length := ho ▸ List.idxOf_lt_length_of_mem (by simpa using e)
  let q j := if e : c j then ins[(controls c).idxOf j]'(lt j e) else outs[(others c).idxOf j]'(lt' j e)
  refine ⟨q, ?_, List.ext_getElem (by simp [hi]) fun m hm _ => ?_, List.ext_getElem (by simp [ho]) fun m hm _ => ?_⟩
  · rw [List.ofFn_eq_map, ← List.filterMap_eq_map]
    exact List.filterMap_congr fun j _ => by cases e : c j <;> simp [q, e]
  · have := (mem_controls c).1 (List.getElem_mem (by simpa using hm))
    simp [q, this, (nodup_controls c).idxOf_getElem]
  · have := (mem_others c).1 (List.getElem_mem (by simpa using hm))
    simp [q, this, (nodup_others c).idxOf_getElem]

private theorem weave_map {k : ℕ} (c : Fin k → Bool) (q : Fin k → ι) :
    weave c ((controls c).map q) ((others c).map q) = .ofFn q := by
  rw [List.ofFn_eq_map, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun j _ => by cases e : c j <;> simp [e, List.getElem?_idxOf]

private theorem injective_of_nodup {k : ℕ} {c : Fin k → Bool} {q : Fin k → ι}
    (h : ((controls c).map q ++ (others c).map q).Nodup) : q.Injective := by
  rw [← List.nodup_ofFn, List.ofFn_eq_map]
  exact ((List.filter_append_perm c _).map q).nodup_iff.1 (List.map_append ▸ h)

/-- The gates `own` are gates of the machine; the set has the gates `letter` of the machine, and the inverses `inv` of
its other gates; `read` finds a gate from its name. -/
class Letters (G : Type) [Gates G] [Gates.Matrices G] [Enc G] : Type where
  own : G → Option Crypto.Gate
  letter : Crypto.Gate → Option G
  inv : G → G
  read : BinaryTree → Option G
  is_own {g γ} : own g = some γ → Gates.Is (G := Crypto.Gate) γ (Gates.control g) (Gates.Matrices.mat g)
  is_letter {γ g} : letter γ = some g → Gates.Is g (Gates.control γ) (Gates.Matrices.mat γ)
  basic : ∀ γ ∈ [Crypto.Gate.h, .x, .cnot, .ccx], (letter γ).isSome
  is_inv {g} : own g = none → Gates.Is (inv g) (Gates.control g) (Gates.Matrices.mat g)ᴴ
  read_eq {v g} : read v = some g ↔ v = enc g

namespace Letters

variable [Gates.Matrices G] [Enc G] [Letters G]

/-- The gate of `G` that is the foreign gate `f`. -/
@[expose] def find (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Letters G] (f : Foreign) : Option G :=
  (read f.name).filter fun g => own g = none ∧ Gates.foreign g = f

theorem find_eq_some {f} {g : G} : find G f = some g ↔ own g = none ∧ Gates.foreign g = f := by
  simp only [find, Option.filter_eq_some_iff, decide_eq_true_eq, read_eq, and_iff_right_iff_imp]
  rintro ⟨-, rfl⟩; rfl

/-- A gate of `G` as gates of a circuit. -/
@[expose] def gates (p : Placed n G) : Circ (Fin n) :=
  (own p.gate).elim [.ext (Gates.foreign p.gate) false ((controls (Gates.control p.gate)).map p.qubit)
      ((others (Gates.control p.gate)).map p.qubit)]
    fun γ => (Placed.on γ (.ofFn p.qubit)).flatMap Placed.gates

/-- An elementary gate as a gate of `G`. -/
@[expose] def placed (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Letters G] : Gate (Fin n) → List (Placed n G)
  | .ext f b ins outs =>
    ((find G f).filter fun _ => ins.length = f.a ∧ outs.length = f.o).toList.flatMap fun g =>
      Placed.on (bif b then inv g else g) (weave (Gates.control g) ins outs)
  | g => g.placed.flatMap fun p => (letter p.gate).toList.flatMap (Placed.on · (.ofFn p.qubit))

private theorem gates_own {p : Placed n G} {γ} (e : own p.gate = some γ) :
    gates p = (recast γ (is_own e).1 p.distinct).gates := by
  simp [gates, e, on_ofFn (is_own e).1 p.distinct]

/-- A foreign gate of `G` is written as the gate or its inverse on the same qubits. -/
theorem placed_foreign {g : G} (h : own g = none) (b) (q : Fin (Gates.arity g) → Fin n) :
    placed G (.ext (Gates.foreign g) b ((controls (Gates.control g)).map q) ((others (Gates.control g)).map q)) =
      Placed.on (bif b then inv g else g) (.ofFn q) := by
  rw [placed, find_eq_some.2 ⟨h, rfl⟩]
  simp [Option.filter, weave_map, Gates.foreign]

/-- The translation does not depend on the numbering of the wires. -/
theorem placed_map {m : ℕ} {e : Fin n → Fin m} (he : e.Injective) (g : Gate (Fin n)) :
    placed G (g.map e) = (placed G g).map (·.move he) := by
  have native : (g.map e).placed = g.placed.map (·.move he) := by
    cases g <;> simp [Gate.placed_machine, Gate.native, Gate.map, ← Placed.on_map he]
  have letters : ((g.map e).placed.flatMap fun p => (letter (G := G) p.gate).toList.flatMap
      (Placed.on · (.ofFn p.qubit))) = (g.placed.flatMap fun p => (letter p.gate).toList.flatMap
        (Placed.on · (.ofFn p.qubit))).map (·.move he) := by
    simp only [native, List.flatMap_map, List.map_flatMap, ← Placed.on_map (G := G) he, List.map_ofFn]
    rfl
  cases g
  case ext =>
    simp only [placed, Gate.map, List.map_flatMap, ← Placed.on_map (G := G) he, weave, List.map_filterMap,
      List.length_map, List.getElem?_map, Bool.apply_cond (Option.map e)]
  all_goals exact letters

private theorem is_dir {g : G} (h : own g = none) (b : Bool) :
    Gates.Is (bif b then inv g else g) (Gates.control g) (bif b then (Gates.Matrices.mat g)ᴴ
      else Gates.Matrices.mat g) := by
  cases b
  exacts [⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, is_inv h]

instance spelling : Spelling G where
  hasT := (letter (G := G) .t).isSome
  gates := gates
  placed := placed G
  cost_gates p := by
    cases e : own p.gate
    exacts [by simp [gates, e, Circ.cost, Gate.cost], gates_own e ▸ Spelling.cost_gates _]
  mem_gates {_ p g} h := by
    cases e : own p.gate with
    | none =>
      obtain rfl : g = _ := by simpa [gates, e] using h
      exact ⟨trivial, List.forall_mem_map.2 fun j hj => ⟨j, (mem_others _).1 hj, rfl⟩⟩
    | some γ =>
      refine (Spelling.mem_gates (gates_own e ▸ h :)).imp_right fun targets i hi => ?_
      obtain ⟨j, hj, rfl⟩ := targets i hi
      exact ⟨_, ((is_own e).2.1 j).symm.trans hj, rfl⟩
  gates_on p _ he := by
    cases e : own p.gate with
    | none => simp [gates, e, Circ.on, Gate.map]
    | some γ =>
      exact gates_own e ▸ (Spelling.gates_on _ he).trans (gates_own (p := ⟨p.gate, _, he.comp p.distinct⟩) e).symm
  length_placed g := by
    have few {α β : Type} {l : List α} {f : α → List β} (h : l.length ≤ 1) (hf : ∀ x, (f x).length ≤ 1) :
        (l.flatMap f).length ≤ 1 := by
      rcases l with _ | ⟨x, _ | _⟩ <;> simp_all
    unfold placed
    split
    exacts [few Option.length_toList_le fun _ => Placed.length_on, few (Spelling.length_placed _) fun _ =>
      few Option.length_toList_le fun _ => Placed.length_on]
  target_placed {_ g p} h i hi := by
    unfold placed at h
    split at h
    · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 h
      obtain ⟨found, wires⟩ := Option.filter_eq_some_iff.1 (Option.mem_toList.1 hx)
      obtain ⟨foreign, rfl⟩ := find_eq_some.1 found
      obtain ⟨q, e, -, rfl⟩ := exists_weave (of_decide_eq_true wires).1 (of_decide_eq_true wires).2
      obtain ⟨j, hj, e'⟩ := (is_dir foreign _).target (e ▸ hp) hi
      exact List.mem_map.2 ⟨j, (mem_others _).2 hj, by simpa using e'⟩
    · obtain ⟨p', hp', h⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
      obtain ⟨j, hj, e⟩ := (is_letter (Option.mem_toList.1 hx)).target h hi
      exact Spelling.target_placed hp' i ⟨j, hj, by simpa using e⟩

section
variable [Gates.Lawful G]

/-- The foreign gates. -/
@[expose] noncomputable def env (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] :
    HEnv where
  V f x := match e : find G f with
    | some g => Gates.slices g (find_eq_some.1 e).2 x
    | none => 1
  unitary f x := by
    split
    · obtain ⟨-, rfl⟩ := find_eq_some.1 ‹_›
      exact isUnitary_slice (Gates.Lawful.keeps _) (Gates.Lawful.unitary _).1 x
    · exact .one

private theorem env_foreign {g : G} (h : own g = none) :
    (env G).V (Gates.foreign g) = slice (Gates.control g) (Gates.Matrices.mat g) := by
  have e := find_eq_some.2 ⟨h, rfl⟩
  funext x
  simp only [env]
  split
  · obtain rfl := Option.some.inj (e.symm.trans ‹_›); rfl
  · cases e.symm.trans ‹_›

private theorem env_none {f} (h : find G f = none) (x) : (env G).V f x = 1 := by
  simp only [env]
  split
  · cases h.symm.trans ‹_›
  · rfl

private theorem act_foreign {g : G} (h : own g = none) (b) {q : Fin (Gates.arity g) → Fin n} (hq : q.Injective) (ψ)
    (y : BitVec n) : (Gate.ext (Gates.foreign g) b ((controls (Gates.control g)).map q)
      ((others (Gates.control g)).map q)).act (ex := env G) ψ (y[·]) =
      (onQubits (bif b then (Gates.Matrices.mat g)ᴴ else Gates.Matrices.mat g) q *ᵥ fun z : BitVec n => ψ (z[·])) y :=
        by
  rw [Gate.act_ext (ex := _), HEnv.dir, env_foreign h]
  cases b
  · exact (onQubits_mulVec_slice (Gates.Lawful.keeps g) hq ψ y).symm
  · exact (onQubits_mulVec_slice (fun j x y c ne => (Gates.Lawful.keeps g j y x c (star_ne_zero.1 ne)).symm) hq ψ
    y).symm

private theorem act_gates (p : Placed n G) (ψ) (y : BitVec n) :
    (gates p).act (ex := env G) ψ (y[·]) = (p.operator *ᵥ fun z : BitVec n => ψ (z[·])) y := by
  cases own_gate : own p.gate with
  | none => rw [gates, own_gate]; exact act_foreign own_gate false p.distinct ψ y
  | some γ =>
    have same : (recast γ (is_own own_gate).1 p.distinct).operator = p.operator := by
      simpa [on_ofFn (is_own own_gate).1 p.distinct, circuitOperator] using (is_own own_gate).op p.distinct
    rw [gates_own own_gate, ← same, ← Spelling.Sound.gates]
    exact congrFun (LinearMap.congr_fun (Circ.WF.act_congr (Elem.wf_gatesOf _) nofun) ψ) _

/-- A gate on the qubits `q` acts by its matrix. -/
private theorem act_on {g : G} {k : ℕ} {c : Fin k → Bool} {U} (h : Gates.Is g c U) {q : Fin k → Fin n}
    (hq : q.Injective) (ψ) (y : BitVec n) :
    Circ.act (ex := env G) ((Placed.on g (.ofFn q)).flatMap Placed.gates) ψ (y[·]) =
      (onQubits U q *ᵥ fun z : BitVec n => ψ (z[·])) y := by
  have op := h.op hq
  rw [on_ofFn h.1 hq] at op ⊢
  rw [← op, List.flatMap_singleton, circuitOperator, circuitOperator, Matrix.one_mul]
  exact act_gates _ ψ y

/-- An action is known by what it does to the words. -/
private theorem act_ext {L L' : Amp (Fin n) →ₗ[ℂ] Amp (Fin n)} (h : ∀ ψ (y : BitVec n), L ψ (y[·]) = L' ψ (y[·])) :
    L = L' := by
  refine LinearMap.ext fun ψ => funext fun y => ?_
  simpa [BitVec.getElem_ofFnLE] using h ψ (.ofFnLE y)

private theorem act_letter {al ph} {g : Gate (Fin n)} (wf : g.WF (al := al) (ph := ph)) (he : g.Elem)
    (hv : g.foreign? = none) (has : ∀ p ∈ g.placed, (letter (G := G) p.gate).isSome) :
    Circ.act (ex := env G) ((g.placed.flatMap fun p => (letter (G := G) p.gate).toList.flatMap
      (Placed.on · (.ofFn p.qubit))).flatMap Placed.gates) = g.act (ex := env G) := by
  have one : g.placed.flatMap Placed.gates = [g] := wf.gatesOf_native he hv
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 ((Spelling.length_placed (G := Crypto.Gate) g).antisymm
    (List.length_pos_iff.2 fun e : g.placed = [] => by simp [e] at one))
  replace hp : g.placed = [p] := hp
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (has p (hp ▸ .head _))
  rw [hp, List.flatMap_singleton] at one ⊢
  rw [hx, Option.toList_some, List.flatMap_singleton]
  refine act_ext fun ψ y => (act_on (is_letter hx) p.distinct ψ y).trans ((Spelling.Sound.gates p ψ y).symm.trans ?_)
  rw [one]
  cases g <;> first | rfl | cases hv

instance sound : Spelling.Sound G (env G) where
  gates := act_gates
  placed {_ _ _ g} wf he phase := by
    have gates {n} {γ : Crypto.Gate} {l : List (Fin n)} {p} (h : p ∈ Placed.on γ l) : p.gate = γ := by
      unfold Placed.on at h
      split at h
      exacts [by rw [List.mem_singleton.1 h], nomatch h]
    rcases g with _ | _ | _ | ⟨f, b, ins, outs⟩ | _
    case xor => exact he.elim
    case h => exact act_letter wf he rfl fun p hp => gates (γ := .h) (l := [_]) hp ▸ basic _ (by simp)
    case t => exact act_letter wf he rfl fun p hp => gates (γ := .t) (l := [_]) hp ▸ phase _ rfl
    case ccx =>
      refine act_letter wf he rfl fun p hp => basic _ ?_
      simp only [Gate.placed_machine, Gate.native, List.mem_append] at hp
      rcases hp with (hp | hp) | hp <;> simp [gates hp]
    obtain ⟨-, hi, ho, ni, no, disjoint⟩ := wf
    change Circ.act (ex := _) ((placed G (.ext f b ins outs)).flatMap Placed.gates) = _
    cases found : find G f with
    | none =>
      refine LinearMap.ext fun ψ => funext fun p => ?_
      have : (env G).dir f b = 1 := funext fun x => by cases b <;> simp [HEnv.dir, env_none found]
      simp only [placed, found, Gate.act_ext (ex := env G), this, Pi.one_apply, one_mulVec, Gate.put_read ho]
      rfl
    | some g =>
      obtain ⟨foreign, rfl⟩ := find_eq_some.1 found
      obtain ⟨q, -, rfl, rfl⟩ := exists_weave hi ho
      have hq := injective_of_nodup (List.nodup_append.2 ⟨ni, no, fun _ h _ h' e => disjoint h (e ▸ h')⟩)
      rw [placed_foreign foreign]
      exact act_ext fun ψ y => (act_on (is_dir foreign b) hq ψ y).trans (act_foreign foreign b hq ψ y).symm

end

/-- A mode that allows the foreign gates of `G`. -/
theorem hosts [mode : HMode] [ph : Phase] (ext : ∀ g : G, own g = none → mode.ext (Gates.foreign g))
    (own_phase : ∀ (g : G) γ, own g = some γ → γ = .s ∨ γ = .t → ph.allow)
    (phase : ph.allow → (letter (G := G) .t).isSome) : Hosts G where
  gates p g h := by
    change g ∈ Letters.gates p at h
    cases e : own p.gate with
    | none =>
      obtain rfl : g = _ := by simpa [Letters.gates, e] using h
      exact ⟨ext _ e, List.length_map _, List.length_map _, (nodup_controls _).map p.distinct,
        (nodup_others _).map p.distinct, List.disjoint_map p.distinct (disjoint_controls _)⟩
    | some γ => exact (Elem.mem_gatesOf _ (gates_own e ▸ h :) (own_phase _ γ e)).1
  phase := phase

/-- The tables of the set are computed in polynomial time. -/
class Fast (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Letters G] : Prop where
  own {Γ : Ctx} {g : Γ.ι → G} : Poly Γ g → Poly Γ fun i => own (g i)
  letter {Γ : Ctx} {γ : Γ.ι → Crypto.Gate} : Poly Γ γ → Poly Γ fun i => letter (G := G) (γ i)
  inv {Γ : Ctx} {g : Γ.ι → G} : Poly Γ g → Poly Γ fun i => inv (g i)
  read {Γ : Ctx} {v : Γ.ι → BinaryTree} : Poly Γ v → Poly Γ fun i => read (G := G) (v i)
  mask {Γ : Ctx} {g : Γ.ι → G} : Poly Γ g → Poly Γ fun i => Gates.mask (g i)

section
variable [Fast G] {Γ : Ctx} {g : Γ.ι → G} (h : Poly Γ g)
include h

theorem polyU_arity : PolyU Γ fun i => Gates.arity (g i) := (Fast.mask h).un_length.congr (by simp [Gates.mask])

theorem poly_control : Poly Γ fun i => Gates.control (g i) := .of_ofFn' (polyU_arity h) (Fast.mask h)

private theorem poly_controls : Poly Γ fun i => controls (Gates.control (g i)) := by
  have := polyU_arity h
  have := poly_control h
  poly [controls]

private theorem poly_others : Poly Γ fun i => others (Gates.control (g i)) := by
  have := polyU_arity h
  have := poly_control h
  poly [others]

theorem poly_foreign : Poly Γ fun i => Gates.foreign (g i) := by
  have := poly_controls h
  have := poly_others h
  poly [Gates.foreign]

end

instance inj : Enc.Injective G := ⟨fun _ _ e => Option.some.inj ((read_eq.2 rfl).symm.trans (read_eq.2 e))⟩

instance readable [Fast G] : Gates.Readable G where
  reads _ := ⟨inferInstance, ((Fast.read (G := G) .var).option_isSome.eq (.const true)).congr_iff fun _ =>
    Option.isSome_iff_exists.trans (exists_congr fun _ => read_eq.trans (eq_comm.trans (and_iff_left trivial).symm))⟩
  arity h := (polyU_arity h).toPoly

private theorem poly_gates [Fast G] {Γ : Ctx} {n : Γ.ι → ℕ} {p : ∀ i, Placed (n i) G} (h : Poly Γ p) :
    Poly Γ fun i => gates (p i) := by
  have gate := h.placed_gate
  have qubits := h.placed_qubits
  have qubit : Poly Γ fun i => (p i).qubit := .of_ofFn' (polyU_arity gate) qubits
  have wires {l : ∀ i, List (Fin (Gates.arity (p i).gate))} (hl : Poly Γ l) : Poly Γ fun i => (l i).map (p i).qubit :=
    hl.list_map (qubit.weaken.app .var)
  have foreign := (Poly.gate_ext (poly_foreign gate) (.const false) (wires (poly_controls gate))
    (wires (poly_others gate))).cons .nil
  exact (Fast.own gate).option_elim foreign.weakenSub
    ((Poly.placed_on .var (Gates.Readable.arity .var) qubits.weaken).list_flatMap Poly.var.placed_gates)

private theorem poly_find [Fast G] {Γ : Ctx} {f : Γ.ι → Foreign} (h : Poly Γ f) : Poly Γ fun i => find G (f i) :=
  (Fast.read (Foreign.poly_name h)).option_filter
    (((Fast.own .var).eq (.const none)).and ((poly_foreign Poly.var.weakenSub).eq h.weaken⁺))

/-- At most one list is written. -/
private theorem _root_.QL.Poly.option_flatMap {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {o : ∀ i, Option (α i)} {f : ∀ i, α i → List (β i)} (ho : Poly Γ o)
    (hf : Poly (Γ.ext α fun i x => o i = some x) fun p => f p.1 p.2.1) : Poly Γ fun i => (o i).toList.flatMap (f i) :=
  (ho.option_elim (b := fun _ => []) .nil hf).congr fun i => by cases o i <;> simp

private theorem poly_placed [Fast G] {Γ : Ctx} {n : Γ.ι → ℕ} {g : ∀ i, Gate (Fin (n i))} (h : Poly Γ g) :
    Poly Γ fun i => placed G (g i) := by
  have native : Poly Γ fun i => (g i).placed.flatMap fun p =>
      (letter (G := G) p.gate).toList.flatMap (Placed.on · (.ofFn p.qubit)) :=
    h.gate_placed.list_flatMap (.option_flatMap (Fast.letter Poly.var.placed_gate)
      (.placed_on .var (polyU_arity .var).toPoly Poly.var.weaken.placed_qubits))
  have foreign {Δ : Ctx} {n : Δ.ι → ℕ} {x : Δ.ι → G} {b : Δ.ι → Bool} {ins outs : ∀ i, List (Fin (n i))}
      (hx : Poly Δ x) (hb : Poly Δ b) (hi : Poly Δ ins) (ho : Poly Δ outs) : Poly Δ fun i =>
        Placed.on (bif b i then inv (x i) else x i) (weave (Gates.control (x i)) (ins i) (outs i)) := by
    have gate : Poly Δ fun i => bif b i then inv (x i) else x i := hb.cond_bool (Fast.inv hx).weakenSub hx.weakenSub
    have := polyU_arity hx
    have := poly_control hx
    have := poly_controls hx
    have := poly_others hx
    exact .placed_on gate (polyU_arity gate).toPoly (by poly [weave])
  refine h.gate_cases (F := fun _ => placed G) (G := fun _ γ => γ.placed.flatMap fun p =>
    (letter p.gate).toList.flatMap (Placed.on · (.ofFn p.qubit))) native ?_
  exact .option_flatMap ((poly_find Poly.var.fst).option_filter (by poly))
    (foreign .var Poly.var.weaken.snd.fst Poly.var.weaken.snd.snd.fst Poly.var.weaken.snd.snd.snd)

instance polys [Fast G] : Spelling.Polys G := ⟨poly_gates, poly_placed⟩

end Letters

end QL
