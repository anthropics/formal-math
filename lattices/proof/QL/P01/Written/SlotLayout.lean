/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Written.Slots
import QL.Comb.Fun
import Batteries.Data.BitVec.Lemmas

/-! # Short circuits and calls on a slot; the template that consists of the slots -/

public section

namespace QL

open Crypto Matrix Staged Function Common Slotted Slotted.Rows

variable {D : SlotLayout} {𝒢 : GateSet} {W : 𝒢.Wording} {G : Type} [Gates G] [Gates.Matrices G] {a o : ℕ}
  {𝒰 : Several a o G} {which : Fin D.r → ℕ} {X Y : Type} {used : ℕ → Prop}

/-- The output of the call is written as a tree, the short circuit acts on it, and a value is copied to the first
row. -/
@[expose] def Slotted.Rows.afterCall {D : Rows} (S : Short) (fits : S.n ≤ D.n) (k : Fin D.r) (cs : List D.Wire)
    (pack clear copy : BinaryTree × ℕ) : Circ D.Wire :=
  [addRow pack k true, addRow clear k false] ++ onSlot S fits k cs ++ [addRow copy k false]

namespace Slotted.SlotLayout

variable (W) in
/-- A call on the first row of the slot, a short circuit, and the measurement of that row. -/
@[expose] noncomputable def sampling (k : Fin D.r) (ha : a ≤ D.h) (ho : o ≤ D.n) (C : Circ D.Wire) :
    List (D.Op 𝒢) :=
  .inl (.call false (.ofFn (qubit ∘ .inl ∘ Fin.castLE ha)) (.ofFn (qubit ∘ row (k, false) ∘ Fin.castLE ho)) k) ::
    (gates W C).map .inl ++ (List.ofFn (qubit ∘ row (k, false))).map .inr

namespace Runs

variable {s s' : ℕ} {P : X → (D.Wire → Bool) → Prop}

section
variable {S : Short} {fits : S.n ≤ D.n} {k : Fin D.r} {cs : List D.Wire} (le : s ≤ k) (lt : k < s')
  (low : ∀ i ∈ cs, Early s i) {J : Type} {mine : J → Prop} {bits : J → List Bool} {φ : X → J}
include le lt low

/-- A short trial with one basis state, whose code `c x` is kept. -/
theorem short {E : J → Staged Unit Unit} {c : J → BinaryTree}
    (does : S.Does mine bits E (fun _ _ => .nil) fun j _ => c j) (quiet : ∀ j, (E j).Quiet)
    (room : ∀ γ ∈ onSlot S fits k cs, Circ.anc [γ] ≤ D.A) {y : X → Y} {kept : X → Unit → List Bool × ℕ → Bool}
    (pre : ∀ x z, P x z → mine (φ x) ∧ cs.map z = bits (φ x))
    (left : ∀ i, ∃ p : _ ⊕ Bool, ∀ x, (c (φ x)).prefixCode.getD i false = p.elim (kept x ()) id) :
    Runs 𝒰 which used ((gates W (onSlot S fits k cs)).map .inl) s s' (fun x => ⟨Unit, E (φ x), fun _ => y x, kept x⟩) P
      fun x v z => v = y x ∧ z ∘ row (k, true) = padTo _ (c (φ x)).prefixCode := by
  have low' i hi := (low i hi).mono le
  have wf := wf_onSlot (le := fits) low' does.wf
  refine ⟨⟨within_gates wf fun γ hγ i hi => (targets_onSlot γ hγ i hi).elim fun _ same => same ▸ ⟨le.not_gt, lt⟩,
      List.pairwise_map.2 (List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => ⟨nofun, nofun⟩))⟩,
    fun x _ => some (update 0 k 0, fill k (cond · (c (φ x)).prefixCode []) fun _ => false), fun _ _ _ _ _ _ _ => rfl,
    ?_, ?_, fun X' ψ z inj ok => ?_⟩
  · rintro x _ _ ⟨⟩ z -
    exact ⟨rfl, (splice_row le lt ..).trans (funext fun _ => ite_eq_left rfl)⟩
  · rintro (_ | ⟨⟨k', f⟩, p⟩) - -
    · exact ⟨.inr false, by rintro _ _ _ ⟨⟩; rfl⟩
    obtain ⟨rfl, rfl⟩ | other := em (k' = k ∧ f = true)
    · exact (left p).imp fun _ held => by rintro x _ _ ⟨⟩; exact (ite_eq_left rfl).trans (held x)
    · refine ⟨.inr false, ?_⟩
      rintro _ _ _ ⟨⟩
      cases f
      exacts [by simp [fill], ite_eq_right fun same => other ⟨same, rfl⟩]
  have start x := (ok x).2.fill le lt
  have run := compiles_onSlot (le := fits) low' does (θ := fun x => update (z x).1 k 0) (z := fun x => (z x).2)
    (fun x => (pre _ _ (ok x).1).1) (fun x => (pre _ _ (ok x).1).2) (by simpa only [start] using inj)
  refine ((compiles_gates run wf room).measuring fun _ => quiet _).places (fun a => ?_) fun b => ?_
  · refine congrArg (some <| place ·) (.trans (congrArg _ (funext fun i => ?_)) (start _))
    rcases i with _ | ⟨⟨_, _ | _⟩, _ | _, _⟩ <;> rfl
  · simp only [Option.map_some, splice_fill le lt (ok _).2]

omit low [Gates G] [Gates.Matrices G] in
private theorem tidy_sampling (wf : (onSlot S fits k cs).WF) (call : used k) {ha : a ≤ D.h} {ho : o ≤ D.n}
    {pack clear copy} : (∀ g ∈ sampling W k ha ho (afterCall S fits k cs pack clear copy), g.Within a o used s s') ∧
      (sampling W k ha ho (afterCall S fits k cs pack clear copy)).Pairwise Op.NotDisturbedBy := by
  have inside f (p : Fin D.n) : ¬Early s (row (k, f) p) ∧ Early s' (row (k, f) p) := And.intro le.not_gt lt
  constructor
  · refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2
      ⟨⟨fun _ hq i same => ?_, ⟨by simp, by simp, ?_⟩, call, le, lt⟩,
      within_gates (by simp [afterCall, wf, wf_addRow]) ?_⟩,
      by simpa only [List.forall_mem_map, List.forall_mem_ofFn_iff] using! fun p => ⟨_, rfl, inside false p⟩⟩
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hq
      exact qubit_injective same ▸ inside ..
    · simp [List.nodup_append, List.nodup_ofFn, qubit_injective.eq_iff, qubit_injective.comp,
        Sum.inl_injective.comp (Fin.castLE_injective ha), (row_injective _).comp (Fin.castLE_injective ho)]
    · simp only [afterCall, List.forall_mem_append, List.forall_mem_cons, addRow, Gate.targets,
        List.forall_mem_ofFn_iff, inside]
      exact ⟨⟨by simp, fun γ hγ i hi => (targets_onSlot γ hγ i hi).elim fun _ same => same ▸ inside ..⟩, by simp⟩
  · have gate {g} (hg : g ∈ (gates W (afterCall S fits k cs pack clear copy)).map (Sum.inl (β := Fin (D.u + 1)))) :
        ∃ p, g = .inl (.gate p) := by
      obtain ⟨_, step, rfl⟩ := List.mem_map.1 hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 step
      exact ⟨p, rfl⟩
    refine List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨fun g hg => ?_,
      List.pairwise_map.2 (List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => ⟨nofun, nofun⟩))⟩,
      List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => ⟨nofun, nofun⟩), fun g hg g' hg' => ?_⟩
    · obtain ⟨p, same⟩ := gate hg
      exact same ▸ ⟨nofun, fun _ _ => nofun⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg'
      exact ⟨nofun, fun _ _ => nofun⟩

omit le lt low in
/-- The string `y` in the first row is written as `u` into the second row and then erased. -/
private theorem run_pack {pack clear : BinaryTree × ℕ} {y u : List Bool} {z}
    (packs : answer pack.1 pack.2 (.ofFn (padTo D.n y)) = u)
    (clears : answer clear.1 clear.2 (.ofFn (padTo D.n u)) = y) :
    (Gate.ops D.Wire).run [addRow pack k true, addRow clear k false] (Amp.ket (fill k (cond · [] y) z)) =
      Amp.ket (fill k (cond · u []) z) := by
  have first := run_addRow (k := k) (f := true) (l := (cond · [] y)) (z := z) packs (l' := (cond · u y)) (by simp) rfl
  have second := run_addRow (k := k) (f := false) (l := (cond · u y)) (z := z) clears (l' := (cond · u []))
    (by simp) rfl
  exact (Acts.run_append _ [_] [_] _).trans ((congrArg _ first).trans second)

omit le lt low in
/-- Zeros in the first row are a blank row. -/
private theorem fill_zeros {z : D.Wire → Bool} :
    fill k (cond · [] (.ofFn fun _ : Fin o => false)) z = fill k (fun _ => []) z := by
  funext i
  rcases i with _ | ⟨⟨_, _ | _⟩, p⟩
  exacts [rfl, ite_congr rfl (fun _ => by by_cases p < o <;> simp [*]) fun _ => rfl, rfl]

/-- One application of a given circuit on fresh qubits, a short circuit on its output register, and the measurement of
the value `f` at once. -/
theorem sample {A B : Type} [Enc A] [Enc B] [Enc Y] {E : J → Staged A B}
    (does : S.Does mine bits E (fun _ => enc) fun _ => enc) (quiet : ∀ j, (E j).Quiet) (call : used k)
    {j} (copy_of : which k = j) {ha : a ≤ D.h} {ho : o ≤ D.n} {pack clear copy : BinaryTree × ℕ}
    (room : ∀ γ ∈ afterCall S fits k cs pack clear copy, Circ.anc [γ] ≤ D.A)
    {read : (Fin o → Bool) → A} {f : B → Y} {input : X → Fin a → Bool}
    {code : BitVec 𝒰.w → BinaryTree}
    (pre : ∀ x z, P x z → mine (φ x) ∧ cs.map z = bits (φ x) ∧ z ∘ .inl ∘ Fin.castLE ha = input x)
    (packs : ∀ y, answer pack.1 pack.2 (.ofFn (padTo D.n (.ofFn y))) = (enc (read y)).prefixCode)
    (clears : ∀ y, answer clear.1 clear.2 (.ofFn (padTo D.n (enc (read y)).prefixCode)) = .ofFn y)
    (copies : ∀ b, answer copy.1 copy.2 (.ofFn (padTo D.n (enc b).prefixCode)) = (enc (f b)).prefixCode)
    [Enc.Injective A] [Enc.Injective B] (hA : ∀ u : A, 2 * leafCount u ≤ D.n + 1)
    (hB : ∀ b : B, 2 * leafCount b ≤ D.n + 1) (hY : ∀ b, (enc (f b)).prefixCode.length ≤ D.n) :
    Runs 𝒰 which used (sampling W k ha ho (afterCall S fits k cs pack clear copy)) s s'
      (fun x => ((Trial.born ((Staged.map (fun _ => (fun _ => false, (0 : BitVec 𝒰.w))) ⨾
        step (A := _ × BitVec 𝒰.w) (B := _ × BitVec 𝒰.w) ((𝒰.circuit j).socket.circuit (input x)).mat ⨾
          Staged.map (Prod.map read id)) ⨾
        onFst fun _ => E (φ x)) fun p => f p.1).leaving fun p => (enc (p.1, code p.2)).bitAt).measured enc) P
      fun _ y z => z ∘ row (k, false) = padTo _ (enc y).prefixCode := by
  classical
  subst copy_of
  have low' i hi := (low i hi).mono le
  have wf := wf_onSlot (le := fits) low' does.wf
  refine ⟨tidy_sampling le lt wf call, fun _ (t : B × BitVec 𝒰.w) =>
      some (update 0 k t.2, fill k (cond · (enc t.1).prefixCode (enc (f t.1)).prefixCode) fun _ => false),
    apart_last le lt (T := fun _ => B × _) fun _ _ _ regs rows => Prod.ext (prefixCode_injective hB (rows true)) regs,
    ?_, ?_, fun X' ψ z inj ok => ?_⟩
  · rintro x _ _ ⟨⟩ z -
    exact (splice_row le lt ..).trans (funext fun _ => ite_eq_left rfl)
  · rintro (_ | ⟨⟨k', g⟩, p⟩) - -
    · exact ⟨.inr false, by rintro _ _ _ ⟨⟩; rfl⟩
    obtain rfl | other := eq_or_ne k' k
    · exact ⟨.inl (cond g [true, false] [false], p), by rintro x _ _ ⟨⟩; cases g <;> exact ite_eq_left rfl⟩
    · exact ⟨.inr false, by rintro _ _ _ ⟨⟩; exact ite_eq_right other⟩
  let lay {T : Type} (l : T → Bool → List Bool) (t : Σ _ : X', T × BitVec 𝒰.w) :=
    some (update (z t.1).1 k t.2.2, fill k (l t.2.1) (z t.1).2)
  have blank x := (ok x).2
  have start x := Prod.ext_iff.1 ((blank x).fill le lt)
  have apart {T : Type} {l : T → Bool → List Bool}
      (once : ∀ u u', (∀ g, padTo D.n (l u g) = padTo D.n (l u' g)) → u = u') : Apart (lay l) :=
    apart_fill le lt (T := fun _ => T × _) (fun _ _ _ regs rows => Prod.ext (once _ _ rows) regs) inj blank
  have answered := apart (l := fun y : Fin o → Bool => (cond · [] (.ofFn y))) fun _ _ rows =>
    funext fun i => by simpa [padTo] using congrFun (rows false) (i.castLE ho)
  have packed := apart (l := fun u : A => (cond · (enc u).prefixCode [])) fun _ _ rows =>
    prefixCode_injective hA (rows true)
  have computed := apart (l := fun b : B => (cond · (enc b).prefixCode [])) fun _ _ rows =>
    prefixCode_injective hB (rows true)
  have copied := apart (l := fun b : B => (cond · (enc b).prefixCode (enc (f b)).prefixCode)) fun _ _ rows =>
    prefixCode_injective hB (rows true)
  have fresh := compiles_map (𝒢 := 𝒢) (which := which) (lay := fun t => some (z t.1))
    (f := fun _ (_ : Unit) => ((fun _ => false), 0)) answered (by
      rintro x _ _ ⟨⟩
      exact congrArg some (Prod.ext (start x).1 (fill_zeros.trans (start x).2)))
  have called := compiles_call (𝒢 := 𝒢) (which := which) (e := .inl ∘ Fin.castLE ha) (z := z)
    ((row_injective (k, false)).comp (Fin.castLE_injective ho)) (fun _ => nofun)
    (fun x p => congrArg (fun u => some (_, u))
      ((extend_fill ho (l := fun _ => []) (l' := (cond · [] (.ofFn p.1))) (u := p.1) (by simp)
        (fun _ far => by simp [far]) rfl).symm.trans (congrArg _ (start x).2))) answered
  simp only [fun x => (pre _ _ (ok x).1).2.2] at called
  simp only [afterCall, List.forall_mem_append] at room
  have moved : Compiles ((Gate.ops D.Wire).hardware _ False) [addRow pack k true, addRow clear k false]
      (fun _ => Staged.map (Prod.map read id)) (lay fun y : Fin o → Bool => (cond · [] (.ofFn y)))
      (lay fun u : A => (cond · (enc u).prefixCode [])) := by
    refine .step ⟨.map (fun _ _ _ _ => rfl) packed ?_, nofun⟩
    rintro x p _ ⟨⟩
    exact ⟨_, rfl, run_pack (packs p.1) (clears p.1)⟩
  have inner := compiles_onSlot (le := fits) low' does (ψ := fun x : Σ _ : X', BitVec 𝒰.w => φ (ψ x.1))
    (θ := fun x => update (z x.1).1 k x.2) (z := fun x => (z x.1).2) (fun x => (pre _ _ (ok x.1).1).1)
    (fun x => (pre _ _ (ok x.1).1).2.1) fun x x' same => apart_fill le lt (T := fun _ => BitVec 𝒰.w)
      (l := fun _ _ _ => []) (fun _ _ _ regs _ => regs) inj blank x x' _ rfl (congrArg some same.symm)
  have sampled : Compiles ((Gate.ops D.Wire).hardware _ False) (onSlot S fits k cs ++ [addRow copy k false])
      (fun x => onFst fun _ => E (φ (ψ x))) (lay fun u : A => (cond · (enc u).prefixCode []))
      (lay fun b : B => (cond · (enc b).prefixCode (enc (f b)).prefixCode)) := by
    refine .after (.onFst inner packed computed) ⟨.move copied ?_, nofun⟩
    rintro x p _ ⟨⟩
    exact ⟨_, rfl, run_addRow (f := false) (l := (cond · (enc p.1).prefixCode [])) (copies p.1) (by simp) rfl⟩
  have seen := compiles_measured (𝒢 := 𝒢) (which := which) (v := fun _ p => enc (f p.1)) copied (k, false)
    (fun _ _ => hY _) (by rintro _ _ ⟨⟩; exact funext fun _ => ite_eq_left rfl)
  have whole := (fresh.seq (called.seq (compiles_gates (W := W) moved (by simp [wf_addRow]) room.1.1))).seq
    (compiles_gates (W := W) sampled (by simp [wf, wf_addRow]) (List.forall_mem_append.2 ⟨room.1.2, room.2⟩))
  have born := Compiles.settled trivial whole (fun _ => .inl rfl) (fun _ => .inl rfl) fun _ _ _ _ _ => rfl
  simp only [Option.map_some, splice_fill le lt (blank _)]
  have all := ((born.measuring fun _ => by simp [quiet, onFst, Staged.map]).seq seen.1).seq seen.2
  simpa only [sampling, afterCall, gates, hardware, Hardware.measuring, Template.hardwareOf, Hardware.inOrder,
    List.cons_append, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.map_cons, List.map_map, List.map_ofFn, List.append_assoc, Option.map_some] using! all

end

end Runs

/-! ## The template -/

/-- The steps among the operations. -/
@[expose, reducible] def template (l : List (D.Op 𝒢)) : Template 𝒢.Gate := ⟨_, D.r, [(1, l.filterMap Sum.getLeft?)]⟩

theorem steps_template (l : List (D.Op 𝒢)) : (template l).steps = l.filterMap Sum.getLeft? := by simp [Template.steps]

/-- The measurements stand among the steps; no further qubit is needed. -/
theorem inserted_template (l : List (D.Op 𝒢)) : Template.Inserted le_rfl (template l).steps l := by
  rw [steps_template]
  induction l with
  | nil => exact .nil
  | cons g l ih =>
    obtain g | q := g
    · have same : g.wide le_rfl = g := by cases g <;> simp [Template.Step.wide, Placed.move]
      simpa only [same] using! ih.step (s := g)
    · exact ih.read

theorem size_template_le (l : List (D.Op 𝒢)) : (template l).size ≤ 2 * (D.u + 1) + D.r + l.length :=
  Nat.add_le_add_left (steps_template l ▸ List.length_filterMap_le ..) _

/-- The output is computed from the wires `cs` and written after the `b` bits of the input. -/
@[expose] def outputGate {D : Rows} (c : BinaryTree × ℕ) (cs : List D.Wire) {b e : ℕ} (le : b + e ≤ D.h) :
    Gate D.Wire :=
  .xor c.1 c.2 cs (.ofFn (.inl ∘ Fin.castLE le ∘ Fin.natAdd b))

theorem wf_outputGate {D : Rows} {c cs b e} {le : b + e ≤ D.h} (late : ∀ i ∈ cs, ¬Early 0 i) :
    (outputGate c cs le).WF :=
  ⟨List.nodup_ofFn.2 (Sum.inl_injective.comp ((Fin.castLE_injective _).comp (Fin.natAdd_injective ..))),
    fun i hi mem => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 mem
      exact late _ hi trivial⟩

/-- The output is written on wires that are blank. -/
private theorem run_outputGate {c cs b e} {le : b + e ≤ D.h} (wf : (outputGate c cs le).WF)
    (room : Circ.anc [outputGate c cs le] ≤ D.A) {y : D.Place 𝒰.w} {u : List Bool}
    (free : ∀ p, y.2 ((.inl ∘ Fin.castLE le ∘ Fin.natAdd b : Fin e → D.Wire) p) = false)
    (computes : answer c.1 c.2 (cs.map y.2) = u) :
    (gates W [outputGate c cs le]).foldl (fun χ s => s.matrix (𝒰.circuit (s.register.elim 0 which)) *ᵥ χ)
      (Pi.single (place y) 1) =
      Pi.single (place (y.1, Function.extend (.inl ∘ Fin.castLE le ∘ Fin.natAdd b) (padTo e u) y.2)) 1 := by
  have placed : Injective fun u => place (y.1, u) := place_injective.comp (Prod.mk_right_injective _)
  have acts := run_gates (W := W) (which := which) (List.forall_mem_singleton.2 wf)
    (List.forall_mem_singleton.2 room) y.1 (Amp.ket y.2)
  rw [← Gate.run_ops, outputGate, Gate.act_adding wf computes, Acts.push_ket placed, Acts.push_ket placed] at acts
  simpa only [Amp.ket_eq, free, Bool.false_xor] using! acts

/-- The input on the first wires; all other qubits are blank. -/
private theorem word_eq_place {b w : ℕ} (le : b ≤ D.h) (input : Fin b → Bool) :
    (word (D.u + 1) (.ofFn input), 0) = place (w := w) (0, Sum.elim (padTo _ (.ofFn input)) fun _ => false) := by
  refine Prod.ext (BitVec.eq_of_getElem_eq fun q hq => ?_) rfl
  have word : (word (D.u + 1) (.ofFn input))[q] = (List.ofFn input).getD q false :=
    (BitVec.getLsbD_eq_getElem hq).symm.trans (by rw [Common.word, BitVec.getLsbD_ofFnLE, dite_eq_left hq])
  have far (high : D.h ≤ q) := List.getD_eq_default (.ofFn input) false (n := q) (by simp; omega)
  refine word.trans (.symm ?_)
  by_cases wire : ⟨q, hq⟩ ∈ Set.range (qubit (D := D))
  · obtain ⟨i | i, same⟩ := wire <;> obtain rfl : (qubit _ : ℕ) = q := congrArg Fin.val same
    exacts [getElem_place .., (getElem_place ..).trans (far (Nat.le_add_right ..)).symm]
  · exact (getElem_place_of_notMem _ wire).trans (far (not_lt.1 fun low => wire ⟨.inl ⟨q, low⟩, rfl⟩)).symm

/-- What the wires hold, their qubits hold; the other qubits are blank. -/
private theorem only_place {T : Type} {w : ℕ} {v : T → List Bool × ℕ → Bool} {lay : T → Option (D.Place w)}
    (h : Only (·.2) v ⊤ lay) : Only (·.1.getLsbD) v ⊤ fun t => (lay t).map place := by
  intro q
  by_cases wire : ∃ i : D.Wire, qubit i = q
  · obtain ⟨i, rfl⟩ := wire
    have bit (y : D.Place w) : (place y).1.getLsbD (qubit i) = y.2 i :=
      (BitVec.getLsbD_eq_getElem (qubit i).2).trans (getElem_place ..)
    simpa only [Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, bit]
      using h i
  · have blank (y : D.Place w) : (place y).1.getLsbD q = false := by
      obtain low | high := lt_or_ge q (D.u + 1)
      · exact (BitVec.getLsbD_eq_getElem low).trans
          (getElem_place_of_notMem y (q := ⟨q, low⟩) fun ⟨i, same⟩ => wire ⟨i, congrArg Fin.val same⟩)
      · exact BitVec.getLsbD_of_ge _ _ high
    refine .inr fun _ _ _ _ placed _ placed' => ?_
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 placed
    obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 placed'
    exact (blank y).trans (blank y').symm

section
variable [Enc Y] {l : List (D.Op 𝒢)} {R : X → Trial Y} {P P'} (h : Runs 𝒰 which used l 0 D.r R P P')
  {b e : ℕ} {le : b + e ≤ D.h} {input : X → Fin b → Bool} (inj : input.Injective) {output : Y → List Bool}
  (pre : ∀ x z, z ∘ .inl = padTo _ (.ofFn (input x)) → P x z) {c : BinaryTree × ℕ} {cs : List D.Wire}
include h inj pre

/-- After the trial one gate writes the output; then each qubit holds a bit of the input, of the output, a kept bit or a
constant. -/
private theorem Runs.yields (wf : (outputGate c cs le).WF) (room : Circ.anc [outputGate c cs le] ≤ D.A)
    (post : ∀ x y z, P' x y z → (output y).length = e ∧ answer c.1 c.2 (cs.map z) = output y) :
    Template.Yields 𝒰 (hardware 𝒰 which 𝒢) (l ++ (gates W [outputGate c cs le]).map .inl) input R output := by
  classical
  obtain ⟨-, last, apart, good, kept, run⟩ := h
  let e' : Fin e → D.Wire := .inl ∘ Fin.castLE le ∘ Fin.natAdd b
  have he : e'.Injective := Sum.inl_injective.comp ((Fin.castLE_injective _).comp (Fin.natAdd_injective ..))
  let z x : D.Place 𝒰.w := (0, Sum.elim (padTo _ (.ofFn (input x))) fun _ => false)
  have once : z.Injective := fun x x' same => inj (funext fun i => by
    simpa [z, padTo] using congrFun (congrArg (·.2) same) (.inl (i.castLE (le_of_add_le_left le))))
  have blank x : Blank 0 D.r (z x) :=
    Prod.ext (funext fun _ => ite_self _) (funext fun i => by cases i <;> simp [splice, z, Early])
  let written (t : Σ x, (R x).T) (y : D.Place 𝒰.w) : D.Place 𝒰.w :=
    (y.1, Function.extend e' (padTo e (output ((R _).out t.2))) y.2)
  have free {x t y} (hy : y ∈ (last x t).map (splice 0 D.r · (z x))) k : y.2 (e' k) = false := by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (splice_low _ _ (i := .inl _) trivial).trans (List.getD_eq_default _ _ (by simp))
  have ends {x t y} (hy : y ∈ (last x t).map (splice 0 D.r · (z x))) : P' x ((R x).out t) y.2 := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact good x t c hc _ (pre x _ rfl)
  refine ⟨fun t => (((last _ t.2).map (splice 0 D.r · (z t.1))).map (written t)).map place,
    .after ((run X id z once fun x => ⟨pre x _ rfl, blank x⟩).places
      (fun x => congrArg some (word_eq_place (le_of_add_le_left le) _).symm) fun _ => rfl)
      ⟨_, rfl, Hardware.applies_inOrder (T := none) (f := fun _ => id) (fun _ _ _ _ => by simp [one_apply])
        (.map (fun t t' _ ht ht' => ?apart) place_injective) fun x t _ hy => ?gate⟩, fun x t _ hy => ?output,
    only_place fun i => ?only⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨y', hy', same⟩ := Option.map_eq_some_iff.1 ht'
    have back {t y} (free : ∀ k, y.2 (e' k) = false) : Function.extend e' (fun _ => false) (written t y).2 = y.2 :=
      (he.extend_twice ..).trans (he.extend_eq free fun _ _ => rfl)
    refine apart_splice once blank (fun x => apart x _) t t' y hy (hy'.trans (congrArg some (Prod.ext
      (congrArg (·.1) same) ((back (free hy')).symm.trans (same ▸ back (free hy))))))
  · obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨_, congrArg (Option.map place <| Option.map _ ·) hy',
      run_outputGate wf room (free hy') (post _ _ _ (ends hy')).2⟩
  · obtain ⟨_, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨y, found, rfl⟩ := Option.map_eq_some_iff.1 hy'
    have length := (post _ _ _ (ends found)).1
    refine ⟨(congrArg (b + ·) length).trans_le (by dsimp only [u]; omega), fun i hi => ?_⟩
    exact ((BitVec.getLsbD_eq_getElem (qubit (e' ⟨i, length ▸ hi⟩)).2).trans (getElem_place ..)).trans
      (he.extend_apply ..)
  have shown {bit : (Σ x, (R x).T) → Bool} (held : ∀ t, ∀ y ∈ (last _ t.2).map (splice 0 D.r · (z t.1)),
      (written t y).2 i = bit t) t :
      ∀ v ∈ ((last _ t.2).map (splice 0 D.r · (z t.1))).map (written t), v.2 i = bit t := by
    intro _ hv
    obtain ⟨y, found, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact held t y found
  by_cases out : ∃ k, e' k = i
  · obtain ⟨k, rfl⟩ := out
    exact .inl ⟨([true, false], k), shown fun _ _ _ => he.extend_apply ..⟩
  obtain i | i := i
  · refine .inl ⟨([false], i), shown fun t _ hy => (extend_apply' _ _ _ out).trans ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact splice_low _ _ (i := .inl _) trivial
  obtain ⟨p, held⟩ := kept (.inr i) (Nat.not_lt_zero _) i.1.1.2
  have bit := shown (bit := fun t => p.elim ((R _).kept t.2) id) fun t y hy => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (extend_apply' _ _ _ out).trans ((ite_eq_left ⟨Nat.not_lt_zero _, i.1.1.2⟩).trans (held _ _ c hc))
  obtain p | constant := p
  · exact .inl ⟨(true :: true :: true :: p.1, p.2), bit⟩
  · exact .inr fun t t' _ v hv v' hv' => (bit t v hv).trans (bit t' v' hv').symm

/-- CLOSING. A trial on all slots, and the gate that writes the output. -/
theorem Runs.measures (late : ∀ i ∈ cs, ¬Early 0 i) (room : Circ.anc [outputGate c cs le] ≤ D.A)
    (post : ∀ x y z, P' x y z → (output y).length = e ∧ answer c.1 c.2 (cs.map z) = output y) :
    let L := l ++ (gates W [outputGate c cs le]).map .inl
    (template L).CarriesOut 𝒰 which input R output ∧ Template.Measures 𝒰 (template L) which input R output L ∧
      ∀ k ∈ (template L).registers, used k := by
  intro L
  obtain ⟨within, spares⟩ := h.1
  let e' : Fin e → D.Wire := .inl ∘ Fin.castLE le ∘ Fin.natAdd b
  have wf : (outputGate c cs le).WF := wf_outputGate late
  have target {p q} (hp : p ∈ W.write D.u.lt_succ_self spot D.ancillas (outputGate c cs le)) (hq : q ∈ target p) i
      (same : qubit i = q) : ∃ k, e' k = i := by
    have h := GateSet.Wording.mem_write wf spot_injective hp (hq.imp fun _ => And.right)
    subst same
    obtain last | ⟨_, spare, same⟩ | ⟨i', -, same, changed⟩ := h
    · exact ((spot i).2.ne last).elim
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 spare
      exact ((number_lt i).not_ge ((Nat.le_add_right ..).trans_eq (congrArg Fin.val same))).elim
    · exact qubit_injective same ▸ List.mem_ofFn.1 (changed hq)
  have each {Q : Template.Step _ D.r 𝒢.Gate → Prop} (early : ∀ g, Op.Within a o used 0 D.r (.inl g) → Q g)
      (final : ∀ p ∈ W.write D.u.lt_succ_self spot D.ancillas (outputGate c cs le), Q (.gate p)) :
      ∀ g ∈ (template L).steps, Q g := by
    simp only [steps_template, List.mem_filterMap, Sum.getLeft?_eq_some_iff, exists_eq_right, L, List.mem_append]
    rintro g (hg | hg)
    · exact early g (within _ hg)
    · simp only [gates, List.flatMap_singleton, List.mem_map, Sum.inl.injEq, exists_eq_right] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact final p hp
  have after {q : Fin (D.u + 1)} (off : ∀ i : Fin D.h, qubit (.inl i) = q → b ≤ i) : b ≤ q := by_contra fun low =>
    low (off ⟨q, by omega⟩ rfl)
  have all : L.Pairwise Op.NotDisturbedBy := by
    refine List.pairwise_append.2 ⟨spares, List.pairwise_map.2 (List.pairwise_map.2
      (List.pairwise_of_forall fun _ _ => ⟨nofun, nofun⟩)), fun g hg g' hg' => ?_⟩
    simp only [gates, List.flatMap_singleton, List.map_map, List.mem_map] at hg'
    obtain ⟨p, hp, rfl⟩ := hg'
    refine ⟨?_, nofun⟩
    rintro q _ rfl ⟨⟩ hq
    obtain ⟨i, same, far, -⟩ := within _ hg
    obtain ⟨_, rfl⟩ := target hp hq i same
    exact far trivial
  have runs := h.yields (W := W) inj pre wf room post
  have deferred : Template.Yields 𝒰 (Template.hardwareOf 𝒢.Gate _ 𝒰 which) (L.filterMap Sum.getLeft?) input R output :=
    runs.imp fun _ => .imp_left Compiles.unmeasured
  rw [← steps_template] at deferred
  refine ⟨⟨each (fun g h => ?wf) fun _ _ => trivial, each (fun g h => ?plain) fun _ _ => trivial,
    each (fun g h => ?reads) fun p hp q hq => after fun i same => ?readsLast, ?once, deferred⟩,
    ⟨(steps_template L).symm, all.imp And.left, runs⟩, fun k hk => ?used⟩
  · cases g
    exacts [trivial, h.2.1, trivial, h.2.elim]
  · cases g
    exacts [trivial, trivial, h.2, h.2]
  · have far q (hq : q ∈ g.targets) : b ≤ q := after fun i same => ((h.1 q hq _ same).1 trivial).elim
    cases g
    exacts [far, far, h.2.elim, trivial]
  · obtain ⟨k, ⟨⟩⟩ := target hp hq _ same
    exact Nat.le_add_right ..
  · rw [Template.registers, steps_template, List.filterMap_filterMap]
    exact List.pairwise_filterMap.2 (all.imp fun h k hk k' hk' (same : k = k') => h.2 k hk (same ▸ hk'))
  · obtain ⟨g, hg, call⟩ := List.mem_filterMap.1 hk
    refine each (Q := fun g => g.register = some k → used k) (fun g h call => ?_) (fun _ _ => nofun) g hg call
    cases g <;> cases call
    obtain ⟨-, -, called, -⟩ := h
    exact called

end

end Slotted.SlotLayout

/-! ## The first wires of rows -/

section
variable {D : Rows} {b s m : ℕ} {le : b ≤ D.n} {f : Bool}

/-- The first `b` wires of the rows `f` of the slots `s`, …, `s + m - 1`. -/
@[expose] def Slotted.Rows.rowPrefixes (le : b ≤ D.n) (s m : ℕ) (f : Bool) : List D.Wire :=
  (((List.finRange D.r).drop s).take m).flatMap fun k => .ofFn (row (k, f) ∘ Fin.castLE le)

/-- The row `f` of the slot `k` holds the code `v`. -/
@[expose] def Slotted.Rows.Spells (k : ℕ) (f : Bool) (v : BinaryTree) (z : D.Wire → Bool) : Prop :=
  ∀ lt : k < D.r, z ∘ row (⟨k, lt⟩, f) = padTo _ v.prefixCode

theorem Slotted.Rows.below_spells {k v} (lt : k < s) : Below (D := D) s (Rows.Spells k f v) :=
  fun _ _ same held inside => (funext fun p => (same (row (⟨k, inside⟩, f) p) lt).symm).trans (held inside)

private theorem slots_eq (fits : s + m ≤ D.r) : ((List.finRange D.r).drop s).take m =
    List.ofFn fun i : Fin m => ⟨s + i, (Nat.add_lt_add_left i.2 _).trans_le fits⟩ :=
  List.ext_getElem (by simp; omega) (by simp)

theorem Slotted.Rows.mem_rowPrefixes (fits : s + m ≤ D.r) :
    ∀ i ∈ rowPrefixes le s m f, ¬Early 0 i ∧ Early (s + m) i := by
  simp only [rowPrefixes, slots_eq fits, List.forall_mem_flatMap, List.forall_mem_ofFn_iff]
  exact fun i _ => ⟨Nat.not_lt_zero _, Nat.add_lt_add_left i.2 _⟩

theorem Slotted.Rows.map_rowPrefixes (fits : s + m ≤ D.r) {v : ℕ → BinaryTree} {z}
    (h : ∀ i < m, Rows.Spells (s + i) f (v i) z) :
    (rowPrefixes le s m f).map z = (List.range m).flatMap fun i => (v i).pad b := by
  rw [rowPrefixes, slots_eq fits, List.map_flatMap, List.ofFn_eq_map, List.flatMap_map,
    ← List.map_coe_finRange_eq_range,
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => List.ext_getElem (by simp [BinaryTree.pad]) fun p _ _ => ?_
  simpa [BinaryTree.pad, padTo] using congrFun (h i i.2 _) ⟨p, _⟩

/-- The code in the block `i` is read. -/
theorem BinaryTree.parse_drop {v : ℕ → BinaryTree} {i} (lt : i < m) (short : 2 * (v i).size ≤ b + 1)
    (rest : List Bool) :
    BinaryTree.parse ((((List.range m).flatMap fun i => (v i).pad b) ++ rest).drop (i * b)) = v i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [add_assoc, List.range_add, List.flatMap_append, List.append_assoc,
    List.drop_left' (by simp [List.length_flatMap, BinaryTree.pad]), List.range_succ_eq_map]
  refine BinaryTree.parse_eq_of_prefix (.trans ?_ (by
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]; exact List.prefix_append ..))
  have := (v i).length_prefixCode
  exact List.prefix_iff_getElem?.2 fun p lt => by simp [BinaryTree.pad, show p < b by omega, lt]

end

/-! ## Uniform families -/

/-- The parts are computed in polynomial time. -/
structure Slotted.Short.Polys (Γ : Ctx) (S : Γ.ι → Short) : Prop where
  n : PolyU Γ fun i => (S i).n
  gates : Poly Γ fun i => (S i).gates
  code : Poly Γ fun i => (S i).code
  fuel : PolyU Γ fun i => (S i).fuel

theorem Slotted.Short.Polys.le {Γ Δ : Ctx} {S : Γ.ι → Short} (h : Short.Polys Γ S) {φ} (le : Δ.Le Γ φ) :
    Short.Polys Δ fun k => S (φ k) := ⟨h.n.le le, h.gates.le le, h.code.le le, h.fuel.le le⟩

/-- A short circuit whose input is computed from the bits `bits j`. -/
theorem QCoded.exists_short {Q : QCtx} {A B : Q.all.ι → Type} {c₀ : ∀ j, A j → BinaryTree} {c : ∀ j, B j → BinaryTree}
    {E : ∀ j, Staged (A j) (B j)} (h : QCoded Q c₀ ⊤ c ⊤ E) (inp : PBd Q.par fun i => (Q.par.inp i).size)
    {bits : Q.all.ι → List Bool} {m : Q.par.ι → ℕ} (hm : PBd Q.par m) (short : ∀ j, (bits j).length ≤ m (Q.π j))
    {read : Q.par.ι → List Bool → BinaryTree}
    (fast : ∀ {Δ φ} {v : Δ.ι → List Bool}, Δ.Le Q.par φ → Poly Δ v → Poly Δ fun k => read (φ k) (v k))
    (reads : ∀ j, read (Q.π j) (bits j) = Q.all.inp j) :
    ∃ S, Short.Polys Q.par S ∧ ∀ i, (S i).Does (Q.π · = i) bits E c₀ c := by
  obtain ⟨n, C, mask, hn, hC, wf, ⟨S, hS, lies⟩, src, tgt, run⟩ := h.flat
  have gates : Poly Q.par C := (hC.circ_on (e := fun _ u => u.n) (PolyU.toPoly .var)).of_enc fun i => by
    rw [Circ.on_on, enc_eq_list, enc_eq_list]
    exact congrArg _ (Circ.map_enc_on (e := Fin.val) (fun _ => rfl) (C i))
  obtain ⟨code, fuel, hc, hf, answers⟩ := exists_code h.ok.unary inp (T := fun i => {j // Q.π j = i})
    (x := fun _ j => bits j.1) (y := fun i j => (S i).map (lay (tapes [read i (bits j.1)]))) hm
    (fun _ j => (short j.1).trans_eq (congrArg m j.2)) fun le hx => (hS.poly.le le).map_lay (fast le hx)
  refine ⟨fun i => ⟨n i, C i, code i, fuel i⟩, ⟨hn, gates, hc, hf⟩, fun i => ⟨wf i, fun j a mine => mine ▸ src j a,
    fun j b mine => mine ▸ tgt j b trivial, fun j => ⟨fun _ _ => h.src.inj j _ _ trivial trivial,
      fun _ _ => h.tgt.inj j _ _ trivial trivial⟩, fun j => mask i (Q.all.inp j), fun j mine => ?_,
    fun X Θ ψ τ mine inj => (run i X Θ ψ τ mine inj).places (fun _ => rfl) fun _ => ite_eq_left trivial⟩⟩
  subst mine
  exact (answers _ ⟨j, rfl⟩).trans (by rw [reads, lies])

section
variable {Γ : Ctx} {R : Γ.ι → Rows} {k : ∀ i, Fin (R i).r} (hk : Poly Γ k) {m : Γ.ι → ℕ} (hm : PolyU Γ m)
include hk hm

theorem Slotted.Rows.poly_row {le : ∀ i, m i ≤ (R i).n} (f : Bool) :
    Poly Γ fun i => List.ofFn (row (k i, f) ∘ Fin.castLE (le i)) :=
  .ofFn_fun (.lam (.fin hm) ((hk.weaken.mk (.const f)).mk Poly.var.fin_castLE).inr)

omit hm in
theorem Slotted.Rows.poly_onSlot {S : Γ.ι → Short} (hS : Short.Polys Γ S) {le : ∀ i, (S i).n ≤ (R i).n} {cs}
    (hc : Poly Γ cs) : Poly Γ fun i => onSlot (S i) (le i) (k i) (cs i) :=
  have gates := hS.gates.circ_on (e := fun i => row (k i, true) ∘ Fin.castLE (le i))
    ((hk.weaken.mk (.const true)).mk Poly.var.fin_castLE).inr
  have input := (Poly.gate_xor hS.code hS.fuel hc (poly_row hk hS.n (le := le) true)).cons .nil
  input.list_append (gates.list_append input)

omit hm in
theorem Slotted.Rows.poly_addRow (hn : PolyU Γ fun i => (R i).n) {c : Γ.ι → BinaryTree} {t : Γ.ι → ℕ} (hc : Poly Γ c)
    (ht : PolyU Γ t) (f : Bool) : Poly Γ fun i => addRow (c i, t i) (k i) f :=
  .gate_xor hc ht (poly_row hk hn (le := fun _ => le_rfl) _) (poly_row hk hn (le := fun _ => le_rfl) _)

omit hk in
theorem Slotted.Rows.poly_rowPrefixes (hr : PolyU Γ fun i => (R i).r) {le : ∀ i, m i ≤ (R i).n}
    {s d : Γ.ι → ℕ}
    (hs : PolyU Γ s) (hd : PolyU Γ d) (f : Bool) : Poly Γ fun i => rowPrefixes (le i) (s i) (d i) f :=
  (Poly.list_take_un hd (.list_drop_un hs (.list_finRange hr))).list_flatMap (poly_row .var hm.weaken f)

end

namespace Slotted.SlotLayout

variable (W) in
/-- A short circuit, or a call, a short circuit and a measurement. -/
@[expose] noncomputable def item (ha : a ≤ D.h) (ho : o ≤ D.n) (x : Option (Fin D.r) × Circ D.Wire) : List (D.Op 𝒢) :=
  x.1.elim ((gates W x.2).map .inl) (sampling W · ha ho x.2)

section
variable {table : BinaryTree} (known : W.table = table) {Γ : Ctx} {D : Γ.ι → SlotLayout} (hh : PolyU Γ fun i => (D i).h)
  (hr : PolyU Γ fun i => (D i).r) (hn : PolyU Γ fun i => (D i).n) (hA : PolyU Γ fun i => (D i).A)
include hh hn

private theorem poly_number {w : ∀ i, (D i).Wire} (hw : Poly Γ w) : Poly Γ fun i => number (w i) := by
  have base := hh.toPoly
  have wide := hn.toPoly
  refine (Poly.sum_elim (f := fun _ i => i.1) (g := fun i p => (D i).h + ((p.1.1 * 2 + p.1.2.toNat) * (D i).n + p.2)) hw
    Poly.var.fin_val (by poly)).congr fun i => ?_
  cases w i <;> rfl

include known in
/-- The gates are written, given the number of qubits and the ancillas. -/
private theorem poly_gates_with (all : PolyU Γ fun i => (D i).u) (spare : Poly Γ fun i => (D i).ancillas)
    {C : ∀ i, Circ (D i).Wire} (hC : Poly Γ C) (wf : ∀ i, (C i).WF) :
    Poly Γ fun i => (gates W (C i)).map (Sum.inl (β := Fin ((D i).u + 1))) :=
  .list_map (.list_map (hC.list_flatMap (GateSet.Wording.poly_write known .var (fun p => wf _ _ p.2.2)
    (fun _ => spot_injective) all.toPoly.weaken (poly_number hh.weaken⁺ hn.weaken⁺ .var).fin_mk spare.weaken
    (.of_le spare.weaken.leafCount fun _ _ => leafCount_le_of_mem))) (((Poly.const 0).mk .var).of_enc fun _ => rfl))
    Poly.var.inl

include hr hA

theorem polyU_u : PolyU Γ fun i => (D i).u := (hh.un_add ((hr.un_mul (.const (UnaryNumber.mk 2))).un_mul hn)).un_add hA

private theorem poly_ancillas : Poly Γ fun i => (D i).ancillas :=
  (Poly.list_finRange hA).list_map
    (((hh.un_add ((hr.un_mul (.const (UnaryNumber.mk 2))).un_mul hn)).toPoly.weaken.nat_add Poly.var.fin_val).of_enc
      fun _ => rfl)

include known in
theorem poly_gates {C : ∀ i, Circ (D i).Wire} (hC : Poly Γ C) (wf : ∀ i, (C i).WF) :
    Poly Γ fun i => (gates W (C i)).map (Sum.inl (β := Fin ((D i).u + 1))) := by
  have all := polyU_u hh hr hn hA
  have spare := poly_ancillas hh hr hn hA
  exact poly_gates_with known hh hn all spare hC wf

include known in
theorem poly_items {a o : Γ.ι → ℕ} (ha : PolyU Γ a) (ho : PolyU Γ o) {le : ∀ i, a i ≤ (D i).h}
    {le' : ∀ i, o i ≤ (D i).n}
    {l : ∀ i, List (Option (Fin (D i).r) × Circ (D i).Wire)} (hl : Poly Γ l) (wf : ∀ i, ∀ x ∈ l i, x.2.WF) :
    Poly Γ fun i => (l i).flatMap (item W (le i) (le' i)) := by
  have all := polyU_u hh hr hn hA
  have spare := poly_ancillas hh hr hn hA
  have qubits {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) {ws : ∀ j, List (D (φ j)).Wire} (h : Poly Δ ws) :
      Poly Δ fun j => (ws j).map qubit :=
    h.list_map ((poly_number (hh.le le).weaken (hn.le le).weaken .var).of_enc fun _ => rfl)
  have short := poly_gates_with known hh.weaken hn.weaken all.weaken spare.weaken (Γ := Γ.ext _ fun i x => x ∈ l i)
    Poly.var.snd fun p => wf _ _ p.2.2
  refine hl.list_flatMap (.option_elim (Γ := Γ.ext _ fun i x => x ∈ l i)
    (f := fun p k => sampling W k (le _) (le' _) p.2.1.2) Poly.var.fst
    short.weakenSub (.list_append (.cons (Poly.inl ?_) short.weaken) (.list_map ?_ Poly.var.inr)))
  · have ins : Poly Γ fun i => List.ofFn (.inl ∘ Fin.castLE (le i) : _ → (D i).Wire) :=
      .ofFn_fun (.lam (.fin ha) Poly.var.fin_castLE.inl)
    exact ((Poly.const 1).mk ((Poly.const false).mk ((qubits .refl ins).weaken.weaken.mk
      ((qubits Ctx.Le.refl.ext.ext (poly_row .var ho.weaken.weaken (le := fun _ => le' _) false)).mk .var)))).of_enc
      fun _ => by simp only [List.map_ofFn]; rfl
  · exact (qubits Ctx.Le.refl.ext.ext (poly_row .var hn.weaken.weaken (le := fun _ => le_rfl) false)).congr
      fun _ => List.map_ofFn

theorem poly_template {l : ∀ i, List ((D i).Op 𝒢)} (hl : Poly Γ l) : Poly Γ fun i => template (l i) :=
  (Poly.unary (polyU_u hh hr hn hA).un_succ).mk ((Poly.unary hr).mk
    (((Poly.const 1).mk (hl.list_filterMap Poly.var.sum_getLeft?)).cons .nil))

end

end Slotted.SlotLayout

end QL
