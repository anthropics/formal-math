/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Several
import Batteries.Data.BitVec.Lemmas
public import QL.Quantum.GateSets.Wording
public import QL.Quantum.Listing.Reversible.Typed
import QL.Comb.List.Blocks
public import QL.Quantum.Listing.Reversible.Placed
import QL.Quantum.Stages.Rules.Numbered

/-! # Lists of gates of the machine, and of a set of P01 Definition A.8, carry out staged circuits -/

public section

namespace QL

open Crypto Matrix

variable {ι : Type} {w : ℕ} {e : ι → Fin w} {anc : List (Fin w)}

theorem Circ.anc_le_of_cost {D : Circ ι} {A : ℕ} (h : ∀ γ ∈ D, γ.cost ≤ A) : D.anc ≤ A :=
  anc_le_iff.2 fun γ mem => (Nat.le_mul_of_pos_left _ three_pos).trans (γ.anc_le_cost.trans (h γ mem))

theorem Circ.anc_le_of_mem {γ : Gate ι} {D : Circ ι} (h : γ ∈ D) : Circ.anc [γ] ≤ D.anc :=
  anc_le_iff.2 (List.forall_mem_singleton.2 (anc_le_iff.1 le_rfl γ h))

/-- Each gate is replaced by at least one gate of the machine. -/
private theorem placed_ne_nil {γ : Gate ι} (wf : γ.WF) (he : e.Injective) (len : Circ.anc [γ] ≤ anc.length) :
    Circ.placed [γ] e anc ≠ [] := fun empty => by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | ⟨elem, -, low⟩ := (γ.map e).lower_cases.imp_left fun ⟨c, f, i, o, same⟩ =>
    show ∃ c fuel ins outs, γ = Gate.xor c fuel ins outs by cases γ <;> first | exact ⟨_, _, _, _, rfl⟩ | cases same
  · obtain ⟨t, mem⟩ := Toff.exists_not_mem_program (c := c) (fuel := fuel) (ins := ins.map e) (outs := outs.map e)
      (A := anc) (by simpa [Circ.anc, Gate.anc] using len)
    simpa [Gate.placed_machine, Gate.native, Placed.on, Gates.arity, Crypto.Gate.numQubits] using
      List.flatMap_eq_nil_iff.1 empty (.ccx [] t) (List.mem_append_left _ (List.mem_map_of_mem mem))
  · have back := (wf.map he).gatesOf_native elem (by cases γ <;> first | rfl | exact (Gate.not_wf_ext wf).elim)
    have none : (γ.map e).native = [] := by simpa [Circ.placed, Circ.on, low, Gate.placed_machine] using empty
    cases none ▸ back

/-- The gates that replace `γ` act on its wires and on the ancillas. -/
private theorem qubit_placed {γ : Gate ι} {p q} (h : p ∈ Circ.placed [γ] e anc)
    (hq : q ∈ Set.range p.qubit) : (∃ i ∈ γ.wires, e i = q) ∨ q ∈ anc := by
  obtain ⟨_, ⟨⟩ | ⟨_, ⟨⟩⟩, g, low, hp⟩ := Circ.mem_placed.1 h
  exact (Gate.wires_lower low q (Gate.qubit_native hp hq)).imp_left fun hit => List.mem_map.1 (γ.wires_map e ▸ hit)

/-- The program of a gate contains the input. -/
theorem exists_code {Γ : Ctx} (unary : Γ.Unary) (short : PBd Γ fun i => (Γ.inp i).size) {T : Γ.ι → Type}
    {x y : ∀ i, T i → List Bool} {n : Γ.ι → ℕ} (hn : PBd Γ n) (le : ∀ i t, (x i t).length ≤ n i)
    (h : let Δ := Γ.pull (κ := Σ i, T i) (·.1) fun k => Γ.inp k.1 ⫶ enc (x k.1 k.2)
      Δ.Le Γ (·.1) → (Poly Δ fun k => x k.1 k.2) → Poly Δ fun k => y k.1 k.2) :
    ∃ (c : Γ.ι → BinaryTree) (f : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧ ∀ i t, answer (c i) (f i) (x i t) = y i t := by
  obtain ⟨c, t, ht, h⟩ := (h (Ctx.Le.refl.pull Computes.inp.hd) ⟨Computes.inp.tl,
    ((((hn.mul (.const 2)).add (.const 1)).pull _).of_le fun k =>
      (leafCount_bits_le _).trans (by have := le k.1 k.2; dsimp only; omega))⟩).1
  obtain ⟨f₀, hf₀, le₀⟩ := ht.of_pull
  obtain ⟨f, hf, le⟩ := unary _ (hf₀.add (.const 6))
  exact ⟨_, f, PolyT.beside ⟨.inp, short⟩ c, hf, fun i t => ((h ⟨i, t⟩).mono (le₀ _)).answer_beside (le i)⟩

instance {G : Type} [Gates G] [Gates.Matrices G] : (Placed.hardware w G).Idles := ⟨id⟩
instance {G : Type} [Gates G] [Gates.Matrices G] : (Placed.hardware w G).Defers := ⟨id⟩

/-- P01 Definition A.8: the circuit `𝒞°` carries out the same stages, the measurements being deferred. -/
theorem Compiles.unmeasured {G Λ X : Type} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec w}
    {T} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {L lay lay'}
    (h : Compiles ((Hardware.inOrder run bits T).measuring bits) L C lay lay') :
    Compiles (Hardware.inOrder run bits T) (L.filterMap Sum.getLeft?) C lay lay' := by
  have steps (l : List G) : (l.map (Sum.inl (β := Fin w))).filterMap Sum.getLeft? = l :=
    (List.filterMap_map ..).trans (List.filterMap_some ..)
  refine h.replace (H' := .inOrder run bits T) (f := (·.filterMap Sum.getLeft?)) (see := id) (ok := ⊤) trivial
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => List.filterMap_append) (fun _ ⟨l, e, h⟩ => e ▸ (steps l).symm ▸ h)
    (fun h => h.1 ▸ h.2) (fun h => h.1 ▸ h.2) id (.inr fun _ read => ?_)
  obtain ⟨h, l, rfl, -⟩ := read
  simpa [List.filterMap_map, Function.comp_def] using Compiles.measured h

/-- Gates that carry out a circuit without measurements. -/
theorem Compiles.measuring {G Λ X : Type} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec w}
    {T} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {l lay lay'} (h : Compiles (.inOrder run bits T) l C lay lay')
    (quiet : ∀ x, (C x).Quiet) : Compiles ((Hardware.inOrder run bits T).measuring bits) (l.map .inl) C lay lay' := by
  classical
  refine (h.quiet quiet).replace (H' := (Hardware.inOrder run bits T).measuring bits) (f := (·.map .inl))
    (see := id) (ok := ⊤) trivial
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => List.map_append) (fun _ h => ⟨_, rfl, h⟩)
    (fun h => ⟨congrArg _ h.1, rfl, h.2⟩) (fun h => ⟨congrArg _ h.1, rfl, h.2⟩) id
    (.inr fun {_ _ _ v _ _} _ ⟨empty, h⟩ => ?_)
    (guards := fun _ h => by simpa [Hardware.measuring, List.filterMap_map, Function.comp_def] using! h)
  obtain same : (fun x => Staged.measured (v x)) = fun _ => .step 1 := funext empty.elim
  exact same ▸ .step ⟨_, rfl, h⟩

/-- The qubits that are no wires are blank. -/
theorem Only.wordAt {A : Type} {v} {alike : A → A → Prop} {lay : A → Option (Unit × (ι → Bool))}
    (h : Only (·.2) v alike lay) (he : e.Injective) :
    Only BitVec.getLsbD v alike fun a => (lay a).map fun y => wordAt e y.2 := by
  refine h.sole.words (bits := (·)) fun j => (em (∃ i, e i = j)).imp (.imp ?_) fun off _ _ _ => ?_
  · rintro i rfl y
    exact (getElem_wordAt ..).trans (he.extend_apply ..)
  · simp only [getElem_wordAt, Function.extend_apply' _ _ _ off]

section
variable [Fintype ι] [DecidableEq ι] {X : Type} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}

theorem circuitOp_flatMap [Extra] {G : Type} [Gates G] [Gates.Matrices G] {f : Gate ι → List (Placed w G)} {D : Circ ι}
    (act : ∀ γ ∈ D, ∀ ψ : Amp ι, circuitOperator (f γ) *ᵥ funMatrix (wordAt e) *ᵥ ψ = funMatrix (wordAt e) *ᵥ γ.act ψ)
    (ψ : Amp ι) : circuitOperator (D.flatMap f) *ᵥ funMatrix (wordAt e) *ᵥ ψ = funMatrix (wordAt e) *ᵥ D.act ψ := by
  induction D generalizing ψ with
  | nil => exact one_mulVec _
  | cons γ D ih =>
    rw [List.flatMap_cons, circuitOp_append, ← mulVec_mulVec, act γ (.head _), ih fun γ hγ => act γ (.tail _ hγ)]
    rfl

section
variable [Lined ι] [Extra] {G : Type} [Gates G] [Gates.Matrices G] {f : Gate ι → List (Placed w G)} {D : Circ ι}
  {kept : ι → Prop} (he : e.Injective) {c : ℕ} (keeps : Lined.Keeps e c)
  (act : ∀ γ ∈ D, ∀ ψ : Amp ι, circuitOperator (f γ) *ᵥ funMatrix (wordAt e) *ᵥ ψ = funMatrix (wordAt e) *ᵥ γ.act ψ)
  (writes : ∀ γ ∈ D, ∀ p ∈ f γ, ∀ i, e i ∈ Common.target p → i ∈ γ.targets)

variable (w G) in
/-- Gates of `G` as operations on words. -/
private noncomputable abbrev onWords : Acts (Placed w G) (BitVec w) (Fin w) :=
  .numbered (fun g => g.operator.mulVecLin) id (some Common.target)

include he keeps act writes in
private theorem hom_spelt {defers} : (Gate.ops ι defers kept).Hom (onWords w G) False (· ∈ D) f
    (fun _ : Unit => wordAt e) e := .lax
  (.fixed (wordAt_injective he) he (fun _ _ => (getElem_wordAt ..).trans (he.extend_apply ..))
    (fun _ row => Lined.Straight.map row keeps)
    (fun _ off _ _ _ => by simp only [id, getElem_wordAt, Function.extend_apply' _ _ _ off]) fun _ _ _ => trivial)
  (fun γ hγ _ ψ => by
    simpa only [Acts.run_eq_foldl, Acts.push_eq_mulVec (wordAt_injective he), ← foldl_op_mulVec] using! act γ hγ ψ)
  nofun (by rintro _ ⟨⟩; exact ⟨_, rfl, writes⟩)

variable {he keeps act writes}

/-- Each gate is replaced by gates of `G` that act as it does and write on no further wire. -/
theorem Compiles.spelt {lay lay'} (h : Compiles ((Gate.ops ι).hardware Unit False) D C lay lay') (he : e.Injective)
    {c : ℕ} (keeps : Lined.Keeps e c) (act : ∀ γ ∈ D, ∀ ψ : Amp ι,
      circuitOperator (f γ) *ᵥ funMatrix (wordAt e) *ᵥ ψ = funMatrix (wordAt e) *ᵥ γ.act ψ)
    (writes : ∀ γ ∈ D, ∀ p ∈ f γ, ∀ i, e i ∈ Common.target p → i ∈ γ.targets) :
    Compiles (Placed.hardware w _) (D.flatMap f) C (fun a => (lay a).map fun y => wordAt e y.2)
      fun b => (lay' b).map fun y => wordAt e y.2 := by
  simpa only [Option.map_map] using! Acts.compiles_inOrder (h.fixed (hom_spelt he keeps act writes) fun _ => id)

variable (e f kept) in
/-- The gates for a gate, and the measurements that it marks. -/
@[expose] def Gate.operations [DecidablePred kept] (γ : Gate ι) : List (Placed w G ⊕ Fin w) :=
  (f γ).map .inl ++ (γ.probed.filter kept).map fun i => .inr (e i)

/-- … and the marked measurements are carried out. -/
theorem Compiles.spelt_measuring [Gates.Lawful G] [DecidablePred kept] {lay lay'}
    (h : Compiles ((Gate.ops ι False kept).hardware Unit False) D C lay lay') (occurs : ∃ a, (lay a).isSome)
    (he : e.Injective) {c : ℕ} (keeps : Lined.Keeps e c) (act : ∀ γ ∈ D, ∀ ψ : Amp ι,
      circuitOperator (f γ) *ᵥ funMatrix (wordAt e) *ᵥ ψ = funMatrix (wordAt e) *ᵥ γ.act ψ)
    (writes : ∀ γ ∈ D, ∀ p ∈ f γ, ∀ i, e i ∈ Common.target p → i ∈ γ.targets) :
    Compiles (Placed.measuring w _) (D.flatMap (Gate.operations e f kept)) C
      (fun a => (lay a).map fun y => wordAt e y.2)
      fun b => (lay' b).map fun y => wordAt e y.2 := by
  have M := hom_spelt (defers := False) (kept := kept) he keeps act writes
  have gates {γ : Gate ι} (plain : ∀ i ∈ γ.probed, ¬kept i) : γ.operations e f kept = (f γ).map .inl := by
    simpa [Gate.operations] using plain
  have marks : (Gate.ops ι False kept).Hom (onWords w G).measuring False (· ∈ D) (Gate.operations e f kept)
      (fun _ : Unit => wordAt e) e :=
    { M.toSees with
      act γ hγ θ ψ := by
        simpa [Acts.run_measuring, Gate.operations, List.filterMap_map, Function.comp_def] using M.act γ hγ θ ψ
      back := nofun
      plain γ _ plain := gates plain ▸ List.forall_mem_map.2 fun _ _ => rfl
      plain_back := nofun
      observes := by
        rintro _ _ ⟨l, ws, rfl, plain, -, marked, rfl⟩
        refine .inl ⟨(l ++ [Gate.probe ws]).flatMap f, ws.map e, ?_, funext fun _ => List.getElem?_map.symm⟩
        have first : l.flatMap (Gate.operations e f kept) = (l.flatMap f).map .inl :=
          (List.flatMap_congr fun γ hγ => gates (by simp [plain γ hγ])).trans List.map_flatMap.symm
        simp [first, Gate.operations, Gate.probe, Gate.probed,
          List.filter_eq_self.2 fun i hi => decide_eq_true (marked i hi)]
      defers := id
      writes := by
        rintro _ ⟨⟩
        refine ⟨_, rfl, fun γ hγ s hs i hit => ?_⟩
        obtain ⟨p, hp, rfl⟩ | ⟨_, -, rfl⟩ := (List.mem_append.1 hs).imp List.mem_map.1 List.mem_map.1
        exacts [writes γ hγ p hp i hit, hit.elim] }
  simpa only [Option.map_map] using! Acts.compiles_measuring
    (fun g => Function.LeftInverse.injective (g := (g.operatorᴴ *ᵥ ·)) fun ψ => by
      simp [show g.operatorᴴ * g.operator = 1 from g.isUnitary]) (h.fixed marks fun _ => id)
    (by simpa using occurs)

end

end

/-! ## Over a set of gates -/

theorem funMatrix_wordAt_castLE [Fintype ι] [DecidableEq ι] {m : ℕ} (le : w ≤ m) (he : e.Injective) (φ : Amp ι) :
    funMatrix (wordAt (Fin.castLE le ∘ e)) *ᵥ φ = funMatrix (BitVec.setWidth m) *ᵥ funMatrix (wordAt e) *ᵥ φ := by
  rw [mulVec_mulVec, funMatrix_mul]
  refine congrArg (funMatrix · *ᵥ φ) (funext fun u => BitVec.eq_of_getElem_eq fun j hj => ?_)
  refine (getElem_wordAt _ u ⟨j, hj⟩).trans ?_
  by_cases low : j < w
  · rw [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem low]
    refine .trans ?_ (getElem_wordAt e u ⟨j, low⟩).symm
    rw [he.extend_comp (Fin.castLE_injective le)]
    exact (Fin.castLE_injective le).extend_apply _ _ ⟨j, low⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨i, same⟩ => low ((congrArg Fin.val same).ge.trans_lt (e i).2)]
    simp [BitVec.getLsbD_of_ge _ _ (not_lt.1 low)]

section
variable {𝒢 : GateSet} {g : BinaryTree} {f : Foreign} {b : Bool} {ins ws : List ι}

/-- The gate with the code `g` on the qubits `l`. -/
private noncomputable def GateSet.placed (𝒢 : GateSet) (g : BinaryTree) (l : List (Fin w)) : List (Placed w 𝒢.Gate) :=
  (𝒢.named g).elim [] (Placed.on · l)

private theorem GateSet.length_placed {l : List (Fin w)} : (𝒢.placed g l).length ≤ 1 := by
  unfold placed
  cases 𝒢.named g <;> simp [Placed.on, apply_dite List.length]
  split <;> simp

variable [Extra] [Allowed] [Extra.In 𝒢]

private theorem GateSet.exists_placed (wf : (QL.Gate.ext f b ins ws).WF) (he : e.Injective) : ∃ p : Placed w 𝒢.Gate,
    𝒢.placed (f.code b) (ws.map e) = [p] ∧ enc p.gate = f.code b ∧ .ofFn p.qubit = ws.map e ∧ ins = [] ∧
      Extra.env.Is f b (𝒢.mat p.gate) := by
  obtain ⟨ok, none, len, -, nodup, -⟩ := wf
  obtain ⟨γ, code, same⟩ := Extra.In.gate (𝒢 := 𝒢) ok
  have fits : (ws.map e).length = Gates.arity γ ∧ (ws.map e).Nodup :=
    ⟨(List.length_map e).trans (len.trans same.2.1.symm), nodup.map he⟩
  rw [placed, ← code, named_enc, Option.elim_some, Placed.on, dite_eq_left fits]
  exact ⟨_, rfl, rfl, List.ext_getElem (by simp [fits.1.symm]) (by simp),
    List.length_eq_zero_iff.1 (none.trans same.1), same⟩

private theorem GateSet.circuitOp_placed [Fintype ι] [DecidableEq ι] (wf : (QL.Gate.ext f b ins ws).WF)
    (he : e.Injective) (ψ : Amp ι) : circuitOperator (𝒢.placed (f.code b) (ws.map e)) *ᵥ funMatrix (wordAt e) *ᵥ ψ =
      funMatrix (wordAt e) *ᵥ (Gate.ext f b ins ws).act ψ := by
  obtain ⟨p, placed, -, qubits, rfl, same⟩ := 𝒢.exists_placed wf he
  rw [placed, circuitOperator, circuitOperator, Matrix.one_mul, ← Gate.op_mulVec wf, mulVec_mulVec, mulVec_mulVec]
  refine congrArg (· *ᵥ ψ) (Matrix.ext fun x u => ?_)
  have word : x = .ofFnLE (x[·]) := by ext i hi; simp [BitVec.getElem_ofFnLE]
  have act := congrFun (Circ.WF.act_on_ket (C := [.ext f b [] ws]) (by simpa using wf) he u fun _ => false) (x[·])
  simp only [Circ.on, List.map, Circ.act_cons, Circ.act_nil, gatesOp_cons, gatesOp_nil, Matrix.one_mul, Amp.ket_eq,
    ← Gate.op_mulVec (wf.map he), mulVec_single_one] at act
  rw [mul_funMatrix_apply, word]
  rw [Gate.map, ← qubits, List.map_nil, Gate.op_ext_placed same] at act
  refine act.trans ?_
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_apply, funMatrix_apply, smul_eq_mul, mul_comm]
  refine Finset.sum_congr rfl fun v _ => congrArg _ (if_congr ⟨fun e => congrArg _ e, fun e => ?_⟩ rfl rfl)
  exact funext fun j => by simpa [wordAt] using congrArg (·[j]) e

end

namespace GateSet.Wording

variable {𝒢 : GateSet} {m : ℕ}

/-- A foreign gate is written as it is; the others are carried out by gates of the machine, for which the words are
written. -/
noncomputable def write (W : 𝒢.Wording) (lt : w < m) (e : ι → Fin w) (anc : List (Fin w)) :
    QL.Gate ι → List (Placed m 𝒢.Gate)
  | .ext f b _ ws => 𝒢.placed (f.code b) (ws.map (Fin.castLE lt.le ∘ e))
  | γ => W.list lt (Circ.placed [γ] e anc)

variable {W : 𝒢.Wording} {lt : w < m} {γ : QL.Gate ι}

private theorem write_cases (γ : QL.Gate ι) : (∃ f b ins ws, γ = .ext f b ins ws) ∨
    W.write lt e anc γ = W.list lt (Circ.placed [γ] e anc) ∧ ∀ [Extra] [Allowed], γ.WF →
      γ.WF (al := Extra.none.allowed) ∧ ∀ [DecidableEq ι], γ.act = γ.act (ex := .trivial) := by
  cases γ
  case ext => exact .inl ⟨_, _, _, _, rfl⟩
  all_goals exact .inr ⟨rfl, fun wf => ⟨wf, rfl⟩⟩

theorem length_write {B : ℕ} (h : γ.Within B) : (W.write lt e anc γ).length ≤ 10 * gateBound B := by
  obtain ⟨f, b, ins, ws, rfl⟩ | ⟨eq, -⟩ := write_cases (W := W) (lt := lt) (e := e) (anc := anc) γ
  · exact 𝒢.length_placed.trans (Nat.mul_pos (by omega) (gateBound_pos B))
  · exact eq ▸ (W.length_list ..).trans (Nat.mul_le_mul_left _
      ((Circ.length_placed_le (List.forall_mem_singleton.2 h) e anc).trans_eq (one_mul _)))

theorem length_flatMap_write {B : ℕ} {D : Circ ι} (h : ∀ γ ∈ D, γ.Within B) :
    (D.flatMap (W.write lt e anc)).length ≤ D.length * (10 * gateBound B) :=
  List.length_flatMap_le_mul fun γ hγ => length_write (h γ hγ)

variable [Extra] [al : Allowed] [Extra.In 𝒢] (wf : γ.WF) (he : e.Injective)
include wf he

theorem write_ne_nil (len : Circ.anc [γ] ≤ anc.length) : W.write lt e anc γ ≠ [] := by
  obtain ⟨f, b, ins, ws, rfl⟩ | ⟨eq, plain⟩ := write_cases (W := W) (lt := lt) (e := e) (anc := anc) γ
  · obtain ⟨p, placed, -⟩ := 𝒢.exists_placed wf ((Fin.castLE_injective lt.le).comp he)
    exact placed.trans_ne (List.cons_ne_nil _ _)
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (placed_ne_nil (plain wf).1 he len)
    exact eq ▸ fun empty => W.gate_ne_nil lt p (List.flatMap_eq_nil_iff.1 empty p hp)

/-- A gate that is written stands in a word, or it is a foreign gate that may be applied. -/
theorem gate_write {p} (h : p ∈ W.write lt e anc γ) :
    (∃ g, ∃ q ∈ W.word g, q.gate = p.gate) ∨ ∃ f b, al.ok f b ∧ enc p.gate = f.code b := by
  obtain ⟨f, b, ins, ws, rfl⟩ | ⟨eq, -⟩ := write_cases (W := W) (lt := lt) (e := e) (anc := anc) γ
  · obtain ⟨p', placed, code, -⟩ := 𝒢.exists_placed wf ((Fin.castLE_injective lt.le).comp he)
    obtain rfl : p = p' := List.mem_singleton.1 (placed ▸ show p ∈ 𝒢.placed _ _ from h)
    exact .inr ⟨f, b, wf.1, code⟩
  · obtain ⟨x, -, word⟩ := List.mem_flatMap.1 (eq ▸ h :)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 word
    exact .inl ⟨_, q, hq, rfl⟩

/-- The gates that replace `γ` act on its wires, on the ancillas and on the borrowed qubit; they change only the wires
that `γ` may change. -/
theorem mem_write {p} (h : p ∈ W.write lt e anc γ) {q} (hq : q ∈ Set.range p.qubit) :
    q.1 = w ∨ (∃ a ∈ anc, a.castLE lt.le = q) ∨
      ∃ i ∈ γ.wires, (e i).castLE lt.le = q ∧ (q ∈ Common.target p → i ∈ γ.targets) := by
  obtain ⟨f, b, ins, ws, rfl⟩ | ⟨eq, -⟩ := write_cases (W := W) (lt := lt) (e := e) (anc := anc) γ
  · obtain ⟨p', placed, -, qubits, -⟩ := 𝒢.exists_placed wf ((Fin.castLE_injective lt.le).comp he)
    obtain rfl : p = p' := List.mem_singleton.1 (placed ▸ show p ∈ 𝒢.placed _ _ from h)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (qubits ▸ List.mem_ofFn.2 hq :)
    exact .inr (.inr ⟨i, List.mem_append_right _ hi, rfl, fun _ => hi⟩)
  · obtain ⟨x, hx, word⟩ := List.mem_flatMap.1 (eq ▸ h :)
    refine or_iff_not_imp_left.2 fun own => or_iff_not_imp_left.2 fun off => ?_
    obtain ⟨j, hj, rfl⟩ := (qubit_gate word hq).resolve_left own
    obtain ⟨i, hi, rfl⟩ := (qubit_placed hx hj).resolve_right fun mem => off ⟨_, mem, rfl⟩
    refine ⟨i, hi, rfl, fun target => ?_⟩
    obtain ⟨j, hj, same⟩ := (target_gate word target).resolve_left own
    obtain ⟨_, ⟨⟩ | ⟨_, ⟨⟩⟩, i', hi', rfl⟩ := (Circ.target_placed hx hj).resolve_right fun mem => off ⟨_, mem, same⟩
    exact he (Fin.castLE_injective _ same) ▸ hi'

theorem circuitOp_write [Fintype ι] [DecidableEq ι] (nodup : anc.Nodup) (fresh : ∀ i, e i ∉ anc)
    (len : Circ.anc [γ] ≤ anc.length) (ψ : Amp ι) :
    circuitOperator (W.write lt e anc γ) *ᵥ funMatrix (wordAt (Fin.castLE lt.le ∘ e)) *ᵥ ψ =
      funMatrix (wordAt (Fin.castLE lt.le ∘ e)) *ᵥ γ.act ψ := by
  obtain ⟨f, b, ins, ws, rfl⟩ | ⟨eq, plain⟩ := write_cases (W := W) (lt := lt) (e := e) (anc := anc) γ
  · exact 𝒢.circuitOp_placed wf ((Fin.castLE_injective lt.le).comp he) ψ
  · rw [eq, funMatrix_wordAt_castLE lt.le he, funMatrix_wordAt_castLE lt.le he, (W.embeds_list ..).mulVec,
      Circ.circuitOp_placed (List.forall_mem_singleton.2 (plain wf).1) he nodup fresh len, (plain wf).2]
    rfl

omit wf he in
theorem poly_write {table : BinaryTree} (known : W.table = table) {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)]
    {w m : Γ.ι → ℕ} {lt : ∀ i, w i < m i} {γ : ∀ i, QL.Gate (ι i)} {e : ∀ i, ι i → Fin (w i)}
    {anc : ∀ i, List (Fin (w i))} (hγ : Poly Γ γ) (wf : ∀ i, (γ i).WF) (inj : ∀ i, (e i).Injective) (hw : Poly Γ w)
    (he : Poly (Γ.ext ι fun _ _ => True) fun p => e p.1 p.2.1) (hA : Poly Γ anc)
    (spare : Small Γ (fun i => Fin (w i)) fun i a => a ∈ anc i) :
    Poly Γ fun i => W.write (lt i) (e i) (anc i) (γ i) := by
  have words := (((hγ.cons .nil).circ_placed he hA spare).list_flatMap (f := fun i => W.gate (lt i))
    (poly_gate known hw.weaken .var)).enc
  have own : Poly (Γ.ext _ fun i x => (γ i).foreign? = some x) fun p =>
      enc [(p.2.1.1.code p.2.1.2.1, p.2.1.2.2.2.map (e p.1))] :=
    (((Foreign.poly_code Poly.var.fst Poly.var.snd.fst).mk (Poly.var.snd.snd.snd.list_map
      (he.feed (f := e) Ctx.Le.refl.ext.ext .var fun _ => trivial))).cons .nil).enc
  refine (hγ.gate_cases (G := fun i γ => enc (W.list (lt i) (Circ.placed [γ] (e i) (anc i)))) (F := fun i γ =>
    γ.foreign?.elim (enc (W.list (lt i) (Circ.placed [γ] (e i) (anc i)))) fun x =>
      enc [(x.1.code x.2.1, x.2.2.2.map (e i))]) words own).of_enc fun i => ?_
  have wf := wf i
  generalize γ i = γ at wf
  cases γ with
  | ext f b ins ws =>
    obtain ⟨p, placed, code, qubits, -⟩ := 𝒢.exists_placed wf ((Fin.castLE_injective (lt i).le).comp (inj i))
    rw [write, placed]
    change (f.code b ⫶ enc (ws.map (e i))) ⫶ _ = (enc p.gate ⫶ enc (List.ofFn p.qubit)) ⫶ _
    simp only [code, qubits, enc_eq_list, List.map_map]
    rfl
  | _ => exact enc_val _

end GateSet.Wording

/-- The circuits whose gates stand in the words of the table or are foreign gates that long circuits may apply. -/
@[expose] def GateSet.forward [Extra] [Sockets] (𝒢 : GateSet) (table : BinaryTree) :
    Set (Common.QuantumCircuit 𝒢.Gate) :=
  {C | ∀ p ∈ C.gates, (∃ W : 𝒢.Wording, W.table = table ∧ ∃ g, ∃ q ∈ W.word g, q.gate = p.gate) ∨
    ∃ f b, Sockets.allowed.ok f b ∧ enc p.gate = f.code b}

end QL
