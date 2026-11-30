/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Block
public import QL.Quantum.GateSets.Wording
import QL.Quantum.Listing.Written.Gates
import QL.Quantum.Listing.Trusted.Given
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Uniform.Template.Numbered
public import QL.Quantum.Mixed

/-! # A permutation of a register of plain qubits, chosen by the input register

It shows that hypotheses on given circuits can be met. Fact A.10 (a) itself is `Common.reversible_circuit` (first
assertion) and `Common.inPlace_circuit` (second assertion). -/

public section

namespace QL

open Crypto Matrix Function

variable {𝒢 : GateSet} {a o n : ℕ}

/-! ## Programs on plain qubits are written out -/

/-- The input register, the output register and the further qubits. -/
private abbrev Wires (a o n : ℕ) : Type := Fin a ⊕ Fin o ⊕ Fin n

/-- The wires lie before `A` ancillas. -/
private def Wires.qubit (A : ℕ) : Wires a o n → Fin (a + o + (n + A)) := Fin.castLE (by omega) ∘ Hole.wires a o n

private theorem Wires.qubit_injective (A : ℕ) : (qubit (a := a) (o := o) (n := n) A).Injective :=
  (Fin.castLE_injective _).comp (Hole.wires a o n).injective

/-- The ancillas. -/
private def Wires.spare (a o n A : ℕ) : List (Fin (a + o + (n + A))) :=
  (List.finRange A).map fun j : Fin A => ⟨a + o + n + j, by omega⟩

/-- With zeros on the further wires, the word holds the two registers and zeros. -/
private theorem Wires.wordAt_eq_join (n : ℕ) {A : ℕ} {steps} (x : Fin a → Bool) (y : Fin o → Bool) :
    wordAt (Fin.castLE (Nat.le_succ _) ∘ qubit (n := n) A) (Sum.elim x (Sum.elim y fun _ => false)) =
      (⟨a, o, n + A + 1, steps⟩ : Common.QuantumCircuit 𝒢.Gate).join (.ofFn x) (.ofFn y) (.ofFnLE fun _ => false) := by
  have inj := (Fin.castLE_injective (Nat.le_succ _)).comp (qubit_injective (a := a) (o := o) (n := n) A)
  refine BitVec.eq_of_getElem_eq fun j hj => (getElem_wordAt _ _ ⟨j, hj⟩).trans ?_
  obtain ⟨s, same⟩ := (Hole.wires a o (n + A + 1)).surjective ⟨j, hj⟩
  have joined := Common.QuantumCircuit.join_wires (C := ⟨a, o, n + A + 1, steps⟩) x y (.ofFnLE fun _ => false) s
  simp only [same] at joined
  refine .trans ?_ joined.symm
  obtain i | i | i := s
  · exact (congrArg _ same.symm).trans (inj.extend_apply _ _ (.inl i))
  · exact (congrArg _ same.symm).trans (inj.extend_apply _ _ (.inr (.inl i)))
  · have high : a + o ≤ j := (Nat.le_add_right ..).trans_eq (congrArg Fin.val same)
    by_cases wire : ∃ s, (Fin.castLE (Nat.le_succ _) ∘ qubit (n := n) A) s = ⟨j, hj⟩
    · obtain ⟨s, place⟩ := wire
      rw [← place, inj.extend_apply]
      replace place := congrArg Fin.val place
      obtain k | k | k := s <;> simp [qubit, Hole.wires, BitVec.getElem_ofFnLE] at place ⊢ <;> omega
    · simp [extend_apply' _ _ _ wire, BitVec.getElem_ofFnLE]

private theorem join_injective {C : Common.QuantumCircuit 𝒢.Gate} (x : Fin C.inputQubits → Bool) :
    Injective fun p : C.Work => C.join (.ofFn x) (.ofFn p.1) (.ofFnLE p.2) := fun p q same =>
  injective_id.prodMap (bitsEquiv _).symm.injective
    (Common.QuantumCircuit.join_injective x (a₁ := (p.1, .ofFnLE p.2)) (a₂ := (q.1, .ofFnLE q.2)) same)

/-- A circuit that reads its input register and maps basis states to basis states, written over `𝒢`. -/
private theorem exists_written (W : 𝒢.Wording) {D : Circ (Wires a o n)} (wf : D.WF)
    (reads : ∀ γ ∈ D, ∀ k, .inl k ∉ γ.targets) {A : ℕ} (many : xorCost (leafCount D) ≤ A) :
    ∃ gates : List (Placed (a + o + (n + A + 1)) 𝒢.Gate),
      gates.length ≤ D.length * (10 * gateBound (leafCount D)) ∧
      let C : Common.QuantumCircuit 𝒢.Gate := ⟨a, o, _, gates.map .inl⟩
      C.WellFormed ∧ ∀ x y u, D.act (.ket (Sum.elim x (Sum.elim y fun _ => false))) =
        .ket (Sum.elim x (Sum.elim u fun _ => false)) →
        ∀ p, C.block x p (y, fun _ => false) = if p = (u, fun _ => false) then 1 else 0 := by
  let write := W.write (Nat.lt_succ_self _) (Wires.qubit A) (Wires.spare a o n A)
  have inj := Wires.qubit_injective (a := a) (o := o) (n := n) A
  have short γ (hγ : γ ∈ D) : leafCount γ ≤ leafCount D := leafCount_le_of_mem hγ
  have room γ (hγ : γ ∈ D) : Circ.anc [γ] ≤ (Wires.spare a o n A).length := (Circ.anc_le_of_cost
    (List.forall_mem_singleton.2 (γ.cost_le_leafCount.trans ((xorCost_mono (short γ hγ)).trans many)))).trans_eq
      (by simp [Wires.spare])
  have apart : (Wires.spare a o n A).Nodup :=
    (List.nodup_finRange A).map fun _ _ same => Fin.ext (by simpa using congrArg Fin.val same)
  have fresh s : Wires.qubit A s ∉ Wires.spare a o n A := fun mem => by
    obtain ⟨j, -, same⟩ := List.mem_map.1 mem
    have low := (Hole.wires a o n s).2
    have : a + o + n + j = Hole.wires a o n s := congrArg Fin.val same
    omega
  refine ⟨D.flatMap write, GateSet.Wording.length_flatMap_write fun γ hγ => γ.within_leafCount.mono (short γ hγ),
    .of_gates fun g hg q hq => ?_, fun x y u acts p => ?_⟩
  · obtain ⟨γ, hγ, hg⟩ := List.mem_flatMap.1 hg
    have used : q ∈ Set.range g.qubit := have ⟨j, _, same⟩ := hq; ⟨j, same⟩
    obtain last | ⟨_, spare, rfl⟩ | ⟨k | k | k, -, rfl, target⟩ := GateSet.Wording.mem_write (wf γ hγ) inj hg used
    · exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans last.ge
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 spare
      exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
    · exact (reads γ hγ k (target hq)).elim
    · exact Nat.le_add_right ..
    · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · have column := circuitOp_flatMap (f := write)
      (fun γ hγ => GateSet.Wording.circuitOp_write (wf γ hγ) inj apart fresh (room γ hγ))
      (Amp.ket (Sum.elim x (Sum.elim y fun _ => false)))
    have joined := Wires.wordAt_eq_join (𝒢 := 𝒢) n (steps := (D.flatMap write).map .inl) x
    rw [acts, Amp.ket_eq, Amp.ket_eq, funMatrix_mulVec_single, funMatrix_mulVec_single, joined, joined,
      mulVec_single_one] at column
    have gates : (⟨a, o, n + A + 1, (D.flatMap write).map .inl⟩ : Common.QuantumCircuit 𝒢.Gate).gates =
        D.flatMap write :=
      (List.filterMap_map ..).trans (List.filterMap_some ..)
    rw [Common.QuantumCircuit.block, of_apply, gates]
    have apart := join_injective (C := ⟨a, o, n + A + 1, (D.flatMap write).map .inl⟩) x
    refine (congrFun column _).trans ?_
    rw [Pi.single_apply]
    exact if_congr (apart.eq_iff (a := p) (b := (u, fun _ => false))) rfl rfl

/-! ## The four gates -/

section
variable {m : ℕ} {c c' : BinaryTree} {f f' : ℕ}

/-- The wires of the input register, … -/
private def Wires.input (a m : ℕ) : List (Wires a m m) := (List.finRange a).map .inl

/-- … of the register … -/
private def Wires.first (a m : ℕ) : List (Wires a m m) := (List.finRange m).map (.inr ∘ .inl)

/-- … and of a second register. -/
private def Wires.second (a m : ℕ) : List (Wires a m m) := (List.finRange m).map (.inr ∘ .inr)

open Wires

/-- The image is computed into the second register, the argument is erased, and the image is moved back. -/
private def permuting (a m : ℕ) (c c' : BinaryTree) (f f' : ℕ) : Circ (Wires a m m) :=
  [.xor c f (input a m ++ first a m) (second a m), .xor c' f' (input a m ++ second a m) (first a m),
    .xor .id 1 (second a m) (first a m), .xor .id 1 (first a m) (second a m)]

private theorem wf_permuting : (permuting a m c c' f f').WF := by
  have left : (first a m).Nodup := (List.nodup_finRange m).map (Sum.inr_injective.comp Sum.inl_injective)
  have right : (second a m).Nodup := (List.nodup_finRange m).map (Sum.inr_injective.comp Sum.inr_injective)
  simp only [permuting, Circ.wf_cons, Circ.wf_nil, Gate.WF, left, right]
  simp [input, first, second, List.disjoint_left]

private theorem act_permuting {x : Fin a → Bool} {y v : Fin m → Bool}
    (forth : answer c f (.ofFn x ++ .ofFn y) = .ofFn v) (back : answer c' f' (.ofFn x ++ .ofFn v) = .ofFn y) :
    (permuting a m c c' f f').act (.ket (Sum.elim x (Sum.elim y fun _ => false))) =
      .ket (Sum.elim x (Sum.elim v fun _ => false)) := by
  have wf := wf_permuting (a := a) (m := m) (c := c) (c' := c') (f := f) (f' := f')
  simp only [permuting, Circ.wf_cons] at wf
  obtain ⟨compute, erase, copy, clear, -⟩ := wf
  have read (y z : Fin m → Bool) : (input a m).map (Sum.elim x (Sum.elim y z)) = .ofFn x ∧
      (first a m).map (Sum.elim x (Sum.elim y z)) = .ofFn y ∧
      (second a m).map (Sum.elim x (Sum.elim y z)) = .ofFn z := by
    simp [input, first, second, List.ofFn_eq_map, comp_def]
  have same (l : List Bool) : answer .id 1 l = l := Eval.id.answer_eq.trans (BinaryTree.unbits_bits l)
  have onFirst {c f ins y z u} (h : answer c f (List.map (Sum.elim x (Sum.elim y z)) ins) = .ofFn u) :
      Gate.flip c f ins (first a m) (Sum.elim x (Sum.elim y z)) = Sum.elim x (Sum.elim (fun k => y k ^^ u k) z) :=
    Hole.flip_first h
  have onSecond {c f ins y z u} (h : answer c f (List.map (Sum.elim x (Sum.elim y z)) ins) = .ofFn u) :
      Gate.flip c f ins (second a m) (Sum.elim x (Sum.elim y z)) = Sum.elim x (Sum.elim y fun k => z k ^^ u k) :=
    Hole.flip_second h
  simp only [permuting, Circ.act_cons, Circ.act_nil]
  rw [Gate.act_xor_ket compute, onSecond (u := v) (by simpa only [List.map_append, read] using forth)]
  simp only [Bool.false_xor]
  rw [Gate.act_xor_ket erase, onFirst (u := y) (by simpa only [List.map_append, read] using back)]
  simp only [Bool.xor_self]
  rw [Gate.act_xor_ket copy, onFirst (u := v) (by simp only [read, same])]
  simp only [Bool.false_xor]
  rw [Gate.act_xor_ket clear, onSecond (u := v) (by simp only [read, same])]
  simp only [Bool.xor_self]

end

variable {Γ : Ctx} (hΓ : (QCtx.of Γ).Ok) (inp : Poly Γ Γ.inp) {a m : Γ.ι → ℕ} (ha : PolyU Γ a) (hm : PolyU Γ m)
  {X : Γ.ι → Type} {code : ∀ i, X i → Fin (a i) → Bool} (inj : ∀ i, (code i).Injective)
include hΓ inp ha hm inj

/-- A function of the two registers that is computed in polynomial time is the answer of a program. -/
private theorem exists_program {F : ∀ i, X i → (Fin (m i) → Bool) → Fin (m i) → Bool}
    (poly : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, X (φ j)} {y : ∀ j, Fin (m (φ j)) → Bool}, Δ.Le Γ φ →
      (Poly Δ fun j => code _ (x j)) → Poly Δ y → Poly Δ fun j => F _ (x j) (y j)) :
    ∃ (c : Γ.ι → BinaryTree) (f : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧
      ∀ i x y, answer (c i) (f i) (.ofFn (code i x) ++ .ofFn y) = .ofFn (F i x y) := by
  let Read i (l : List Bool) := l.length = a i + m i ∧ ∃ x, code i x = fun t : Fin (a i) => l.getD t false
  have small : Small Γ (fun _ => List Bool) Read :=
    (Small.all_bool.list (ha.un_add hm).bd).mono fun _ _ read => ⟨read.1.le, fun _ _ => trivial⟩
  let Δ := Γ.ext (fun _ => List Bool) Read
  have control : Poly Δ fun p (t : Fin (a p.1)) => p.2.1.getD t false := .lam (.fin ha.weaken) (by poly)
  replace control : Poly Δ fun p => code p.1 p.2.2.2.choose := control.congr fun p => p.2.2.2.choose_spec.symm
  have register : Poly Δ fun p (t : Fin (m p.1)) => (p.2.1.drop (a p.1)).getD t false :=
    .lam (.fin hm.weaken) (by poly)
  obtain ⟨c, f, hc, hf, answers⟩ :=
    Poly.exists_answer_with hΓ inp small (poly Ctx.Le.refl.ext control register).ofFn_fun
  refine ⟨c, f, hc, hf, fun i x y => ?_⟩
  have bits : code i x = fun t : Fin (a i) => (List.ofFn (code i x) ++ List.ofFn y).getD t false :=
    funext fun t => by simp [List.getElem?_append_left]
  have read : Read i (.ofFn (code i x) ++ .ofFn y) := ⟨by simp, x, bits⟩
  refine (answers i _ read _ le_rfl).trans
    (congrArg _ (congrArg₂ (F i) (inj i (read.2.choose_spec.trans bits.symm)) ?_))
  simp

/-- A permutation of the register that is chosen by the input register, and computed and inverted in polynomial time,
is carried out on all strings; the ancillas are returned. -/
theorem exists_permuting {table : BinaryTree} (words : 𝒢.Worded table) {π : ∀ i, X i → Equiv.Perm (Fin (m i) → Bool)}
    (forth : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, X (φ j)} {y : ∀ j, Fin (m (φ j)) → Bool}, Δ.Le Γ φ →
      (Poly Δ fun j => code _ (x j)) → Poly Δ y → Poly Δ fun j => π _ (x j) (y j))
    (back : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, X (φ j)} {y : ∀ j, Fin (m (φ j)) → Bool}, Δ.Le Γ φ →
      (Poly Δ fun j => code _ (x j)) → Poly Δ y → Poly Δ fun j => (π _ (x j)).symm (y j)) :
    ∃ (w : Γ.ι → ℕ) (gates : ∀ i, List (Placed (a i + m i + w i) 𝒢.Gate)), (PBd Γ fun i => w i + (gates i).length) ∧
      ∀ i, let C : Common.QuantumCircuit 𝒢.Gate := ⟨a i, m i, w i, (gates i).map .inl⟩
        C.WellFormed ∧ ∀ x y z y', C.block (code i x) (y, z) (y', fun _ => false) =
          if z = fun _ => false then funMatrix (π i x) y y' else 0 := by
  obtain ⟨W, -⟩ := words
  obtain ⟨c, f, hc, hf, image⟩ := exists_program hΓ inp ha hm inj (F := fun i x => π i x) forth
  obtain ⟨c', f', hc', hf', preimage⟩ := exists_program hΓ inp ha hm inj (F := fun i x => (π i x).symm) back
  have input : Poly Γ fun i => Wires.input (a i) (m i) := .list_map (PolyEnum.fin ha) Poly.var.inl
  have first : Poly Γ fun i => Wires.first (a i) (m i) := .list_map (PolyEnum.fin hm) Poly.var.inl.inr
  have second : Poly Γ fun i => Wires.second (a i) (m i) := .list_map (PolyEnum.fin hm) Poly.var.inr.inr
  have one : PolyU Γ fun _ => 1 := .const (UnaryNumber.mk 1)
  have circuit : Poly Γ fun i => permuting (a i) (m i) (c i) (c' i) (f i) (f' i) :=
    (Poly.gate_xor hc hf (input.list_append first) second).cons
      ((Poly.gate_xor hc' hf' (input.list_append second) first).cons
        ((Poly.gate_xor (.const _) one second first).cons ((Poly.gate_xor (.const _) one first second).cons .nil)))
  have reads i : ∀ γ ∈ permuting (a i) (m i) (c i) (c' i) (f i) (f' i), ∀ k, .inl k ∉ γ.targets := by
    simp [permuting, Gate.targets, Wires.first, Wires.second]
  obtain ⟨A, ancillas, many⟩ : Γ.Bdd fun i A =>
      xorCost (leafCount (permuting (a i) (m i) (c i) (c' i) (f i) (f' i))) ≤ A :=
    ⟨_, circuit.leafCount.xorCost, fun _ => le_rfl⟩
  choose gates few written using fun i => exists_written W wf_permuting (reads i) (many i)
  have four i : (permuting (a i) (m i) (c i) (c' i) (f i) (f' i)).length = 4 := rfl
  simp only [four] at few
  have size := ((hm.bd.add ancillas).add (.const 1)).add
    ((PBd.const 4).mul ((PBd.const 10).mul circuit.leafCount.gateBound))
  refine ⟨fun i => m i + A i + 1, gates, size.of_le fun i => Nat.add_le_add_left (few i) _,
    fun i => ⟨(written i).1, fun x y z y' => ?_⟩⟩
  have undone := (preimage i x (π i x y')).trans (congrArg _ ((π i x).symm_apply_apply y'))
  rw [(written i).2 _ _ _ (act_permuting (image i x y') undone), funMatrix_apply, ← ite_and]
  exact if_congr (Prod.mk_inj.trans and_comm) rfl rfl

end QL
