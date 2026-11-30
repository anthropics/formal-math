/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Device
public import QL.Quantum.Closings.Sent
import QL.Quantum.Built.Applied
import QL.Quantum.Texts.Close.Access
import QL.Given.Programs.Basic
import QL.Quantum.Density.Read
import QL.Ket.Operator.Mirror
import Batteries.Data.BitVec.Lemmas
import Crypto.Probability.Uniform

/-! # Consistency of `Template.WrittenAs`, `PolyOracleProgram.OnCopies` and `sentDisplay`

A template that is written out has no test and no exchange (`Template.WrittenAs.plain`, `length`). If `V` prepares the
advice, copies of `C` on the advice have the outcomes of copies of `V⁻¹ C V` on blank registers. Over a standard set of
gates a purification of the advice is prepared up to any error: the outcomes on the advice of a text that follows a
script for every circuit are limits of outcomes on blank registers. -/

public section

namespace QL.Consistency

open Crypto Quantum Matrix Common QuantumGame Density Ket
open scoped Kronecker

section
variable {Y H A J : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq A] [Fintype J] [DecidableEq J]

/-- An operator on the second factor passes if it passes each block. -/
private theorem mul_one_kronecker {M M' : Matrix (Y × H) (Y × H) ℂ} {P : Matrix H H ℂ}
    (block : ∀ y y', M.submatrix (y, ·) (y', ·) * P = P * M'.submatrix (y, ·) (y', ·)) :
    M * (1 : Matrix Y Y ℂ) ⊗ₖ P = (1 : Matrix Y Y ℂ) ⊗ₖ P * M' := by
  ext ⟨y, h⟩ ⟨y', h'⟩
  simpa [mul_apply, Fintype.sum_prod_type, one_apply] using congrFun₂ (block y y') h h'

/-- A unitary operator on the second factor keeps the weight of each value of the first. -/
private theorem trace_block_conj [DecidableEq H] {P : Matrix H H ℂ} (hP : IsUnitary P) (ρ : Matrix (Y × H) (Y × H) ℂ)
    (y : Y) : (((1 : Matrix Y Y ℂ) ⊗ₖ P * ρ * ((1 : Matrix Y Y ℂ) ⊗ₖ P)ᴴ).submatrix (y, ·) (y, ·)).trace =
      (ρ.submatrix (y, ·) (y, ·)).trace := by
  have block : ((1 : Matrix Y Y ℂ) ⊗ₖ P * ρ * ((1 : Matrix Y Y ℂ) ⊗ₖ P)ᴴ).submatrix (y, ·) (y, ·) =
      P * ρ.submatrix (y, ·) (y, ·) * Pᴴ := by
    ext h h'
    simp [mul_apply, Fintype.sum_prod_type, one_apply, apply_ite star]
  rw [block, trace_mul_cycle, hP, Matrix.one_mul]

/-- An operator on the register `k` alone. -/
private theorem kron_update_one (k : J) (M : Matrix A A ℂ) (u v : J → A) :
    piKron (Function.update 1 k M) u v = if ∀ j ≠ k, u j = v j then M (u k) (v k) else 0 := by
  rw [piKron, of_apply, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k), Function.update_self,
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (by simpa using hj), Pi.one_apply, one_apply]]
  simp [Finset.prod_boole]

private theorem kron_update_mul [Fintype A] (k : J) {M M' V : Matrix A A ℂ} (h : M * V = V * M') :
    piKron (Function.update 1 k M) * piKron (fun _ => V) = piKron (fun _ => V) * piKron (Function.update 1 k M') := by
  rw [← piKron_mul, ← piKron_mul]
  refine congrArg piKron (funext fun j => ?_)
  by_cases e : j = k <;> simp [e, h]

end

variable {G₀ G : Type} [Gates G₀] [Gates G] {T : Template G} {a o w k : ℕ}

/-- The circuit with `a` input, `o` output and `w` other qubits and the steps `l`. -/
abbrev given (l : List (Placed (a + o + w) G₀ ⊕ Fin (a + o + w))) : Common.QuantumCircuit G₀ := ⟨a, o, w, l⟩

/-- The qubits outside the input and the output. -/
abbrev register (a o : ℕ) : Fin w ↪ Fin (a + o + w) := Fin.natAddEmb (a + o)

/-- `V⁻¹ U V`, with `V` on the register. -/
@[expose] def turn (U : Density.StepList (a + o + w) G) (V : Density.StepList w G) : Density.StepList (a + o + w) G :=
  V.map (.along (register a o)) ++ U ++ V.inv.map (.along (register a o))

variable {l l' : List (Placed (a + o + w) G₀ ⊕ Fin (a + o + w))} {V : Matrix (BitVec w) (BitVec w) ℂ}

/-- An operator on the register leaves the inputs and the outputs alone. -/
private theorem onQubits_mul_join (V : Matrix (BitVec w) (BitVec w) ℂ) (x y : List Bool) :
    onQubits V (register a o) * funMatrix ((given l).join x y) = funMatrix ((given l).join x y) * V := by
  rw [funext (join_eq_setBits (given l) x y)]
  exact onQubits_mul_setBits (register a o).injective V _

private theorem controls (wf : (given l).WellFormed) : ∀ g ∈ (given l).gates, ∀ q ∈ target g, a ≤ q :=
  fun g hg => wf.input g (Common.QuantumCircuit.mem_gates.1 hg)

variable [Gates.Matrices G₀] [Gates.Matrices G]

section
variable (hV : IsUnitary V) (turned : circuitOperator (given l').gates =
  (onQubits V (register a o))ᴴ * circuitOperator (given l).gates * onQubits V (register a o))
include hV turned

/-- `V` on all registers passes a gate or a call. -/
private theorem mat_mul_kron (plain : T.Plain) {s} (hs : s ∈ T.steps) :
    s.matrix (given l) * (1 : Matrix _ _ ℂ) ⊗ₖ piKron (fun _ => V) =
      (1 : Matrix _ _ ℂ) ⊗ₖ piKron (fun _ => V) * s.matrix (given l') := by
  have allowed := plain s hs
  refine mul_one_kronecker fun y y' => ?_
  cases s with
  | gate g =>
    have scalar (D : Common.QuantumCircuit G₀) :
        (Template.Step.matrix (r := T.registerCount) D (.gate g)).submatrix (y, ·) (y', ·) = g.operator y y' • 1 := by
      ext
      simp [Template.Step.matrix, one_apply]
    rw [scalar, scalar, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  | call inv ins outs k =>
    let F (y : BitVec T.qubits) := funMatrix ((given l).join (ins.map (y[·])) (outs.map (y[·])))
    let copy (l) := bif inv then (circuitOperator (given (G₀ := G₀) (a := a) (o := o) (w := w) l).gates)ᴴ
      else circuitOperator (given l).gates
    have block (l) : (Template.Step.matrix (G' := G) (given l) (.call inv ins outs k)).submatrix (y, ·) (y', ·) =
        (if ∀ i ∉ outs, y[i] = y'[i] then 1 else 0 : ℂ) • piKron (Function.update 1 k ((F y)ᴴ * copy l * F y')) := by
      ext u v
      simp only [Matrix.smul_apply, kron_update_one, F, mul_funMatrix_apply, conjTranspose_funMatrix_mul, smul_eq_mul,
        boole_mul, ← ite_and]
      rfl
    have left : (F y)ᴴ * onQubits V (register a o) = V * (F y)ᴴ := by
      simpa only [conjTranspose_mul, onQubits_conjTranspose, conjTranspose_conjTranspose] using
        congrArg conjTranspose (onQubits_mul_join (l := l) Vᴴ (ins.map (y[·])) (outs.map (y[·])))
    have cancel : onQubits V (register a o) * (onQubits V (register a o))ᴴ = 1 :=
      mul_eq_one_comm.1 (onQubits_unitary (register a o).injective hV)
    have copied : copy l' = (onQubits V (register a o))ᴴ * copy l * onQubits V (register a o) := by
      cases inv <;> simp [copy, turned, Matrix.mul_assoc]
    rw [block, block, smul_mul_assoc, mul_smul_comm, kron_update_mul]
    calc (F y)ᴴ * copy l * F y' * V
        = (F y)ᴴ * (onQubits V (register a o) * (onQubits V (register a o))ᴴ) * copy l *
            (onQubits V (register a o) * F y') := by rw [cancel, Matrix.mul_one, onQubits_mul_join, ← Matrix.mul_assoc]
      _ = V * ((F y)ᴴ * copy l' * F y') := by simp only [copied, ← Matrix.mul_assoc, left]
  | _ => exact allowed.elim

private theorem probM_turned (plain : T.Plain) (σ : (given l').State) (τ : (given l).State)
    (prepared : τ.1 = V * σ.1 * Vᴴ) (y : BitVec T.qubits) :
    T.probWithState (given l) τ y = T.probWithState (given l') σ y := by
  let P := (1 : Matrix (BitVec T.qubits) (BitVec T.qubits) ℂ) ⊗ₖ piKron fun _ : Fin T.registerCount => V
  have start (σ : Crypto.QState w) : (of fun p q : BitVec T.qubits × (Fin T.registerCount → BitVec w) =>
      if p.1 = 0 ∧ q.1 = 0 then ∏ k, σ (p.2 k) (q.2 k) else 0) = single 0 0 (1 : ℂ) ⊗ₖ piKron fun _ => σ := by
    ext p q
    exact (if_congr (and_congr eq_comm eq_comm) rfl rfl).trans (boole_mul ..).symm
  have first : single 0 0 (1 : ℂ) ⊗ₖ piKron (fun _ => τ.1) = P * single 0 0 (1 : ℂ) ⊗ₖ piKron (fun _ => σ.1) * Pᴴ := by
    have adjoint : (piKron fun _ : Fin T.registerCount => V)ᴴ = piKron fun _ => Vᴴ := by
      ext
      simp [piKron]
    simp only [P, conjTranspose_kronecker, ← mul_kronecker_mul, adjoint, ← piKron_mul, prepared,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  have steps (S : List (Template.Step T.qubits T.registerCount G)) (sub : S ⊆ T.steps) (ρ) :
      S.foldl (fun ρ s => s.matrix (given l) * ρ * (s.matrix (given l))ᴴ) (P * ρ * Pᴴ) =
        P * S.foldl (fun ρ s => s.matrix (given l') * ρ * (s.matrix (given l'))ᴴ) ρ * Pᴴ := by
    induction S generalizing ρ with
    | nil => rfl
    | cons s S ih =>
      have pass : s.matrix (given l) * P = P * s.matrix (given l') := mat_mul_kron hV turned plain (sub (.head _))
      rw [List.foldl_cons, List.foldl_cons, ← ih fun _ hs => sub (.tail _ hs)]
      congr 1
      calc _ = s.matrix (given l) * P * ρ * (s.matrix (given l) * P)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by simp only [pass, conjTranspose_mul, Matrix.mul_assoc]
  rw [Template.probWithState, Template.probWithState, start, start, first, steps _ (List.Subset.refl _),
    ← Complex.re_sum, ← Complex.re_sum]
  exact congrArg _ (trace_block_conj (isUnitary_piKron fun _ => hV) _ y)

end

private theorem circuitOp_turn {U : Density.StepList (a + o + w) G} {V : Density.StepList w G}
    (hl : (given l).SpeltAs U) (hl' : (given l').SpeltAs (turn U V)) : circuitOperator (given l').gates =
      (onQubits V.matrix (register a o))ᴴ * circuitOperator (given l).gates * onQubits V.matrix (register a o) := by
  rw [← hl.matrix, ← hl'.matrix, turn, Density.StepList.matrix_append, Density.StepList.matrix_append,
      Density.StepList.matrix_along,
    Density.StepList.matrix_along, Density.StepList.matrix_inv, onQubits_conjTranspose, Matrix.mul_assoc]

/-- If `V⁻¹ C V` is a circuit, then its copies on `σ` (say, on blank registers) have the outcomes of the copies of `C`
on the state that `V` prepares from `σ`. -/
theorem prob_turn [Gates.Lawful G₀] [Gates.Lawful G] {U : Density.StepList (a + o + w) G} {V : Density.StepList w G}
    (pure : ∀ s ∈ V, s.Pure) (hl : (given l).SpeltAs U) (hl' : (given l').SpeltAs (turn U V)) (wf : T.WellFormed a o)
    {R R' : Routine w G} (h : T.WrittenAs U R) (h' : T.WrittenAs (turn U V) R') {σ : Crypto.QState w}
    (hσ : IsState σ) (y : BitVec T.qubits) :
    R.prob (V.act σ) (· = .ofFn fun i : Fin T.qubits => y[i]) = R'.prob σ (· = .ofFn fun i : Fin T.qubits => y[i]) := by
  have prepared : IsState (V.act σ) := ⟨(V.act_pos hσ.1).1, (V.act_pos hσ.1).2.trans hσ.2⟩
  rw [h.prob hl wf prepared le_rfl, h'.prob hl' wf hσ le_rfl, (given l).padded_self ⟨_, prepared⟩,
    (given l').padded_self ⟨σ, hσ⟩]
  exact probM_turned V.isUnitary (circuitOp_turn hl hl') h.plain _ _ (Density.StepList.act_eq_conj pure σ) y

/-- Gates that use the input register only as a control form a given circuit. -/
private theorem speltAs_gates {S : List (Placed (a + o + w) G₀)} {U : Density.StepList (a + o + w) G}
    (input : ∀ g ∈ S, ∀ q ∈ target g, a ≤ q) (pure : ∀ s ∈ U, s.Pure) (matrix : U.matrix = circuitOperator S) :
    (given (S.map .inl)).SpeltAs U where
  wf := .of_gates input
  pure := pure
  matrix := by simpa [Common.QuantumCircuit.gates, List.filterMap_map, Function.comp_def] using matrix

/-- `V⁻¹ C V` is a circuit if the inverse of `V` is a word in the gates. -/
theorem exists_speltAs_turn {l : List (Placed (a + o + w) G ⊕ Fin (a + o + w))} {U : Density.StepList (a + o + w) G}
    (hl : (given l).SpeltAs U) {V V' : List (Placed w G)} (inverse : circuitOperator V' = (circuitOperator V)ᴴ) :
    ∃ l' : List (Placed _ G ⊕ _), (given l').SpeltAs (turn U (V.map .gate)) := by
  let moved (V : List (Placed w G)) := V.map (·.move (register a o).injective)
  have op (V) : circuitOperator (moved V) = onQubits (circuitOperator V) (register a o) := circuitOp_move ..
  have high (V) : ∀ g ∈ moved V, ∀ q ∈ target g, a ≤ q := List.forall_mem_map.2 fun g _ q ⟨j, _, e⟩ =>
    e ▸ (Nat.le_add_right a o).trans (Nat.le_add_right ..)
  have pure {n} (V : List (Placed n G)) : ∀ s ∈ V.map Density.Step.gate, s.Pure :=
    List.forall_mem_map.2 fun _ _ => trivial
  refine ⟨_, speltAs_gates (S := moved V ++ (given l).gates ++ moved V') ?_ ?_ ?_⟩
  · exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨high V, controls hl.wf⟩, high V'⟩
  · exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨Density.StepList.pure_along (pure V) _, hl.pure⟩,
      Density.StepList.pure_along (Density.StepList.pure_inv (pure V)) _⟩
  · simp only [turn, Density.StepList.matrix_append, Density.StepList.matrix_along, Density.StepList.matrix_inv,
      Density.StepList.matrix_gates, circuitOp_append, op, inverse, hl.matrix]

/-! ## Mixed advice -/

section
variable {s : ℕ}

/-- The qubits among those of a circuit whose registers have `s` further qubits. -/
abbrev narrow (a o s : ℕ) : Fin (a + o + w) ↪ Fin (a + o + (s + w)) := Fin.castLEEmb (by omega)

variable (s) in
/-- The circuit with `s` further qubits, on which no gate acts. -/
@[expose] def widen (U : Density.StepList (a + o + w) G) : Density.StepList (a + o + (s + w)) G :=
  U.map (.along (narrow a o s))

/-- The vector `φ` is a purification of `σ`: the state of its low qubits is `σ`. -/
@[expose] def IsPurification (φ : BitVec (s + w) → ℂ) (σ : Crypto.QState w) : Prop :=
  σ = mixed fun (κ : BitVec s) u => φ (κ ++ u)

/-- A given circuit with further qubits is a given circuit. -/
theorem exists_speltAs_widen {U : Density.StepList (a + o + w) G} (hl : (given l).SpeltAs U) :
    ∃ l' : List (Placed _ G₀ ⊕ _), (given l').SpeltAs (widen s U) := by
  refine ⟨_, speltAs_gates (S := (given l).gates.map (·.move (narrow a o s).injective)) ?_
    (Density.StepList.pure_along hl.pure _) ?_⟩
  · exact List.forall_mem_map.2 fun g hg _ ⟨j, hj, e⟩ => e ▸ controls hl.wf g hg _ ⟨j, hj, rfl⟩
  · rw [widen, Density.StepList.matrix_along, hl.matrix, circuitOp_move]

private theorem sum_append {M : Type} [AddCommMonoid M] {r : ℕ} (f : (Fin r → BitVec (s + w)) → M) :
    ∑ v, f v = ∑ κ : Fin r → BitVec s, ∑ u : Fin r → BitVec w, f fun j => κ j ++ u j := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => BitVec s) fun _ => BitVec w).symm.trans
    (.piCongrRight fun _ => appendEquiv s w (Nat.add_comm ..))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun u _ =>
    congrArg f (funext fun j => appendEquiv_apply (Nat.add_comm ..) (κ j, u j))

variable {l' : List (Placed (a + o + (s + w)) G₀ ⊕ Fin (a + o + (s + w)))}

omit [Gates.Matrices G₀] in
private theorem onQubits_narrow (W : Matrix _ _ ℂ) (x y x' y' : List Bool) (κ κ' : BitVec s) (u u' : BitVec w) :
    onQubits W (narrow a o s) ((given l').join x y (κ ++ u)) ((given l').join x' y' (κ' ++ u')) =
      if κ = κ' then W ((given l).join x y u) ((given l).join x' y' u') else 0 := by
  have low (x y) (κ : BitVec s) (u) : pick (narrow a o s) ((given l').join x y (κ ++ u)) = (given l).join x y u := by
    ext i hi
    rw [getElem_pick', Common.QuantumCircuit.join, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE,
      BitVec.getElem_ofFnLE]
    simp [BitVec.getLsbD_append]
    grind
  have high (x y) (κ : BitVec s) (u : BitVec w) {i} (hi : i < a + o + (s + w)) (le : a + o + w ≤ i) :
      ((given l').join x y (κ ++ u))[i] = κ.getLsbD (i - (a + o + w)) := by
    simp [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, BitVec.getLsbD_append, show ¬i < a by omega,
      show ¬i < a + o by omega, show ¬i - (a + o) < w by omega, Nat.sub_sub]
  rw [onQubits, of_apply, low, low]
  refine if_congr ⟨fun h => BitVec.eq_of_getLsbD_eq fun i hi => ?_, fun e i hi => ?_⟩ rfl rfl
  · simpa [high] using h ⟨a + o + w + i, by omega⟩ fun j e => by
      have place := congrArg Fin.val e
      simp at place
      omega
  · have le : a + o + w ≤ i := not_lt.1 fun lt => hi ⟨i, lt⟩ rfl
    simp [high _ _ _ _ i.2 le, e]

/-- The steps of a plain template do not act on the further qubits. -/
private theorem mulVec_append
    (wide : circuitOperator (given l').gates = onQubits (circuitOperator (given l).gates) (narrow a o s))
    (plain : T.Plain) {t} (ht : t ∈ T.steps) (ψ) (κ : Fin T.registerCount → BitVec s) :
    (fun p : BitVec T.qubits × (Fin T.registerCount → BitVec w) =>
      (t.matrix (given l') *ᵥ ψ) (p.1, fun j => κ j ++ p.2 j)) =
      t.matrix (given l) *ᵥ fun p => ψ (p.1, fun j => κ j ++ p.2 j) := by
  have append {κ κ' : BitVec s} {u u' : BitVec w} : κ ++ u = κ' ++ u' ↔ κ = κ' ∧ u = u' :=
    ⟨append_inj, fun e => e.1 ▸ e.2 ▸ rfl⟩
  have entry (y y' u u' κ') : t.matrix (given l') (y, fun j => κ j ++ u j) (y', fun j => κ' j ++ u' j) =
      if κ = κ' then t.matrix (given l) (y, u) (y', u') else 0 := by
    have allowed := plain t ht
    cases t with
    | gate g =>
      simp [Template.Step.matrix, funext_iff, append, forall_and, ite_and]
    | call inv ins outs k =>
      have copy : (bif inv then (circuitOperator (given l').gates)ᴴ else circuitOperator (given l').gates) =
          onQubits (bif inv then (circuitOperator (given l).gates)ᴴ else circuitOperator (given l).gates)
            (narrow a o s) := by
        cases inv <;> simp [wide, onQubits_conjTranspose]
      simp only [Template.Step.matrix, of_apply, copy, onQubits_narrow (l := l), append, ← ite_and]
      refine if_congr ?_ rfl rfl
      grind
    | _ => exact allowed.elim
  funext p
  simp [mulVec, dotProduct, Fintype.sum_prod_type, sum_append, entry]

/-- A plain template has the same outcomes on copies of a state and on copies of a purification. -/
theorem probM_eq_prob_of_isPurification
    (wide : circuitOperator (given l').gates = onQubits (circuitOperator (given l).gates) (narrow a o s))
    (plain : T.Plain) {σ : (given l).State} {φ : (given l').Advice} (h : IsPurification φ.1 σ.1) (y : BitVec T.qubits) :
    T.probWithState (given l) σ y = T.probFrom (given l') φ y := by
  have steps (S : List (Template.Step T.qubits T.registerCount G)) (sub : S ⊆ T.steps)
      (ψ) (κ : Fin T.registerCount → BitVec s) :
      (fun p : BitVec T.qubits × (Fin T.registerCount → BitVec w) =>
        S.foldl (fun ψ t => t.matrix (given l') *ᵥ ψ) ψ (p.1, fun j => κ j ++ p.2 j)) =
      S.foldl (fun ψ t => t.matrix (given l) *ᵥ ψ) fun p => ψ (p.1, fun j => κ j ++ p.2 j) := by
    induction S generalizing ψ with
    | nil => rfl
    | cons t S ih =>
      rw [List.foldl_cons, List.foldl_cons, ih fun _ ht => sub (.tail _ ht), mulVec_append wide plain (sub (.head _))]
  rw [Common.QuantumCircuit.template_probM_eq h, Template.probFrom, sum_append]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun u _ => congrArg (‖·‖ ^ 2) (.symm ?_)
  exact congrFun (steps _ (List.Subset.refl _) (fun p => if p.1 = 0 then ∏ k, φ.1 (p.2 k) else 0) κ) (y, u)

end

/-! ## The limit -/

section
variable {s : ℕ} {δ : ℝ}

/-- The outcomes of a plain template depend continuously on the advice. -/
theorem tv_le_of_mem_spec [Gates.Lawful G] [Gates.Lawful G₀] {C : Common.QuantumCircuit G₀} (hC : C.WellFormed)
    (wf : T.WellFormed C.inputQubits C.outputQubits) (plain : T.Plain) {φ ψ : C.Advice} {μ ν}
    (hμ : μ ∈ C.specFrom φ G T) (hν : ν ∈ C.specFrom ψ G T) :
    μ.totalVariation ν ≤ T.registerCount * knorm (φ.1 - ψ.1) := by
  obtain ⟨W, unitary, run⟩ :
      ∃ W : Matrix _ _ ℂ, IsUnitary W ∧ ∀ χ, T.steps.foldl (fun χ t => t.matrix C *ᵥ χ) χ = W *ᵥ χ :=
    ⟨_, .wordProd fun _ => plain.isUnitary hC wf, foldl_mulVec _ _⟩
  let start (φ : C.Advice) := tensorOfTwo (ket (0 : BitVec T.qubits))
    (tensorOfFamily fun _ : Fin T.registerCount => φ.1)
  have unit (φ) : nsq (W *ᵥ start φ) = 1 := by
    simp [start, nsq_mulVec_of_isometry _ unitary, show nsq φ.1 = 1 from φ.2]
  have law {φ μ} (hμ : μ ∈ C.specFrom φ G T) :
      μ = ((born (W *ᵥ start φ)).map Prod.fst).map fun y => some (.ofFn fun i : Fin T.qubits => y[i]) := by
    refine PMF.eq_map_of_apply_eq (fun y y' e => ?_) fun y => (hμ wf y).trans ?_
    · exact bitList_injective (Option.some.inj e)
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ y)]
    refine congrArg _ (.trans ?_ (real_map_born_fst (unit φ) Function.injective_id y).symm)
    rw [← run]
    refine Finset.sum_congr rfl fun u _ => congrArg (‖·‖ ^ 2)
      (congrFun (congrArg (List.foldl _ · _) (funext fun p => ?_)) _)
    simp [start, tensorOfTwo, tensorOfFamily, Pi.single_apply]
  calc _ ≤ knorm (W *ᵥ start φ - W *ᵥ start ψ) := by
        rw [law hμ, law hν]
        exact (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (tv_born_le (unit φ) (unit ψ)))
    _ = knorm (tensorOfFamily (fun _ : Fin T.registerCount => φ.1) - tensorOfFamily fun _ => ψ.1) := by
        rw [← mulVec_sub, knorm_mulVec_of_isometry _ unitary, knorm_tensorOfTwo_ket_sub]
    _ ≤ _ := by simpa using knorm_tensorOfFamily_sub_le (J := Fin T.registerCount) (fun _ => φ.2.le) fun _ => ψ.2.le

private theorem IsPurification.nsq_eq {φ : BitVec (s + w) → ℂ} {σ : Crypto.QState w} (h : IsPurification φ σ)
    (hσ : IsState σ) : nsq φ = 1 := by
  have parts : ∑ κ : BitVec s, nsq (fun u : BitVec w => φ (κ ++ u)) = 1 := mod_cast trace_mixed.symm.trans (h ▸ hσ.2)
  rw [← parts, nsq, ← (appendEquiv s w (Nat.add_comm ..)).sum_comp, Fintype.sum_prod_type]
  simp only [appendEquiv_apply, BitVec.cast_eq, nsq]

/-- On blank registers, the copies of `C` give to a plain template the outcomes that `L` allows, up to `δ` for each
register. -/
@[expose] def Imitates (C : Common.QuantumCircuit G₀) (L : OracleClass (Template G) fun _ => List Bool)
    (δ : ℝ) : Prop :=
  ∀ T : Template G, T.WellFormed C.inputQubits C.outputQubits → T.Plain → ∀ μ ∈ L T, ∀ ν ∈ C.spec G T,
    μ.totalVariation ν ≤ T.registerCount * δ

/-- If `V` prepares a purification of the advice up to `δ`, then `V⁻¹ C V` imitates `C` with the advice. -/
theorem imitates_turn [Gates.Lawful G] [Gates.Lawful G₀] {U : Density.StepList (a + o + w) G}
    {V : Density.StepList (s + w) G} {l' : List (Placed _ G₀ ⊕ _)} (hl : (given l).SpeltAs U)
    (hl' : (given l').SpeltAs (turn (widen s U) V)) {σ : (given l).State} {φ : BitVec (s + w) → ℂ}
    (purifies : IsPurification φ σ.1) (near : knorm (φ - V.matrix *ᵥ ket 0) ≤ δ) :
    Imitates (given l') ((given l).specWithState σ G) δ := by
  intro T wf plain μ hμ ν hν
  obtain ⟨lw, wide⟩ := exists_speltAs_widen (s := s) hl
  let advice : (given lw).Advice := ⟨φ, purifies.nsq_eq σ.2⟩
  let prepared : (given lw).Advice := ⟨V.matrix *ᵥ ket 0, (nsq_mulVec_of_isometry _ V.isUnitary _).trans (nsq_ket _)⟩
  have purified (y) : T.probWithState (given l) σ y = T.probFrom (given lw) advice y := by
    refine probM_eq_prob_of_isPurification ?_ plain purifies y
    rw [← wide.matrix, ← hl.matrix, widen, Density.StepList.matrix_along]
  have turned (y) : T.prob (given l') y = T.probFrom (given lw) prepared y := by
    rw [← Template.probFrom_blank, ← Common.QuantumCircuit.template_probM_state,
      ← Common.QuantumCircuit.template_probM_state]
    refine (probM_turned V.isUnitary (circuitOp_turn wide hl') plain _ _ ?_ y).symm
    exact .symm ((congrArg (· * _) (mul_vecMulVec ..)).trans ((vecMulVec_mul ..).trans (by rw [← star_mulVec]; rfl)))
  exact (tv_le_of_mem_spec wide.wf wf plain (fun _ y => (hμ wf y).trans (congrArg _ (purified y)))
    fun _ y => (hν wf y).trans (congrArg _ (turned y))).trans (by gcongr)

/-- A text whose templates have at most `Q` registers in all, on average, has the same output law up to `Q δ`. -/
theorem Imitates.tv_le [Enc G] {C : Common.QuantumCircuit G₀} {L : OracleClass (Template G) fun _ => List Bool}
    (h : Imitates C L δ) (hδ : 0 ≤ δ) {β : Type} {τ : Alg (Ask (Template G) fun _ => List Bool) β} {bd : _ → ℕ}
    {𝒪 𝒪' : RandomFunction (Template G) fun _ => List Bool}
    (advised : ∀ T, τ.Asked (askLaws bd 𝒪.spec).ans (.inr T) → T.WellFormed C.inputQubits C.outputQubits ∧ T.Plain ∧
      𝒪 T ∈ L T) (blank : ∀ T, 𝒪' T ∈ C.spec G T) {Q : ℕ}
    (registers : τ.wp ((askLaws bd 𝒪.spec).fn (Sum.elim 0 fun T => T.registerCount)) 0 0 ≤ Q) {μ ν : PMF β}
    (hμ : τ.Dist (askLaws bd 𝒪.spec) μ) (hν : τ.Dist (askLaws bd 𝒪'.spec) ν) : μ.totalVariation ν ≤ Q * δ := by
  have near : τ.NearLaws (askLaws bd 𝒪.spec) (askLaws bd 𝒪'.spec) (Sum.elim 0 fun T => T.registerCount * δ) := by
    rintro (n | T) asked
    · exact fun μ hμ => ⟨μ, hμ, (PMF.tv_self _).le⟩
    · rintro _ ⟨_, rfl, rfl⟩
      obtain ⟨wf, plain, law⟩ := advised T asked
      exact ⟨_, ⟨_, rfl, rfl⟩, (PMF.tv_map_le ..).trans (h T wf plain _ law _ (blank T))⟩
  refine PMF.tv_le_of_pr _ _ fun A => ?_
  have close := near.prob_le_mul (P := (· ∈ A)) (e := δ) (by rintro (n | T) <;> simp [ENNReal.ofReal_mul]) registers
  rwa [hμ.prob, hν.prob, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul Q.cast_nonneg,
    ← ENNReal.ofReal_add (PMF.pr_nonneg ..) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (PMF.pr_nonneg ..) (by positivity))] at close

end

section
variable {𝒢 : GateSet}

/-- Over a standard set of gates, a purification of a state can be prepared up to any error. -/
theorem exists_prepares (standard : 𝒢.Standard) {σ : Crypto.QState w} (hσ : IsState σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : ℕ) (φ : BitVec (s + w) → ℂ) (V : List (Placed (s + w) 𝒢.Gate)),
      IsPurification φ σ ∧ knorm (φ - circuitOperator V *ᵥ ket 0) ≤ δ := by
  obtain ⟨n, universal⟩ := standard.exists_universalOn
  obtain ⟨χ, rfl⟩ := exists_mixed hσ.1
  let F := funMatrix (BitVec.setWidth (w := w) (n + w))
  let ψ (v : BitVec (n + w + w)) := (F * of χ) (v.extractLsb' w _) (v.setWidth w)
  have part (κ : BitVec (n + w)) (u : BitVec w) : ψ (κ ++ u) = (F * of χ) κ u := by
    simp [ψ, extractLsb'_append_high, BitVec.setWidth_append]
  have purifies {z : ℂ} (hz : ‖z‖ = 1) : IsPurification (z • ψ) (mixed χ) := by
    have gram : (F * of χ)ᴴ * (F * of χ) = (of χ)ᴴ * of χ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ,
        funMatrix_isometry (setWidth_injective (Nat.le_add_left ..)), Matrix.one_mul]
    have phase (x y : ℂ) : z * x * star (z * y) = star y * x := by
      rw [star_mul', mul_mul_mul_comm, Complex.star_def, Complex.mul_conj', hz, mul_comm x]
      simp
    ext u v
    calc mixed χ u v = ((of χ)ᴴ * of χ) v u := by simp [mixed, mul_apply, mul_comm]
      _ = ∑ κ, star ((F * of χ) κ v) * (F * of χ) κ u := gram ▸ mul_apply
      _ = _ := by simp only [mixed, of_apply, Pi.smul_apply, smul_eq_mul, phase, part]
  obtain ⟨W, unitary, column⟩ := exists_unitary_mulVec_ket (ω := ψ) (by simpa using (purifies norm_one).nsq_eq hσ) 0
  obtain ⟨V, z, hz, near⟩ := universal (n + w + w) (by omega) W (mem_unitaryGroup_iff'.2 unitary)
    (δ / √(2 ^ (n + w + w))) (by positivity)
  refine ⟨_, _, V, purifies (z := star z) (by simpa), Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩⟩
  have entry (v) : ‖(star z • ψ - circuitOperator V *ᵥ ket 0) v‖ ≤ δ / √(2 ^ (n + w + w)) := by
    have phase : (star z • ψ - circuitOperator V *ᵥ ket 0) v = star z * (W v 0 - z * circuitOperator V v 0) := by
      simp [← column, mul_sub, ← mul_assoc, Complex.conj_mul', hz]
    rw [phase, norm_mul, norm_star, hz, one_mul]
    exact near v 0
  calc _ ≤ ∑ _ : BitVec (n + w + w), (δ / √(2 ^ (n + w + w))) ^ 2 :=
        Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (entry v) 2
    _ = δ ^ 2 := by simp [div_pow]; field_simp

/-- A circuit whose gates belong to the set is a circuit over the set. -/
private theorem exists_speltAs [Gates.Lawful G₀] (has : ∀ g : G₀, 𝒢.Has (Gates.Matrices.mat g))
    {U : Density.StepList (a + o + w) G} (hl : (given l).SpeltAs U) :
    ∃ l' : List (Placed _ 𝒢.Gate ⊕ _), (given l').SpeltAs U := by
  have gate (p : Placed (a + o + w) G₀) : ∃ p' : Placed _ 𝒢.Gate, p'.operator = p.operator ∧ target p' ⊆ target p := by
    obtain ⟨g, e, same⟩ := has p.gate
    refine ⟨⟨g, p.qubit ∘ Fin.cast e, p.distinct.comp (Fin.cast_injective e)⟩, ?_, ?_⟩
    · have recast {k} {W : Matrix _ _ ℂ} (e : 𝒢.arity g = k) (same : ∀ x y, 𝒢.mat g x y = W (x.cast e) (y.cast e))
          (q : Fin k → Fin (a + o + w)) : onQubits (𝒢.mat g) (q ∘ Fin.cast e) = onQubits W q := by
        subst e
        exact congrArg (onQubits · q) (Matrix.ext same)
      exact recast e same _
    · classical
      rintro _ ⟨j, changes, rfl⟩
      refine ⟨j.cast e, Bool.eq_false_iff.2 fun control => of_decide_eq_false changes fun x y ne => ?_, rfl⟩
      simpa using Gates.Lawful.keeps p.gate _ _ _ control ((same x y).symm.trans_ne ne)
  choose over op inside using gate
  refine ⟨_, speltAs_gates (S := (given l).gates.map over) ?_ hl.pure (hl.matrix.trans ?_)⟩
  · exact List.forall_mem_map.2 fun g hg q hq => controls hl.wf g hg q (inside g hq)
  · induction (given l).gates <;> simp [circuitOperator, *]

/-- CONSISTENCY of the clauses "for every circuit", over a standard set of gates. The outcomes of plain templates with
copies of `C` and of the advice `σ` are limits of outcomes on blank registers, with circuits that have the property. -/
theorem limit_of_forall (standard : 𝒢.Standard) {follows : Common.QuantumCircuit 𝒢.Gate → Prop}
    {C : Common.QuantumCircuit 𝒢.Gate} (wf : C.WellFormed) (σ : C.State)
    (all : ∀ D : Common.QuantumCircuit 𝒢.Gate, D.WellFormed → D.inputQubits = C.inputQubits →
      D.outputQubits = C.outputQubits → follows D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Common.QuantumCircuit 𝒢.Gate, D.WellFormed ∧ D.inputQubits = C.inputQubits ∧ D.outputQubits = C.outputQubits ∧
      follows D ∧ Imitates D (C.specWithState σ 𝒢.Gate) δ := by
  obtain ⟨s, φ, V, purifies, near⟩ := exists_prepares standard σ.2 hδ
  obtain ⟨_, -, inverse⟩ := Common.QuantumCircuit.exists_inverse_gates standard.inverse V
  obtain ⟨l₁, wide⟩ := exists_speltAs_widen (s := s) wf.speltAs
  obtain ⟨l₂, turned⟩ := exists_speltAs_turn wide inverse
  exact ⟨given l₂, turned.wf, rfl, rfl, all _ turned.wf rfl rfl,
    imitates_turn wf.speltAs turned purifies (Density.StepList.matrix_gates V ▸ near)⟩

/-- CONSISTENCY of `PolyOracleProgram.OnCopies`, the same for templates that are written out (the gates of `l` are gates
of the set or their inverses: `Has.gate`, `has_signed`). -/
theorem limit_of_onCopies (standard : 𝒢.Standard) [Gates.Lawful G₀] (has : ∀ g : G₀, 𝒢.Has (Gates.Matrices.mat g))
    {U : Density.StepList (a + o + w) 𝒢.Gate} (hl : (given l).SpeltAs U) {α β : Type} [Enc α] [Enc β]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {follows : Alg _ (Option β) → Common.QuantumCircuit 𝒢.Gate → Prop}
    (h : P.OnCopies k U u x follows) (le : k ≤ w) {σ : Crypto.QState k} (hσ : IsState σ) :
    ∃ τ, (P.Behaves u x (fun _ => ⊤) fun W => τ.Shown (copiesDisplay k U W)) ∧ ∀ δ > (0 : ℝ),
      ∃ D : Common.QuantumCircuit 𝒢.Gate, D.WellFormed ∧ D.inputQubits = a ∧ D.outputQubits = o ∧ follows τ D ∧
        Imitates D (fun T => laboratory σ 𝒢.Gate '' {R | T.WrittenAs U R}) δ := by
  obtain ⟨τ, all, behaves⟩ := h
  refine ⟨τ, behaves, fun δ hδ => ?_⟩
  obtain ⟨l', over⟩ := exists_speltAs has hl
  obtain ⟨D, wf, input, output, followed, imitates⟩ :=
    limit_of_forall standard over.wf ((given l').padded hσ le) all hδ
  refine ⟨D, wf, input, output, followed, fun T fits plain μ ⟨R, written, law⟩ => imitates T fits plain μ ?_⟩
  exact fun fits => law ▸ Template.WrittenAs.law_mem over fits written hσ le fits

protected theorem Has.gate (g : 𝒢.Gate) : 𝒢.Has (Gates.Matrices.mat g) := ⟨g, rfl, fun _ _ => rfl⟩

theorem has_signed (standard : 𝒢.Standard) : ∀ g : Gates.Signed 𝒢.Gate, 𝒢.Has (Gates.Matrices.mat g)
  | (g, false) => Has.gate g
  | (g, true) => standard.inverse g

end

/-! ## A run on copies is a run of the text that generates the templates -/

open Alg Filter

/-- An execution that is seen in another way for all large `W`, call by call and record by record. -/
private theorem shown_eventually {S : Interface} {E α : Type} {E' : ℕ → Type} {D : Display S E}
    {D' : ∀ W, Display S (E' W)} {R : ∀ W, E' W → E → Prop}
    (calls : ∀ q l a, D.call q l (some a) → ∀ᶠ W in atTop, ∃ l', (D' W).call q l' (some a) ∧ l'.Forall₂ (R W) l)
    (notes : ∀ v l, D.note v l (some ()) → ∀ W, ∃ l', (D' W).note v l' (some ()) ∧ l'.Forall₂ (R W) l)
    {t : Alg S α} {l a} (run : t.Shown D l (some a)) :
    ∀ᶠ W in atTop, ∃ l', t.Shown (D' W) l' (some a) ∧ l'.Forall₂ (R W) l := by
  induction run using Shown.induction with
  | pure => exact .of_forall fun _ => ⟨[], shown_pure.2 ⟨rfl, rfl⟩, .nil⟩
  | ask call => exact calls _ _ _ call
  | note noted => exact .of_forall (notes _ _ noted)
  | bind _ _ first rest =>
    filter_upwards [first, rest] with W ⟨_, first, related⟩ ⟨_, rest, related'⟩
    exact ⟨_, first.bind rest, List.rel_append related related'⟩
  | last _ one => exact one.mono fun _ h => h.imp fun _ h => ⟨h.1.last, h.2⟩
  | more _ _ one rest =>
    filter_upwards [one, rest] with W ⟨_, first, related⟩ ⟨_, rest, related'⟩
    exact ⟨_, first.more rest, List.rel_append related related'⟩

variable {G : Type} [Gates G] [Enc G] {k : ℕ} (written : Template G → Density.Routine k G → Prop) {W W' : ℕ}

/-- The same event on words of another length, except that the query for a template stands for the query for this
template written out; the answers agree. -/
@[expose] def Unwritten : Event (oracleAndCoin W') → Event (oracleAndCoin W) → Prop
  | .note x, .note y => x = y
  | .act x, .act y => x = y
  | .call ⟨none, _, x⟩, .call ⟨none, _, y⟩ => x = y
  | .call ⟨some none, q', r'⟩, .call ⟨some none, q, r⟩ => ∃ (T : Template G) (R : Density.Routine k G), IsQuery q' T ∧
      IsQuery q R ∧ written T R ∧ ∀ y : List Bool, (enc y).size ≤ T.qubits * 2 + 1 → (Holds r' y ↔ Holds r y)
  | _, _ => False

/-- Idle events are idle for words of any length. -/
private theorem exists_idle {l : List (Sight (oracleAndCoin W))} (idle : Idle l) :
    ∃ l' : List (Sight (oracleAndCoin W')), Idle l' ∧ l'.Forall₂ (fun e' e => Unwritten written e'.1 e.1) l := by
  induction l with
  | nil => exact ⟨[], nofun, .nil⟩
  | cons e l ih =>
    obtain ⟨l', idle', same⟩ := ih fun x hx => idle x (.tail _ hx)
    obtain ⟨top, n, act | act⟩ := idle e (.head _)
    · exact ⟨(.act (.fresh top n), ∅) :: l', List.forall_mem_cons.2 ⟨⟨top, n, .inl rfl⟩, idle'⟩, .cons (act ▸ rfl) same⟩
    · exact ⟨(.act (.free n), ∅) :: l', List.forall_mem_cons.2 ⟨⟨top, n, .inr rfl⟩, idle'⟩, .cons (act ▸ rfl) same⟩

/-- The events `f x`, on words of another length. -/
private theorem exists_events {X : Type} {f : X → Event (oracleAndCoin W)} {f' : X → Event (oracleAndCoin W')}
    (same : ∀ x, Unwritten written (f' x) (f x)) {l : List (Sight (oracleAndCoin W))} {xs : List X}
    (h : l.map (·.1) = xs.map f) :
    ∃ l' : List (Sight (oracleAndCoin W')), l'.map (·.1) = xs.map f' ∧
      l'.Forall₂ (fun e' e => Unwritten written e'.1 e.1) l := by
  induction xs generalizing l with
  | nil => exact ⟨[], rfl, List.map_eq_nil_iff.1 h ▸ .nil⟩
  | cons x xs ih =>
    obtain ⟨e, l, rfl, first, rest⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨l', events, related⟩ := ih rest
    exact ⟨(f' x, ∅) :: l', congrArg _ events, .cons (first ▸ same x) related⟩

variable {written} {β : Type} {τ : Alg (Ask (Template G) fun _ => List Bool) β} {l : List (Sight (oracleAndCoin W))}
  {y : β}

/-- A run that sends the templates written out is a run of the text that asks for the templates. -/
private theorem shown_of_sent (measured : ∀ {T R}, written T R → R.out.length = T.qubits)
    (run : τ.Shown (sentDisplay written W) l (some y)) :
    ∃ W' l', τ.Shown (askDisplay (·.qubits * 2 + 1) W') l' (some y) ∧
      l'.Forall₂ (fun e' e => Unwritten written e'.1 e.1) l := by
  refine (shown_eventually ?_ ?_ run).exists
  · rintro (n | T) _ r
    · rintro ⟨_, l, rfl, idle, xs, events, short, bits⟩
      refine .of_forall fun W' => ?_
      obtain ⟨first, idle', same⟩ := exists_idle written (W' := W') idle
      obtain ⟨l', events', same'⟩ :=
        exists_events written (W' := W') (f' := fun x => .call ⟨none, (0 : BitVec 0), x⟩) (by exact fun _ => rfl) events
      exact ⟨_, ⟨first, l', rfl, idle', xs, events', short, bits⟩, List.rel_append same same'⟩
    rintro ⟨R, hR, _, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨q, ans, asked, ⟨-, read⟩, events⟩, same⟩⟩
    obtain rfl := same _ rfl
    simp only [measured hR] at read
    filter_upwards [eventually_ge_atTop (bitsOf T).length, eventually_ge_atTop (r.elim 0 fun y => (bitsOf y).length),
      eventually_ge_atTop (2 * (T.qubits * 2 + 1))] with W' fits room wide
    obtain ⟨first, idle', same⟩ := exists_idle written (W' := W') idle
    let ans' : BitVec W' := r.elim (.allOnes W') fun y => word W' (bitsOf y)
    have agree (y : List Bool) (short : (enc y).size ≤ T.qubits * 2 + 1) : Holds ans' y ↔ Holds ans y := by
      have found : r = some y ↔ Holds ans y := (read y).trans (and_iff_left short)
      rw [← found]
      obtain _ | z := r
      · exact iff_of_false (not_holds_allOnes y) nofun
      · exact ⟨fun h => congrArg some ((holds_word room).unique h), fun e => Option.some.inj e ▸ holds_word room⟩
    obtain ⟨e, rfl, event⟩ := List.map_eq_singleton_iff.1 events
    refine ⟨first ++ [(.call ⟨some none, word W' (bitsOf T), ans'⟩, ∅)], ⟨first, _, rfl, idle', .inr
      ⟨_, ⟨_, ans', ⟨fits, rfl⟩, ⟨wide, fun y => (read y).trans (and_congr_left fun short => (agree y short).symm)⟩,
        rfl⟩, fun _ e => (Option.some.inj e).symm⟩⟩, List.rel_append same (.cons ?_ .nil)⟩
    rw [event]
    exact ⟨T, R, ⟨fits, rfl⟩, asked, hR, agree⟩
  · rintro v _ ⟨_, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, events, -⟩⟩ W'
    obtain ⟨first, idle', same⟩ := exists_idle written (W' := W') idle
    obtain ⟨l', events', same'⟩ := exists_events written (W' := W') (f' := .note) (by exact fun _ => rfl) events
    exact ⟨_, ⟨first, l', rfl, idle', .inr ⟨(), events', fun _ _ => rfl⟩⟩, List.rel_append same same'⟩

/-- CONSISTENCY of `PolyOracleProgram.OnCopies`: a run on copies is a run of the text to which `Alg.Follows` and
`Alg.FollowsOver` apply, with the same records, templates, outcomes and output. -/
theorem shown_of_copies {a o w : ℕ} {U : Density.StepList (a + o + w) G}
    (run : τ.Shown (copiesDisplay k U W) l (some y)) : ∃ W' l', τ.Shown (askDisplay (·.qubits * 2 + 1) W') l' (some y) ∧
      l'.Forall₂ (fun e' e => Unwritten (k := k) (·.WrittenAs U) e'.1 e.1) l :=
  shown_of_sent (·.length_out) run

variable [Gates.Matrices G] {C : Common.QuantumCircuit G}

/-- CONSISTENCY of `BitwiseOracleProgram.SendsWritten`: the same for templates that are written out with the lines `Z`.
In particular, each query of the text is matched by a query of the program. -/
theorem shown_of_sendsWritten {Z : Glue G} :
    let written T := Copies T C (Z.lines C.inputQubits C.outputQubits C.otherQubits)
    τ.Shown (sentDisplay written W) l (some y) →
    ∃ W' l', τ.Shown (askDisplay (·.qubits * 2 + 1) W') l' (some y) ∧
      l'.Forall₂ (fun e' e => Unwritten written e'.1 e.1) l :=
  shown_of_sent (·.length_out)

/-- CONSISTENCY of `BitwiseOracleProgram.Sends`: it fails for the property `⊥`, which no law has. -/
theorem not_sends_bot [Enc.Injective G] {α γ : Type} [Enc α] [Enc γ] {P : BitwiseOracleProgram} {u x w} :
    ¬P.Sends (α := α) (γ := γ) u x w C ⊥ :=
  P.not_runs_bot u _

omit [Enc G] in
/-- CONSISTENCY of the clause «for every circuit with as many input and output qubits» in `PolyOracleProgram.OnCopies`
and `P03.Runners.FollowsOver`: a template without calls serves two circuits only if the amplitudes of the printed
circuits `R` and `R'` are the same, however they are laid out. -/
theorem amplitude_of_no_call {a o w : ℕ} {l l' : List (Placed (a + o + w) G ⊕ Fin (a + o + w))} {T : Template G}
    (free : T.calls = 0) {Y Y' : Type} {out out'} {R : Trial Y} {R' : Trial Y'} (h : T.Runs (given l) out R)
    (h' : T.Runs (given l') out' R') {t} (occurs : R.circuit.mat t () ≠ 0) :
    ∃ t', R'.circuit.mat t' () = R.circuit.mat t () := by
  classical
  obtain ⟨_, compiles, -⟩ := h
  obtain ⟨_, compiles', -⟩ := h'
  obtain ⟨F, z, mem, inj, -, final⟩ := exists_places (fun _ => (mulVecLin _).isLinear) compiles (x := ()) (a := ()) rfl
  obtain ⟨F', z', -, inj', -, final'⟩ :=
    exists_places (fun _ => (mulVecLin _).isLinear) compiles' (x := ()) (a := ()) rfl
  have blind s (hs : s ∈ T.steps) : s.matrix (given l) = s.matrix (given l') := by
    have := List.countP_eq_zero.1 free s hs
    cases s <;> first | rfl | simp at this
  have same := final.symm.trans ((List.foldl_ext _ _ _ fun ψ s hs => congrArg (· *ᵥ ψ) (blind s hs)).trans final')
  have read {B : Type} {F : Finset B} {z : B → BitVec T.qubits × (Fin T.registerCount → BitVec w)} {c : B → ℂ}
      (inj : Set.InjOn z F) {b} (hb : b ∈ F) : (∑ b ∈ F, c b • (Pi.single (z b) 1 : _ → ℂ)) (z b) = c b := by
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem b hb fun b' hb' ne => ?_]
    · simp
    · simp [Pi.single_eq_of_ne' (mt (inj hb' hb) ne)]
  have value := (read inj ((mem t).2 occurs)).symm.trans (congrFun same (z t))
  by_cases hit : ∃ t' ∈ F', z' t' = z t
  · obtain ⟨t', ht', place⟩ := hit
    exact ⟨t', (value.trans (place ▸ read inj' ht')).symm⟩
  · refine absurd (value.trans ?_) occurs
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun t' ht' => by simp [Pi.single_eq_of_ne' fun e => hit ⟨t', ht', e⟩]

omit [Enc G] in
open Staged in
/-- One run of `C` on the input `x`. -/
@[expose] noncomputable def once (C : Common.QuantumCircuit G) (x : Fin C.inputQubits → Bool) :
    Trial (Fin C.outputQubits → Bool) where
  T := (Fin C.outputQubits → Bool) × C.socket.W
  circuit := Staged.map (fun _ => (fun _ => false, C.socket.zero)) ⨾ C.socket.circuit x
  out := Prod.fst

omit [Enc G] in
private theorem amplitude_once {x t} : (once C x).circuit.mat t () = circuitOperator C.gates
    (C.join (.ofFn x) (.ofFn t.1) t.2) (C.join (.ofFn x) (.ofFn fun _ : Fin C.outputQubits => false) 0) := by
  classical
  simp only [once, Staged.mat, QuantumCircuit.socket, of_apply]
  let start : (Fin C.outputQubits → Bool) × BitVec C.otherQubits := (fun _ => false, 0)
  refine (finsum_eq_single _ start fun b hb => mul_eq_zero_of_right _ ?_).trans (by simp [Staged.map, start])
  simp only [Staged.map, Staged.mat, of_apply]
  exact ite_eq_right hb

/-- No template without calls carries out a run of every circuit with one output qubit; the Hadamard gate and
the empty circuit have different amplitudes. -/
theorem not_runs_of_no_call {T : Template Crypto.Gate} (free : T.calls = 0) :
    ¬∀ C : Common.QuantumCircuit Crypto.Gate, C.WellFormed → C.inputQubits = 0 → C.outputQubits = 1 →
      ∀ x, ∃ out, T.Runs C out (once C x) := by
  intro all
  let hadamard : Placed (0 + 1 + 0) := ⟨.h, fun _ => 0, fun _ _ _ => Subsingleton.elim (α := Fin 1) ..⟩
  obtain ⟨_, runs⟩ :=
    all (given [.inl hadamard]) ⟨fun _ _ _ _ => Nat.zero_le _, List.pairwise_singleton ..⟩ rfl rfl nofun
  obtain ⟨_, runs'⟩ := all (given (a := 0) (o := 1) (w := 0) []) ⟨nofun, .nil⟩ rfl rfl nofun
  have value : (once (given [.inl hadamard]) nofun).circuit.mat (fun _ => false, (0 : BitVec 0)) () = (√2 : ℂ)⁻¹ := by
    refine amplitude_once.trans ?_
    simp only [QuantumCircuit.gates, List.filterMap_cons, Sum.getLeft?, List.filterMap_nil, circuitOperator,
      Matrix.one_mul]
    simp [Placed.operator, onQubits, hadamard, Gates.Matrices.mat, Gate.mat, AgreeOff]
    decide
  obtain ⟨t, same⟩ := amplitude_of_no_call free runs runs' (value.trans_ne (by simp))
  have entry := amplitude_once.symm.trans (same.trans value)
  simp only [QuantumCircuit.gates, List.filterMap_nil, circuitOperator, one_apply] at entry
  split_ifs at entry
  · have one : (√2 : ℂ) = 1 := inv_eq_one.1 entry.symm
    exact absurd (mod_cast one : √2 = 1) (by simp)
  · exact absurd entry.symm (by simp)

end QL.Consistency
