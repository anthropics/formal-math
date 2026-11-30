/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Placed
public import QL.Quantum.GateSets.Words.Dense
public import QL.Quantum.GateSets.Solovay.Numeric
import QL.Quantum.GateSets.Templates.Letters
import QL.Close.Short.FP
import QL.Data.Real.Closure
public import QL.Data.Real.Complex

/-! # The gates of the machine are universal

Circuits over the gates of the machine approximate every unitary operator up to a phase; with the inverses of S and T
these gates form a standard set of gates. -/

namespace QL

open Crypto Matrix Ket VMW12
open scoped Matrix.Norms.L2Operator

namespace Gates

/-! ## Density up to a phase, in two forms -/

section Forms

variable {N : Type} [Fintype N] [DecidableEq N] {W : Set (Matrix N N ℂ)} {U : Matrix N N ℂ}

theorem mem_closure_upToPhase_iff : U ∈ closure (upToPhase W) ↔ ∀ ε > 0, ∃ V ∈ W, NearUpToPhase ε U V := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨c, hc, V, hV, rfl⟩, near⟩ := h ε hε
    exact ⟨V, hV, c, hc, dist_eq_norm U _ ▸ near.le⟩
  · intro h ε hε
    obtain ⟨V, hV, c, hc, near⟩ := h (ε / 2) (half_pos hε)
    exact ⟨c • V, ⟨c, hc, V, hV, rfl⟩, dist_eq_norm U _ ▸ near.trans_lt (half_lt_self hε)⟩

omit [DecidableEq N] in
public theorem mem_closure_upToPhase_iff_entries : U ∈ closure (upToPhase W) ↔
    ∀ ε > (0 : ℝ), ∃ V ∈ W, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x y, ‖U x y - c * V x y‖ ≤ ε := by
  refine (Metric.mem_closure_iff (α := N → N → ℂ)).trans ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨_, ⟨c, hc, V, hV, rfl⟩, near⟩ := h ε hε
    exact ⟨V, hV, c,
      hc, fun x y => dist_eq_norm (U x y) _ ▸ (dist_pi_le_iff hε.le).1 ((dist_pi_le_iff hε.le).1 near.le x) y⟩
  · obtain ⟨V, hV, c, hc, near⟩ := h (ε / 2) (half_pos hε)
    refine ⟨c • V, ⟨c, hc, V, hV, rfl⟩, (dist_pi_lt_iff hε).2 fun x => (dist_pi_lt_iff hε).2 fun y => ?_⟩
    exact dist_eq_norm (U x y) _ ▸ (near x y).trans_lt (half_lt_self hε)

end Forms

/-! ## Circuits -/

section Circuits

variable {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G] {U : Matrix (BitVec k) (BitVec k) ℂ}

/-- The operators of the circuits on `k` qubits. -/
def circuits (k : ℕ) (G : Type) [Gates G] [Gates.Matrices G] : Submonoid (Matrix (BitVec k) (BitVec k) ℂ) where
  carrier := Set.range (circuitOperator (G := G))
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨C, rfl⟩ ⟨D, rfl⟩
    exact ⟨D ++ C, circuitOp_append ..⟩

/-- Circuits over a set with the Hadamard, T and controlled-NOT gates approximate every unitary operator up to a
phase. -/
theorem mem_closure_circuits
    (has : ∀ p : Placed k, p.gate ∈ [.h, .t, .cnot] → ∃ p' : Placed k G, p'.operator = p.operator)
    (hU : IsUnitary U) : U ∈ closure (upToPhase (circuits k G : Set _)) := by
  let e := bitsEquiv k
  let M := (circuits k G).comap (reindexAlgEquiv ℂ ℂ e.symm)
  have gate (p : Placed k) (mem : p.gate ∈ [.h, .t, .cnot] := by simp) : gatesOp (Elem.gatesOf p) ∈ M :=
    (has p mem).elim fun p' same => ⟨[p'], (Matrix.one_mul _).trans (same.trans (Elem.onQubits_eq p))⟩
  have hadamards (i) : (Gate.h i).op ∈ M := by
    simpa [Elem.gatesOf, gatesOp, wordProd] using
      gate ⟨.h, fun _ => i, Function.injective_of_subsingleton (α := Fin 1) _⟩
  have tees (i) : (Gate.t i).op ∈ M := by
    simpa [Elem.gatesOf, gatesOp, wordProd] using
      gate ⟨.t, fun _ => i, Function.injective_of_subsingleton (α := Fin 1) _⟩
  have cnots (j i) (ne : j ≠ i) : cnot j i ∈ M := by
    have flip : (Gate.ccx [j] i).op = cnot j i := congrArg funMatrix (funext fun x => by simp)
    simpa [Elem.gatesOf, gatesOp, wordProd, flip] using gate ⟨.cnot, ![j, i], List.nodup_ofFn.1 (by simpa)⟩
  have limit := mem_closure_upToPhase hadamards tees cnots (hU.submatrix e.symm)
  have back : U = (U.submatrix e.symm e.symm).submatrix e e := by simp
  rw [back]
  refine map_mem_closure (f := fun V : Matrix _ _ ℂ => V.submatrix e e) (by fun_prop) limit ?_
  rintro _ ⟨c, hc, V, hV, rfl⟩
  exact ⟨c, hc, _, hV, rfl⟩

end Circuits

end Gates

section
variable {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

/-- A gate with the matrix `U` on the qubits `q`. -/
public theorem Placed.op_cast {g : G} {m : ℕ} {U : Matrix (BitVec m) (BitVec m) ℂ} (e : Gates.arity g = m)
    (same : ∀ x y, Gates.Matrices.mat g x y = U (x.cast e) (y.cast e)) {q : Fin m → Fin k} (hq : q.Injective) :
    (⟨g, q ∘ Fin.cast e, hq.comp (Fin.cast_injective e)⟩ : Placed k G).operator = onQubits U q := by
  subst e
  exact congrArg (onQubits · q) (Matrix.ext same)

variable [Gates.Lawful G]

/-- The operator of a gate as an element of the unitary group. -/
@[expose] public noncomputable def Placed.unitary (p : Placed k G) : unitaryGroup (BitVec k) ℂ :=
  ⟨p.operator, mem_unitaryGroup_iff'.2 p.isUnitary⟩

public theorem word_unitary (C : List (Placed k G)) : (wordProd Placed.unitary C).1 = circuitOperator C := by
  induction C with
  | nil => rfl
  | cons p C ih => rw [wordProd_cons, Submonoid.coe_mul, ih, circuitOperator, Placed.unitary]

theorem Gates.universalUpToPhase_of_dense
    (dense : ∀ U, IsUnitary U → U ∈ closure (upToPhase (circuits k G : Set (Matrix (BitVec k) (BitVec k) ℂ)))) :
    UniversalUpToPhase (Placed.unitary : Placed k G → _) := fun U ε hε =>
  have ⟨_, ⟨C, same⟩, near⟩ := mem_closure_upToPhase_iff.1 (dense U (mem_unitaryGroup_iff'.1 U.2)) ε hε
  ⟨C, (word_unitary C).trans same ▸ near⟩

/-- The hypothesis of Theorem 4.3 of vMW12 holds on any number of qubits for a set with the gates of the machine. -/
public theorem Gates.universalUpToPhase_placed (has : ∀ p : Placed k, ∃ p' : Placed k G, p'.operator = p.operator) :
    UniversalUpToPhase (Placed.unitary : Placed k G → _) :=
  universalUpToPhase_of_dense fun _ => mem_closure_circuits fun p _ => has p

end

namespace GateSet

variable {𝒢 : GateSet}

theorem universalOn_iff_dense {n : ℕ} : 𝒢.UniversalOn n ↔ ∀ U, IsUnitary U →
    U ∈ closure (Gates.upToPhase (Gates.circuits n 𝒢.Gate : Set (Matrix (BitVec n) (BitVec n) ℂ))) := by
  simp only [Gates.mem_closure_upToPhase_iff_entries]
  exact forall_congr' fun _ => imp_congr mem_unitaryGroup_iff' <| forall₂_congr fun _ _ =>
    ⟨fun ⟨C, near⟩ => ⟨_, ⟨C, rfl⟩, near⟩, fun ⟨_, ⟨C, same⟩, near⟩ => ⟨C, same ▸ near⟩⟩

/-- Universality as papers 2 and 3 state it gives the hypothesis of Theorem 4.3 of vMW12. -/
public theorem Universal.exists_upToPhase (h : 𝒢.Universal) :
    ∃ l ≥ 2, UniversalUpToPhase (Placed.unitary : Placed l 𝒢.Gate → _) :=
  h.imp fun _ => .imp_right fun on => Gates.universalUpToPhase_of_dense (universalOn_iff_dense.1 on)

public theorem Has.exists_placed {k n : ℕ} {U : Matrix (BitVec k) (BitVec k) ℂ} (h : 𝒢.Has U) {q : Fin k → Fin n}
    (hq : q.Injective) : ∃ p : Placed n 𝒢.Gate, p.operator = onQubits U q :=
  have ⟨_, e, same⟩ := h
  ⟨_, Placed.op_cast e same hq⟩

/-- A set with the Hadamard, T and controlled-NOT gates is universal. -/
public theorem universalOn_of_has (h : ∀ g ∈ [Crypto.Gate.h, .t, .cnot], 𝒢.Has g.mat) (n : ℕ) : 𝒢.UniversalOn n :=
  universalOn_iff_dense.2 fun _ => Gates.mem_closure_circuits fun p mem => (h _ mem).exists_placed p.distinct

open Gates in
/-- A standard set is universal on all large numbers of qubits: an operator on one qubit is approximated on this qubit
and some others, so that all gates of the machine are limits of circuits over the set. -/
public theorem Standard.exists_universalOn (h : 𝒢.Standard) : ∃ l, ∀ n ≥ l, 𝒢.UniversalOn n := by
  obtain ⟨_ | l, two_le, universal⟩ := h.universal
  · omega
  refine ⟨l + 1, fun n le => universalOn_iff_dense.2 fun U hU => ?_⟩
  let L := closure (upToPhase (circuits n 𝒢.Gate : Set (Matrix (BitVec n) (BitVec n) ℂ)))
  have exact (C : List (Placed n 𝒢.Gate)) : circuitOperator C ∈ L :=
    subset_closure ⟨1, norm_one, _, ⟨C, rfl⟩, (one_smul ..).symm⟩
  have single {W : Matrix (BitVec 1) (BitVec 1) ℂ} (hW : IsUnitary W) (q : Fin 1 → Fin n) : onQubits W q ∈ L := by
    let e := (Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le 0) (q 0)).toEmbedding
    have among : q = e ∘ fun _ => 0 := funext fun j => by simp [e, Subsingleton.elim j 0]
    rw [among, ← onQubits_onQubits e.injective]
    refine mem_closure_upToPhase_iff_entries.2 fun ε hε => ?_
    obtain ⟨C, z, hz, near⟩ := universal _
      (mem_unitaryGroup_iff'.2 (onQubits_unitary (Function.injective_of_subsingleton fun _ => 0) hW)) ε hε
    refine ⟨_, ⟨C.map (·.move e.injective), circuitOp_move ..⟩, z, hz, fun x y => ?_⟩
    simp only [onQubits.eq_1 _ e, of_apply]
    split
    exacts [near .., by simpa using hε.le]
  have gate (p : Placed n) : p.operator ∈ L := by
    by_cases basic : p.gate ∈ [Crypto.Gate.h, .x, .cnot, .ccx]
    · obtain ⟨p', same⟩ := (h.basic _ basic).exists_placed p.distinct
      exact (show circuitOperator [p'] = p.operator from (Matrix.one_mul _).trans same) ▸ exact [p']
    · obtain ⟨g, q, hq⟩ := p
      cases g <;> simp at basic <;> exact single (Lawful.unitary _).1 q
  have circuit (C : List (Placed n)) : circuitOperator C ∈ L := by
    induction C with
    | nil => exact exact []
    | cons p C ih =>
      refine map_mem_closure₂ (f := (· * ·)) continuous_mul ih (gate p) ?_
      rintro _ ⟨c, hc, V, hV, rfl⟩ _ ⟨d, hd, W, hW, rfl⟩
      exact ⟨c * d, by simp [hc, hd], V * W, mul_mem hV hW, smul_mul_smul_comm ..⟩
  refine closure_minimal ?_ isClosed_closure (mem_closure_circuits (fun p _ => ⟨p, rfl⟩) hU)
  rintro _ ⟨c, hc, _, ⟨C, rfl⟩, rfl⟩
  refine map_mem_closure (continuous_const_smul c) (circuit C) ?_
  rintro _ ⟨d, hd, V, hV, rfl⟩
  exact ⟨c * d, by simp [hc, hd], V, hV, smul_smul ..⟩

/-- It is enough to compute each of the finitely many entries by a program of its own. -/
public theorem computed_of_polyC (h : ∀ g x y (Γ : Ctx), PolyC Γ fun _ => 𝒢.mat g x y) : 𝒢.Computed := by
  let Entry := Σ g : Fin 𝒢.card, BitVec (𝒢.arity g) × BitVec (𝒢.arity g)
  let name (e : Entry) : Fin 𝒢.card × ℕ × ℕ := (e.1, e.2.1.toNat, e.2.2.toNat)
  have name_inj : name.Injective := by
    rintro ⟨g, x, y⟩ ⟨g', x', y'⟩ same
    obtain ⟨rfl, same⟩ := Prod.mk.inj same
    simp_all [BitVec.toNat_inj]
  let Γ : Ctx := .given fun i : Entry × ℕ => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, unary i.2)
  have input : Poly Γ fun i : Entry × ℕ => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, unary i.2) := .given
  have named : Poly Γ fun i : Entry × ℕ => name i.1 := by poly
  have table (s : Finset Entry) :
      PolyC Γ fun i : Entry × ℕ => ∑ e ∈ s, if name i.1 = name e then 𝒢.mat e.1 e.2.1 e.2.2 else 0 := by
    induction s using Finset.induction_on with
    | empty => exact .zero
    | insert e s he ih =>
      simp only [Finset.sum_insert he]
      exact (PolyC.ite' (named.eq (.const _)) (h ..) .zero).add ih
  obtain ⟨a, ha, near⟩ := table .univ
  refine ⟨fun i => ((a i i.2).re, (a i i.2).im), Poly.fp ?_, fun g x y j => ?_⟩
  · poly
  · simpa [name_inj.eq_iff, norm_sub_rev, Complex.mk_eq_add_mul_I, QI.toC_eq] using near (⟨g, x, y⟩, j) j

/-! ## The gates of the machine with their inverses -/

/-- The gate of the machine, or its inverse from the number 6 on, that an element of `machine` is. -/
@[expose] public def machineGate : Fin 8 → Crypto.Gate := ![.x, .h, .s, .t, .cnot, .ccx, .s, .t]

/-- The six gates of the machine, numbered as they are written, and the inverses of S and T. -/
@[expose] public noncomputable def machine : GateSet where
  card := 8
  arity g := (machineGate g).numQubits
  mat g := if g < 6 then (machineGate g).mat else (machineGate g).matᴴ
  unitary g := by
    have unitary := Gates.Lawful.unitary (machineGate g)
    split
    exacts [unitary, Unitary.star_mem unitary]

public theorem machine_has (g : Crypto.Gate) : machine.Has g.mat := by
  have native (i : Fin 8) (h : machine.mat i = (machineGate i).mat) : machine.Has (machineGate i).mat :=
    ⟨i, rfl, congrFun₂ h⟩
  cases g
  exacts [native 0 rfl, native 1 rfl, native 2 rfl, native 3 rfl, native 4 rfl, native 5 rfl]

/-- The number of the inverse of a gate of `machine`. -/
@[expose] public def machineInv : Fin 8 → Fin 8 := ![0, 1, 6, 7, 4, 5, 2, 3]

/-- The NOT, Hadamard, controlled-NOT and Toffoli gates are their own inverses. -/
public theorem adjoint_basic (g : Crypto.Gate) (basic : g ∈ [.x, .h, .cnot, .ccx] := by simp) : g.matᴴ = g.mat := by
  have classical {k} {π : BitVec k → BitVec k} (h : ∀ u, π (π u) = u) : (classicalU π)ᴴ = classicalU π :=
    funMatrix_conjTranspose h h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at basic
  obtain rfl | rfl | rfl | rfl := basic
  case inr.inl =>
    ext u v
    simp [Crypto.Gate.mat, apply_ite star, and_comm]
  all_goals exact classical (by decide)

public theorem machine_adjoint (g : Fin 8) : ∃ e : machine.arity (machineInv g) = machine.arity g,
    ∀ x y, machine.mat (machineInv g) x y = (machine.mat g)ᴴ (x.cast e) (y.cast e) := by
  fin_cases g
  exacts [⟨rfl, congrFun₂ (adjoint_basic .x).symm⟩, ⟨rfl, congrFun₂ (adjoint_basic .h).symm⟩, ⟨rfl, fun _ _ => rfl⟩,
    ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, congrFun₂ (adjoint_basic .cnot).symm⟩, ⟨rfl, congrFun₂ (adjoint_basic .ccx).symm⟩,
    ⟨rfl, fun _ _ => (star_star _).symm⟩, ⟨rfl, fun _ _ => (star_star _).symm⟩]

/-- The controls of a gate of the machine are the qubits whose content it keeps. -/
public theorem control_iff_keeps (γ : Crypto.Gate) (j) :
    Gates.control γ j = true ↔ ∀ x y, γ.mat x y ≠ 0 → x[j] = y[j] := by
  refine ⟨fun control x y => Gates.Lawful.keeps γ j x y control, ?_⟩
  revert j
  cases γ <;> simp [Gates.control, Crypto.Gate.mat, classicalU, ite_eq_iff] <;> decide

open scoped PolyR in
theorem polyC_mat (g : Crypto.Gate) (x y) (Γ : Ctx) : PolyC Γ fun _ => g.mat x y := by
  have root : PolyC Γ fun _ => (√2 : ℂ)⁻¹ := by
    simpa using PolyC.ofReal (x := fun _ => (√2)⁻¹) (PolyP.val (by poly))
  have omega : PolyC Γ fun _ => ⟨√2 / 2, √2 / 2⟩ := .of_re_im (PolyP.val (by poly)) (PolyP.val (by poly))
  cases g <;> simp only [Crypto.Gate.mat, classicalU, of_apply] <;> split_ifs <;> poly

/-- The notion of a standard set of gates is not empty. -/
public theorem standard_machine : machine.Standard where
  basic g _ := machine_has g
  inverse g := ⟨machineInv g, machine_adjoint g⟩
  universal := ⟨2, le_rfl, universalOn_of_has (fun g _ => machine_has g) 2⟩
  computed := computed_of_polyC fun g x y Γ => by
    obtain native | inverse : machine.mat g = _ ∨ machine.mat g = _ := ite_eq_or_eq ..
    · exact native ▸ polyC_mat ..
    · exact inverse ▸ (polyC_mat ..).conj

end GateSet

end QL
