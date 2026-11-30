/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Index.Words
import Batteries.Data.BitVec.Lemmas
public import Crypto.World.Instrument
public import QL.Quantum.Density.Adversary
public import QLStatement.Base.Tie.Given.Copies

/-! # Circuits without measurements; the unitary implementation of a device -/

public section

namespace QL.Density

open Crypto Quantum Matrix Ket

section
variable {w s k : ℕ}

@[simp] theorem length_wires (h : s + k ≤ w) : (wires w s k).length = k := by simp [wires]; omega

theorem getElem_wires {j : ℕ} (h : j < (wires w s k).length) : (wires w s k)[j].1 = s + j := by simp [wires]

theorem nodup_wires : (wires w s k).Nodup := (List.nodup_finRange _).drop.take

theorem le_of_mem_wires {j : Fin w} (h : j ∈ wires w s k) : s ≤ j := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp [getElem_wires]

theorem lt_of_mem_wires {j : Fin w} (h : j ∈ wires w s k) : j < s + k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact getElem_wires hi ▸ Nat.add_lt_add_left (hi.trans_le (List.length_take_le ..)) _

end

variable {A H : Type} {n s w : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

/-! ## Bits that are added -/

/-- The bits `y` are added to the qubits `l`. -/
@[expose] def xored (l : List (Fin n)) (y : List Bool) (x : BitVec n) : BitVec n := .ofFnLE (added l y (x[·]))

@[simp] theorem getElem_xored (l : List (Fin n)) (y x) (j : ℕ) (hj : j < n) :
    (xored l y x)[j] = (x[j] ^^ ((l.zip y).count (⟨j, hj⟩, true)).bodd) := BitVec.getElem_ofFnLE ..

@[simp] theorem xored_xored (l : List (Fin n)) (y x) : xored l y (xored l y x) = x := by
  ext j hj
  simp

/-- Zeros at the end of the string do not matter. -/
theorem xored_congr {l : List (Fin n)} {y y' : List Bool} (h : ∀ k < l.length, y.getD k false = y'.getD k false) :
    xored l y = xored l y' := by
  have count (p : Fin n) : (l.zip y).count (p, true) = (l.zip y').count (p, true) := by
    induction l generalizing y y' with
    | nil => rfl
    | cons i l ih =>
      have step (y : List Bool) : ((i :: l).zip y).count (p, true) =
          (l.zip y.tail).count (p, true) + if i = p ∧ y.getD 0 false then 1 else 0 := by
        rcases y with _ | ⟨b, y⟩ <;> simp [List.count_cons]
      rw [step, step, h 0 (by simp), ih (y' := y'.tail) fun k hk => by simpa using h (k + 1) (by simpa)]
  funext x
  ext j hj
  simp [count]

theorem getElem_xored_of_notMem {l : List (Fin n)} {j : Fin n} (h : j ∉ l) (y x) : (xored l y x)[j] = x[j] := by
  simp [List.count_eq_zero.2 fun h' : (j, true) ∈ l.zip y => h (List.of_mem_zip h').1]

/-- What is added to the `j`-th of the distinct qubits `l`. -/
theorem getElem_xored_of_nodup {l : List (Fin n)} (nd : l.Nodup) (y : List Bool) (x : BitVec n) {j : ℕ}
    (hj : j < l.length) : (xored l y x)[l[j]] = (x[l[j]] ^^ y.getD j false) := by
  refine (getElem_xored ..).trans (congrArg (x[l[j]] ^^ ·) ?_)
  change ((l.zip y).count (l[j], true)).bodd = _
  induction l generalizing y j with
  | nil => simp at hj
  | cons i l ih =>
    obtain _ | ⟨b, y⟩ := y
    · simp
    rw [List.nodup_cons] at nd
    obtain _ | j := j
    · have : (l.zip y).count (i, true) = 0 := List.count_eq_zero.2 fun h => nd.1 (List.of_mem_zip h).1
      cases b <;> simp [this]
    · have : ¬i = l[j]'(by simpa using hj) := fun e => nd.1 (e ▸ List.getElem_mem _)
      simpa [List.count_cons, this] using ih nd.2 y _

theorem involutive_copy {l l' : List (Fin n)} (apart : ∀ i ∈ l, i ∉ l') :
    (fun x => xored l' (l.map (x[·])) x).Involutive := fun x => by
  simp only [List.map_congr_left fun i hi => getElem_xored_of_notMem (apart i hi) _ x, xored_xored]

/-! ## Circuits without measurements -/

/-- No measurement. -/
@[expose] def Step.Pure : Step w G → Prop
  | .measure _ => False
  | _ => True

/-- The operator of a step that is not a measurement. -/
@[expose] noncomputable def Step.matrix : Step w G → Matrix (BitVec w) (BitVec w) ℂ
  | .gate g => g.operator
  | .inverse g => g.operatorᴴ
  | .measure _ => 1

theorem Step.isUnitary [Gates.Lawful G] (g : Step w G) : IsUnitary g.matrix := by
  cases g
  exacts [Placed.isUnitary _, (Placed.isUnitary _).adj, .one]

theorem Step.matrix_along (e : Fin n ↪ Fin w) (g : Step n G) : (g.along e).matrix = onQubits g.matrix e := by
  cases g
  · exact (onQubits_onQubits e.injective _).symm
  · exact (congrArg _ (onQubits_onQubits e.injective _).symm).trans (onQubits_conjTranspose ..)
  · exact (onQubits_one _).symm

theorem Step.matrix_cnot [Cnot G] (i j : Fin w) (h : i ≠ j) :
    (Step.cnot i j h : Step w G).matrix = funMatrix fun x => flipIf x[i] j x := by
  have cast {k} (e : k = 2) {U : Matrix (BitVec k) (BitVec k) ℂ}
      (hU : ∀ x y, U x y = Gate.cnot.mat (x.cast e) (y.cast e)) :
      onQubits U (![i, j] ∘ Fin.cast e) = onQubits Gate.cnot.mat ![i, j] := by
    subst e
    exact congrArg (onQubits · _) (funext₂ hU)
  exact (cast Cnot.two Cnot.is.2).trans (onQubits_gateMap (g := .cnot) (q := ![i, j]) (by simp) fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])

namespace StepList

/-- The operator of a circuit without measurements. -/
noncomputable abbrev matrix : StepList w G → Matrix (BitVec w) (BitVec w) ℂ := wordProd Step.matrix

theorem matrix_cons (g : Step w G) (C : StepList w G) : matrix (g :: C) = C.matrix * g.matrix := wordProd_cons ..

theorem matrix_append (C C' : StepList w G) : matrix (C ++ C') = C'.matrix * C.matrix := wordProd_append ..

theorem matrix_gates (C : List (Placed w G)) : matrix (C.map .gate) = circuitOperator C := by
  simp [circuitOp_eq, matrix, wordProd, Function.comp_def, Step.matrix]

theorem isUnitary [Gates.Lawful G] (C : StepList w G) : IsUnitary C.matrix := .wordProd fun g _ => g.isUnitary

theorem matrix_inv (C : StepList w G) : C.inv.matrix = C.matrixᴴ := by
  have step (g : Step w G) : g.inv.matrix = g.matrixᴴ := by cases g <;> simp [Step.matrix, Step.inv]
  simp only [conjTranspose_wordProd, inv, matrix, wordProd, List.map_map, Function.comp_def, step]

theorem matrix_along (e : Fin n ↪ Fin w) (C : StepList n G) :
    matrix (C.map (Step.along e)) = onQubits C.matrix e := by
  rw [onQubits_wordProd e.injective]
  simp only [matrix, wordProd, List.map_map, Function.comp_def, Step.matrix_along]

theorem act_eq_conj {C : StepList n G} (pure : ∀ s ∈ C, s.Pure) (ρ : Crypto.QState n) :
    C.act ρ = C.matrix * ρ * C.matrixᴴ := by
  induction C generalizing ρ with
  | nil => simp [StepList.act, matrix, wordProd]
  | cons s C ih =>
    have first : s.act ρ = s.matrix * ρ * s.matrixᴴ := by
      cases s with
      | measure i => exact (pure _ (.head _)).elim
      | _ => rfl
    refine (ih (fun s hs => pure s (.tail _ hs)) _).trans ?_
    simp only [first, wordProd_cons, conjTranspose_mul, Matrix.mul_assoc]

theorem act_mixed [Fintype H] {C : StepList w G} (pure : ∀ g ∈ C, g.Pure) (φ : H → BitVec w → ℂ) :
    C.act (mixed φ) = mixed fun h => C.matrix *ᵥ φ h := (act_eq_conj pure _).trans (mixed_mulVec _).symm

theorem pure_defer [Cnot G] (C : StepList n G) : ∀ g ∈ C.defer, g.Pure := by
  simp only [defer, List.mem_ofFn]
  rintro _ ⟨k, rfl⟩
  cases C[k] <;> trivial

omit [Gates.Matrices G] in
theorem pure_inv {C : StepList n G} (h : ∀ g ∈ C, g.Pure) : ∀ g ∈ C.inv, g.Pure := by
  simp only [inv, List.mem_map, List.mem_reverse]
  rintro _ ⟨g, hg, rfl⟩
  have := h g hg
  cases g <;> trivial

theorem pure_copy [Cnot G] (l l' : List (Fin w)) : ∀ g ∈ cnots (G := G) l l', g.Pure := by
  simp only [cnots, List.mem_filterMap]
  rintro g ⟨p, -, e⟩
  split at e <;> cases e
  trivial

omit [Gates.Matrices G] in
theorem pure_along {C : StepList n G} (h : ∀ g ∈ C, g.Pure) (e : Fin n ↪ Fin w) :
    ∀ g ∈ C.map (Step.along e), g.Pure :=
  List.forall_mem_map.2 fun g hg => by have := h g hg; cases g <;> trivial

/-- The bits on the qubits `l` are added to those on the qubits `l'`. -/
theorem matrix_copy [Cnot G] {l l' : List (Fin w)} (apart : ∀ i ∈ l, i ∉ l') :
    (cnots (G := G) l l').matrix = funMatrix fun x => xored l' (l.map (x[·])) x := by
  induction l generalizing l' with
  | nil => exact funMatrix_id.symm.trans (congrArg _ (funext fun x => by ext j hj; simp))
  | cons i l ih =>
    obtain _ | ⟨j, l'⟩ := l'
    · exact funMatrix_id.symm.trans (congrArg _ (funext fun x => by ext j hj; simp))
    have ne : i ≠ j := fun e => apart i (.head _) (e ▸ .head _)
    have : cnots (G := G) (i :: l) (j :: l') = .cnot i j ne :: cnots l l' := by simp [cnots, ne]
    rw [this, matrix_cons, ih fun k hk hk' => apart k (.tail _ hk) (.tail _ hk'), Step.matrix_cnot, funMatrix_mul]
    refine congrArg _ (funext fun x => BitVec.eq_of_getElem_eq fun k hk => ?_)
    have same : l.map ((flipIf x[i] j x)[·]) = l.map (x[·]) :=
      List.map_congr_left fun k hk => getElem_flipIf_ne _ _ fun e => apart k (.tail _ hk) (e ▸ .head _)
    rw [same, List.map_cons]
    generalize l.map (x[·]) = y
    generalize x[i] = c
    by_cases e : k = j <;> cases c <;> simp_all [getElem_flipIf, Fin.ext_iff, eq_comm (a := j.1)]

end StepList

theorem Device.pure_coherent [Cnot G] (D : Device G) (e : Fin D.width ↪ Fin w) (ins outs : List (Fin w)) :
    ∀ g ∈ D.coherent e ins outs, g.Pure :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨StepList.pure_copy _ _,
    StepList.pure_along (StepList.pure_defer _) _⟩, StepList.pure_copy _ _⟩

/-! ## Operators on chosen qubits -/

theorem xored_setBits {e : Fin n → Fin w} (he : e.Injective) (l : List (Fin n)) (y : List Bool) (u : BitVec n)
    (z : BitVec w) : xored (l.map e) y (setBits e u z) = setBits e (xored l y u) z := by
  refine (eq_setBits_iff he ..).2 ⟨fun i hi => ?_, BitVec.eq_of_getElem_eq fun j hj => ?_⟩
  · rw [getElem_xored_of_notMem (by simpa using fun j _ => hi j), agreeOff_setBits e u z i hi]
  · rw [getElem_pick', getElem_xored, getElem_xored, getElem_setBits_at he u z ⟨j, hj⟩ rfl, List.zip_map_left,
      ← List.count_map_of_injective _ _ (he.prodMap Function.injective_id)]
    rfl

/-! ## Measurements are deferred -/

/-- The operator that a step applies, or the bit that it measures. -/
private noncomputable def kind : Step n G → Matrix (BitVec n) (BitVec n) ℂ ⊕ (BitVec n → Bool)
  | .measure i => .inr (·[i])
  | g => .inl g.matrix

private theorem act_eq_channel (g : Step n G) (ρ : Crypto.QState n) : g.act ρ = channel (kind g) ρ := by
  rcases g with g | g | i
  · rfl
  · rfl
  · ext x y
    change (if x[i] = false ∧ y[i] = false then ρ x y else 0) + (if x[i] = true ∧ y[i] = true then ρ x y else 0) =
      if x[i] = y[i] then ρ x y else 0
    cases x[i] <;> cases y[i] <;> simp

/-- The old qubits hold `x`, the new ones `z`. -/
private def both (x : BitVec n) (z : Fin s → Bool) : BitVec (n + s) := glue x (.ofFnLE z)

private theorem both_inj {x x' : BitVec n} {z z' : Fin s → Bool} (e : both x z = both x' z') : x = x' ∧ z = z' :=
  (glue_inj.1 e).imp_right fun same => (bitsEquiv s).symm.injective same

private theorem defers [Cnot G] (g : Step n G) (k : Fin s) : Defers both k ((g.defer k).matrix *ᵥ ·) (kind g) := by
  have low (x : BitVec n) (z : Fin s → Bool) (j : Fin n) : (both x z)[j.1] = x[j.1] := getElem_glue_lo ..
  have high (x : BitVec n) (z : Fin s → Bool) (j : Fin s) : (both x z)[n + j.1] = z j :=
    (getElem_glue_hi ..).trans (by simp [BitVec.getElem_ofFnLE])
  have pure (e : (g.defer k).matrix = onQubits g.matrix (Fin.castLEEmb (Nat.le_add_right n s))) (ψ x z) :
      ((g.defer k).matrix *ᵥ ψ) (both x z) = (g.matrix *ᵥ fun x => ψ (both x z)) x := by
    rw [e.trans (onQubits_castAdd _ id), onQubits_id]
    simp [mulVec, dotProduct, sum_split, both, kron_apply, one_apply]
  rcases g with g | g | i
  · exact pure (Step.matrix_along _ (.gate g))
  · exact pure (Step.matrix_along _ (.inverse g))
  · intro ψ x z
    have twice : (fun y : BitVec (n + s) => flipIf y[i.castAdd s] (k.natAdd n) y).Involutive := fun y => by
      ext j hj
      have : ¬i.1 = n + k := by omega
      simp [getElem_flipIf, this]
    beta_reduce
    rw [Step.defer, Step.matrix_cnot, funMatrix_mulVec twice.leftInverse twice.rightInverse]
    refine congrArg ψ (BitVec.eq_of_getElem_eq fun j hj => ?_)
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + s), j = j' := ⟨⟨j, hj⟩, rfl⟩
    induction j using Fin.addCases with
    | left j => simp [getElem_flipIf, low, show ¬j.1 = n + k by omega]
    | right j => by_cases e : j = k <;> simp_all [getElem_flipIf, Fin.ext_iff]

/-- The state of the old qubits is the one that the circuit with measurements leaves. -/
private theorem act_defer [Cnot G] [Fintype H] (C : StepList n G) (φ : H → BitVec n → ℂ) :
    C.act (mixed φ) = mixed fun (p : H × (Fin C.length → Bool)) x =>
      (C.defer.matrix *ᵥ funMatrix (both · fun _ => false) *ᵥ φ p.1) (both x p.2) := by
  have val (h x) (z : Fin C.length → Bool) : (funMatrix (both · fun _ => false) *ᵥ φ h) (both x z) =
      if z = fun _ => false then φ h x else 0 := by
    split
    next e => exact e ▸ funMatrix_mulVec_apply (fun _ _ e => (both_inj e).1) ..
    next e => exact funMatrix_mulVec_of_ne (fun v e' => e (both_inj e').2) _
  have steps (l : List (Step n G × Fin C.length)) (ψ) : StepList.matrix (l.map fun p => p.1.defer p.2) *ᵥ ψ =
      l.foldl (fun ψ p => (p.1.defer p.2).matrix *ᵥ ψ) ψ := by
    rw [foldl_mulVec, StepList.matrix, wordProd, List.map_map]
    rfl
  have := mixed_foldl_defer both (l := List.ofFn fun k : Fin C.length => (C[k], k)) (fun p _ => defers p.1 p.2)
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 fun _ _ => id)
    (ψ := fun h => funMatrix (both · fun _ => false) *ᵥ φ h) fun p _ h u z hz => by
      rw [val, ite_eq_right fun e => by simp [e] at hz]
  simp only [← steps, ← act_eq_channel, List.map_ofFn, Function.comp_def] at this
  refine .trans ?_ this.symm
  rw [← List.foldl_map (f := Prod.fst) (g := fun ρ (s : Step n G) => s.act ρ), List.map_ofFn]
  refine congrArg₂ StepList.act (by simp [Function.comp_def]) ?_
  ext x y
  simp [mixed, val, Fintype.sum_prod_type]

private theorem dens_ofFn [Fintype H] (φ : H → BitVec n → ℂ) : (dens fun h u => φ h (.ofFnLE u)) = mixed φ :=
  congrArg mixed (funext₂ fun h x => congrArg (φ h) ((bitsEquiv n).symm_apply_apply x))

/-- The qubits `l` are measured. -/
theorem yields_results [Fintype H] {φ : H → BitVec n → ℂ} (unit : ∑ h, nsq (φ h) = 1) (l : List (Fin n)) :
    Yields φ (fun x => l.map (x[·])) ((results l (mixed φ)).map List.ofFn) := by
  obtain ⟨μ, hμ⟩ := Yields.exists_law unit fun x (k : Fin l.length) => x[l[k]]
  obtain rfl : results l (mixed φ) = μ := PMF.ext_real fun y => by
    rw [← PMF.pr_singleton μ, ← hμ, ← one_mul (PMF.real ..), ← unit, ← Complex.ofReal_re (∑ h, nsq (φ h)),
      ← trace_mixed, mul_real_results posSemidef_mixed, ← dens_ofFn, trace_read]
    refine Finset.sum_congr rfl fun h _ => weight_comp_equiv (bitsEquiv n).symm (φ h) fun u => ?_
    simp [bitsEquiv, ← List.ofFn_inj, List.ofFn_getElem_eq_map]
  exact (hμ.map List.ofFn).congr fun _ x _ => List.ofFn_getElem_eq_map l (x[·])

theorem setWidth_setWidth {k : ℕ} (le : n ≤ k) (u : BitVec n) : (u.setWidth k).setWidth w = u.setWidth w :=
  BitVec.setWidth_setWidth fun h => h.1.not_ge le

/-- Further qubits in the state `0`. -/
theorem extend_eq_setWidth (σ : Crypto.QState n) (b : ℕ) :
    σ.extend b = funMatrix (BitVec.setWidth (w := n) (n + b)) * σ * (funMatrix (BitVec.setWidth (w := n) _))ᴴ := by
  rw [extend_eq_conj, extendK, ← funext glue_zero]
  rfl

theorem extend_mixed [Fintype H] (φ : H → BitVec n → ℂ) (b : ℕ) :
    QState.extend (mixed φ) b = mixed fun h => funMatrix (·.setWidth (n + b)) *ᵥ φ h :=
  (extend_eq_setWidth ..).trans (mixed_mulVec _).symm

theorem write_mixed [Fintype H] (l : List (Fin n)) (x : List Bool) (φ : H → BitVec n → ℂ) :
    write l x (mixed φ) = mixed fun h => funMatrix (xored l x) *ᵥ φ h := by
  rw [← dens_ofFn, write_dens, ← dens_ofFn]
  refine congrArg dens (funext₂ fun h u => ?_)
  simp only [funMatrix_mulVec (xored_xored _ _) (xored_xored _ _), xored]
  exact congrArg _ (congrArg _ (congrArg _ ((bitsEquiv _).apply_symm_apply u).symm))

/-- The unitary implementation of `D` has the output law of `D`. -/
theorem Device.yields_defer [Gates.Lawful G] [Cnot G] [Fintype H] (D : Device G) {φ : H → BitVec D.adviceQubits → ℂ}
    (unit : ∑ h, nsq (φ h) = 1) (x) :
    Yields (fun h =>
      D.circuit.defer.matrix *ᵥ funMatrix (fun u => (xored D.input x (u.setWidth _)).setWidth _) *ᵥ φ h)
      (fun y => D.output.map fun j => y[j.1]) (D.law (mixed φ) x) := by
  let start h := funMatrix (xored D.input x) *ᵥ funMatrix (·.setWidth (D.adviceQubits + D.zeroQubits)) *ᵥ φ h
  have written : write D.input x (QState.extend (mixed φ) D.zeroQubits) = mixed start := by
    rw [extend_mixed, write_mixed]
  have run := act_defer D.circuit start
  have state h : D.circuit.defer.matrix *ᵥ funMatrix (fun u => (xored D.input x (u.setWidth _)).setWidth _) *ᵥ φ h =
      D.circuit.defer.matrix *ᵥ funMatrix (both · fun _ => false) *ᵥ start h := by
    simp only [start, mulVec_mulVec (v := φ h), funMatrix_mul]
    refine congrArg (fun f => (_ * funMatrix f) *ᵥ φ h) (funext fun u => (glue_zero _).symm.trans (congrArg _ ?_))
    ext
    simp [BitVec.getElem_ofFnLE]
  have parts (ψ : BitVec (D.adviceQubits + D.zeroQubits + D.circuit.length) → ℂ) (S : Set (List Bool)) :
      weight ψ ((fun y => D.output.map fun j => y[j.1]) ⁻¹' S) =
        ∑ z, weight (fun u => ψ (both u z)) ((fun u => D.output.map (u[·])) ⁻¹' S) := by
    classical
    simp only [weight, Finset.sum_filter, ← (splitEquiv (D.adviceQubits + D.zeroQubits) D.circuit.length).sum_comp,
      Fintype.sum_prod_type_right, ← (bitsEquiv D.circuit.length).symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => if_congr (iff_of_eq ?_) rfl rfl
    exact congrArg (· ∈ S) (List.map_congr_left fun j _ => getElem_glue_lo ..)
  have trace := (D.circuit.act_pos (σ := mixed start) posSemidef_mixed).2
  rw [run, trace_mixed, trace_mixed, Complex.ofReal_inj] at trace
  have law := yields_results (trace.trans (.trans (Finset.sum_congr rfl fun h _ => ?_) unit)) D.output
  · intro S
    rw [← run, ← written] at law
    simp only [state, parts, Fintype.sum_prod_type, ← show _ = (D.law (mixed φ) x).prob S from law S]
  · rw [nsq_mulVec_of_isometry _ (funMatrix_isometry (Function.LeftInverse.injective (xored_xored _ _))),
      nsq_mulVec_of_isometry _ (funMatrix_isometry (setWidth_injective (Nat.le_add_right ..)))]

end QL.Density
