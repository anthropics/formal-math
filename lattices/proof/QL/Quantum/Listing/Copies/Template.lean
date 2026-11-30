/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Density.Unitary
import QL.Quantum.Density.Mass
import Crypto.Words.Pack
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Listing.Trusted.Given
public import QL.Ket.Operator.Embeds

/-! # A template that is written out with copies of a circuit has the outcomes of the template -/

public section

/-- A law that gives to the values of an injective map the probabilities of another law is its image. -/
theorem PMF.eq_map_of_apply_eq {A B : Type} {μ : PMF B} {ν : PMF A} {f : A → B} (hf : f.Injective)
    (h : ∀ x, μ (f x) = ν x) : μ = ν.map f := PMF.eq_of_le fun y => by
  by_cases value : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := value
    exact ((ν.map_apply_of_injective hf x).trans (h x).symm).le
  · exact ((ν.map f).apply_eq_zero_iff y).2 (fun mem => value (by grind [PMF.mem_support_map_iff])) ▸ zero_le

namespace QL

open Crypto Matrix Density
open scoped ComplexOrder

/-! ## Operators and states on the span of some basis states -/

section
variable {A B : Type} [Fintype A] [DecidableEq B] {f : A → B}

theorem conj_funMatrix_apply (hf : f.Injective) (ρ : Matrix A A ℂ) (p q : A) :
    (funMatrix f * ρ * (funMatrix f)ᴴ) (f p) (f q) = ρ p q := by
  classical
  simp [mul_apply, funMatrix_apply, hf.eq_iff]

theorem exists_of_conj_funMatrix_ne_zero {ρ : Matrix A A ℂ} {x y : B}
    (h : (funMatrix f * ρ * (funMatrix f)ᴴ) x y ≠ 0) : (∃ p, x = f p) ∧ ∃ q, y = f q := by
  constructor <;> by_contra off <;> exact h (by simp [mul_apply, funMatrix_apply, not_exists.1 off])

/-- An operator that lies on the span of the basis states `f p`. -/
theorem eq_conj_funMatrix (hf : f.Injective) {τ : Matrix B B ℂ} {ρ : Matrix A A ℂ}
    (on : ∀ p q, τ (f p) (f q) = ρ p q) (off : ∀ x y, τ x y ≠ 0 → (∃ p, x = f p) ∧ ∃ q, y = f q) :
    τ = funMatrix f * ρ * (funMatrix f)ᴴ := by
  ext x y
  by_cases h : (∃ p, x = f p) ∧ ∃ q, y = f q
  · obtain ⟨⟨p, rfl⟩, q, rfl⟩ := h
    rw [on, conj_funMatrix_apply hf]
  · rw [of_not_not (mt (off x y) h), of_not_not (mt exists_of_conj_funMatrix_ne_zero h)]

/-- The weight of the basis states in `S`, if `f p` is in `S` exactly if the first component of `p` is `y`. -/
theorem sum_diag_conj_funMatrix {Y H : Type} [Fintype B] [Fintype Y] [Fintype H] {f : Y × H → B} (hf : f.Injective)
    {S : B → Prop} [DecidablePred S] {y : Y} (seen : ∀ p, S (f p) ↔ p.1 = y) (ρ : Matrix (Y × H) (Y × H) ℂ) :
    ∑ z, (if S z then ((funMatrix f * ρ * (funMatrix f)ᴴ) z z).re else 0) = ∑ u, (ρ (y, u) (y, u)).re := by
  have distinct : Set.InjOn (fun u => f (y, u)) (Finset.univ (α := H)) := fun _ _ _ _ e => (Prod.ext_iff.1 (hf e)).2
  refine (Finset.sum_of_injOn _ distinct (by simp) (fun z _ other => ite_eq_right_iff.2 fun shown => ?_)
    fun u _ => ?_).symm
  · refine (congrArg Complex.re (of_not_not fun ne => other ?_)).trans Complex.zero_re
    obtain ⟨p, rfl⟩ := (exists_of_conj_funMatrix_ne_zero ne).1
    exact ⟨p.2, by simp, congrArg _ (Prod.ext ((seen p).1 shown).symm rfl)⟩
  · rw [ite_eq_left ((seen _).2 rfl), conj_funMatrix_apply hf]

end

variable {G₀ G : Type} [Gates G₀] [Gates G] [Gates.Matrices G₀] [Gates.Matrices G] {n k : ℕ} {σ : Crypto.QState k}

/-! ## Circuits on density operators -/

namespace Density


/-- The probability of an outcome is the weight of the basis states that show it. -/
theorem Routine.prob_eq_sum (R : Routine k G) (σ : Crypto.QState k) {y : List Bool} (len : y.length = R.out.length) :
    R.prob σ (· = y) =
      ∑ z, if R.out.map (z[·]) = y then (R.circuit.act ((copies σ R.copyCount).extend R.zeroQubits) z z).re else 0 := by
  obtain ⟨x, rfl⟩ := List.exists_ofFn len
  refine (Finset.sum_eq_single x (fun _ _ ne => ite_eq_right (mt List.ofFn_injective.eq_iff.1 ne)) (by simp)).trans ?_
  rw [ite_eq_left rfl, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diag_apply, read_apply, apply_ite Complex.re]
  exact if_congr and_self_iff rfl rfl

theorem Routine.law_apply [Gates.Lawful G] (R : Routine k G) (hσ : IsState σ) (y : List Bool) :
    R.law σ y = .ofReal (R.prob σ (· = y)) := by
  rw [R.prob_eq_pr hσ, PMF.ofReal_pr, ← PMF.toOuterMeasure_apply_singleton]
  rfl

theorem lab_apply [Gates.Lawful G] (R : Routine k G) (hσ : IsState σ) (y : List Bool) :
    laboratory σ G R (some y) = .ofReal (R.prob σ (· = y)) :=
  (PMF.map_apply_of_injective _ (Option.some_injective _) _).trans (R.law_apply hσ y)

end Density

namespace Common

/-! ## The given circuit and its advice -/

/-- The circuit `U` without measurements has the operator of the gates of `C`. -/
structure QuantumCircuit.SpeltAs (C : QuantumCircuit G₀)
    (U : Density.StepList (C.inputQubits + C.outputQubits + C.otherQubits) G) : Prop where
  wf : C.WellFormed
  pure : ∀ s ∈ U, s.Pure
  matrix : U.matrix = circuitOperator C.gates

theorem QuantumCircuit.WellFormed.speltAs {C : QuantumCircuit G} (h : C.WellFormed) : C.SpeltAs (C.gates.map .gate) :=
  ⟨h, List.forall_mem_map.2 fun _ _ => trivial, Density.StepList.matrix_gates _⟩

/-- The circuit and its inverse do not change the input register. -/
theorem QuantumCircuit.WellFormed.keeps_input [Gates.Lawful G₀] {C : QuantumCircuit G₀} (hC : C.WellFormed)
    {inv : Bool} {x y} (ne : (bif inv then (circuitOperator C.gates)ᴴ else circuitOperator C.gates) x y ≠ 0)
    (i : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) (hi : i < C.inputQubits) : x[i] = y[i] := by
  cases inv
  exacts [hC.input_kept (.refl _) ne hi, (hC.input_kept (.refl _) (star_ne_zero.1 ne) hi).symm]

/-- The state `σ` on the first `k` qubits of the register, zeros on the others. -/
@[expose]
noncomputable def QuantumCircuit.padded (C : QuantumCircuit G₀) {k : ℕ} {σ : Crypto.QState k} (hσ : IsState σ)
    (le : k ≤ C.otherQubits) :
    C.State :=
  ⟨funMatrix (BitVec.setWidth (w := k) C.otherQubits) * σ * (funMatrix (BitVec.setWidth (w := k) C.otherQubits))ᴴ,
    hσ.1.mul_mul_conjTranspose_same _, by
    rw [trace_mul_cycle, funMatrix_isometry (setWidth_injective le), Matrix.one_mul, hσ.2]⟩

omit [Gates.Matrices G₀] in
theorem QuantumCircuit.padded_self {C : QuantumCircuit G₀} (σ : C.State) : C.padded σ.2 le_rfl = σ :=
  Subtype.ext (by
    simp [padded, show BitVec.setWidth C.otherQubits = fun x : BitVec C.otherQubits => x from
      funext BitVec.setWidth_eq])

/-! ## The basis states of a template among those of the circuit that is written -/

namespace Template

section
variable {t r w m : ℕ} {place : Fin t ⊕ Fin r × Fin w ↪ Fin n} {p q : BitVec t × (Fin r → BitVec w)}

private theorem eq_iff_getElem {x y : BitVec n} : x = y ↔ ∀ i : Fin n, x[i] = y[i] :=
  ⟨fun e _ => e ▸ rfl, fun h => BitVec.eq_of_getElem_eq fun i hi => h ⟨i, hi⟩⟩

/-- The bit on a qubit of the template or of a register. -/
@[expose] def bit (p : BitVec t × (Fin r → BitVec w)) : Fin t ⊕ Fin r × Fin w → Bool :=
  Sum.elim (p.1[·]) fun i => (p.2 i.1)[i.2]

/-- The word with the bits of `p` on their places and zeros elsewhere. -/
noncomputable def rest (place : Fin t ⊕ Fin r × Fin w ↪ Fin n) (p : BitVec t × (Fin r → BitVec w)) : BitVec n :=
  .ofFnLE (Function.extend place (bit p) fun _ => false)

private theorem rest_place (i) : (rest place p)[place i] = bit p i :=
  (BitVec.getElem_ofFnLE ..).trans (place.injective.extend_apply ..)

private theorem rest_off {x : Fin n} (h : ¬∃ i, place i = x) : (rest place p)[x] = false :=
  (BitVec.getElem_ofFnLE ..).trans (Function.extend_apply' _ _ _ h)

private theorem rest_injective : (rest place).Injective := fun p q e =>
  have same (i) : bit p i = bit q i := by rw [← rest_place (place := place), e, rest_place]
  Prod.ext (BitVec.eq_of_getElem_eq fun i hi => same (.inl ⟨i, hi⟩))
    (funext fun j => BitVec.eq_of_getElem_eq fun i hi => same (.inr (j, ⟨i, hi⟩)))

private theorem eq_rest {z : BitVec n} (on : ∀ i, z[place i] = bit p i)
    (off : ∀ x, (¬∃ i, place i = x) → z[x] = false) :
    z = rest place p := BitVec.eq_of_getElem_eq fun x hx => by
  by_cases h : ∃ i, place i = ⟨x, hx⟩
  · obtain ⟨i, e⟩ := h
    simpa only [e, Fin.getElem_fin] using (on i).trans (rest_place (place := place) i).symm
  · exact (off _ h).trans (rest_off h).symm

theorem getLsbD_rest_place (i) : (rest place p).getLsbD (place i) = bit p i :=
  (BitVec.getLsbD_eq_getElem _).trans (rest_place i)

theorem getLsbD_rest_off {x : ℕ} (h : ∀ i, (place i).1 ≠ x) : (rest place p).getLsbD x = false := by
  by_cases lt : x < n
  · exact (BitVec.getLsbD_eq_getElem lt).trans (rest_off (x := ⟨x, lt⟩) fun ⟨i, e⟩ => h i (congrArg _ e))
  · exact BitVec.getLsbD_of_ge _ _ (not_lt.1 lt)

theorem eq_getLsbD_rest {y : ℕ → Bool} (on : ∀ i, y (place i) = bit p i)
    (off : ∀ x, (∀ i, (place i).1 ≠ x) → y x = false) : y = (rest place p).getLsbD := funext fun x => by
  by_cases h : ∃ i, (place i).1 = x
  · obtain ⟨i, rfl⟩ := h
    rw [on, getLsbD_rest_place]
  · rw [off x (not_exists.1 h), getLsbD_rest_off (not_exists.1 h)]

private theorem agreeOff_rest {e : Fin m → Fin n} :
    AgreeOff e (rest place p) (rest place q) ↔ ∀ i, place i ∉ List.ofFn e → bit p i = bit q i := by
  simp only [List.mem_ofFn, not_exists]
  refine ⟨fun h i hi => by simpa only [rest_place] using h _ hi, fun h x hx => ?_⟩
  by_cases placed : ∃ i, place i = x
  · obtain ⟨i, rfl⟩ := placed
    rw [rest_place, rest_place, h i hx]
  · rw [rest_off placed, rest_off placed]

/-- An operator on qubits that are places keeps the span of the basis states of the template. -/
private theorem embeds_rest {e : Fin m → Fin n} (inside : ∀ j, ∃ i, place i = e j) {V} {M : Matrix _ _ ℂ}
    (entries : ∀ p q, onQubits V e (rest place p) (rest place q) = M p q) :
    Ket.Embeds (rest place) (onQubits V e) M := by
  refine .of_range rest_injective entries fun z q ne => ⟨(.ofFnLE fun i => z[place (.inl i)],
    fun j => .ofFnLE fun i => z[place (.inr (j, i))]), (eq_rest ?_ fun x off => ?_).symm⟩
  · rintro (i | i) <;> simp [bit, BitVec.getElem_ofFnLE]
  · have agree : AgreeOff e z (rest place q) := of_not_not fun h => ne (ite_eq_right h)
    exact (agree x fun j hj => off (hj ▸ inside j)).trans (rest_off off)

end

variable {C : QuantumCircuit G₀} {t r : ℕ} {place : Fin t ⊕ Fin r × Fin C.otherQubits ↪ Fin n}

theorem embeds_rest_gate (g : Placed t G) :
    Ket.Embeds (rest place) (onQubits g.operator (.trans .inl place : _ ↪ _)) (Step.matrix C (.gate g)) := by
  have picked (p) : pick (.trans .inl place : _ ↪ _) (rest place p) = p.1 :=
    BitVec.eq_of_getElem_eq fun i hi => (getElem_pick' ..).trans (rest_place (.inl ⟨i, hi⟩))
  refine embeds_rest (fun j => ⟨.inl j, rfl⟩) fun p q =>
    if_congr (agreeOff_rest.trans ?_) (congrArg₂ g.operator (picked p) (picked q)) rfl
  simp [List.mem_ofFn, bit, funext_iff, eq_iff_getElem]

private theorem ite_congr_of_ne_zero {P Q : Prop} [Decidable P] [Decidable Q] {c : ℂ} (h : c ≠ 0 → (P ↔ Q)) :
    (if P then c else 0) = if Q then c else 0 := by
  by_cases zero : c = 0
  · simp [zero]
  · exact if_congr (h zero) rfl rfl

omit [Gates.Matrices G₀] in
private theorem join_eq_word {x y : List Bool} (hx : x.length = C.inputQubits) (hy : y.length = C.outputQubits)
    (h : BitVec C.otherQubits) :
    C.join x y h = word _ (x ++ y ++ bitList h) := by
  refine congrArg BitVec.ofFnLE (funext fun i => ?_)
  split_ifs with input output
  · simp [List.getElem?_append, hx, input]
  · simp [List.getElem?_append, hx, hy, input, show i - C.inputQubits < C.outputQubits by omega]
  · simp [List.getElem?_append, hx, hy, input, show ¬i - C.inputQubits < C.outputQubits by omega, bitList, Nat.sub_sub,
      show i - (C.inputQubits + C.outputQubits) < C.otherQubits by omega]

theorem embeds_rest_call [Gates.Lawful G₀] (hC : C.WellFormed) (inv : Bool) {ins outs : List (Fin t)} (j : Fin r)
    (hi : ins.length = C.inputQubits) (ho : outs.length = C.outputQubits)
    {e : Fin (C.inputQubits + C.outputQubits + C.otherQubits) ↪ Fin n}
    (he : .ofFn e = (ins ++ outs).map (place ∘ .inl) ++ List.ofFn fun i => place (.inr (j, i))) :
    Ket.Embeds (rest place) (onQubits (bif inv then (circuitOperator C.gates)ᴴ else circuitOperator C.gates) e)
      (Step.matrix (G' := G) C (.call inv ins outs j)) := by
  have picked (p) : pick e (rest place p) = C.join (ins.map (p.1[·])) (outs.map (p.1[·])) (p.2 j) := by
    have bits : List.ofFn (fun i => (rest place p)[e i]) = ins.map (p.1[·]) ++ outs.map (p.1[·]) ++
        bitList (p.2 j) := by
      simpa [List.map_ofFn, Function.comp_def, rest_place, bit, bitList, -Fin.getElem_fin] using!
        congrArg (List.map ((rest place p)[·])) he
    rw [join_eq_word (by simpa) (by simpa), ← bits]
    exact congrArg BitVec.ofFnLE (funext fun i => by simp)
  refine embeds_rest (fun i => ?_) fun p q => ?_
  · have mem : e i ∈ List.ofFn e := List.mem_ofFn.2 ⟨i, rfl⟩
    simp only [he, List.mem_append (s := List.map ..), List.mem_map, List.mem_ofFn] at mem
    obtain ⟨a, -, same⟩ | ⟨a, same⟩ := mem <;> exact ⟨_, same⟩
  refine (if_congr agreeOff_rest (by rw [picked, picked]) rfl).trans ?_
  refine ite_congr_of_ne_zero fun ne => ?_
  have kept (i) (mem : i ∈ ins) : p.1[i] = q.1[i] := by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem mem
    simpa [QuantumCircuit.join, BitVec.getElem_ofFnLE, ha, hi ▸ ha] using hC.keeps_input ne ⟨a, by omega⟩ (hi ▸ ha)
  have outside (i) : (i ∉ ins → i ∉ outs → p.1[i] = q.1[i]) ↔ i ∉ outs → p.1[i] = q.1[i] :=
    ⟨fun h out => by_cases (kept i) (h · out), fun h _ => h⟩
  have wire (i) : place (.inl i) ∈ List.ofFn e ↔ i ∈ ins ∨ i ∈ outs := by simp [he, -List.map_append]
  have register (k i) : place (.inr (k, i)) ∈ List.ofFn e ↔ k = j := by simp [he, eq_comm]
  simp only [Sum.forall, Prod.forall, wire, register, not_or, and_imp, bit, Sum.elim_inl, Sum.elim_inr, outside,
    eq_iff_getElem, forall_comm (α := Fin C.otherQubits)]

variable (C place) in
/-- The circuit `l` has no measurement and acts as the step `s` on the basis states of the template. -/
structure Step.ActedBy (s : Step t r G) (l : Density.StepList n G) : Prop where
  pure : ∀ g ∈ l, g.Pure
  acts : Ket.Embeds (rest place) l.matrix (s.matrix C)

private theorem act_flatten {S L} (h : List.Forall₂ (Step.ActedBy (G := G) C place) S L) (ρ : Matrix _ _ ℂ) :
    Density.StepList.act L.flatten (funMatrix (rest place) * ρ * (funMatrix (rest place))ᴴ) = funMatrix (rest place) *
      S.foldl (fun ρ s => s.matrix C * ρ * (s.matrix C)ᴴ) ρ * (funMatrix (rest place))ᴴ := by
  induction h generalizing ρ with
  | nil => rfl
  | cons first _ ih =>
    have step := (Density.StepList.act_eq_conj first.pure _).trans (first.acts.conj ρ)
    exact List.foldl_append.trans ((congrArg (Density.StepList.act _) step).trans (ih _))

end Template

open Template

/-! ## The steps -/

/-- The qubits on which a call acts. -/
@[expose] def Template.called {t r w : ℕ} (p : Fin t ⊕ Fin r × Fin w ↪ Fin n) (ins outs : List (Fin t)) (j : Fin r) :
    List (Fin n) :=
  (ins ++ outs).map (p ∘ .inl) ++ List.ofFn fun i => p (.inr (j, i))

theorem Template.fits_called {a o t r w : ℕ} {p : Fin t ⊕ Fin r × Fin w ↪ Fin n} {ins outs : List (Fin t)} {j : Fin r}
    (h : ins.length = a ∧ outs.length = o ∧ (ins ++ outs).Nodup) :
    (called p ins outs j).length = a + o + w ∧ (called p ins outs j).Nodup := by
  obtain ⟨inputs, outputs, distinct⟩ := h
  refine ⟨by simp [called, inputs, outputs, add_assoc], List.nodup_append.2 ⟨?_, ?_, ?_⟩⟩
  · exact distinct.map (p.injective.comp Sum.inl_injective)
  · exact List.nodup_ofFn.2 (p.injective.comp (Sum.inr_injective.comp (Prod.mk_right_injective j)))
  · simp only [List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact fun _ _ _ => p.injective.ne nofun

variable {C : QuantumCircuit G₀} {U : Density.StepList (C.inputQubits + C.outputQubits + C.otherQubits) G}
  {T : Template G} {R : Routine k G}

/-- What is written for a step acts as the step. -/
private theorem written_step [Gates.Lawful G₀] {place : Fin T.qubits ⊕ Fin T.registerCount × Fin C.otherQubits ↪ Fin n}
    (hU : C.SpeltAs U) (wf : T.WellFormed C.inputQubits C.outputQubits) {s} (hs : s ∈ T.steps)
    {l : Density.StepList n G} (h : s.WrittenAs U place l) : s.ActedBy C place l := by
  have fine := wf s hs
  cases s with
  | gate g =>
    obtain rfl : l = _ := h
    refine ⟨List.forall_mem_singleton.2 trivial, ?_⟩
    simp only [Density.StepList.matrix, wordProd, List.map_singleton, List.reverse_singleton, List.prod_singleton,
      Density.Step.matrix_along]
    exact embeds_rest_gate g
  | call inv ins outs j =>
    obtain ⟨e, he, rfl⟩ := h
    have copy : (∀ g ∈ bif inv then U.inv else U, g.Pure) ∧
        Density.StepList.matrix (bif inv then U.inv else U) = bif inv then (circuitOperator C.gates)ᴴ
          else circuitOperator C.gates := by
      cases inv
      · exact ⟨hU.pure, hU.matrix⟩
      · exact ⟨Density.StepList.pure_inv hU.pure, U.matrix_inv.trans (congrArg _ hU.matrix)⟩
    refine ⟨Density.StepList.pure_along copy.1 e, ?_⟩
    rw [Density.StepList.matrix_along, copy.2]
    exact embeds_rest_call hU.wf inv j fine.1 fine.2.1 he
  | _ => exact h.elim

/-- A gate and a call are unitary: they are what a unitary operator does on the basis states of the template. -/
theorem Template.Plain.isUnitary [Gates.Lawful G₀] [Gates.Lawful G] (plain : T.Plain) (hC : C.WellFormed)
    (wf : T.WellFormed C.inputQubits C.outputQubits) {s} (hs : s ∈ T.steps) : Ket.IsUnitary (s.matrix C) := by
  let place : Fin T.qubits ⊕ Fin T.registerCount × Fin C.otherQubits ↪
      Fin (T.qubits + T.registerCount * C.otherQubits) :=
    (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv).toEmbedding
  suffices ∃ W, Ket.IsUnitary W ∧ Ket.Embeds (rest place) W (s.matrix C) from
    this.elim fun _ h => h.2.isometry rest_injective rest_injective h.1
  have fine := wf s hs
  have allowed := plain s hs
  cases s with
  | gate g => exact ⟨_, onQubits_unitary (Function.Embedding.injective _) g.isUnitary, embeds_rest_gate g⟩
  | call inv ins outs j =>
    obtain ⟨length, nodup⟩ := fits_called (p := place) (j := j) fine
    let e : Fin (C.inputQubits + C.outputQubits + C.otherQubits) ↪ Fin _ :=
      ⟨fun i => List.get _ (i.cast length.symm), nodup.injective_get.comp (Fin.cast_injective _)⟩
    refine ⟨_, onQubits_unitary e.injective ?_, embeds_rest_call hC inv j fine.1 fine.2.1 (e := e) ?_⟩
    · cases inv
      exacts [circuitOp_isUnitary _, (circuitOp_isUnitary _).adj]
    · exact List.ext_getElem (List.length_ofFn.trans length.symm) fun _ _ _ => List.getElem_ofFn _
  | _ => exact allowed.elim

/-! ## The start -/

section
variable {t r w b : ℕ} {place : Fin t ⊕ Fin r × Fin w ↪ Fin (k * r + b)}

/-- The basis state of the template with `u j` at the beginning of the register `j` and zeros elsewhere. -/
private def advised (t w : ℕ) (u : Fin r → BitVec k) : BitVec t × (Fin r → BitVec w) := (0, fun j => (u j).setWidth w)

private theorem extend_copies (σ : Crypto.QState k) (r b : ℕ) : (copies σ r).extend b =
    funMatrix (fun u => (pack u).setWidth (k * r + b)) * piKron (fun _ : Fin r => σ) *
      (funMatrix fun u => (pack u).setWidth (k * r + b))ᴴ := by
  have packed : copies σ r = funMatrix pack * piKron (fun _ : Fin r => σ) * (funMatrix pack)ᴴ :=
    eq_conj_funMatrix (Function.LeftInverse.injective blocks_pack) (fun _ _ => by simp [copies, piKron])
      fun x y _ => ⟨⟨_, (pack_blocks x).symm⟩, _, (pack_blocks y).symm⟩
  rw [extend_eq_setWidth, packed, ← funMatrix_mul pack]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem rest_advised (le : k ≤ w) (first : ∀ j i, i.1 < k → (place (.inr (j, i))).1 = k * j + i)
    (u : Fin r → BitVec k) : rest place (advised t w u) = (pack u).setWidth (k * r + b) := by
  have advice (x : Fin (k * r + b)) (lt : x < k * r) : ∃ j, ∃ i : Fin w, i < k ∧ place (.inr (j, i)) = x :=
    have low : x % k < k := Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by simp [e] at lt)
    ⟨⟨x / k, Nat.div_lt_of_lt_mul lt⟩, ⟨x % k, low.trans_le le⟩, low,
      Fin.ext ((first _ _ low).trans (Nat.div_add_mod ..))⟩
  have other (x : Fin (k * r + b)) (h : ∀ j, ∀ i : Fin w, i < k → place (.inr (j, i)) ≠ x) :
      ((pack u).setWidth (k * r + b))[x] = false := by
    have high : k * r ≤ x := not_lt.1 fun lt => have ⟨j, i, hi, e⟩ := advice x lt; h j i hi e
    simp [BitVec.getLsbD_of_ge _ _ high]
  refine (eq_rest ?_ fun x off => other x fun j i _ e => off ⟨_, e⟩).symm
  rintro (i | ⟨j, i⟩)
  · exact (other _ (by simp)).trans (by simp [bit, advised])
  by_cases lt : i.1 < k
  · simp [bit, advised, first j i lt, getLsbD_pack_fin u j lt]
  · refine (other _ fun j' i' lt' e => lt ?_).trans (by simp [bit, advised, BitVec.getLsbD_of_ge _ _ (not_lt.1 lt)])
    cases place.injective e
    exact lt'

omit [Gates.Matrices G₀] in
private theorem start_eq (t r : ℕ) (hσ : IsState σ) (le : k ≤ C.otherQubits) :
    (of fun p q : BitVec t × (Fin r → BitVec C.otherQubits) =>
      if p.1 = 0 ∧ q.1 = 0 then ∏ j, (C.padded hσ le).1 (p.2 j) (q.2 j) else 0) =
    funMatrix (advised t C.otherQubits) * piKron (fun _ : Fin r => σ) * (funMatrix (advised t C.otherQubits))ᴴ := by
  refine eq_conj_funMatrix (fun u v e => funext fun j => setWidth_injective le (congrFun (Prod.ext_iff.1 e).2 j))
    (fun u v => ?_) fun p q ne => ?_
  · simp [QuantumCircuit.padded, advised, piKron, conj_funMatrix_apply (setWidth_injective le)]
  have zero : p.1 = 0 ∧ q.1 = 0 := of_not_not fun h => ne (ite_eq_right h)
  have entry j := exists_of_conj_funMatrix_ne_zero
    (Finset.prod_ne_zero_iff.1 ((ite_eq_left zero).symm.trans_ne ne) j (Finset.mem_univ j))
  choose u hu using fun j => (entry j).1
  choose v hv using fun j => (entry j).2
  exact ⟨⟨u, Prod.ext zero.1 (funext hu)⟩, v, Prod.ext zero.2 (funext hv)⟩

end

/-! ## The outcomes -/

/-- A circuit whose parts act as the steps has the outcomes of the template. -/
theorem Template.prob_of_actedBy (hσ : IsState σ) (le : k ≤ C.otherQubits) {b : ℕ}
    {place : Fin T.qubits ⊕ Fin T.registerCount × Fin C.otherQubits ↪ Fin (k * T.registerCount + b)}
    (first : ∀ j i, i.1 < k → (place (.inr (j, i))).1 = k * j + i) {L}
    (steps : List.Forall₂ (Step.ActedBy C place) T.steps L) (y : BitVec T.qubits) :
    Routine.prob ⟨T.registerCount, b, L.flatten, .ofFn (place ∘ .inl)⟩ σ (· = List.ofFn fun i : Fin T.qubits => y[i]) =
      T.probWithState C (C.padded hσ le) y := by
  have start : (copies σ T.registerCount).extend b = funMatrix (rest place) *
      (funMatrix (advised T.qubits C.otherQubits) * piKron (fun _ : Fin T.registerCount => σ) *
        (funMatrix (advised T.qubits C.otherQubits))ᴴ) *
        (funMatrix (rest place))ᴴ := by
    rw [extend_copies, ← funext (rest_advised le first), ← funMatrix_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [Routine.prob_eq_sum _ σ (by simp), probWithState, start_eq]
  dsimp only
  rw [start, act_flatten steps]
  refine sum_diag_conj_funMatrix rest_injective (fun p => ?_) _
  simp [List.map_ofFn, List.ofFn_inj, funext_iff, rest_place, bit, eq_iff_getElem, -Fin.getElem_fin]

namespace Template.WrittenAs

omit [Gates.Matrices G] in
theorem length_out {a o w : ℕ} {U : Density.StepList (a + o + w) G} (h : T.WrittenAs U R) :
    R.out.length = T.qubits := by
  obtain ⟨-, -, place, L, -, out, -⟩ := h
  rw [out, List.length_ofFn]

omit [Gates.Matrices G] in
/-- CONSISTENCY of `Template.WrittenAs`. Tests for `|0⟩` and exchanges of registers have no written form. -/
theorem plain {a o w : ℕ} {U : Density.StepList (a + o + w) G} (h : T.WrittenAs U R) : T.Plain := by
  obtain ⟨-, -, place, L, -, -, steps, -⟩ := h
  intro s hs
  obtain ⟨_, -, written⟩ := forall₂_mem_left steps hs
  cases s <;> trivial

omit [Gates.Matrices G] in
/-- CONSISTENCY of `Template.WrittenAs`. Nothing is written but the gates of the template and one copy of `U` a call. -/
theorem length {a o w : ℕ} {U : Density.StepList (a + o + w) G} (h : T.WrittenAs U R) :
    R.circuit.length + T.calls = T.steps.length + T.calls * U.length := by
  obtain ⟨-, -, place, L, -, -, steps, written⟩ := h
  rw [written, Template.calls]
  generalize T.steps = S at steps
  clear written
  induction steps with
  | nil => simp
  | @cons s l S L first _ ih =>
    cases s with
    | gate =>
      obtain rfl : l = _ := first
      simp at ih ⊢
      omega
    | call inv =>
      obtain ⟨e, -, rfl⟩ := first
      have copy : (bif inv then U.inv else U).length = U.length := by cases inv <;> simp [Density.StepList.inv]
      simp [copy, Nat.add_mul, -Bool.cond_eq_ite] at ih ⊢
      omega
    | _ => exact first.elim

variable [Gates.Lawful G₀] (hU : C.SpeltAs U) (wf : T.WellFormed C.inputQubits C.outputQubits)
  (h : T.WrittenAs (a := C.inputQubits) (o := C.outputQubits) (w := C.otherQubits) U R) (hσ : IsState σ)
  (le : k ≤ C.otherQubits)
include hU wf h

/-- The circuit that is written has the outcomes of the template. -/
theorem prob (y : BitVec T.qubits) :
    R.prob σ (· = List.ofFn fun i : Fin T.qubits => y[i]) = T.probWithState C (C.padded hσ le) y := by
  obtain ⟨r, b, circuit, out⟩ := R
  dsimp only [WrittenAs] at h
  obtain ⟨rfl, -, place, L, first, measured, steps, written⟩ := h
  rw [measured, written]
  refine prob_of_actedBy hσ le first (List.forall₂_iff_zip.2 ⟨steps.length_eq, fun mem => ?_⟩) y
  exact written_step hU wf (List.of_mem_zip mem).1 (List.forall₂_zip steps mem)

/-- The oracle that runs circuits on copies of the advice answers as the oracle that runs templates. -/
theorem law_mem [Gates.Lawful G] : laboratory σ G R ∈ C.specWithState (C.padded hσ le) G T :=
  fun _ y => (lab_apply R hσ _).trans (congrArg _ (h.prob hU wf hσ le y))

end Template.WrittenAs

end Common

end QL
