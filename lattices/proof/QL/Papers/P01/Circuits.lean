/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.ClassState
public import PaperDetails.P01.Circuits
public import QLStatement.P01.Circuits.Lists
public import QLStatement.P01.Lemmas.Circuits.GivenPair
public import QLStatement.P01.Lemmas.Circuits.Reversible
import QL.Quantum.Built.Applied
import QL.Quantum.Listing.Trusted.Block
import QL.Quantum.Built.OneCircuit.Written
import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Stages.Rules.Forms
import Batteries.Data.BitVec.Lemmas
public import QL.Ket.State.Weight
public import QLStatement.Base.Model.Lawful

/-! # Paper 1: the plain notions on uniform circuits follow from those that are tied to the printed circuits -/

public section

namespace QL.P01

open Crypto Matrix Common

variable {G : Type} [Gates G]

theorem prefix_takeD {u : List Bool} {κ : ℕ} (short : u.length ≤ κ) : u <+: u.takeD κ false := by
  induction u generalizing κ with
  | nil => exact List.nil_prefix
  | cons b u ih =>
    obtain _ | κ := κ
    · cases short
    · exact (List.prefix_cons_inj b).2 (ih (Nat.le_of_succ_le_succ short))

open Crypto.Quantum Deferred in
/-- The circuit, run operation by operation, has on its output register the law of the circuit. -/
theorem exists_law_measured [Gates.Matrices G] [Gates.Lawful G] {𝒞 : QuantumCircuit G} (wf : 𝒞.WellFormed)
    (x : List Bool) :
    ∃ μ, (𝒞.measured x).HasLaw μ ∧
      μ.map (fun z (k : Fin 𝒞.outputQubits) => z.getLsbD (𝒞.inputQubits + k)) = 𝒞.law (x.getD · false) := by
  have rounds k : (Staged.iter (S := fun _ => BitVec (𝒞.inputQubits + 𝒞.outputQubits + 𝒞.otherQubits))
      (𝒞.steps[·]?.elim (.map id) 𝒞.operation) k).mat = circuitOperator ((𝒞.steps.take k).filterMap Sum.getLeft?) := by
    induction k with
    | zero => exact (Staged.mat_map id).trans funMatrix_id
    | succ k ih =>
      rw [Staged.iter, Staged.mat_seq, ih, List.take_add_one, List.filterMap_append, circuitOp_append]
      obtain _ | g | q := 𝒞.steps[k]?
      · exact congrArg (· * _) ((Staged.mat_map id).trans funMatrix_id)
      · simp [QuantumCircuit.operation, Staged.holdsBits]
      · exact congrArg (· * _) (Staged.mat_measured _)
  let ψ := circuitOperator 𝒞.gates *ᵥ Ket.ket (𝒞.join x [] 0)
  have unit : nsq ψ = 1 := (nsq_mulVec_of_isometry _ (circuitOp_isUnitary _) _).trans (Ket.nsq_ket _)
  have amp z : (𝒞.measured x).amp z = ψ z := by
    simp only [Trial.amp, QuantumCircuit.measured, Trial.leaving, Trial.born, Staged.mat_settled,
      Staged.mat_map_seq, rounds, List.take_length, ψ, mulVec_single_one]
    rfl
  refine ⟨Ket.born ψ, fun z => ?_, PMF.ext_real fun y => ?_⟩
  · simp only [amp]
    simp [Ket.born, unit, QuantumCircuit.measured, Trial.leaving, Trial.born]
  · have start : 𝒞.join (.ofFn fun i : Fin 𝒞.inputQubits => x.getD i false) [] 0 = 𝒞.join x [] 0 :=
      BitVec.eq_of_getLsbD_eq fun i hi => by by_cases lt : i < 𝒞.inputQubits <;> simp [getLsbD_join _ _ _ hi, lt]
    rw [QuantumCircuit.law_real wf, PMF.real_map, Ket.pr_born unit]
    simp only [QuantumCircuit.prob, start, List.sum_map_finsetSum,
      QuantumCircuit.sum_branches wf.measured]
    exact (by simp [Ket.weight, Finset.sum_filter, funext_iff] : _ = _).trans (sum_join y fun u => ‖ψ u‖ ^ 2).symm

theorem outputProbability_le_one [Gates.Matrices G] (𝒞 : QuantumCircuit G) (x S) : circuitProbability 𝒞 x S ≤ 1 :=
  PMF.pr_le_one ..

/-- A set of lists is read off the output register with at least the probability that it has for the printed circuit. -/
theorem ReturnsList.of_uniformIn {α X Y : Type} [Enc α] [Enc X] [Enc Y] {𝒢 : GateSet} {P : Prog Empty Empty}
    {C r β n κ : ℕ} {p : α} {size space : ℝ} {R : X → Trial (List Y)}
    (uniform : IntLat.UniformIn 𝒢 P C r β p size space R (fun l => inCells κ (IntLat.slots n l)) {n * κ})
    {Φ : X → (Set (List Y) → ℝ) → Prop} (result : ∀ x, ∃ K, (R x).HasLaw K ∧ (∀ l ∈ K.support, IntLat.FitsIn n κ l) ∧
      ∀ probability : Set (List Y) → ℝ, (∀ S, K.prob S ≤ probability S ∧ probability S ≤ 1) → Φ x probability) :
    ReturnsList 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β, p) ((β + 2) ^ C) size space n Φ := fun some => by
  obtain ⟨𝒞, -, listed, cells, small, room, carries⟩ := uniform some
  refine ⟨𝒞, κ, carries.1, listed, small, room, cells, fun x => ⟨carries.2.1 x, ?_⟩⟩
  obtain ⟨K, law, fits, follows⟩ := result x
  refine follows _ fun S => ⟨?_, outputProbability_le_one ..⟩
  refine (PMF.pr_le_of_support (B := S ∩ K.support) fun l hl mem => ⟨mem, hl⟩).trans
    ((Consistency.pr_le_pr_law carries law _).trans (PMF.pr_mono _ ?_))
  rintro y ⟨l, ⟨mem, occurs⟩, begins⟩
  exact ⟨_, ⟨l, mem, (fits l occurs).1, (fits l occurs).2, rfl⟩, begins⟩

theorem ReturnsList.of_uniformList {α X Y : Type} [Enc α] [Enc X] [Enc Y] {𝒢 : GateSet} {P : Prog Empty Empty}
    {C r β n : ℕ} {p : α} {size space : ℝ} {R : X → Trial (List Y)} (h : IntLat.UniformList 𝒢 P C r β p size space n R)
    {Φ : X → (Set (List Y) → ℝ) → Prop} (result : ∀ x, ∃ K, (R x).HasLaw K ∧
      ∀ probability : Set (List Y) → ℝ, (∀ S, K.prob S ≤ probability S ∧ probability S ≤ 1) → Φ x probability) :
    ReturnsList 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β, p) ((β + 2) ^ C) size space n Φ :=
  have ⟨_, _, fits, uniform⟩ := h
  .of_uniformIn uniform fun x => (result x).imp fun K both => ⟨both.1, fits x K both.1, both.2⟩

/-- Inputs that are written in the same way are served by the same circuit. -/
theorem ReturnsList.comap {α X X' Y : Type} [Enc α] [Enc X] [Enc X'] [Enc Y] {𝒢 P} {p : α} {T size space n}
    {Φ : X → (Set (List Y) → ℝ) → Prop} (h : ReturnsList 𝒢 P p T size space n Φ) (f : X' → X)
    (same : ∀ x, enc (f x) = enc x) {Φ' : X' → (Set (List Y) → ℝ) → Prop} (imp : ∀ x q, Φ (f x) q → Φ' x q) :
    ReturnsList 𝒢 P p T size space n Φ' := fun some => by
  obtain ⟨𝒞, κ, wf, listed, small, room, cells, result⟩ := h (some.map f)
  refine ⟨𝒞, κ, wf, listed, small, room, cells, fun x => ?_⟩
  have bits : bitsOf (f x) = bitsOf x := congrArg BinaryTree.prefixCode (same x)
  exact bits ▸ (result (f x)).imp_right (imp x _)

/-- A register holds at most one list. -/
theorem HoldsList.unique {Y : Type} [Enc Y] [Enc.Injective Y] {n κ : ℕ} {l l' : List Y} {s s' t : List Bool}
    (h : HoldsList n κ l s) (h' : HoldsList n κ l' s') (begins : s <+: t) (begins' : s' <+: t) : l = l' := by
  let cells (l : List Y) :=
    (List.replicate (n - l.length) [] ++ l.map (true :: bitsOf ·)).map (List.takeD κ · false)
  have lengths {l s} (h : HoldsList n κ l s) : (cells l).map List.length = .replicate n κ := by
    simp [cells, Function.comp_def, List.map_const', h.1]
  have string {l s} (h : HoldsList n κ l s) : s = (cells l).flatten := h.2.2
  have read {l s} (h : HoldsList n κ l s) : (cells l).filterMap reading = l := by
    have blank : (reading (List.takeD κ [] false) : Option Y) = none :=
      Option.eq_none_iff_forall_ne_some.2 fun y e => by
        cases κ <;> simpa [List.replicate_succ] using reading_eq_some.1 e
    simp only [cells, List.map_append, List.map_replicate, List.filterMap_append,
      List.filterMap_replicate_of_none blank, List.nil_append, List.filterMap_map]
    exact (List.filterMap_congr fun y hy => reading_eq_some.2 (prefix_takeD (h.2.1 y hy))).trans l.filterMap_some
  have same : s = s' := (List.prefix_of_prefix_length_le begins begins' (by
    rw [string h, string h', List.length_flatten, List.length_flatten, lengths h, lengths h'])).eq_of_length (by
    rw [string h, string h', List.length_flatten, List.length_flatten, lengths h, lengths h'])
  rw [← read h, ← read h', (List.eq_iff_flatten_eq ..).2
    ⟨(string h).symm.trans (same.trans (string h')), (lengths h).trans (lengths h').symm⟩]

/-- So the probabilities of a set of lists and of its complement add up to at most one. -/
theorem ReturnsList.imp {α X Y : Type} [Enc α] [Enc X] [Enc Y] [Enc.Injective Y] {𝒢 P} {p : α} {T size space n}
    {Φ Φ' : X → (Set (List Y) → ℝ) → Prop} (h : ReturnsList 𝒢 P p T size space n Φ)
    (imp : ∀ x q, (∀ S, q S + q Sᶜ ≤ 1) → Φ x q → Φ' x q) : ReturnsList 𝒢 P p T size space n Φ' := fun some => by
  obtain ⟨𝒞, κ, wf, listed, small, room, cells, result⟩ := h some
  refine ⟨𝒞, κ, wf, listed, small, room, cells, fun x => (result x).imp_right (imp x _ fun S => ?_)⟩
  refine le_of_le_of_eq (add_le_add le_rfl (PMF.pr_mono _ ?_)) (PMF.pr_add_pr_compl ..)
  rintro y ⟨_, ⟨l, mem, holds⟩, begins⟩ ⟨_, ⟨l', mem', holds'⟩, begins'⟩
  exact mem (holds'.unique holds begins' begins ▸ mem')

theorem describes_iff {ι α β : Type} [Enc α] [Enc β] {d T} {x : ι → α} {f : ι → β} :
    Describes d T x f ↔ Stab.Computes d T x f := .rfl

/-- The output register that is written for `()` is the empty one. -/
theorem join_unit (C : QuantumCircuit G) (x : List Bool) (h : BitVec C.otherQubits) :
    C.join x (bitsOf ()) h = C.join x [] h := by
  have zero i : [false].getD i false = false := by cases i <;> rfl
  change C.join _ [false] h = _
  simp only [QuantumCircuit.join, zero, List.getD_nil]

namespace GivenCircuits

variable {n : ℕ} (D : GivenCircuits n G)

/-- The same data. -/
@[expose, reducible] def toCircuits : Sieve.Circuits n G :=
  ⟨D.dataQubits, D.registerQubits, D.ancillaQubits, D.prepGates, D.actGates⟩

variable [Gates.Matrices G] (x : Fin D.dataQubits → Bool)

omit [Gates.Matrices G] in
private theorem join_zeros (C : QuantumCircuit G) (x : List Bool) (h : BitVec C.otherQubits) :
    C.join x (.ofFn fun _ : Fin C.outputQubits => false) h = C.join x [] h := by
  simp [QuantumCircuit.join, List.getD_eq_getElem?_getD, List.getElem?_replicate, apply_ite (Option.getD · false)]

theorem state_eq : D.state x = ((D.toCircuits.prepare x).mat · ()) := by
  ext y
  have entry : (D.toCircuits.prepare x).mat y () =
      D.toCircuits.prepCircuit.block x (y, fun _ => false) D.toCircuits.prepCircuit.clear := by
    simp [Sieve.Circuits.prepare, QuantumCircuit.mat_staged, mul_apply, funMatrix_apply, Fintype.sum_prod_type]
    exact congrArg (fun z => D.toCircuits.prepCircuit.block x (y, z) _) (Subsingleton.elim ..)
  rw [entry, QuantumCircuit.block, of_apply, QuantumCircuit.clear, join_zeros]
  simp only [state, QuantumCircuit.gates, List.filterMap_map, Function.comp_def, Sum.getLeft?_inl, List.filterMap_some]
  congr 2

theorem applies_iff {Γ : Type} {code : Γ → Fin n → Bool} {U} : D.Applies x code U ↔ ∀ g y z y',
    (D.toCircuits.action x code g).mat (y, z) (y', fun _ => false) = if z = fun _ => false then U g y y' else 0 := by
  have zero : (.ofFnLE fun _ => false : BitVec D.ancillaQubits) = 0 := by ext; simp [BitVec.getElem_ofFnLE]
  have inj (z : Fin D.ancillaQubits → Bool) : (z = fun _ => false) ↔ (.ofFnLE z : BitVec D.ancillaQubits) = 0 :=
    ⟨fun e => e ▸ zero, fun e => funext fun i => by simpa [BitVec.getElem_ofFnLE] using congrArg (·[i]) e⟩
  simp only [Sieve.Circuits.action, QuantumCircuit.mat_staged, QuantumCircuit.block, of_apply, QuantumCircuit.gates,
    List.filterMap_map, Function.comp_def, Sum.getLeft?_inl, List.filterMap_some, zero, inj]
  refine ⟨fun h g y z y' => h g y _ y', fun h g y z y' => ?_⟩
  have back : BitVec.ofFnLE (z[·]) = z := by ext; simp [BitVec.getElem_ofFnLE]
  simpa only [back] using h g y (z[·]) y'

theorem Applies.acts {Γ : Type} {code : Γ → Fin n → Bool} {U} (h : D.Applies x code U) (g y z y') :
    (D.toCircuits.action x code g).mat (y, z) (y', fun _ => false) = if z = fun _ => false then U g y y' else 0 :=
  (D.applies_iff x).1 h g y z y'

theorem hide_iff {Γ : Type} [Group Γ] {code : Γ → Fin n → Bool} {U H ε₁} :
    D.Hide x code U H ε₁ ↔ D.toCircuits.Source x code U H ε₁ :=
  ⟨fun h => ⟨h.1.acts, D.state_eq x ▸ h.2⟩, fun h => ⟨(D.applies_iff x).2 h.acts, (D.state_eq x).symm ▸ h.near⟩⟩

theorem Hide.source {Γ : Type} [Group Γ] {code : Γ → Fin n → Bool} {U H ε₁} (h : D.Hide x code U H ε₁) :
    D.toCircuits.Source x code U H ε₁ := (D.hide_iff x).1 h

end GivenCircuits

/-! ## States that are prepared -/

section
variable {𝔤 : Type} [Gates 𝔤] {𝒞 : Common.QuantumCircuit 𝔤} {x : List Bool}

/-- Objects whose strings fit into the output register give different basis states. -/
private theorem eq_of_join {Z : Type} [Enc Z] [Enc.Injective Z] {z z' : Z} (fits : (bitsOf z).length ≤ 𝒞.outputQubits)
    (fits' : (bitsOf z').length ≤ 𝒞.outputQubits) (same : 𝒞.join x (bitsOf z) 0 = 𝒞.join x (bitsOf z') 0) : z = z' := by
  have bit i (hi : i < 𝒞.outputQubits) : (bitsOf z).getD i false = (bitsOf z').getD i false := by
    have := congrArg (·.getLsbD (𝒞.inputQubits + i)) same
    simpa [Common.QuantumCircuit.join, BitVec.getLsbD_ofFnLE,
      hi, show 𝒞.inputQubits + i < 𝒞.inputQubits + 𝒞.outputQubits + 𝒞.otherQubits by omega] using this
  have begins {l : List Bool} (le : l.length ≤ 𝒞.outputQubits) :
      l <+: .ofFn fun i : Fin 𝒞.outputQubits => l.getD i false :=
    List.prefix_iff_getElem.2 ⟨by simpa, fun i hi => by simp [hi]⟩
  have second := begins fits'
  rw [← funext fun i : Fin 𝒞.outputQubits => bit i i.2] at second
  exact Enc.Injective.inj (BinaryTree.eq_of_prefixCode_prefix (begins fits) second)

variable [Gates.Matrices 𝔤] [Gates.Lawful 𝔤] {Z : Type} [Enc Z] [Enc.Injective Z] {ψ : Z → ℂ} {F : Finset Z}
  (reached : ∀ z, ψ z ≠ 0 → z ∈ F ∧ (bitsOf z).length ≤ 𝒞.outputQubits)
  (state : circuitOperator 𝒞.gates *ᵥ Pi.single (𝒞.join x [] 0) 1 = ∑ z ∈ F, ψ z • Pi.single (𝒞.join x (bitsOf z) 0) 1)
include reached state

omit [Gates.Lawful 𝔤] in
/-- The amplitudes of the final state. -/
theorem finalAmplitude_eq (z : Z) : finalAmplitude 𝒞 x (bitsOf z) = ψ z := by
  classical
  unfold finalAmplitude
  split
  · next fits =>
    have entry := congrFun state (𝒞.join x (bitsOf z) 0)
    rw [mulVec_single_one, col_apply, Finset.sum_apply,
      Finset.sum_eq_single z (fun z' _ ne => ?_) fun off => ?_] at entry
    · simpa using entry
    · by_cases zero : ψ z' = 0
      · simp [zero]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne (mt (eq_of_join fits (reached z' zero).2) ne.symm), smul_zero]
    · simp [by_contra fun ne => off (reached z ne).1]
  · next long => exact (by_contra fun ne => long (reached z ne).2 : ψ z = 0).symm

/-- The final state is a unit vector. -/
theorem sum_normSq : ∑ z ∈ F, star (ψ z) * ψ z = 1 := by
  have unit : star (circuitOperator 𝒞.gates *ᵥ Pi.single (𝒞.join x [] 0) 1) ⬝ᵥ
      circuitOperator 𝒞.gates *ᵥ Pi.single (𝒞.join x [] 0) (1 : ℂ) = 1 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, circuitOp_isUnitary, one_mulVec]
    simp
  nth_rw 2 [state] at unit
  rw [dotProduct_sum] at unit
  refine (Finset.sum_congr rfl fun z _ => ?_).trans unit
  by_cases zero : ψ z = 0
  · simp [zero]
  have entry := finalAmplitude_eq reached state z
  rw [finalAmplitude, ite_eq_left (reached z zero).2] at entry
  rw [dotProduct_smul, dotProduct_single_one, Pi.star_apply, mulVec_single_one, col_apply, entry, smul_eq_mul, mul_comm]

end

open Classical in
/-- From the distance to the inner product. -/
theorem le_norm_innerProduct {A B : Type} [Zero B] {ψ : Option A × B → ℂ} {F : Finset (Option A × B)}
    (supp : ∀ z, ψ z ≠ 0 → z ∈ F) (unit : ∑ z ∈ F, star (ψ z) * ψ z = 1) {φ : A → ℂ} (unit' : innerProduct φ φ = 1)
    {φ' : Option A → ℂ} (padded : ∀ z, φ' z = z.elim 0 φ) {c : ℂ} (hc : ‖c‖ = 1) {δ : ℝ}
    (close : StateNear id ψ (besideZero (c • φ')) δ) :
    1 - δ ^ 2 / 2 ≤ ‖innerProduct φ fun l => ψ (some l, 0)‖ := by
  obtain rfl : φ' = fun z => z.elim 0 φ := funext padded
  set Φ : Option A × B → ℂ := besideZero (c • fun z => z.elim 0 φ)
  have finite : φ.support.Finite := by_contra fun infinite => by
    rw [innerProduct, finsum_of_infinite_support (Set.Infinite.mono (fun l hl => by simpa using hl) infinite)] at unit'
    exact zero_ne_one unit'
  let F' := F ∪ finite.toFinset.image fun l => (some l, 0)
  have pairing (χ : Option A × B → ℂ) :
      ∑ z ∈ F', star (Φ z) * χ z = star c * innerProduct φ fun l => χ (some l, 0) := by
    rw [innerProduct,
      finsum_eq_sum_of_support_subset (s := finite.toFinset) _ fun l hl => by simpa using left_ne_zero_of_mul hl,
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_image fun _ _ _ _ e => by simpa using e, Finset.mul_sum]
    · simp [Φ, besideZero, mul_assoc]
    · rintro ⟨_ | l, b⟩ - off
      · simp [Φ, besideZero]
      · by_cases zero : b = 0
        · simp [Φ, besideZero, show φ l = 0 by simpa [zero] using off]
        · simp [Φ, besideZero, zero]
  have target : ∑ z ∈ F', star (Φ z) * Φ z = 1 := by
    have scaled : innerProduct φ (fun l => Φ (some l, 0)) = c * innerProduct φ φ := by
      simp only [innerProduct, Φ, besideZero, ite_true, Option.elim_some, Pi.smul_apply, smul_eq_mul, mul_finsum,
        mul_left_comm]
    rw [pairing, scaled, unit', mul_one, Complex.star_def, Complex.conj_mul', hc]
    simp
  have source : ∑ z ∈ F', star (ψ z) * ψ z = 1 :=
    (Finset.sum_subset Finset.subset_union_left fun z _ off => by simp [by_contra fun ne => off (supp z ne)]).symm.trans
      unit
  have expand : ∑ z ∈ F', ‖ψ z - Φ z‖ ^ 2 = 2 - 2 * (∑ z ∈ F', star (Φ z) * ψ z).re := by
    have term z : ‖ψ z - Φ z‖ ^ 2 = (star (ψ z) * ψ z).re + (star (Φ z) * Φ z).re - 2 * (star (Φ z) * ψ z).re := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, source, target,
      Complex.one_re]
    ring
  have near := close.2 F'
  rw [Function.extend_id, Real.sqrt_le_left ((Real.sqrt_nonneg _).trans near), expand, pairing] at near
  have le := Complex.re_le_norm (star c * innerProduct φ fun l => ψ (some l, 0))
  rw [norm_mul, norm_star, hc, one_mul] at le
  linarith

end QL.P01
