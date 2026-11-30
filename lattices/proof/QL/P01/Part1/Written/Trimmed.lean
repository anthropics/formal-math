/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.ByGates
public import QL.P01.Stab.GivenPair
public import QL.Quantum.GateSets.Templates.Letters
import Batteries.Data.BitVec.Lemmas
import QL.P01.Sieve.Group.Gamma
import QL.Quantum.Listing.Trusted.Given
public import QLStatement.P01.Lemmas.Circuits.Sieve
public import QL.Comb.List.Merge

/-! # Corollary 4.6 and Theorem 4.11 for `Q` that bounds the numbers of gates

The size of a circuit in `LiftPar` counts its qubits too; that of Definition A.8 counts the operations. Qubits on which
no gate acts are left out. Conversely, ancillas of `Prep` (Theorems 4.11 and 32.16) are added to the register. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Common
open scoped Kronecker

namespace Sieve

/-! ## Qubits on which the group does not act -/

variable {Γ T Z Z' Y : Type} [Group Γ] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z'] [Fintype Y] [DecidableEq Y] {K : Subgroup Γ}

/-- Vectors `Ψ(t, ·)` with the same inner products and the same entries at `z₀` are found in a space of dimension
`|T| + 1`. -/
private theorem exists_purified (Ψ : T × Z → ℂ) (z₀ : Z) : ∃ Φ : T × Option T → ℂ, (∀ t, Φ (t, none) = Ψ (t, z₀)) ∧
    ∀ t t', ∑ z, star (Φ (t, z)) * Φ (t', z) = ∑ z, star (Ψ (t, z)) * Ψ (t', z) := by
  open scoped MatrixOrder ComplexOrder in
  let W : Matrix {z // z ≠ z₀} T ℂ := of fun z t => Ψ (t, z)
  obtain ⟨B, gram⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (posSemidef_conjTranspose_mul_self W).nonneg
  refine ⟨fun p => p.2.elim (Ψ (p.1, z₀)) (B · p.1), fun _ => rfl, fun t t' => ?_⟩
  rw [Fintype.sum_option, Fintype.sum_eq_add_sum_subtype_ne _ z₀]
  exact congrArg _ (congrFun₂ gram t t').symm

/-- A state that hides `K` beside further qubits may be replaced by one beside other qubits, if these have more basis
states than the register; the distance to states `ψ ⊗ |z₀⟩` stays. -/
private theorem Hides.exists_beside {Δ : Representation Γ T} {Ψ : T × Z → ℂ} (h : Hides (Δ.beside Z) K Ψ) (z₀ : Z)
    (z₀' : Z') (many : Fintype.card T < Fintype.card Z') : ∃ Ψ', Hides (Δ.beside Z') K Ψ' ∧
      ∀ ψ : T → ℂ, knorm (tensorOfTwo ψ (ket z₀') - Ψ') = knorm (tensorOfTwo ψ (ket z₀) - Ψ) := by
  obtain ⟨Φ, first, gram⟩ := exists_purified Ψ z₀
  obtain ⟨e⟩ : Nonempty (Option T ↪ Z') := Function.Embedding.nonempty_of_card_le (by simpa using many)
  let E := (1 : Matrix T T ℂ) ⊗ₖ funMatrix (e.setValue none z₀')
  have isometry : Eᴴ * E = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, funMatrix_isometry (e.setValue none z₀').injective]
    simp
  have coeff (A : Matrix T T ℂ) : braket Φ ((A ⊗ₖ 1) *ᵥ Φ) = braket Ψ ((A ⊗ₖ 1) *ᵥ Ψ) := by
    have expand {Z : Type} [Fintype Z] [DecidableEq Z] (Ψ : T × Z → ℂ) :
        braket Ψ ((A ⊗ₖ 1) *ᵥ Ψ) = ∑ t, ∑ t', A t t' * ∑ z, star (Ψ (t, z)) * Ψ (t', z) := by
      simp only [braket, dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, one_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans ?_
      simp [mul_left_comm]
    simp only [expand, gram]
  have hides : Hides (Δ.beside (Option T)) K Φ :=
    ⟨fun g hg => (coeff _).trans (h.one g hg), fun g hg => (coeff _).trans (h.zero g hg)⟩
  refine ⟨E *ᵥ Φ, hides.map isometry fun g => ?_, fun ψ => ?_⟩
  · simp [Representation.beside, E, ← mul_kronecker_mul]
  · have start : tensorOfTwo ψ (ket z₀') = E *ᵥ tensorOfTwo ψ (ket none) := by
      rw [kronecker_mulVec_tensorOfTwo, one_mulVec, funMatrix_mulVec_single, Function.Embedding.setValue_eq]
    have overlap : braket (tensorOfTwo ψ (ket none)) Φ = braket (tensorOfTwo ψ (ket z₀)) Ψ := by
      simp [braket, dotProduct, Fintype.sum_prod_type, tensorOfTwo_apply, Pi.single_apply, apply_ite, ite_mul, first]
    rw [start, ← mulVec_sub, knorm_mulVec_of_isometry _ isometry, knorm_eq_sqrt, knorm_eq_sqrt, nsq_sub,
      nsq_sub, overlap, hides.nsq_eq, h.nsq_eq, nsq_tensorOfTwo, nsq_tensorOfTwo, nsq_ket, nsq_ket]

/-- A representation that acts on the first of two registers. -/
private theorem Representation.exists_factor (Δ : Representation Γ Y) (e : Y ≃ T × Z) (z₀ : Z) {A : Γ → Matrix T T ℂ}
    (h : ∀ g, Δ.act g = (A g ⊗ₖ 1).submatrix e e) : ∃ Δ₀ : Representation Γ T, Δ₀.act = A := by
  have cancel {B B' : Matrix T T ℂ} (same : (B ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix e e = (B' ⊗ₖ 1).submatrix e e) :
      B = B' := by
    ext t t'
    simpa using congrFun₂ same (e.symm (t, z₀)) (e.symm (t', z₀))
  refine ⟨⟨A, cancel ?_, fun g g' => cancel ?_, fun g => cancel ?_⟩, rfl⟩
  · rw [← h, Δ.act_one, one_kronecker_one, submatrix_one_equiv]
  · rw [← h, Δ.act_mul, h, h, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  · rw [one_kronecker_one, submatrix_one_equiv, ← Δ.unitary g, h, conjTranspose_submatrix, submatrix_mul_equiv,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul]

/-- The representation on a register that consists of `T` and further qubits. -/
private def Representation.onParts (Δ : Representation Γ T) (e : Y ≃ T × Z) : Representation Γ Y where
  act g := ((Δ.beside Z).act g).submatrix e e
  act_one := by rw [Representation.act_one, submatrix_one_equiv]
  act_mul g g' := by rw [Representation.act_mul, submatrix_mul_equiv]
  unitary g := ((Δ.beside Z).unitary g).submatrix e

end Sieve

/-! ## A circuit on more qubits -/

section
variable {a b a' b' : ℕ} (e : Fin a ↪ Fin a') (f : Fin b ↪ Fin b')

@[simp] private theorem sideBySide_castAdd (i : Fin a) : sideBySide e f (i.castAdd b) = (e i).castAdd b' := by
  simp [sideBySide]

@[simp] private theorem sideBySide_natAdd (i : Fin b) : sideBySide e f (i.natAdd a) = (f i).natAdd a' := by
  simp [sideBySide]

private theorem append_sideBySide {α : Type} (x : Fin a' → α) (y : Fin b' → α) :
    Fin.append x y ∘ sideBySide e f = Fin.append (x ∘ e) (y ∘ f) :=
  funext fun i => by induction i using Fin.addCases <;> simp

private theorem castAdd_mem (i : Fin a') : i.castAdd b' ∈ Set.range (sideBySide e f) ↔ i ∈ Set.range e := by
  refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨j.castAdd b, by simp [hj]⟩⟩
  induction j using Fin.addCases <;> simp [Fin.ext_iff] at hj
  · exact ⟨_, Fin.ext hj⟩
  · omega

private theorem natAdd_mem (i : Fin b') : i.natAdd a' ∈ Set.range (sideBySide e f) ↔ i ∈ Set.range f := by
  refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨j.natAdd a, by simp [hj]⟩⟩
  induction j using Fin.addCases <;> simp [Fin.ext_iff] at hj
  · omega
  · exact ⟨_, Fin.ext hj⟩

private theorem le_sideBySide (i : Fin (a + b)) : a' ≤ sideBySide e f i ↔ a ≤ i := by
  induction i using Fin.addCases with
  | left i => simpa using (iff_of_false (e i).2.not_ge i.2.not_ge)
  | right i => simp

end

private theorem Common.QuantumCircuit.join_eq {𝔤 : Type} [Gates 𝔤] {C : QuantumCircuit 𝔤} (x : Fin C.inputQubits → Bool)
    (p : C.Work) :
    C.join (.ofFn x) (.ofFn p.1) (.ofFnLE p.2) = .ofFnLE (Fin.append (Fin.append x p.1) p.2) := by
  refine congrArg BitVec.ofFnLE (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;> simp
  | right i => simp [BitVec.getElem_ofFnLE, show ¬C.inputQubits + C.outputQubits + i < C.inputQubits by omega]

/-- The gates of `C₀` on some of the qubits of `C` leave the others alone. -/
private theorem Common.QuantumCircuit.block_move {𝔤 : Type} [Gates 𝔤] {C₀ C : QuantumCircuit 𝔤}
    {ea : Fin C₀.inputQubits ↪ Fin C.inputQubits} {eo : Fin C₀.outputQubits ↪ Fin C.outputQubits}
    {ew : Fin C₀.otherQubits ↪ Fin C.otherQubits} [Gates.Matrices 𝔤]
    (h : C.gates = C₀.gates.map (·.move (sideBySide (sideBySide ea eo) ew).injective)) (x : Fin C.inputQubits → Bool)
    (p q : C.Work) : C.block x p q =
      if (∀ i ∉ Set.range eo, p.1 i = q.1 i) ∧ ∀ i ∉ Set.range ew, p.2 i = q.2 i then
        C₀.block (x ∘ ea) (p.1 ∘ eo, p.2 ∘ ew) (q.1 ∘ eo, q.2 ∘ ew) else 0 := by
  have picked (p : C.Work) : pick (sideBySide (sideBySide ea eo) ew) (.ofFnLE (Fin.append (Fin.append x p.1) p.2)) =
      .ofFnLE (Fin.append (Fin.append (x ∘ ea) (p.1 ∘ eo)) (p.2 ∘ ew)) := by
    rw [← append_sideBySide, ← append_sideBySide]
    exact congrArg BitVec.ofFnLE (funext fun i => by simp [BitVec.getElem_ofFnLE])
  rw [block, block, of_apply, of_apply, h, circuitOp_move, onQubits, of_apply, join_eq, join_eq, join_eq, join_eq,
    picked, picked]
  refine if_congr ?_ rfl rfl
  have off (i) : (∀ j, sideBySide (sideBySide ea eo) ew j ≠ i) ↔ i ∉ Set.range (sideBySide (sideBySide ea eo) ew) :=
    not_exists.symm
  simp only [AgreeOff, off, Fin.forall_fin_add, castAdd_mem, natAdd_mem, Fin.getElem_fin, BitVec.getElem_ofFnLE,
    Fin.eta, Fin.append_left, Fin.append_right, implies_true, true_and]

namespace Sieve.Circuits

variable {𝔤 : Type} [Gates 𝔤] {n : ℕ}

namespace Inside

variable {D₀ D : Circuits n 𝔤} (h : D₀.Inside D)

include h in
theorem wf_iff : D.WF ↔ D₀.WF := by
  have gates {a o w : ℕ} (l : List (Placed (a + o + w) 𝔤)) :
      (⟨a, o, w, l.map .inl⟩ : QuantumCircuit 𝔤).WellFormed ↔
        ∀ g ∈ l, ∀ j, ¬Gates.control g.gate j → a ≤ g.qubit j := by
    refine ⟨fun wf g hg j free => wf.input g (List.mem_map_of_mem hg) _ ⟨j, by simpa using free, rfl⟩,
      fun h => ⟨?_, ?_⟩⟩
    · rintro g hg _ ⟨j, free, rfl⟩
      exact h g (by simpa using hg) j (by simpa using free)
    · simp [List.pairwise_map, List.pairwise_of_forall]
  have outside {a o w a' o' w' : ℕ} (ea : Fin a ↪ Fin a') (eo : Fin o ↪ Fin o') (ew : Fin w ↪ Fin w') (q) :
      a' ≤ sideBySide (sideBySide ea eo) ew q ↔ a ≤ q := by
    induction q using Fin.addCases with
    | left q => simpa using le_sideBySide ea eo q
    | right q => simp [Nat.add_assoc]
  simp only [WF, gates, h.prep, h.act, List.forall_mem_map, Placed.move, Function.comp, outside]

/-- The contents of the further qubits of the register. -/
private abbrev Idle : Type := {i // i ∉ Set.range h.register} → Bool

/-- The contents of the register of `D₀`, and those of the further qubits. -/
private noncomputable def split : (Fin D.m → Bool) ≃ (Fin D₀.m → Bool) × h.Idle :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range h.register) _).trans
    (.prodCongr (.arrowCongr (Equiv.ofInjective _ h.register.injective).symm (.refl _)) (.refl _))

private theorem split_apply (y) : h.split y = (y ∘ h.register, fun i => y i.1) := rfl

variable [Gates.Matrices 𝔤] {Γ : Type} (x : Fin D.a → Bool) (code : Γ → Fin n → Bool)

private theorem mat_prepare : ((D.prepare x).mat · ()) =
    tensorOfTwo ((D₀.prepare (x ∘ h.input)).mat · ()) (ket fun _ => false) ∘ h.split := by
  have entry (D : Circuits n 𝔤) (x y) :
      (D.prepare x).mat y () = D.prepCircuit.block x (y, fun _ => false) D.prepCircuit.clear := by
    simp [prepare, QuantumCircuit.mat_staged, mul_apply, funMatrix_apply, Fintype.sum_prod_type]
    exact congrArg (fun z => D.prepCircuit.block x (y, z) _) (Subsingleton.elim ..)
  have gates : D.prepCircuit.gates = D₀.prepCircuit.gates.map
      (·.move (sideBySide (sideBySide h.input h.register) (.refl (Fin 0))).injective) := by
    simp [QuantumCircuit.gates, List.filterMap_map, Function.comp_def, h.prep]
  funext y
  rw [entry, QuantumCircuit.block_move gates]
  simp [tensorOfTwo_apply, split_apply, entry, Pi.single_apply, funext_iff, QuantumCircuit.clear, Function.comp_def]

private theorem mat_action (g : Γ) (y z y') : (D.action x code g).mat (y, z) (y', fun _ => false) =
    if (h.split y).2 = (h.split y').2 ∧ ∀ i ∉ Set.range h.ancillas, z i = false then
      (D₀.action (x ∘ h.input) code g).mat ((h.split y).1, z ∘ h.ancillas) ((h.split y').1, fun _ => false) else 0 := by
  have gates : D.actCircuit.gates = D₀.actCircuit.gates.map
      (·.move (sideBySide (sideBySide (sideBySide h.input (.refl (Fin n))) h.register) h.ancillas).injective) := by
    simp [QuantumCircuit.gates, List.filterMap_map, Function.comp_def, h.act]
  rw [action, action, QuantumCircuit.mat_staged, QuantumCircuit.mat_staged, QuantumCircuit.block_move gates,
    append_sideBySide]
  exact if_congr (by simp [split_apply, funext_iff]) rfl rfl

end Inside

variable {Γ : Type} [Group Γ] {code : Γ → Fin n → Bool} {H : Subgroup Γ} {ε₁ : ℝ}

/-- `Source`, where the state that hides `H` may lie in further qubits `Z`, which `Prep` leaves in the state `|z₀⟩`. -/
private structure SourceBeside [Gates.Matrices 𝔤] (D : Circuits n 𝔤) (x : Fin D.a → Bool) (code : Γ → Fin n → Bool)
    (U : Representation Γ (Fin D.m → Bool)) (H : Subgroup Γ) (ε₁ : ℝ) {Z : Type} [Fintype Z] [DecidableEq Z] (z₀ : Z) :
      Prop where
  acts : ∀ g y z y', (D.action x code g).mat (y, z) (y', fun _ => false) =
    if z = fun _ => false then U.act g y y' else 0
  near : ∃ Ψ, Hides (U.beside Z) H Ψ ∧ knorm (tensorOfTwo ((D.prepare x).mat · ()) (ket z₀) - Ψ) ≤ ε₁

private theorem Inside.tensorOfTwo_split {D₀ D : Circuits n 𝔤} (h : D₀.Inside D) (Ψ : (Fin D₀.m → Bool) → ℂ) :
    tensorOfTwo Ψ (ket fun _ => false) ∘ h.split =
      fun y => if ∀ i ∉ Set.range h.register, y i = false then Ψ (y ∘ h.register) else 0 := by
  ext y
  simp [tensorOfTwo_apply, split_apply, Pi.single_apply, funext_iff]

private theorem Inside.onParts_act {D₀ D : Circuits n 𝔤} (h : D₀.Inside D) (U₀ : Representation Γ (Fin D₀.m → Bool))
    (g y y') :
    (U₀.onParts h.split).act g y y' =
      if ∀ i ∉ Set.range h.register, y i = y' i then U₀.act g (y ∘ h.register) (y' ∘ h.register) else 0 := by
  simp [Representation.onParts, Representation.beside, one_apply, split_apply, funext_iff]

/-- If the action of `D₀` is `U₀`, that of `D` is `U₀ ⊗ 1`. -/
private theorem Inside.acts [Gates.Matrices 𝔤] {D₀ D : Circuits n 𝔤} (h : D₀.Inside D) (x : Fin D.a → Bool)
    {U₀ : Representation Γ (Fin D₀.m → Bool)}
    (acts : ∀ g y z y', (D₀.action (x ∘ h.input) code g).mat (y, z) (y', fun _ => false) =
      if z = fun _ => false then U₀.act g y y' else 0) (g y z y') :
    (D.action x code g).mat (y, z) (y', fun _ => false) =
      if z = fun _ => false then (U₀.onParts h.split).act g y y' else 0 := by
  have clear : (z = fun _ => false) ↔ (∀ i ∉ Set.range h.ancillas, z i = false) ∧
      z ∘ h.ancillas = fun _ => false := by
    refine ⟨fun zero => zero ▸ ⟨fun _ _ => rfl, rfl⟩, fun ⟨off, on⟩ => funext fun i => ?_⟩
    by_cases inside : i ∈ Set.range h.ancillas
    · obtain ⟨j, rfl⟩ := inside
      exact congrFun on j
    · exact off i inside
  rw [h.mat_action, acts, h.onParts_act, ← ite_and, ← ite_and]
  exact if_congr (by simp only [clear, split_apply, funext_iff, Subtype.forall]; tauto) rfl rfl

private theorem Inside.source_iff [Gates.Matrices 𝔤] {D₀ D : Circuits n 𝔤} (h : D₀.Inside D) (x : Fin D.a → Bool) :
    (∃ U, D.Source x code U H ε₁) ↔ ∃ U₀, D₀.SourceBeside (x ∘ h.input) code U₀ H ε₁ (fun _ => false : h.Idle) := by
  have distance (Ψ) : √(∑ y, ‖(D.prepare x).mat y () - (Ψ ∘ h.split) y‖ ^ 2) =
      knorm (tensorOfTwo ((D₀.prepare (x ∘ h.input)).mat · ()) (ket fun _ => false) - Ψ) := by
    refine congrArg _ (Fintype.sum_equiv h.split _ _ fun y => ?_)
    rw [congrFun (h.mat_prepare x) y]
    rfl
  constructor
  · rintro ⟨U, acts, Ψ, hides, near⟩
    let A (g : Γ) : Matrix _ _ ℂ :=
      of fun t t' => (D₀.action (x ∘ h.input) code g).mat (t, fun _ => false) (t', fun _ => false)
    have factor g : U.act g = (A g ⊗ₖ 1).submatrix h.split h.split := by
      ext y y'
      simpa [A, one_apply, Function.comp_def] using (acts g y (fun _ => false) y').symm.trans (h.mat_action ..)
    obtain ⟨U₀, act_eq⟩ := U.exists_factor h.split (fun _ => false) factor
    obtain ⟨Ψ, rfl⟩ := h.split.injective.surjective_comp_right Ψ
    have beside :=
      hides.regroup (Δ' := U₀.beside _) h.split.symm fun g => by simp [factor, Representation.beside, act_eq]
    refine ⟨U₀, fun g t z t' => ?_, Ψ, by simpa [Function.comp_def] using beside,
      (distance Ψ).symm.trans_le near⟩
    split_ifs with clear
    · rw [clear, act_eq]
      rfl
    · let z' := Function.extend h.ancillas z fun _ => false
      have back : z' ∘ h.ancillas = z := Function.extend_comp h.ancillas.injective ..
      have used : z' ≠ fun _ => false := fun zero => clear (back ▸ zero ▸ rfl)
      have entry := h.mat_action x code g (h.split.symm (t, fun _ => false)) z' (h.split.symm (t', fun _ => false))
      rw [acts, ite_eq_right used, ite_eq_left ⟨by simp, fun i off => Function.extend_apply' _ _ i off⟩, back] at entry
      simpa using entry.symm
  · rintro ⟨U₀, acts, Ψ, hides, near⟩
    exact ⟨U₀.onParts h.split, h.acts x acts, Ψ ∘ h.split, hides.regroup _ fun _ => rfl,
      (distance Ψ).trans_le near⟩

/-! ## Ancillas of `Prep` -/

namespace Printed

variable (D : Printed n 𝔤)

private def inside : D.acting.Inside { D.padded with prepGates := [] } := ⟨.refl _, D.register, .refl _, rfl, rfl⟩

/-- PAPER. The hypothesis on `T` of Theorem 32.16 as printed: `T` bounds the numbers of gates and of qubits of the two
circuits. -/
theorem within {T : ℕ} (prep : D.prepGates.length ≤ T ∧ D.a + D.M ≤ T)
    (act : D.actGates.length ≤ T ∧ D.a + n + D.m + D.w ≤ T) : D.padded.Within T := by
  simp only [Within, QuantumCircuit.size, List.length_map]
  omega

/-- PAPER. The hypothesis of Corollary 4.6 and Theorem 32.16 as printed: if `Prep |0⟩` is within `ε₁` of `Ψ ⊗ |0⟩`,
where `Ψ` hides `H` with respect to `U`, then `Source` holds on the register of all qubits of `Prep`, for `U ⊗ 1`. -/
theorem source [Gates.Matrices 𝔤] {x : Fin D.a → Bool} {U : Representation Γ (Fin D.m → Bool)}
    {Ψ : (Fin D.m → Bool) → ℂ} (acts : ∀ g y z y', (D.acting.action x code g).mat (y, z) (y', fun _ => false) =
      if z = fun _ => false then U.act g y y' else 0) (hides : Hides U H Ψ)
    (near : √(∑ y, ‖(D.padded.prepare x).mat y () -
      if ∀ i ∉ Set.range D.register, y i = false then Ψ (y ∘ D.register) else 0‖ ^ 2) ≤ ε₁) :
    ∃ U', D.padded.Source x code U' H ε₁ ∧ ∀ g y y', U'.act g y y' =
      if ∀ i ∉ Set.range D.register, y i = y' i then U.act g (y ∘ D.register) (y' ∘ D.register) else 0 := by
  let h := D.inside
  refine ⟨U.onParts h.split, ⟨h.acts x acts, tensorOfTwo Ψ (ket fun _ => false) ∘ h.split,
    (hides.beside (nsq_ket _)).regroup _ fun _ => rfl, ?_⟩, h.onParts_act U⟩
  rw [h.tensorOfTwo_split]
  exact near

end Printed

end Sieve.Circuits

/-! ## The qubits on which no gate acts are left out -/

section
variable {𝔤 : Type} [Gates 𝔤] {N N₀ c : ℕ}

/-- The qubits on which the gates act. -/
private noncomputable def touched (l : List (Placed N 𝔤)) : Finset (Fin N) := {q | ∃ g ∈ l, q ∈ Set.range g.qubit}

private theorem card_touched (arity : ∀ g : 𝔤, Gates.arity g ≤ c) (l : List (Placed N 𝔤)) :
    (touched l).card ≤ c * l.length := by
  induction l with
  | nil => simp [touched]
  | cons g l ih =>
    have split : touched (g :: l) = Finset.univ.image g.qubit ∪ touched l := by ext; simp [touched]
    have first : (Finset.univ.image g.qubit).card ≤ c := Finset.card_image_le.trans (by simpa using arity _)
    rw [split, List.length_cons, Nat.mul_succ, add_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add first ih)

private theorem exists_moved (e : Fin N₀ ↪ Fin N) {l : List (Placed N 𝔤)} (inside : ∀ q ∈ touched l, q ∈ Set.range e) :
    ∃ l₀ : List (Placed N₀ 𝔤), l = l₀.map (·.move e.injective) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons g l ih =>
    obtain ⟨l₀, rfl⟩ := ih fun q hq => inside q (by simp [touched] at hq ⊢; exact .inr hq)
    choose q hq using fun j => inside (g.qubit j) (by simp [touched])
    have distinct : q.Injective := fun j j' same => g.distinct (by rw [← hq, ← hq, same])
    refine ⟨⟨g.gate, q, distinct⟩ :: l₀, congrArg (· :: _) ?_⟩
    simp only [Placed.move, show e ∘ q = g.qubit from funext hq]

/-- A register for those qubits `i` of a register whose places `f i` or `f' i` lie in `S` or `S'`. -/
private theorem exists_part {a N' : ℕ} {f : Fin a → Fin N} {f' : Fin a → Fin N'} (hf : f.Injective) (hf' : f'.Injective)
    (S : Finset (Fin N)) (S' : Finset (Fin N')) : ∃ a₀ ≤ S.card + S'.card, ∃ e : Fin a₀ ↪ Fin a,
      (∀ i, f i ∈ S → i ∈ Set.range e) ∧ ∀ i, f' i ∈ S' → i ∈ Set.range e := by
  let part := S.preimage f hf.injOn ∪ S'.preimage f' hf'.injOn
  refine ⟨part.card, (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_), (part.orderEmbOfFin rfl).toEmbedding,
    fun i hi => ?_, fun i hi => ?_⟩
  · exact Finset.card_le_card_of_injOn f (by simp [Set.MapsTo]) hf.injOn
  · exact Finset.card_le_card_of_injOn f' (by simp [Set.MapsTo]) hf'.injOn
  all_goals simp [part, hi]

end

namespace Sieve

namespace Circuits

variable {𝔤 : Type} [Gates 𝔤] {n c : ℕ}

private theorem exists_inside (arity : ∀ g : 𝔤, Gates.arity g ≤ c) (D : Circuits n 𝔤) :
    let s := c * (D.prepGates.length + D.actGates.length)
    ∃ D₀ : Circuits n 𝔤, Nonempty (D₀.Inside D) ∧ D₀.a ≤ s ∧ D₀.m ≤ s ∧ D₀.w ≤ s := by
  have few := Nat.add_le_add (card_touched arity D.prepGates) (card_touched arity D.actGates)
  rw [← Nat.mul_add] at few
  obtain ⟨a, ha, ea, prepA, actA⟩ := exists_part
    (f := fun i : Fin D.a => (i.castAdd D.m).castAdd 0) (f' := fun i => ((i.castAdd n).castAdd D.m).castAdd D.w)
    (fun _ _ => by simp) (fun _ _ => by simp) (touched D.prepGates) (touched D.actGates)
  obtain ⟨m, hm, em, prepM, actM⟩ := exists_part
    (f := fun i : Fin D.m => (i.natAdd D.a).castAdd 0) (f' := fun i => (i.natAdd (D.a + n)).castAdd D.w)
    (fun _ _ => by simp) (fun _ _ => by simp) (touched D.prepGates) (touched D.actGates)
  obtain ⟨w, hw, ew, actW, -⟩ := exists_part (f := Fin.natAdd (D.a + n + D.m)) (f' := id)
    (Fin.natAdd_injective ..) Function.injective_id (touched D.actGates) (∅ : Finset (Fin D.w))
  obtain ⟨prep, prep_eq⟩ := exists_moved (sideBySide (sideBySide ea em) (.refl (Fin 0))) (l := D.prepGates) (by
    simpa only [Fin.forall_fin_add, castAdd_mem, natAdd_mem, IsEmpty.forall_iff, and_true] using ⟨prepA, prepM⟩)
  obtain ⟨act, act_eq⟩ := exists_moved (sideBySide (sideBySide (sideBySide ea (.refl (Fin n))) em) ew)
    (l := D.actGates) (by
      simpa only [Fin.forall_fin_add, castAdd_mem, natAdd_mem] using ⟨⟨⟨actA, fun i _ => ⟨i, rfl⟩⟩, actM⟩, actW⟩)
  rw [Finset.card_empty] at hw
  exact ⟨⟨a, m, w, prep, act⟩, ⟨ea, em, ew, prep_eq, act_eq⟩, ha.trans few, hm.trans few, show w ≤ _ by omega⟩

/-- The register gets `s` more qubits. -/
private def widen (D : Circuits n 𝔤) (s : ℕ) : Circuits n 𝔤 :=
  ⟨D.a, D.m + s, D.w,
    D.prepGates.map (·.move (sideBySide (sideBySide (.refl _) (Fin.castAddEmb s)) (.refl _)).injective),
    D.actGates.map
      (·.move (sideBySide (sideBySide (sideBySide (.refl _) (.refl _)) (Fin.castAddEmb s)) (.refl _)).injective)⟩

private def inside_widen (D : Circuits n 𝔤) (s : ℕ) : D.Inside (D.widen s) :=
  ⟨.refl _, Fin.castAddEmb s, .refl _, rfl, rfl⟩

/-- The gates of `D` on few qubits are again circuits `Prep` and for the controlled action, with the same error. -/
theorem exists_trimmed [Gates.Matrices 𝔤] (arity : ∀ g : 𝔤, Gates.arity g ≤ c) (D : Circuits n 𝔤) :
    let s := c * (D.prepGates.length + D.actGates.length)
    ∃ (D₀ D' : Circuits n 𝔤) (h : D₀.Inside D) (h' : D₀.Inside D'), D'.a ≤ s ∧ D'.m ≤ 2 * s + 1 ∧ D'.w ≤ s ∧
      ∀ x, ∃ x', x' ∘ h'.input = x ∘ h.input ∧ ∀ (Γ : Type) [Group Γ] (code : Γ → Fin n → Bool) U H ε₁,
        D.Source x code U H ε₁ → ∃ U', D'.Source x' code U' H ε₁ := by
  obtain ⟨D₀, ⟨h⟩, ha, hm, hw⟩ := exists_inside arity D
  let h' := D₀.inside_widen (D₀.m + 1)
  refine ⟨D₀, _, h, h', ha, by simp only [widen]; omega,
    hw, fun x => ⟨x ∘ h.input, rfl, fun Γ _ code U H ε₁ source => ?_⟩⟩
  obtain ⟨U₀, acts, Ψ, hides, near⟩ := (h.source_iff x).1 ⟨U, source⟩
  have many : Fintype.card (Fin D₀.m → Bool) < Fintype.card h'.Idle := by
    have idle : Fintype.card {i // i ∉ Set.range h'.register} = D₀.m + 1 := by
      rw [Fintype.card_subtype_compl, Set.card_range_of_injective h'.register.injective]
      exact (congrArg₂ (· - ·) (Fintype.card_fin _) (Fintype.card_fin _)).trans (Nat.add_sub_cancel_left ..)
    rw [Fintype.card_fun, Fintype.card_fun, idle, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_succ one_lt_two
  obtain ⟨Ψ', hides', same⟩ := hides.exists_beside (fun _ => false) (fun _ => false : h'.Idle) many
  exact (h'.source_iff _).2 ⟨U₀, acts, Ψ', hides', (same _).trans_le near⟩

end Circuits

open Gamma

variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤] {r k c : ℕ}

omit [Gates 𝔤] [Gates.Matrices 𝔤] in
/-- PAPER. Proof of Theorem 4.11, Step 1: `k ≤ C Q`, as a circuit for products in `Γ` computes `r² k` bits; no gate acts
on more than `c` qubits. -/
theorem Multiplies.bits_le [Gates 𝔤] [Gates.Matrices 𝔤] [Gates.Lawful 𝔤] (arity : ∀ g : 𝔤, Gates.arity g ≤ c)
    {G : Matrix (Fin r) (Fin r) ℤ} {C : QuantumCircuit 𝔤} (h : Multiplies G k C) : r * r * k ≤ c * C.gates.length := by
  obtain ⟨fits, input, computes⟩ := h
  let ones : Gamma G k := ⟨of fun _ _ => ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k))⟩
  let result (i : Fin (r * r * k)) : Fin (C.inputQubits + C.outputQubits + C.otherQubits) :=
    ((i.castLE fits).natAdd C.inputQubits).castAdd C.otherQubits
  have written (i) : result i ∈ touched C.gates := by
    by_contra idle
    have entry := congrFun (computes (ones, 1)) (C.join (input (ones, 1)) (.ofFn (ones * 1).bits) 0)
    rw [mulVec_single_one, col_apply] at entry
    have kept := getElem_eq_of_circuitOp_ne_zero (q := result i)
      (fun g hg ⟨j, _, at_j⟩ => idle (by simpa [touched] using ⟨g, hg, j, at_j⟩)) (entry.trans_ne (by simp))
    simp [QuantumCircuit.join, BitVec.getElem_ofFnLE, result, Gamma.bits, mul_mat, ones, -Nat.cast_pred,
      ZMod.val_natCast, i.2.trans_le fits] at kept
    exact kept.not_gt i.modNat.2
  calc r * r * k = (Finset.univ : Finset (Fin (r * r * k))).card := by simp
    _ ≤ (touched C.gates).card :=
        Finset.card_le_card_of_injOn result (fun i _ => written i) fun _ _ _ _ => by simp [result]
    _ ≤ c * C.gates.length := card_touched arity _

/-- `Prep` has no larger error in the situation `x'` than in `x`. -/
private def LiftData.AsGood {D D' : Circuits (r * r * k) 𝔤} (x' : LiftData r k D') (x : LiftData r k D) : Prop :=
  ∀ Δ ε₁, D.Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ →
    ∃ Δ', D'.Source x'.x Gamma.bits Δ' (.closure (signs x'.G k)) ε₁

variable {𝒢 : GateSet} {P P' : Prog Empty Empty} {C : ℕ}

/-- The printed hypothesis on `Q` gives that of `LiftPar`, for a polynomial in `Q`. -/
private theorem exists_liftPar (arity : ∀ g, 𝒢.arity g ≤ c) {Q : ℕ} {D : Circuits (r * r * k) 𝒢.Gate}
    (few : GatesLe r k Q D) : ∃ (Q' : ℕ) (D' : Circuits (r * r * k) 𝒢.Gate),
      (∀ C, (Q' + 2) ^ C ≤ (Q + 2) ^ ((9 * c + 3) * C)) ∧ LiftPar r k Q' D' ∧
      ∀ x : LiftData r k D, ∃ x' : LiftData r k D', x'.Trims x ∧ x'.AsGood x := by
  obtain ⟨rank, level, wf, prep, act, G, C, products, few⟩ := few
  obtain ⟨D₀, D', h, h', ha, hm, hw, trimmed⟩ := D.exists_trimmed arity
  have bits : r * r * k ≤ c * Q := (products.bits_le arity).trans (Nat.mul_le_mul_left _ few)
  have touched : c * (D.prepGates.length + D.actGates.length) ≤ 2 * (c * Q) := by nlinarith
  have prep' : D'.prepGates.length ≤ Q := by simpa [h'.prep, h.prep] using prep
  have act' : D'.actGates.length ≤ Q := by simpa [h'.act, h.act] using act
  have small : r ≤ r * r * k ∧ k ≤ r * r * k :=
    ⟨by nlinarith [Nat.mul_le_mul rank level], Nat.le_mul_of_pos_left k (Nat.mul_pos rank rank)⟩
  refine ⟨9 * (c * Q) + Q + 1, D', fun C => (Nat.pow_le_pow_left ?_ C).trans_eq (pow_mul ..).symm,
    ⟨by omega, by omega, h'.wf_iff.2 (h.wf_iff.1 wf), ?_⟩, fun x => ?_⟩
  · calc 9 * (c * Q) + Q + 1 + 2 ≤ (9 * c + 2) * (Q + 2) := by nlinarith
      _ ≤ (Q + 2) ^ (9 * c + 2) * (Q + 2) := by
          gcongr
          exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
  · simp only [QuantumCircuit.size, List.length_map]
    omega
  · obtain ⟨x', same, source⟩ := trimmed x.x
    obtain ⟨Δ, ε₁, given⟩ := x.source
    obtain ⟨Δ', given'⟩ := source _ _ _ _ _ given
    exact ⟨⟨x.G, x', x.form, Δ', ε₁, given'⟩, ⟨rfl, D₀, h, h', same⟩, fun _ _ => source _ _ _ _ _⟩

/-- PAPER. Corollary 4.6, Theorem 4.11: under the printed hypothesis the given circuits, on the qubits that their gates
touch, meet the hypothesis of the uniform forms, for a bound polynomial in `Q` and with the same error of `Prep`. -/
theorem GatesLe.exists_liftPar {𝒢 : GateSet} {c r k Q : ℕ} (arity : ∀ g, 𝒢.arity g ≤ c)
    {D : Circuits (r * r * k) 𝒢.Gate} (few : GatesLe r k Q D) : ∃ (Q' : ℕ) (D' : Circuits (r * r * k) 𝒢.Gate),
      Q' + 2 ≤ (Q + 2) ^ (9 * c + 3) ∧ LiftPar r k Q' D' ∧ ∀ x : LiftData r k D, ∃ x' : LiftData r k D', x'.Trims x ∧
        ∀ Δ ε₁, D.Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ →
          ∃ Δ', D'.Source x'.x Gamma.bits Δ' (.closure (signs x'.G k)) ε₁ :=
  have ⟨Q', D', small, ok, trims⟩ := Sieve.exists_liftPar arity few
  ⟨Q', D', by simpa using small 1, ok, trims⟩

/-- Corollary 4.6 if `Q` bounds the numbers of gates only; no gate acts on more than `c` qubits. -/
theorem SourceCircuit.byGates (h : SourceCircuit 𝒢 P P' C) (arity : ∀ g, 𝒢.arity g ≤ c) :
    SourceByGates 𝒢 ((9 * c + 3) * C) := fun r k Q D few i one le x => by
  obtain ⟨Q', D', bound, par, trimmed⟩ := exists_liftPar arity few
  obtain ⟨x', trims, good⟩ := trimmed x
  obtain ⟨listed, contains, states⟩ := h r k Q' D' par i one le
  obtain ⟨source, action⟩ := listed {x'} (Set.injOn_singleton ..)
  obtain ⟨U, b, -, sizeU, -, -, appliesU⟩ := source ⟨⟨x', rfl⟩⟩
  obtain ⟨A, b', -, sizeA, -, -, appliesA⟩ := action ⟨⟨⟨x', rfl⟩, 1⟩⟩
  refine ⟨D', x', trims, U, A, b, b', ?_, appliesU, fun _ φ => contains _ (Subtype.val ∘ φ), ?_, appliesA,
    fun Δ ε₁ given => (good Δ ε₁ given).elim ((states x').2 · ε₁)⟩
  · exact le_trans (mod_cast sizeU) (Nat.mul_le_mul_left _ (bound C))
  · exact le_trans (mod_cast sizeA) (Nat.mul_le_mul_left _ (bound C))

/-- Theorem 4.11 if `Q` bounds the numbers of gates only. -/
theorem LiftCircuit.byGates [Elimination] (h : LiftCircuit 𝒢 P C) (arity : ∀ g, 𝒢.arity g ≤ c) :
    LiftByGates 𝒢 ((9 * c + 3) * C) := fun r k Q D few x => by
  obtain ⟨Q', D', bound, par, trimmed⟩ := exists_liftPar arity few
  obtain ⟨x', trims, good⟩ := trimmed x
  obtain ⟨listed, contains, laws⟩ := h r k Q' D' par
  obtain ⟨𝒞, -, -, size, carries⟩ := listed {x'} (Set.injOn_singleton ..) ⟨⟨x', rfl⟩⟩
  obtain ⟨-, μ, law, generates⟩ := laws x'
  refine ⟨D', x', trims, ⟨𝒞, ?_, carries⟩, fun _ φ => contains _ (Subtype.val ∘ φ), μ, law,
    fun Δ ε₁ given => (good Δ ε₁ given).elim (generates · ε₁)⟩
  exact le_trans (mod_cast size) (Nat.mul_le_mul_left _ (bound C))

end Sieve

end QL
