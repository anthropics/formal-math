/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Components
public import QLStatement.P01.Lemmas.Five.Rows
import QL.Quantum.Stages.Rules.Forms
import QL.Num.ZMod.Basic
public import QL.Ket.Operator.Embeds

/-! # Selection circuits (Section 37.3) -/

public section

namespace QL.Four

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve QL.Stab
open scoped Kronecker

section Flag
variable {O A B : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- First `U` on the first register, then `U' a` on the second one, where `a` is the content of the first. -/
@[expose] def andThen (U : Matrix A A ℂ) (U' : A → Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ := ctl U' * U ⊗ₖ 1

theorem isUnitary_andThen {U : Matrix A A ℂ} {U' : A → Matrix B B ℂ} (h : IsUnitary U) (h' : ∀ a, IsUnitary (U' a)) :
    IsUnitary (andThen U U') := (isUnitary_ctl h').mul (h.kronecker .one)

theorem andThen_mulVec (U : Matrix A A ℂ) (U' : A → Matrix B B ℂ) (φ : A → ℂ) (ψ : B → ℂ) :
    andThen U U' *ᵥ tensorOfTwo φ ψ = fun x => (U *ᵥ φ) x.1 * (U' x.1 *ᵥ ψ) x.2 := by
  rw [andThen, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec, ctl_mulVec_tensorOfTwo]

open Classical in
/-- The NOT gate on the flag qubit, if `P` holds. -/
@[expose] noncomputable def flagIf (P : Prop) : Matrix (ZMod 2) (ZMod 2) ℂ := funMatrix fun b => if P then b + 1 else b

theorem isUnitary_flagIf (P : Prop) : IsUnitary (flagIf P) :=
  funMatrix_isometry fun a b h => by by_cases hP : P <;> simpa [hP] using h

open Classical in
/-- The flag qubit is left in the state `|0⟩` if and only if `P` fails. -/
theorem flagIf_ket_zero (P : Prop) : (flagIf P *ᵥ ket 0) 0 = if P then 0 else 1 := by
  by_cases hP : P <;> simp [flagIf, hP, funMatrix_apply]

variable [Zero A]

/-- `ψ = ∑ a(o) |o⟩|0⟩|0⟩ + |Ξ⟩|1⟩` for some vector `Ξ`; the second register consists of ancilla qubits, and the last
qubit is the flag qubit. -/
@[expose] def Flagged (ψ : O × A × ZMod 2 → ℂ) (a : O → ℝ) : Prop :=
  ∃ Ξ : O × A → ℂ, ψ = ∑ o, (a o : ℂ) • ket (o, 0, 0) + funMatrix (fun x : O × A => (x.1, x.2, 1)) *ᵥ Ξ

theorem flagged_iff {ψ : O × A × ZMod 2 → ℂ} {a : O → ℝ} :
    Flagged ψ a ↔ ∀ o x, ψ (o, x, 0) = if x = 0 then (a o : ℂ) else 0 := by
  have zero (Ξ : O × A → ℂ) o x : (funMatrix (fun x : O × A => (x.1, x.2, (1 : ZMod 2))) *ᵥ Ξ) (o, x, 0) = 0 :=
    funMatrix_mulVec_of_ne (by simp) _
  have one (Ξ : O × A → ℂ) o x : (funMatrix (fun x : O × A => (x.1, x.2, (1 : ZMod 2))) *ᵥ Ξ) (o, x, 1) = Ξ (o, x) :=
    funMatrix_mulVec_apply (fun _ _ h => by simpa [Prod.ext_iff] using h) Ξ (o, x)
  refine ⟨fun ⟨Ξ, h⟩ o x => by simp [h, zero, Pi.single_apply, ite_and], fun h => ⟨fun x => ψ (x.1, x.2, 1), ?_⟩⟩
  ext ⟨o, x, b⟩
  obtain rfl | rfl := b.two_cases
  · simp [h, zero, Pi.single_apply, ite_and]
  · simp [one]

end Flag

variable {G G₀ Y O A X : Type} [Group G] [Group G₀] [Finite G₀] [Fintype Y] [DecidableEq Y] [Fintype O]
  [DecidableEq O] [Zero O] [Fintype A] [DecidableEq A] [Zero A] [Fintype X] [DecidableEq X] [Zero X]

/-- The qubits of `o`, the ancilla qubits, the flag qubit; the qubits of `η` and the given register. -/
abbrev Drawn (O A X Y : Type) : Type := (O × A × ZMod 2) × X × Y

/-- The operator of the circuit `A⁻¹ S A` (`mat_associatedCircuit`). -/
@[expose] def associated (F : Matrix (X × Y) (X × Y) ℂ) (U : X → Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ) :
    Matrix (Drawn O A X Y) (Drawn O A X Y) ℂ :=
  1 ⊗ₖ Fᴴ * (ctl fun x : X × Y => U x.1).submatrix Prod.swap Prod.swap * 1 ⊗ₖ F

/-- The basis state `|o⟩|y⟩` with all further qubits in the state `|0⟩`. -/
@[expose] def pad (x : O × Y) : Drawn O A X Y := ((x.1, 0, 0), 0, x.2)

variable (A X) in
/-- The representation `∑ |o⟩⟨o| ⊗ Δ ∘ ι_o` on the qubits of the circuit `A⁻¹ S A`. -/
@[expose]
def drawnRep (Δ : Representation G₀ Y) (ι : O → G →* G₀) : Representation G (Drawn O A X Y) :=
  .ctl fun x => (Δ.comp (ι x.1)).after X

variable {Δ : Representation G₀ Y} {K₀ M M' : Subgroup G₀} {Φ : Y → ℂ} {E K : Subgroup G} {𝒪 : Finset O}
  {ι : O → G →* G₀} {e : X ≃ Chars M M'} {F : Matrix (X × Y) (X × Y) ℂ}
  {U : X → Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ} {a : O → Chars M M' → ℝ}

theorem isSplit_iff : IsSplit Δ e F ↔ IsUnitary F ∧
    ∀ Ξ, Δ.Fixes M' Ξ → F *ᵥ tensorOfTwo (ket 0) Ξ = ∑ η, tensorOfTwo (ket η) (proj Δ (e η).1 *ᵥ Ξ) := by
  have entries (Ξ : Y → ℂ) : F *ᵥ tensorOfTwo (ket 0) Ξ = ∑ η, tensorOfTwo (ket η) (proj Δ (e η).1 *ᵥ Ξ) ↔
      ∀ η y, ∑ y', F (η, y) (0, y') * Ξ y' = (proj Δ (e η).1 *ᵥ Ξ) y := by
    simp [funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, tensorOfTwo_apply, Pi.single_apply]
  simp only [entries]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

omit [Fintype Y] [DecidableEq Y] in
private theorem flagged_column_iff {U : Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ} {a : O → ℝ} :
    Flagged (U *ᵥ ket 0) a ↔ ∀ o z, U (o, z, 0) 0 = if z = 0 then (a o : ℂ) else 0 := by
  simp [flagged_iff]

omit [Fintype X] [DecidableEq X] [Zero X] in
theorem IsSelection.of_flagged (unitary : ∀ η, IsUnitary (U η)) (admissible : Admissible Δ Φ E 𝒪 ι K a)
    (flagged : ∀ η, proj Δ (e η).1 *ᵥ Φ ≠ 0 → Flagged (U η *ᵥ ket 0) (a · (e η))) : IsSelection Δ Φ E 𝒪 ι K e U a :=
  ⟨unitary, admissible, fun η ne => flagged_column_iff.1 (flagged η ne)⟩

open Staged in
theorem mat_associatedCircuit :
    (associatedCircuit F U).mat *ᵥ Φ = associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ := by
  simp only [associatedCircuit, mat_seq, mat_map, mat_onSnd_const, mat_onFst, mat_step, associated, mulVec_mulVec]
  rfl

omit [Zero O] [Zero A] [Zero X] in
theorem isUnitary_associated (hF : IsUnitary F) (hU : ∀ η, IsUnitary (U η)) : IsUnitary (associated F U) :=
  ((IsUnitary.one.kronecker hF.adj).mul ((isUnitary_ctl fun x : X × Y => hU x.1).submatrix (Equiv.prodComm ..))).mul
    (IsUnitary.one.kronecker hF)

omit [Fintype Y] [DecidableEq Y] [Fintype O] [DecidableEq O] [Zero O] [Fintype A] [DecidableEq A] [Fintype X]
  [DecidableEq X] in
private theorem pad_injective : (pad : O × Y → Drawn O A X Y).Injective := fun _ _ h => by
  simpa [pad, Prod.ext_iff] using h

omit [Zero O] [Fintype A] [Fintype X] in
theorem pad_mulVec (ψ : O × Y → ℂ) (x : Drawn O A X Y) :
    (funMatrix pad *ᵥ ψ) x = if x.1.2 = 0 ∧ x.2.1 = 0 then ψ (x.1.1, x.2.2) else 0 := by
  split_ifs with h
  · obtain ⟨⟨o, _⟩, _, y⟩ := x
    obtain ⟨rfl, rfl⟩ := h
    exact funMatrix_mulVec_apply pad_injective ψ (o, y)
  · exact funMatrix_mulVec_of_ne (fun a e => h (by subst e; exact ⟨rfl, rfl⟩)) ψ

variable (h : Selection Δ K₀ Φ M M' E 𝒪 ι K) (hF : IsSplit Δ e F) (hU : IsSelection Δ Φ E 𝒪 ι K e U a)
include h hF hU

omit hU in
/-- The result of the circuit `A⁻¹ S A` is `∑ η, U η |0⟩ ⊗ |0⟩ ⊗ Φ_η`. -/
private theorem associated_mulVec : associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ =
    ∑ η, tensorOfTwo (U η *ᵥ ket 0) (tensorOfTwo (ket 0) (proj Δ (e η).1 *ᵥ Φ)) := by
  have e₀ : funMatrix (fun y => (pad (0, y) : Drawn O A X Y)) *ᵥ Φ =
      tensorOfTwo (ket 0) (tensorOfTwo (ket 0) Φ) := by
    rw [ket_tensorOfTwo, ket_tensorOfTwo, mulVec_mulVec, funMatrix_mul]; rfl
  have back (η : X) :
      Fᴴ *ᵥ tensorOfTwo (ket η) (proj Δ (e η).1 *ᵥ Φ) = tensorOfTwo (ket 0) (proj Δ (e η).1 *ᵥ Φ) := by
    have := (isSplit_iff.1 hF).2 _ (fixes_proj (Ξ := Φ) (e η) h.abelian.le)
    rw [Fintype.sum_eq_single η fun η' ne => by
      rw [mulVec_mulVec, proj_mul_proj, ite_eq_right fun e' => ne (e.injective (Subtype.ext e'))]; ext;
        simp [tensorOfTwo_apply], mulVec_mulVec Φ, proj_mul_proj, ite_eq_left rfl] at this
    rw [← this, mulVec_mulVec, hF.unitary, one_mulVec]
  have mid (η : X) (Ξ : Y → ℂ) :
      (ctl fun x : X × Y => U x.1).submatrix Prod.swap Prod.swap *ᵥ tensorOfTwo (ket 0) (tensorOfTwo (ket η) Ξ) =
      tensorOfTwo (U η *ᵥ ket 0) (tensorOfTwo (ket η) Ξ) := by
    ext ⟨x, η', y⟩
    obtain rfl | ne := eq_or_ne η' η <;> simp [mulVec, dotProduct, Fintype.sum_prod_type, tensorOfTwo_apply,
      ctl, Pi.single_apply, *]
  simp only [e₀, associated, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec,
    (isSplit_iff.1 hF).2 _ (h.hides.fixes h.le), map_sum (tensorOfTwo _), mulVec_sum, mid, back]

/-- Where the flag qubit is `0`, the result is `Φ_a ⊗ |0⟩|0⟩`. -/
private theorem associated_apply {x : Drawn O A X Y} (hx : x.1.2.2 = 0) :
    (associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ) x = (funMatrix pad *ᵥ weighted Δ Φ a) x := by
  obtain ⟨⟨o, z, _⟩, η₀, y⟩ := x
  obtain rfl := hx
  have term (η : X) : tensorOfTwo (U η *ᵥ ket 0) (tensorOfTwo (ket 0) (proj Δ (e η).1 *ᵥ Φ)) ((o, z, 0), η₀, y) =
      if z = 0 ∧ η₀ = 0 then a o (e η) * (proj Δ (e η).1 *ᵥ Φ) y else 0 := by
    by_cases h₀ : proj Δ (e η).1 *ᵥ Φ = 0
    · simp [tensorOfTwo_apply, h₀]
    · simp only [tensorOfTwo_apply, flagged_iff.1 (flagged_column_iff.2 (hU.amplitude η h₀))]
      simp [Pi.single_apply, ← ite_and, and_comm]
  rw [associated_mulVec h hF, Finset.sum_apply, pad_mulVec]
  simp only [term]
  simp [weighted, tensorOfTwo_apply, Pi.single_apply, Prod.ext_iff, ← e.sum_comp]

omit [Zero O] hF hU in
private theorem nsq_weighted_eq : nsq (weighted Δ Φ a) = 1 - flagProb Δ Φ a := by
  change _ = 1 - ∑ η : Chars M M', nsq (proj Δ η.1 *ᵥ Φ) * _
  simp only [nsq_weighted, mul_comm (nsq _), sub_mul, Finset.sum_sub_distrib, one_mul,
    sum_nsq_proj h.hides h.abelian h.le, sub_sub_cancel]

private theorem nsq_associated : nsq (associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ) = 1 := by
  rw [nsq_mulVec_of_isometry _ (isUnitary_associated hF.unitary hU.unitary),
    nsq_mulVec_of_isometry _ (funMatrix_isometry fun _ _ h => (Prod.mk.inj (pad_injective h)).2), h.hides.nsq_eq]

omit h hF hU in
/-- PAPER. Lemma 37.6. -/
theorem flagError [Finite G] (h : Selection Δ K₀ Φ M M' E 𝒪 ι K) (hF : IsSplit Δ e F)
    (hU : IsSelection Δ Φ E 𝒪 ι K e U a) :
    √(∑ x, ‖((associatedCircuit F U).mat *ᵥ Φ) x -
      if x.1.2 = 0 ∧ x.2.1 = 0 then selected Δ Φ E 𝒪 ι K (x.1.1, x.2.2) else 0‖ ^ 2) ≤ √(2 * flagProb Δ Φ a) := by
  have inner_ge := (Complex.le_def.1 (h.nsq_le hU.admissible)).1
  have unflagged : (funMatrix pad)ᴴ *ᵥ associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ = weighted Δ Φ a := by
    rw [conjTranspose_funMatrix_mulVec]
    exact funext fun x => (associated_apply h hF hU rfl).trans (funMatrix_mulVec_apply pad_injective ..)
  have unit :=
    (nsq_mulVec_of_isometry _ (funMatrix_isometry (pad_injective (A := A) (X := X))) _).trans h.hides_selected.nsq_eq
  simp only [← pad_mulVec, mat_associatedCircuit]
  refine knorm_sub_le_sqrt (nsq_associated h hF hU) unit ?_
  rw [braket, star_dotProduct, ← braket, braket_mulVec, unflagged, braket, ← star_dotProduct, ← braket,
    ← nsq_weighted_eq h]
  exact inner_ge

omit h hF hU in
/-- PAPER. After Lemma 37.6: `φ` is the probability that the flag qubit is `1` in the result of the circuit `A⁻¹ S
A`. -/
theorem flagProbability (h : Selection Δ K₀ Φ M M' E 𝒪 ι K) (hF : IsSplit Δ e F) (hU : IsSelection Δ Φ E 𝒪 ι K e U a) :
    ∑ x with x.1.2.2 = 1, ‖((associatedCircuit F U).mat *ᵥ Φ) x‖ ^ 2 = flagProb Δ Φ a := by
  let result := associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ
  let raised : Set (Drawn O A X Y) := {x | x.1.2.2 = 1}
  have total : weight result raised + weight result raisedᶜ = 1 :=
    (weight_add_compl ..).trans (nsq_associated h hF hU)
  have padded : pad ⁻¹' raisedᶜ = Set.univ := Set.eq_univ_of_forall fun _ => by simp [raised, pad]
  have unflagged : weight result raisedᶜ = 1 - flagProb Δ Φ a :=
    calc _ = weight (funMatrix pad *ᵥ weighted Δ Φ a) raisedᶜ := Finset.sum_congr rfl fun x hx => by
          rw [← associated_apply h hF hU ((ZMod.two_cases _).resolve_right (by simpa [raised] using hx))]
      _ = _ := by rw [weight_funMatrix pad_injective, padded, weight_univ, nsq_weighted_eq h]
  have flagged : weight result raised = flagProb Δ Φ a := by linarith
  rw [mat_associatedCircuit, ← flagged]
  simp [weight, raised, result]

/-- Lemma 37.6 with Lemma 32.6 (a): the state `Υ` hides `K E`. -/
theorem within_associated [Finite G] : Stab.Within (drawnRep A X Δ ι) (K ⊔ E) √(2 * flagProb Δ Φ a)
    (associated F U *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ) :=
  ⟨nsq_associated h hF hU, _, h.hides_selected.map (funMatrix_isometry pad_injective) fun _ => Intertwines.of_isometry
    pad_injective pad_injective (Representation.unitary ..) (Representation.unitary ..)
      (by simp [drawnRep, Representation.ctl, Representation.after, ctl, pad]),
    by
      have error := flagError h hF hU
      simp only [← pad_mulVec, mat_associatedCircuit] at error
      exact error⟩

end QL.Four
