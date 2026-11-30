/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Typed.Basic
public import QL.Quantum.Listing.Reversible.Flips
import Crypto.Util.PermProd

/-! # Controlled swaps and measured copies (proof of P01 Lemma 13.1, tools for Steps 2 and 3)

A qubit may have a definite value in a state (`Has`). A Fredkin gate is a product of Toffoli and controlled-NOT gates; a
list of Fredkin gates whose controls have definite values permutes the qubits; a measurement of a copy of a qubit is a
measurement of the qubit. -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1

variable {ι κ ρ : Type} {𝒢 : Set QGate}

/-- The qubit `i` has the definite value `b` in the state `ψ`. -/
@[expose] def Has (ψ : (ι → Bool) → ℂ) (i : ι) (b : Bool) : Prop := ∀ x, ψ x ≠ 0 → x i = b

/-- The product of a state of the qubits `κ` and a state of the qubits `ρ`. -/
@[expose]
def join (ψ : (κ → Bool) → ℂ) (χ : (ρ → Bool) → ℂ) : (κ ⊕ ρ → Bool) → ℂ := fun x => ψ (x ∘ .inl) * χ (x ∘ .inr)

theorem Has.join {χ : (ρ → Bool) → ℂ} {w b} (h : Has χ w b) (ψ : (κ → Bool) → ℂ) : Has (join ψ χ) (.inr w) b :=
  fun _ hx => h _ (right_ne_zero_of_mul hx)

theorem sift_join {ψ : (κ → Bool) → ℂ} {χ : (ρ → Bool) → ℂ} {b} (k : κ) :
    sift (· (.inl k)) b (join ψ χ) = join (sift (· k) b ψ) χ := funext fun x => by simp [sift, join]

theorem Has.sift {ψ : (ι → Bool) → ℂ} {i b} (h : Has ψ i b) : sift (· i) b ψ = ψ := funext fun x => by
  by_cases e : ψ x = 0
  · simp [Ket.sift, e]
  · exact ite_eq_left (h x e)

theorem Has.sift_not {ψ : (ι → Bool) → ℂ} {i b} (h : Has ψ i b) : Ket.sift (· i) (!b) ψ = 0 := funext fun x =>
  ite_eq_right_iff.2 fun e => not_not.1 fun ne => by simp [h x ne] at e

theorem Has.sifted {ψ : (ι → Bool) → ℂ} {i b} (h : Has ψ i b) (j c) : Has (Ket.sift (· j) c ψ) i b :=
  fun x hx => h x fun e => hx (by simp [Ket.sift, e])

theorem has_ket [DecidableEq (ι → Bool)] (x : ι → Bool) (i : ι) : Has (ket x) i (x i) := fun y hy => by
  rw [show y = x by simpa [Pi.single_apply] using hy]

/-! ## Lists of controlled swaps, and permutations of the qubits -/

variable (h𝒢 : QGate.reversible ⊆ 𝒢)

/-- The controlled-NOT gate with the control `e 0`. -/
@[expose] def cnot (e : Fin 2 ↪ ι) : Elem 𝒢 ι := .gate ⟨.cnot, h𝒢 (.inr (.inl rfl))⟩ e

/-- The Toffoli gate with the controls `e 0`, `e 1`. -/
@[expose] def toffoli (e : Fin 3 ↪ ι) : Elem 𝒢 ι := .gate ⟨.toffoli, h𝒢 (.inr (.inr rfl))⟩ e

/-- The gates of the controlled swap; the first qubit is the control. -/
@[expose] def fredkin : List (Elem 𝒢 (Fin 3)) :=
  [cnot h𝒢 ⟨![2, 1], by decide⟩, toffoli h𝒢 (.refl _), cnot h𝒢 ⟨![2, 1], by decide⟩]

/-- Controlled swaps one after the other. -/
@[expose] def swaps (L : List (Fin 3 ↪ ι)) : List (Elem 𝒢 ι) := L.flatMap fun φ => (fredkin h𝒢).map (.map φ)

/-- The controls are among the qubits `S`, and the qubits that are swapped are not. -/
@[expose] def Apart (S : ι → Prop) (L : List (Fin 3 ↪ ι)) : Prop := ∀ φ ∈ L, S (φ 0) ∧ ¬S (φ 1) ∧ ¬S (φ 2)

variable {v : ι → Bool} {L : List (Fin 3 ↪ ι)} {i : ι}

theorem measured_swaps : ∀ o ∈ swaps h𝒢 L, o.measured = none := by
  simp only [swaps, List.forall_mem_flatMap]
  simp [fredkin, cnot, toffoli, Elem.map, Elem.measured]

theorem Apart.reverse {S} (h : Apart S L) : Apart S L.reverse := fun φ hφ => h φ (List.mem_reverse.1 hφ)

/-- The qubits change places: the qubit `i` takes the content of `π i`. -/
@[expose]
noncomputable def shuffle {ι : Type} [DecidableEq (ι → Bool)] (π : Equiv.Perm ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  funMatrix (· ∘ π)

theorem controls_shuffle [DecidableEq (ι → Bool)] {π : Equiv.Perm ι} (h : π i = i) : Controls (shuffle π) i :=
  controls_funMatrix fun x => congrArg x h

theorem shuffle_one [DecidableEq (ι → Bool)] : shuffle (1 : Equiv.Perm ι) = 1 := rfl

variable [DecidableEq ι]

/-- The swap of the qubits `φ 1` and `φ 2` if the bit `v (φ 0)` is set. -/
@[expose] def swapIf (v : ι → Bool) (φ : Fin 3 ↪ ι) : Equiv.Perm ι := if v (φ 0) then .swap (φ 1) (φ 2) else 1

/-- The permutation of the qubits if the controls have the values `v`. -/
@[expose] def perm (v : ι → Bool) (L : List (Fin 3 ↪ ι)) : Equiv.Perm ι := (L.map (swapIf v)).prod

theorem swapIf_of_ne {φ : Fin 3 ↪ ι} (h : v (φ 0) → φ 1 ≠ i ∧ φ 2 ≠ i) : swapIf v φ i = i := by
  unfold swapIf; split
  exacts [Equiv.swap_apply_of_ne_of_ne (h ‹_›).1.symm (h ‹_›).2.symm, rfl]

theorem perm_of_ne (h : ∀ φ ∈ L, v (φ 0) → φ 1 ≠ i ∧ φ 2 ≠ i) : perm v L i = i :=
  prod_map_apply_of_fixed fun φ hφ => swapIf_of_ne (h φ hφ)

/-- A swap whose control is set, and whose qubits no other such swap moves, takes place. -/
theorem perm_apply {J : Type} {φ : J → Fin 3 ↪ ι} {l : List J} (nd : l.Nodup) {j : J} (hj : j ∈ l) (hv : v (φ j 0))
    (h : ∀ j' ≠ j, v (φ j' 0) → (φ j' 1 ≠ φ j 1 ∧ φ j' 2 ≠ φ j 1) ∧ φ j' 1 ≠ φ j 2 ∧ φ j' 2 ≠ φ j 2) :
    perm v (l.map φ) (φ j 2) = φ j 1 := by
  rw [perm, List.map_map]
  exact prod_map_apply nd hj (by simp [swapIf, hv]) fun a _ ne =>
    ⟨swapIf_of_ne fun e => (h a ne e).2, swapIf_of_ne fun e => (h a ne e).1⟩

theorem perm_reverse : perm v L.reverse = (perm v L)⁻¹ :=
  prod_map_reverse fun φ => by unfold swapIf; split <;> simp

theorem Apart.perm {S} (h : Apart S L) (hi : S i) : perm v L i = i :=
  perm_of_ne fun φ hφ _ => ⟨fun e => (h φ hφ).2.1 (e ▸ hi), fun e => (h φ hφ).2.2 (e ▸ hi)⟩

/-! ## Definite values -/

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {ψ : (ι → Bool) → ℂ} {b : Bool}

/-- A qubit that is used only as a control keeps its value. -/
theorem Has.mulVec (h : Has ψ i b) {V} (hV : Controls V i) : Has (V *ᵥ ψ) i b := fun y hy => by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact (not_not.1 fun e => left_ne_zero_of_mul hx (hV y x e)).trans (h x (right_ne_zero_of_mul hx))

/-- So it does under gates that all use it only as a control. -/
theorem Has.prod (h : Has ψ i b) {l : List (Elem 𝒢 ι)} (controls : ∀ o ∈ l, o.Controls i) :
    Has (Elem.prod l *ᵥ ψ) i b := by
  induction l generalizing ψ with
  | nil => simpa [Elem.prod] using h
  | cons o l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 controls
    cases o with
    | gate => simpa only [Elem.prod, ← mulVec_mulVec] using ih (h.mulVec first) rest
    | measure => exact ih h rest

/-- Gates that read only the qubits `S`, which have definite values, compute on these values. -/
theorem Has.run {S : ι → Prop} {l : Toff ι} (reads : ∀ f ∈ l, ∀ c ∈ f.1, S c) (h : ∀ i, S i → Has ψ i (v i))
    (hi : S i) : Has (funMatrix l.run *ᵥ ψ) i (l.run v i) := fun y hy => by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain rfl : y = l.run x := by simpa [funMatrix_apply] using left_ne_zero_of_mul hx
  exact Toff.run_congr reads (fun j hj => h j hj x (right_ne_zero_of_mul hx)) i hi

/-! ## Products of states -/

section Join
variable {ψ : (κ → Bool) → ℂ} {χ : (ρ → Bool) → ℂ}

theorem nsq_join : nsq (join ψ χ) = nsq ψ * nsq χ := by
  rw [← nsq_tensorOfTwo, nsq, nsq]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ ρ Bool) _ _ fun _ => rfl

theorem lift_inl_join (U) : (qubits (.inl : κ ↪ κ ⊕ ρ)).lift U *ᵥ join ψ χ = join (U *ᵥ ψ) χ := by
  rw [Lens.lift_mulVec]
  funext y
  have e (u : κ → Bool) : (qubits (.inl : κ ↪ κ ⊕ ρ)).put y u = Sum.elim u (y ∘ .inr) :=
    extend_eq (fun _ => rfl) (by rintro (k | k) hk; exacts [(hk k rfl).elim, rfl])
  simp only [e, join, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rfl

theorem lift_inr_join (U) : (qubits (.inr : ρ ↪ κ ⊕ ρ)).lift U *ᵥ join ψ χ = join ψ (U *ᵥ χ) := by
  rw [Lens.lift_mulVec]
  funext y
  have e (u : ρ → Bool) : (qubits (.inr : ρ ↪ κ ⊕ ρ)).put y u = Sum.elim (y ∘ .inl) u :=
    extend_eq (fun _ => rfl) (by rintro (k | k) hk; exacts [rfl, (hk k rfl).elim])
  simp only [e, join, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (ψ _)]
  rfl

end Join

open Classical in
/-- The measurement of qubits with definite values. -/
theorem weight_of_has {J : Type} {w : J → ι} {y : J → Bool} (h : ∀ j, Has ψ (w j) (y j)) (E : (J → Bool) → Prop) :
    weight ψ {x | E (x ∘ w)} = if E y then nsq ψ else 0 := by
  rw [weight, Finset.sum_filter, nsq, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases zero : ψ x = 0
  · simp [zero]
  · simp [show x ∘ w = y from funext fun j => h j x zero]

/-! ## Controlled swaps -/

/-- Proof of 13.1, Step 2: a controlled swap (Fredkin gate) is a product of Toffoli and controlled-NOT gates. -/
theorem prod_fredkin (φ : Fin 3 ↪ ι) :
    Elem.prod ((fredkin h𝒢).map (.map φ)) = funMatrix fun x => x ∘ swapIf x φ := by
  have : Elem.prod (fredkin h𝒢) = funMatrix fun x => if x 0 then ![x 0, x 2, x 1] else x := by
    simp only [fredkin, Elem.prod, cnot, toffoli, QGate.on_cnot, QGate.on_toffoli, Matrix.one_mul, funMatrix_mul]
    exact congrArg _ (funext (by decide))
  rw [Elem.prod_map, this, Lens.lift_funMatrix]
  refine congrArg _ (funext fun x => extend_eq (fun k => ?_) fun k hk => ?_)
  · have ne {a b : Fin 3} (h : a ≠ b) := φ.injective.ne h
    by_cases h : x (φ 0) <;> fin_cases k <;>
      simp [swapIf, qubits, h,
        Equiv.swap_apply_of_ne_of_ne (ne (a := 0) (b := 1) (by decide)) (ne (b := 2) (by decide))]
  · by_cases h : x (φ 0) <;> simp [swapIf, h, Equiv.swap_apply_of_ne_of_ne (hk 1).symm (hk 2).symm]

/-- The qubits that are not swapped are used only as controls. -/
theorem controls_swaps (h : ∀ φ ∈ L, φ 1 ≠ i ∧ φ 2 ≠ i) : ∀ o ∈ swaps h𝒢 L, o.Controls i := by
  simp only [swaps, List.forall_mem_flatMap, List.forall_mem_map]
  intro φ hφ o ho
  obtain rfl | ne := eq_or_ne (φ 0) i
  · refine Elem.controls_map ?_
    revert o
    have c : (cnot h𝒢 ⟨![2, 1], by decide⟩).Controls (0 : Fin 3) :=
      controls_lift_of_ne (e := (⟨![2, 1], by decide⟩ : Fin 2 ↪ Fin 3)) _ (by decide)
    have t : (toffoli h𝒢 (.refl _)).Controls (0 : Fin 3) :=
      controls_lift (e := .refl (Fin 3)) (U := QGate.toffoli.U) (k := 0) (controls_funMatrix fun _ => rfl)
    simp [fredkin, c, t]
  · exact Elem.controls_map_of_ne (fun k => by fin_cases k; exacts [ne, (h φ hφ).1, (h φ hφ).2]) o

theorem shuffle_mul (π σ : Equiv.Perm ι) : shuffle π * shuffle σ = shuffle (σ * π) := funMatrix_mul ..

/-- To swap, to apply `U` at the positions `p` and to swap back is to apply `U` to the qubits that were swapped in. -/
theorem shuffle_lift (π : Equiv.Perm ι) (p : κ ↪ ι) (U) :
    (qubits p).lift U * shuffle π = shuffle π * (qubits (p.trans π.toEmbedding)).lift U := by
  have e : funMatrix ((qubits π.toEmbedding).put fun _ => false) = shuffle π⁻¹ :=
    congrArg _ (funext fun u => extend_eq (fun k => by simp) fun k hk => (hk (π⁻¹ k) (by simp)).elim)
  have := (qubits π.toEmbedding).lift_mul_put ((qubits p).lift U) fun _ => false
  rw [e, ← lift_qubits_trans] at this
  rw [← Matrix.mul_one (_ * (qubits (p.trans _)).lift U), ← shuffle_one, ← mul_inv_cancel π, ← shuffle_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (shuffle π), this, ← Matrix.mul_assoc, shuffle_mul, inv_mul_cancel,
    shuffle_one, Matrix.one_mul]

/-- Proof of 13.1, Step 3: if the controls have definite values, the controlled swaps permute the qubits. -/
theorem Apart.prod_swaps {S} (h : Apart S L) (hv : ∀ i, S i → Has ψ i (v i)) :
    Elem.prod (swaps h𝒢 L) *ᵥ ψ = shuffle (Deferred.perm v L) *ᵥ ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons φ L ih =>
    obtain ⟨hφ, h⟩ := List.forall_mem_cons.1 h
    have e : funMatrix (fun x => x ∘ swapIf x φ) *ᵥ ψ = shuffle (swapIf v φ) *ᵥ ψ :=
      funMatrix_mulVec_congr fun x hx => by rw [swapIf, swapIf, hv _ hφ.1 x hx]
    rw [swaps, List.flatMap_cons, Elem.prod_append, ← mulVec_mulVec, prod_fredkin, e, ← swaps,
      ih h fun i hi => (hv i hi).mulVec (controls_shuffle (swapIf_of_ne fun _ =>
        ⟨fun e => hφ.2.1 (e ▸ hi), fun e => hφ.2.2 (e ▸ hi)⟩)), mulVec_mulVec, shuffle_mul]
    rfl

/-- Proof of 13.1, Step 2, instruction 2 for one gate: the gate acts on the qubits that are swapped in. -/
theorem Apart.prod_gate {S} (h : Apart S L) (hv : ∀ i, S i → Has ψ i (v i)) (g : 𝒢) (p : Fin g.1.k ↪ ι)
    (hp : ∀ j, ¬S (p j)) : Elem.prod (swaps h𝒢 L ++ .gate g p :: swaps h𝒢 L.reverse) *ᵥ ψ =
      g.1.on (p.trans (Deferred.perm v L).toEmbedding) *ᵥ ψ := by
  rw [Elem.prod_append, Elem.prod, QGate.on, ← mulVec_mulVec, ← mulVec_mulVec, h.prod_swaps h𝒢 hv,
    h.reverse.prod_swaps h𝒢 (v := v)
    fun i hi => ((hv i hi).mulVec (controls_shuffle (h.perm hi))).mulVec
      (controls_lift_of_ne _ fun j e => hp j (e ▸ hi)),
    perm_reverse, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, shuffle_lift, ← Matrix.mul_assoc, shuffle_mul,
    mul_inv_cancel, shuffle_one, Matrix.one_mul, QGate.on]

/-! ## Measured copies -/

/-- The bit `b` is added to the qubit `o`. -/
@[expose] noncomputable def flip (o : ι) (b : Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  funMatrix fun x => Function.update x o (x o ^^ b)

theorem isUnitary_flip (o : ι) (b : Bool) : IsUnitary (flip o b) :=
  funMatrix_isometry (Function.Involutive.injective fun x => by simp)

theorem flip_mulVec (o : ι) (b : Bool) : flip o b *ᵥ ψ = fun x => ψ (Function.update x o (x o ^^ b)) :=
  funMatrix_mulVec (fun x => by simp) (fun x => by simp) ψ

theorem Has.flip {o : ι} (h : Has ψ o false) (b : Bool) : Has (flip o b *ᵥ ψ) o b := fun x hx => by
  rw [flip_mulVec] at hx
  simpa using h _ hx

theorem controls_flip {o : ι} (h : i ≠ o) (b : Bool) : Controls (flip o b) i :=
  controls_funMatrix fun _ => Function.update_of_ne h ..

theorem flip_join {ψ : (κ → Bool) → ℂ} {χ : (ρ → Bool) → ℂ} (o : ρ) (b : Bool) :
    flip (.inr o) b *ᵥ join ψ χ = join ψ (flip o b *ᵥ χ) := by
  simp only [flip_mulVec]
  funext x
  simp [join]

/-- Proof of 13.1, Step 3: a measurement of a copy of a qubit is a measurement of the qubit. The qubit `e 0` is copied
to the fresh qubit `e 1`. -/
theorem measure_copy (e : Fin 2 ↪ ι) (h : Has ψ (e 1) false) (b : Bool) :
    sift (· (e 1)) b (QGate.cnot.on e *ᵥ ψ) = flip (e 1) b *ᵥ sift (· (e 0)) b ψ := by
  have ne : e 0 ≠ e 1 := e.injective.ne (by decide)
  have inv : Function.Involutive fun x : ι → Bool => Function.update x (e 1) (x (e 1) ^^ x (e 0)) :=
    fun x => by simp [ne]
  rw [QGate.on_cnot, funMatrix_mulVec inv.leftInverse inv.rightInverse, flip_mulVec]
  funext x
  have z : ψ (Function.update x (e 1) true) = 0 := not_not.1 fun e => by simpa using h _ e
  cases b <;> cases h₀ : x (e 0) <;> cases h₁ : x (e 1) <;> simp [sift, ne, h₀, h₁, z]

/-- Proof of 13.1, Step 2, instruction 3: the qubit that is swapped in is measured, and the outcome is left on the fresh
qubit `e 1`. -/
theorem Apart.total_measure {S} (h : Apart S L) (hv : ∀ i, S i → Has ψ i (v i)) (e : Fin 2 ↪ ι) (he : ¬S (e 1))
    (fix : ∀ φ ∈ L, φ 1 ≠ e 1 ∧ φ 2 ≠ e 1) (h₀ : Has ψ (e 1) false) (F) :
    Elem.total (swaps h𝒢 L ++ cnot h𝒢 e :: .measure (e 1) :: swaps h𝒢 L.reverse) F ψ =
      ∑ b, F [b] (Deferred.flip (e 1) b *ᵥ sift (· (Deferred.perm v L (e 0))) b ψ) := by
  have fix' : Deferred.perm v L (e 1) = e 1 := perm_of_ne fun φ hφ _ => fix φ hφ
  let e' := e.trans (Deferred.perm v L).toEmbedding
  have copied b : sift (· (e 1)) b (QGate.cnot.on e' *ᵥ ψ) =
      Deferred.flip (e 1) b *ᵥ sift (· (Deferred.perm v L (e 0))) b ψ :=
    (show e' 1 = e 1 from fix') ▸ measure_copy e' (fix'.symm ▸ h₀ : Has ψ (Deferred.perm v L (e 1)) false) b
  have swapped : QGate.cnot.on e * shuffle (Deferred.perm v L) = shuffle _ * QGate.cnot.on e' := shuffle_lift ..
  rw [Elem.total_gates (measured_swaps h𝒢), h.prod_swaps h𝒢 hv]
  change Elem.total (.measure (e 1) :: _) F (QGate.cnot.on e *ᵥ _) = _
  refine Finset.sum_congr (M := ℝ) rfl fun b _ => ?_
  rw [mulVec_mulVec, swapped, ← mulVec_mulVec, ← (controls_shuffle fix').mulVec_sift, ← List.append_nil (swaps ..),
    Elem.total_gates (measured_swaps h𝒢), copied,
    h.reverse.prod_swaps h𝒢 (v := v) fun i hi => (((hv i hi).sifted _ _).mulVec
      (controls_flip (by rintro rfl; exact he hi) b)).mulVec (controls_shuffle (h.perm hi)),
    perm_reverse, mulVec_mulVec, shuffle_mul, mul_inv_cancel, shuffle_one, one_mulVec]
  rfl

end QL.Deferred
