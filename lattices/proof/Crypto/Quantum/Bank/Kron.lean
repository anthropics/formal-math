/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.BitVec
import Crypto.Words.Wires
public import CryptoDefs.Foundations

/-! # Tensor structure of the qubit bank

`kron ψ σ` puts `ψ` on the low qubits and `σ` above; `extend` is a `kron` with a basis state and `traceTo` undoes
it. A gate or a measurement on the qubits of one factor acts on that factor. -/

namespace Crypto

open scoped Matrix

variable {a b k W V : ℕ}

/-- `ψ` on the low `a` qubits, `σ` on the `b` above. -/
@[expose] public noncomputable def QState.kron (ψ : QState a) (σ : QState b) : QState (a + b) :=
  Matrix.of fun x y => ψ (x.extractLsb' 0 a) (y.extractLsb' 0 a) * σ (x.extractLsb' a b) (y.extractLsb' a b)

public theorem kron_apply (ψ : QState a) (σ : QState b) (u u' : BitVec a) (v v' : BitVec b) :
    ψ.kron σ (glue u v) (glue u' v') = ψ u u' * σ v v' := by
  simp [QState.kron, extractLsb'_glue_low, extractLsb'_glue_high]

/-- An operator is a tensor product if its entries are the products. -/
theorem eq_kron {M : QState (a + b)} {ψ : QState a} {σ : QState b}
    (h : ∀ u u' v v', M (glue u v) (glue u' v') = ψ u u' * σ v v') : M = ψ.kron σ := by
  ext x y
  obtain ⟨u, v, rfl⟩ := exists_glue x; obtain ⟨u', v', rfl⟩ := exists_glue y
  rw [h, kron_apply]

/-- Mixed product. -/
public theorem kron_mul_kron (A C : QState a) (B D : QState b) : A.kron B * C.kron D = QState.kron (A * C) (B * D) :=
  eq_kron fun _ _ _ _ => by
    simp only [Matrix.mul_apply, kron_apply, sum_split, Finset.sum_mul_sum, mul_mul_mul_comm]

public theorem conjTranspose_kron (A : QState a) (B : QState b) : (A.kron B)ᴴ = QState.kron Aᴴ Bᴴ :=
  eq_kron fun _ _ _ _ => by simp [kron_apply]

public theorem kron_conj (ψ : QState a) (V σ : QState b) :
    QState.kron (1 : QState a) V * ψ.kron σ * (QState.kron (1 : QState a) V)ᴴ = ψ.kron (V * σ * Vᴴ) := by
  rw [conjTranspose_kron, kron_mul_kron, kron_mul_kron, Matrix.conjTranspose_one, one_mul, mul_one]

public theorem trace_kron (A : QState a) (B : QState b) : (A.kron B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, sum_split, kron_apply, Finset.sum_mul_sum]

/-- A state on no qubits is a scalar. -/
public theorem kron_scalar (ψ : QState a) (c : QState 0) : ψ.kron c = c 0 0 • ψ := by
  ext x y
  have low (z : BitVec (a + 0)) : z.extractLsb' 0 a = z := by ext i hi; simp
  simp only [QState.kron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, low, Subsingleton.elim (_ : BitVec 0) 0,
    mul_comm]

/-! ## Fresh qubits -/

/-- Fresh qubits on top are a tensor factor. -/
public theorem extend_eq_kron (σ : QState W) (k : ℕ) : σ.extend k = σ.kron (QState.basis 0) := by
  ext x y
  simp only [QState.extend, QState.kron, QState.basis, Matrix.of_apply]
  split <;> simp_all

public theorem extend_zero (σ : QState W) : σ.extend 0 = σ := by
  rw [extend_eq_kron, kron_scalar]; simp [QState.basis]

public theorem QBank.mk_eq_of_cast (h : a = b) (M : QState a) (M' : QState b)
    (hM : ∀ x y, M x y = M' (x.cast h) (y.cast h)) : (⟨a, M⟩ : QBank) = ⟨b, M'⟩ := by
  subst h; congr; ext x y; simpa using hM x y

/-- Fresh qubits above a tensor product extend its high factor. -/
public theorem extend_kron (ψ : QState a) (σ : QState b) (k : ℕ) :
    (⟨a + b + k, (ψ.kron σ).extend k⟩ : QBank) = ⟨a + (b + k), ψ.kron (σ.extend k)⟩ := by
  refine QBank.mk_eq_of_cast (Nat.add_assoc ..) _ _ fun x y => ?_
  obtain ⟨x, z, rfl⟩ := exists_glue x; obtain ⟨u, v, rfl⟩ := exists_glue x
  obtain ⟨y, z', rfl⟩ := exists_glue y; obtain ⟨u', v', rfl⟩ := exists_glue y
  simp only [extend_eq_kron, kron_apply]
  simp only [glue_assoc, BitVec.cast_cast, BitVec.cast_eq, kron_apply, mul_assoc]

/-! ## The partial trace -/

/-- The partial trace, entry by entry. -/
public theorem traceTo_apply_cast (e : a + b = V) (σ : QState V) (x y : BitVec a) :
    σ.traceTo a x y = ∑ z : BitVec b, σ ((glue x z).cast e) ((glue y z).cast e) := by
  subst e
  rw [QState.traceTo, dite_eq_left (Nat.le_add_right a b), Matrix.of_apply,
    ← (castEquiv (Nat.add_sub_cancel_left a b).symm).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1

@[inherit_doc traceTo_apply_cast]
public theorem traceTo_apply (σ : QState (a + b)) (x y : BitVec a) :
    σ.traceTo a x y = ∑ z : BitVec b, σ (glue x z) (glue y z) :=
  traceTo_apply_cast rfl σ x y

/-- Tracing out the top qubits of a tensor product acts on the high factor. -/
public theorem traceTo_kron (ψ : QState a) (σ : QState V) (W : ℕ) :
    (ψ.kron σ).traceTo (a + W) = ψ.kron (σ.traceTo W) := by
  refine eq_kron fun u u' v v' => ?_
  by_cases h : W ≤ V
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [traceTo_apply_cast (Nat.add_assoc a W c), traceTo_apply, glue_assoc, BitVec.cast_cast, BitVec.cast_eq,
      kron_apply, Finset.mul_sum]
  · simp [QState.traceTo, h]

public theorem traceTo_extend (σ : QState W) (k : ℕ) : (σ.extend k).traceTo W = σ := by
  ext x y; simp [extend_eq_kron, traceTo_apply, kron_apply, QState.basis]

public theorem traceTo_self (σ : QState W) : σ.traceTo W = σ := by
  simpa [extend_zero] using traceTo_extend σ 0

/-- Tracing out the high qubits keeps the trace. -/
public theorem trace_traceTo (h : W ≤ V) (σ : QState V) : (σ.traceTo W).trace = σ.trace := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Matrix.trace, Matrix.diag, traceTo_apply, sum_split]

/-! ## Operations on the qubits of one factor -/

public theorem measured_kron (ψ : QState a) (σ : QState b) (q : Fin b) (m : Bool) (hq : a + q.val < a + b) :
    (ψ.kron σ).measured ⟨a + q.val, hq⟩ m = ψ.kron (σ.measured q m) :=
  eq_kron fun _ _ _ _ => by
    simp only [QState.measured, Matrix.of_apply, Fin.getElem_fin, getElem_glue_hi, kron_apply, mul_ite, mul_zero]

/-- `q` moved up by `top`. -/
@[expose] public def shift (top : ℕ) {k W : ℕ} (q : Fin k → Fin W) : Fin k → Fin (top + W) := fun j => (q j).natAdd top

public theorem shift_injective {q : Fin k → Fin W} (hq : q.Injective) : (shift a q).Injective :=
  (Fin.natAdd_injective ..).comp hq

/-- Positions named through a window moved up by `a` are the positions, moved up. -/
public theorem qubits_shift (a : ℕ) (win : ℕ → ℕ) (w W k : ℕ) (ix : Fin k → ℕ) :
    qubits (fun i => a + win i) w (a + W) k ix =
      (qubits win w W k ix).map fun q => ⟨shift a q.1, shift_injective q.2⟩ := by
  have inj (q : Fin k → Fin W) : (shift a q).Injective ↔ q.Injective := (Fin.natAdd_injective ..).of_comp_iff q
  unfold qubits
  by_cases h : ∀ j, ix j < w ∧ win (ix j) < W
  · rw [dite_eq_left h, dite_eq_left fun j => ⟨(h j).1, Nat.add_lt_add_left (h j).2 a⟩, apply_dite (Option.map _)]
    exact dite_congr (propext (inj fun j => ⟨_, (h j).2⟩)) (fun _ => rfl) fun _ => rfl
  · rw [dite_eq_right h, dite_eq_right fun h' => h fun j => ⟨(h' j).1, Nat.lt_of_add_lt_add_left (h' j).2⟩]; rfl

/-- A gate on the high qubits is the identity below tensored with the gate. -/
public theorem onQubits_shift (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin b) :
    onQubits U (shift a q) = QState.kron (1 : QState a) (onQubits U q) := by
  refine eq_kron fun u u' v v' => ?_
  have high (u : BitVec a) (v : BitVec b) : pick (shift a q) (glue u v) = pick q v := by
    ext j hj; rw [getElem_pick', getElem_pick']; exact getElem_glue_hi ..
  have agree : AgreeOff (shift a q) (glue u v) (glue u' v') ↔ u = u' ∧ AgreeOff q v v' := by
    simp only [AgreeOff, shift, Fin.forall_fin_add, Fin.getElem_fin, Fin.val_castAdd, Fin.val_natAdd, getElem_glue_lo,
      getElem_glue_hi, ne_eq, Fin.natAdd_inj]
    refine and_congr_left fun _ => ⟨fun h => BitVec.eq_of_getElem_eq fun i hi => h ⟨i, hi⟩ fun j e => ?_,
      fun h _ _ => by rw [h]⟩
    have := congrArg Fin.val e; simp at this; omega
  simp only [onQubits, Matrix.of_apply, high, agree, Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul]

/-- A gate on the low qubits is the gate tensored with the identity above. -/
public theorem onQubits_castAdd (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin a) :
    onQubits U (fun j => (q j).castAdd b) = (onQubits U q).kron (1 : QState b) := by
  refine eq_kron fun u u' v v' => ?_
  have low (u : BitVec a) (v : BitVec b) : pick (fun j => (q j).castAdd b) (glue u v) = pick q u := by
    ext j hj; rw [getElem_pick', getElem_pick']; exact getElem_glue_lo ..
  have agree : AgreeOff (fun j => (q j).castAdd b) (glue u v) (glue u' v') ↔ AgreeOff q u u' ∧ v = v' := by
    simp only [AgreeOff, Fin.forall_fin_add, Fin.getElem_fin, Fin.val_castAdd, Fin.val_natAdd, getElem_glue_lo,
      getElem_glue_hi, ne_eq, Fin.castAdd_inj]
    refine and_congr_right fun _ => ⟨fun h => BitVec.eq_of_getElem_eq fun i hi => h ⟨i, hi⟩ fun j e => ?_,
      fun h _ _ => by rw [h]⟩
    have := congrArg Fin.val e; simp at this; omega
  simp only [onQubits, Matrix.of_apply, low, agree, Matrix.one_apply, and_comm (b := v = v'), ite_and, mul_ite, mul_one,
    mul_zero]

/-- The bank `K` above `t` qubits in the state `ψ`. -/
@[expose] public noncomputable def QBank.embed (t : ℕ) (ψ : QState t) (K : QBank) : QBank := ⟨t + K.W, ψ.kron K.qs⟩

end Crypto
