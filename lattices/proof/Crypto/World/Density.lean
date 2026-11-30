/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Value

/-! # The value on density operators

`valOn` is the value from a bank of the machine; it follows the bank's operations effect by effect. Qubits below a
computation that it never touches only scale its value by their trace. -/

namespace Crypto.Comp

open Matrix Quantum ITree

variable {α : Type}

/-- The value from a bank: the expectation of the observable in its density operator. -/
@[expose] public noncomputable def valOn (t : Comp world ℝ) (K : QBank) : ℝ := (t.obs K.W * K.qs).trace.re

theorem trace_conj_mul {n m : ℕ} (K : Matrix (BitVec m) (BitVec n) ℂ) (A : QState m) (σ : QState n) :
    (Kᴴ * A * K * σ).trace = (A * (K * σ * Kᴴ)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

@[simp] public theorem valOn_proj (t : Comp world ℝ) {n : ℕ} (ψ : Ket n) : t.valOn ⟨n, proj ψ⟩ = t.val ψ := by
  rw [valOn, val_eq_obs, proj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

@[simp] public theorem valOn_done (r : ℝ) (K : QBank) : valOn (.done r) K = K.qs.trace.re * r := by
  simp [valOn, obs, mul_comm]

theorem valOn_call (D : BitDist) (q : BitVec 0) (k : BitVec D.n → Comp world ℝ) (K : QBank) :
    valOn (.ask (.call D) q k) K = Ex D.μ fun x => valOn (k x) K := by
  simp [valOn, obs, Ex, Finset.sum_mul, trace_sum]

public theorem valOn_qcall {a b : ℕ} (f : BitVec a → BitVec b) (blk : ℕ → ℕ) (k : Unit → Comp world ℝ) (K : QBank) :
    valOn (.ask (.qcall ⟨f⟩) (fun j => blk j) k) K = valOn (k ()) (K.oracle f blk) := by
  rw [QBank.oracle_eq_conj]; simp only [valOn, obs, trace_conj_mul]

/-- `query f` as the answer to a coherent call is the machine's oracle call on the block. -/
public theorem valOn_place_query {a b : ℕ} (f : BitVec a → BitVec b) (q : Fin (a + b) → ℕ) (own : ℕ) (x : α)
    (k : α → Comp world ℝ) (K : QBank) :
    valOn ((place (blockWindow q own) (a + b + own) K.W ((query f).map fun _ => x)).bind k) K =
      valOn (k x) (K.oracle f (blockPos fun j => q j + own)) := by
  simp [← valOn_qcall (k := fun _ => k x), renameQuery, blockWindow, blockPos, Nat.lt_add_right]

public theorem valOn_gate (g : Gate) {q : Fin g.numQubits → ℕ} (k : Unit → Comp world ℝ) {K : QBank}
    (h : ∀ j, q j < K.W) : valOn (.ask (.gate g) q k) K = valOn (k ()) (K.applyGate g q) := by
  rw [QBank.applyGate_eq_conj h]; simp only [valOn, obs, trace_conj_mul]

public theorem valOn_measure {q : ℕ} (k : Bool → Comp world ℝ) {K : QBank} (h : q < K.W) :
    valOn (.ask .measure q k) K = ((K.measure q).map fun r => valOn (k r.1) r.2).sum := by
  simp [valOn, obs, trace_conj_mul, QBank.measure, h, measured_eq_conj, Matrix.add_mul, add_comm]

public theorem valOn_alloc (m : ℕ) (k : Unit → Comp world ℝ) (K : QBank) :
    valOn (.ask .alloc m k) K = valOn (k ()) (K.extend m) := by
  simp only [valOn, obs, trace_conj_mul, QBank.extend, extend_eq_conj]; rfl

public theorem valOn_free (m : ℕ) (k : Unit → Comp world ℝ) (K : QBank) :
    valOn (.ask .free m k) K = valOn (k ()) (K.free m) := by
  simp only [valOn, obs, QBank.free, traceTo_eq_sum_conj, Matrix.sum_mul, trace_sum, trace_conj_mul]
  rw [← trace_sum, ← Matrix.mul_sum]; rfl

/-! ## Idle qubits -/

/-- A computation above `m` qubits in the state `φ`, if what follows it sees them as `l'` says. -/
theorem valOn_embed_bind {m w : ℕ} {φ : QState m} {t : Comp world α} {l l' : α → Comp world ℝ} {K : QBank}
    (last : ∀ a (σ : QState w), valOn (l a) (QBank.embed m φ ⟨w, σ⟩) = valOn (l' a) ⟨w, σ⟩) (ht : ScopedFrom w K.W t) :
    valOn ((rename (m + ·) t).bind l) (K.embed m φ) = valOn (t.bind l') K := by
  have conj {k} (U : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin k → ℕ} {K : QBank} (lt : ∀ j, q j < K.W)
      (inj : q.Injective) (u) :
      (obs u (m + K.W) * (onWires U (fun j => m + q j) _ * φ.kron K.qs * (onWires U (fun j => m + q j) _)ᴴ)).trace.re =
        valOn u (QBank.embed m φ ⟨K.W, onWires U q K.W * K.qs * (onWires U q K.W)ᴴ⟩) := by
    rw [onWires_shift U lt inj, kron_conj]; rfl
  induction t generalizing K with
  | done a => obtain ⟨_, σ⟩ := K; obtain rfl := ht; exact last a σ
  | ask e q k ih =>
    cases e <;> simp only [rename_ask, renameQuery, ask_bind]
    case call => simp only [valOn_call, ih _ (ht _)]
    case qcall | gate =>
      simp only [valOn, obs, trace_conj_mul]
      exact (conj _ ht.1 ht.2.1 _).trans (ih _ (K := ⟨K.W, _⟩) ht.2.2)
    case idle => exact ih _ ht
    case measure =>
      rw [valOn_measure _ (Nat.add_lt_add_left ht.1 m), valOn_measure _ ht.1]
      rw [QBank.measure, QBank.measure, dite_eq_left (show _ < (K.embed m φ).W from Nat.add_lt_add_left ht.1 m),
        dite_eq_left ht.1, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun b _ => .trans ?_ (ih b (K := ⟨_, K.qs.measured ⟨q, ht.1⟩ b⟩) (ht.2 b)))
      exact congrArg (fun σ => valOn _ ⟨_, σ⟩) (measured_kron φ K.qs ⟨q, ht.1⟩ b _)
    case alloc => rw [valOn_alloc, valOn_alloc, ← ih _ (K := K.extend q) ht]; exact congrArg _ (extend_kron ..)
    case free =>
      rw [valOn_free, valOn_free, ← ih _ (K := K.free q) ht.2, QBank.free, QBank.embed,
        Nat.add_sub_assoc (Nat.le_of_add_left_le ht.1), traceTo_kron]; rfl
    case abort => simp only [valOn, obs, Matrix.zero_mul, trace_zero]

/-- A computation above `m` qubits in the state `ψ`. -/
public theorem valOn_embed {m w : ℕ} (ψ : QState m) (hψ : ψ.trace = 1) {t : Comp world ℝ} {K : QBank}
    (ht : ScopedFrom w K.W t) : valOn (rename (· + m) t) (K.embed m ψ) = valOn t K := by
  simpa only [bind_done, Nat.add_comm m] using valOn_embed_bind (φ := ψ) (l := .done) (l' := .done)
    (fun _ _ => by simp only [valOn_done, QBank.embed, trace_kron, hψ, one_mul]) ht

/-- Fresh qubits for `t`, then a classical computation. -/
public theorem val_withQubits (w : ℕ) (t : Comp world α) {k : α → Comp world ℝ} (hk : ∀ a, (k a).Classical) :
    val ((withQubits w t).bind k) (Ket.zero 0) = val (t.bind k) (Ket.zero w) := by
  have cl (a) {n} (ψ : Ket n) : val (k a) ψ = nsq ψ * val (k a) (Ket.zero 0) := by
    simpa [mul_comm _ (nsq ψ), val_map_const_mul _ _ fun r => r] using (hk a).val_bind .done ψ
  simp only [withQubits, ITree.bind_assoc, done_bind]
  rw [val_alloc, extendK_mulVec_zero, Nat.zero_add]
  refine val_bind_congr (fun _ a _ n ψ => ?_) _
  rw [val_free, cl a ψ, ← nsq_traceK_sum (Nat.sub_le n w) ψ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => cl ..

/-! ## Computations on no qubits -/

theorem conjTranspose_obs (t : Comp world ℝ) (n : ℕ) : (t.obs n)ᴴ = t.obs n := by
  induction t generalizing n with
  | done r => simp [obs]
  | ask e q k ih => cases e <;> simp [obs, ih, conjTranspose_sum, Matrix.mul_assoc]

theorem valOn_smul (t : Comp world ℝ) {n : ℕ} {φ : QState n} (hφ : φᴴ = φ) (c : ℂ) :
    valOn t ⟨n, c • φ⟩ = c.re * valOn t ⟨n, φ⟩ := by
  have real : star (t.obs n * φ).trace = (t.obs n * φ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hφ, conjTranspose_obs, trace_mul_comm]
  simp [valOn, Complex.conj_eq_iff_im.1 real]

/-- A computation on no qubits is a draw. -/
public theorem Scoped.val_bind_zero {s : Comp world α} (hs : Scoped 0 s) {top : ℕ} {ρ : ℕ → ℕ}
    (hρ : IsPlacement 0 top ρ) (k : α → Comp world ℝ) (ψ : Ket top) :
    val ((Comp.rename ρ s).bind k) ψ = val (s.map fun a => val (k a) ψ) (Ket.zero 0) := by
  obtain rfl : ρ = (top + ·) := funext fun i => by simpa using hρ.above i
  have scalar (a) (c : QState 0) :
      valOn (k a) (QBank.embed top (proj ψ) ⟨0, c⟩) = valOn (.done (val (k a) ψ)) ⟨0, c⟩ := by
    rw [valOn_done, show c.trace = c 0 0 from Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      fun _ _ ne => (ne (Subsingleton.elim ..)).elim, ← valOn_proj,
      ← valOn_smul _ (by simp [proj, conjTranspose_vecMulVec]), ← kron_scalar]
    rfl
  have := valOn_embed_bind scalar (K := ⟨0, proj (Ket.zero 0)⟩) hs
  rw [bind_done_comp, valOn_proj] at this
  rw [← this, ← valOn_proj, QBank.embed, kron_scalar]
  simp [proj_single, QState.basis]

end Crypto.Comp
