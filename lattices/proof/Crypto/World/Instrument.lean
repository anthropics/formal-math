/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Coupling

/-! # Computations as quantum instruments

`t.Acts w K a` says that the closed computation `t`, wherever its `w` qubits lie, applies the Kraus operator `K i` and
returns `a i`, for an outcome `i`; a unitary is the case of one outcome (`Applies`). -/

namespace Crypto

open Matrix Quantum ITree

namespace Comp

variable {α β ι ι' : Type} [Fintype ι] [Fintype ι'] {w w' : ℕ}

/-- Discarding qubits that are in a basis state. -/
public theorem val_free_glue (k : Unit → Comp world ℝ) {n m : ℕ} (z : BitVec m) (ψ : Ket n) :
    val ((free m).bind k) (funMatrix (fun u => glue u z) *ᵥ ψ) = val (k ()) ψ := by
  suffices ∀ n' (h : n' = n) (V) (hV : V = n + m) (e : V - n' = m), ∑ y, val (k ()) (traceK n' V y *ᵥ
      (funMatrix fun u => (glue u z).cast hV.symm) *ᵥ ψ) = val (k ()) ψ from
    (val_free ..).trans (this _ (Nat.add_sub_cancel ..) _ rfl (by omega))
  rintro n rfl _ rfl e
  have trace (y) : traceK n (n + m) y = (funMatrix fun u => glue u (y.cast e))ᴴ := traceK_eq (Nat.le_add_right ..) y
  simp only [trace, conjTranspose_funMatrix_mulVec, BitVec.cast_eq]
  rw [Finset.sum_eq_single (z.cast e.symm) (fun y _ hy => ?_) (by simp)]
  · exact congrArg _ (funext (funMatrix_mulVec_apply (fun _ _ h => (glue_inj.1 h).1) ψ))
  · rw [show (fun _ => _) = 0 from funext fun _ => funMatrix_mulVec_of_ne
      (fun _ h => hy (by simp [← (glue_inj.1 h).2])) ψ, val_zero]

/-- Wherever its `w` qubits lie, `t` applies `K i` and returns `a i`, for an outcome `i`. -/
@[expose] public def Acts (w : ℕ) (t : Comp world α) (K : ι → Matrix (BitVec w) (BitVec w) ℂ) (a : ι → α) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (k : α → Comp world ℝ) (ψ : Ket top),
    val ((rename ρ t).bind k) ψ = ∑ i, val (k (a i)) (onWires (K i) (fun j => ρ j) top *ᵥ ψ)

/-- `t` applies `U` and returns `a`. -/
public abbrev Applies (w : ℕ) (t : Comp world α) (U : Matrix (BitVec w) (BitVec w) ℂ) (a : α) : Prop :=
  Acts w t (fun _ : Unit => U) fun _ => a

variable {t : Comp world α} {K : ι → Matrix (BitVec w) (BitVec w) ℂ} {a : ι → α}

namespace Acts

public theorem val_bind (h : Acts w t K a) (k : α → Comp world ℝ) (ψ : Ket w) :
    val (t.bind k) ψ = ∑ i, val (k (a i)) (K i *ᵥ ψ) := by
  simpa using h w id (isPlacement_id w) k ψ

public theorem val_map (h : Acts w t K a) (f : α → ℝ) (ψ : Ket w) :
    val (t.map f) ψ = ∑ i, f (a i) * nsq (K i *ᵥ ψ) := by
  simpa using h.val_bind (fun a => .done (f a)) ψ

public theorem done (a : α) : Applies w (.done a) 1 a := fun _ _ _ _ _ => by simp

public theorem bind {ι' : ι → Type} [∀ i, Fintype (ι' i)] {f : α → Comp world β}
    {L : ∀ i, ι' i → Matrix (BitVec w) (BitVec w) ℂ} {b : ∀ i, ι' i → β} (h : Acts w t K a)
    (hf : ∀ i, Acts w (f (a i)) (L i) (b i)) :
    Acts w (t.bind f) (fun p : Σ i, ι' i => L p.1 p.2 * K p.1) fun p => b p.1 p.2 := fun top ρ hρ k ψ => by
  simp only [rename_bind, ITree.bind_assoc, h top ρ hρ, hf _ top ρ hρ, Fintype.sum_sigma, onWires_mul, mulVec_mulVec]

/-- The outcomes may be renamed. -/
public theorem reindex (h : Acts w t K a) (e : ι' ≃ ι) : Acts w t (fun i => K (e i)) fun i => a (e i) :=
  fun top ρ hρ k ψ => (h top ρ hρ k ψ).trans (e.sum_comp _).symm

end Acts

namespace Acts

public theorem map (h : Acts w t K a) (f : α → β) : Acts w (t.map f) K fun i => f (a i) := fun top ρ hρ k ψ => by
  simp only [rename_map, bind_map, h top ρ hρ]

public theorem rename {ρ : ℕ → ℕ} (h : Acts w t K a) (hρ : IsPlacement w w' ρ) :
    Acts w' (rename ρ t) (fun i => onWires (K i) (fun j => ρ j) w') a := fun top ρ' hρ' k ψ => by
  simp only [rename_rename, h top _ (hρ'.comp hρ),
    onWires_onWires (fun j : Fin w => hρ.lt j j.2) (hρ.injective.comp Fin.val_injective) hρ', Function.comp]

public theorem gate (g : Gate) {q : Fin g.numQubits → ℕ} (lt : ∀ j, q j < w) (inj : q.Injective) (a : α) :
    Applies w (.ask (.gate g) q fun _ => .done a) (onWires g.mat q w) a := fun _ _ hρ _ _ => by
  simp [val, renameQuery, onWires_onWires lt inj hρ]

public theorem qcall {m n : ℕ} (f : BitVec m → BitVec n) {q : Fin (m + n) → ℕ} (lt : ∀ j, q j < w) (inj : q.Injective)
    (a : α) : Applies w (.ask (.qcall ⟨f⟩) q fun _ => .done a) (onWires (oracleU f) q w) a := fun _ _ hρ _ _ => by
  simp [val, renameQuery, onWires_onWires lt inj hρ]

public theorem measure {q : ℕ} (lt : q < w) (f : Bool → α) :
    Acts w (.ask .measure q fun b => .done (f b)) (measP q) f := fun _ _ hρ _ _ => by
  simp [val, renameQuery, onWires_measP hρ lt]

/-- New qubits that end in the basis state `z i`. -/
public theorem withQubits {m : ℕ} {K : ι → Matrix (BitVec (w + m)) (BitVec (w + m)) ℂ}
    {L : ι → Matrix (BitVec w) (BitVec w) ℂ} {z : ι → BitVec m} (h : Acts (w + m) t K a)
    (hK : ∀ i, K i * funMatrix (glue · 0#m) = funMatrix (glue · (z i)) * L i) : Acts w (withQubits m t) L a :=
  fun top ρ hρ k ψ => by
    simp only [Comp.withQubits, rename_bind, rename_alloc, rename_free, rename_done, ITree.bind_assoc, done_bind,
      val_alloc, h _ ρ (hρ.add m), extendK, mulVec_mulVec, onWires_mul_glue hρ (hK _)]
    simp only [← mulVec_mulVec, val_free_glue]

/-- Computations with the same operators and related results are equivalent. -/
public theorem coupled {R : α → β → Prop} {s : Comp world β} {b : ι → β} (h : Acts w t K a) (h' : Acts w s K b)
    (hR : ∀ i, R (a i) (b i)) : Coupled w R t s := fun top ρ hρ k l hk ψ => by
  rw [h top ρ hρ, h' top ρ hρ]; exact Finset.sum_le_sum fun i _ => hk _ _ (hR i) _

end Acts

end Comp

end Crypto
