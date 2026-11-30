/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Holes.Fresh
public import QL.Quantum.Built.Prepare.Regev.Uniform
public import QL.Quantum.Listing.Units.Single
public import QL.Quantum.Uniform.Template.Calls
import QL.Quantum.Stages.Rules.Forms

/-! # The shape of the quantum steps: a call, an update that reads its answer, and the inverse of the call -/

public section

namespace QL

open Matrix Crypto Crypto.Quantum QL.Ket Staged
open scoped Kronecker

/-- The state in which a call finds the output register and the hidden register. -/
@[expose]
noncomputable def HBox.ready {a o : ℕ} (β : HBox a o) : (Fin o → Bool) × β.W → ℂ :=
  tensorOfTwo (ket fun _ => false) β.adv

theorem HBox.nsq_ready {a o : ℕ} (β : HBox a o) : nsq β.ready = 1 := by simp [ready, β.nsq_adv]

theorem HBox.dilates {a o : ℕ} (β : HBox a o) {T Y : Type} (inp : T → Fin a → Bool) (out : T → (Fin o → Bool) → Y) :
    Regev.Dilates (fun t => (β.law (inp t)).map (out t)) (fun t => β.V (inp t)) β.ready fun t w => out t w.1 :=
  ⟨β.nsq_ready, fun _ => β.unitary _, fun _ => PMF.map_comp ..⟩

/-- The circuit `start`, a call on the input `inp r`, whose answer is held, the circuit `middle`, the inverse of the
call, and `last`. -/
@[expose] noncomputable def Socket.erasing {a o : ℕ} {R S : Type} [Enc R] (𝓢 : Socket a o)
    (start : Staged Unit (R × (Fin o → Bool))) (inp : R → Fin a → Bool)
    (middle : Staged (R × (Fin o → Bool)) (R × (Fin o → Bool))) (last : Staged R S) :
    Staged (Unit × (Fin 1 → 𝓢.W)) ((S × (Fin o → Bool)) × (Fin 1 → 𝓢.W)) :=
  let call := guided fun r => 𝓢.call (inp r) ⨾ holdsBits (·.1)
  beside start ⨾ call ⨾ beside middle ⨾ call.adj ⨾ beside (clean enc ⨾ beside last)

section
variable {a o : ℕ} (β : HBox a o) {P R S : Type} [Fintype R] [DecidableEq P] [DecidableEq R] (U : Matrix S R ℂ)
  (inp : R → Fin a → Bool) (u : R → (Fin o → Bool) → R) (B : Matrix R P ℂ) [Fintype P] (p : P)

/-- The operator `Ket.around` with the box in the middle, as a template: the registers start in the basis state `p`. -/
@[expose] noncomputable def HBox.around : Matrix ((S × (Fin o → Bool)) × β.W) (Unit × β.W) ℂ :=
  (Ket.around U (fun r => β.V (inp r)) (fun r w => u r w.1) B).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) *
    replicateCol Unit (ket (p, fun _ => false)) ⊗ₖ 1

theorem HBox.around_mulVec (ψ : β.W → ℂ) : β.around U inp u B p *ᵥ (fun x => ψ x.2) =
    (Ket.around U (fun r => β.V (inp r)) (fun r w => u r w.1) B *ᵥ tensorOfTwo (ket p)
      (tensorOfTwo (ket fun _ => false) ψ)) ∘
      Equiv.prodAssoc .. := by
  have ready : (replicateCol Unit (ket (p, fun _ => false)) ⊗ₖ (1 : Matrix β.W β.W ℂ)) *ᵥ (fun x => ψ x.2) =
      tensorOfTwo (ket p) (tensorOfTwo (ket fun _ : Fin o => false) ψ) ∘ Equiv.prodAssoc .. := by
    rw [ket, ← tensorOfTwo_single]
    ext x
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, tensorOfTwo_apply, mul_assoc]
  rw [around, ← mulVec_mulVec, ready, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]

variable {U u B p} [Enc R] {start : Staged Unit (R × (Fin o → Bool))}
  {middle : Staged (R × (Fin o → Bool)) (R × (Fin o → Bool))} {last : Staged R S}
  (first : start.mat = funMatrix (·, fun _ => false) * B.submatrix id fun _ => p)
  (update : middle.mat = funMatrix fun x => (u x.1 x.2, x.2)) (final : last.mat = U)
include first update final

theorem HBox.mat_erasing :
    (((Plug.single β).socket a o).erasing start inp middle last).mat = Hole.atReg 0 (β.around U inp u B p) := by
  have idle {A B : Type} (U : Matrix B A ℂ) :
      U ⊗ₖ (1 : Matrix (Fin 1 → β.W) _ ℂ) = Hole.atReg 0 (U ⊗ₖ (1 : Matrix β.W _ ℂ)) := by
    ext
    simp [Hole.atReg, Fin.eq_zero, one_apply, funext_iff]
  have call : (guided fun r => ((Plug.single β).socket a o).call (inp r) ⨾ holdsBits (·.1)).mat =
      Hole.atReg 0 ((ctl fun r => β.V (inp r)).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)) := by
    simp only [mat_guided, holdsBits, mat_seq_holds, Socket.mat_call, Plug.socket, mat_named, mat_step, Plug.widen_self]
    ext
    simp [Hole.atReg, Hole.ctl, Ket.ctl, Fin.eq_zero]
  have blank : start.mat = B ⊗ₖ (1 : Matrix _ (Fin o → Bool) ℂ) * replicateCol Unit (ket (p, fun _ => false)) := by
    ext ⟨r, y⟩
    simp [first, mul_apply, funMatrix_apply, one_apply, Pi.single_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  simp only [Socket.erasing, ↓mat_clean_seq, mat_seq, mat_adj, mat_beside, call, blank, update, final, idle,
    Hole.atReg_zero, conjTranspose_submatrix, submatrix_mul_equiv]
  refine congrArg (submatrix · _ _) ?_
  rw [HBox.around, around_assoc, ← Matrix.one_mul (1 : Matrix β.W _ ℂ), mul_kronecker_mul, Matrix.one_mul]
  simp only [conjTranspose_submatrix, Matrix.mul_assoc]

/-- The law of the outcome, when the box stands in the call. -/
theorem HBox.hasLaw_erasing [Fintype S] [Nonempty S] [Nonempty β.W] (hB : Bᴴ * B = 1)
    (hu : ∀ w, (u · w).Injective) (hU : Uᴴ * U = 1) {Y : Type} (out : S → Y) :
    (Caller.born (((Plug.single β).socket a o).erasing start inp middle last) fun t => out t.1).HasLaw (W := β.W) β.adv
      ((born (Ket.around U (fun r => β.V (inp r)) (fun r w => u r w.1) B *ᵥ tensorOfTwo (ket p) β.ready)).map
        fun t => out t.1) := by
  have unit : nsq (Ket.around U (fun r => β.V (inp r)) (fun r w => u r w.1) B *ᵥ tensorOfTwo (ket p) β.ready) =
      1 := by
    rw [nsq_mulVec_of_isometry _ (isometry_around hU (isUnitary_erase (fun _ => β.unitary _) fun w => hu w.1) hB),
      nsq_tensorOfTwo, nsq_ket, β.nsq_ready, one_mul]
  let e : (S × (Fin o → Bool)) × (Fin 1 → β.W) ≃ S × (Fin o → Bool) × β.W :=
    ((Equiv.refl _).prodCongr (.funUnique ..)).trans (.prodAssoc ..)
  have state : Caller.after (((Plug.single β).socket a o).erasing start inp middle last) β.adv =
      (Ket.around U (fun r => β.V (inp r)) (fun r w => u r w.1) B *ᵥ tensorOfTwo (ket p) β.ready) ∘ e := by
    funext t
    rw [Caller.after, β.mat_erasing inp first update final]
    exact (Hole.val_atReg ..).trans (congrFun (β.around_mulVec ..) _)
  rw [← map_born_comp_equiv e unit, ← state]
  exact Caller.HasLaw.born (state ▸ (nsq_comp_equiv ..).trans unit) _

end

variable [HMode] [Phase] [Among] {Q : QCtx} {a o N₁ N₂ N₃ : Q.par.ι → ℕ} {R S Y : Q.all.ι → Type} [∀ j, Enc (R j)]
  [∀ j, Enc (S j)] [∀ j, Enc (Y j)] {start : ∀ j, Staged Unit (R j × (Fin (o (Q.π j)) → Bool))}
  {inp : ∀ j, R j → Fin (a (Q.π j)) → Bool}
  {middle : ∀ j, Staged (R j × (Fin (o (Q.π j)) → Bool)) (R j × (Fin (o (Q.π j)) → Bool))}
  {last : ∀ j, Staged (R j) (S j)} {out : ∀ j, S j → Y j}

/-- A template with one call, one call of the inverse and one copy of the advice. -/
theorem HCalls.erasing (ha : PolyU Q.par a) (ho : PolyU Q.par o) (hR : Q.Occ R ⊤)
    (first : HStg Q False a o N₁ (fun _ => 0) (fun _ => 1) (.when (A := fun _ => Unit) ⊤)
      (.when (A := fun j => R j × (Fin (o (Q.π j)) → Bool)) ⊤) fun _ j => beside (start j))
    (input : Poly (Q.all.ext R ⊤) fun p => inp p.1 p.2.1)
    (update : HStg Q False a o N₂ (fun _ => 0) (fun _ => 1) (.when (A := fun j => R j × (Fin (o (Q.π j)) → Bool)) ⊤)
      (.when (A := fun j => R j × (Fin (o (Q.π j)) → Bool)) ⊤) fun _ j => beside (middle j))
    (final : HStg Q False a o N₃ (fun _ => 0) (fun _ => 1) (.when (A := fun j => R j × (Fin (o (Q.π j)) → Bool)) ⊤)
      (.when (A := fun j => S j × (Fin (o (Q.π j)) → Bool)) ⊤) fun _ j => beside (clean enc ⨾ beside (last j)))
    (hS : Q.Occ S ⊤) (output : Poly (Q.all.ext S ⊤) fun p => out p.1 p.2.1) (hY : Q.Occ Y ⊤) :
    HCalls Q a o (fun i => N₁ i + N₂ i + N₃ i + 5) (fun _ => 2) (fun _ => 1) ⊤ fun 𝓑 j =>
      .born ((𝓑.socket _ _).erasing (start j) (inp j) (middle j) (last j)) fun t => out j t.1 := by
  have held := HStg.answered (rev := True) (tight := ⊤) false nofun (first.ok.ext hR.small) ha ho input trivial
  have call := (HStg.guided (rev := True) (r := fun _ => 1) (A := fun j => Fin (o (Q.π j)) → Bool)
    (B := fun j => Fin (o (Q.π j)) → Bool) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤)
    (C := fun 𝓑 j r => (𝓑.socket _ (o (Q.π j))).call (inp j r) ⨾ holdsBits (·.1)) first.ok hR
    held).codes (α₁ := .when ⊤) (β₁ := .when ⊤)
      (fun _ _ _ => by simp [Codes.when]) fun _ _ _ => by simp [Codes.when]
  have answer : Q.Occ (fun j => Fin (o (Q.π j)) → Bool) ⊤ := .of_small (QCtx.Reg.pi (.fin (first.ok.poly ho)) .bool)
  have measured := HCalls.born (first.seq (call.oneWay.seq (update.seq (call.adj.seq final))))
    ((hS.prod answer).mono fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => id) (fun _ _ _ _ _ => trivial)
    (out := fun j t => out j t.1) (output.feed (f := out) Ctx.Le.refl.ext Poly.var.fst fun _ => trivial) hY
    fun _ _ => id
  exact measured.mono (.const 1) (fun _ => by omega) fun _ => le_rfl

end QL
