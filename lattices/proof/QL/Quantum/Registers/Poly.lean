/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Tape
public import QL.Quantum.Ops.Poly
import QL.Poly.Given.Held

/-! # Registers are constructed in polynomial time -/

public section

namespace QL

open QL.BinaryTree

namespace Poly

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {C : ∀ i, Circ (ι i)}
  {m n : Γ.ι → ℕ}

@[poly] theorem wire_mk (hm : PolyU Γ m) (hn : PolyU Γ n) : Poly Γ fun i => Wire.mk (m i) (n i) := PolyT.cons hm hn

@[poly high] theorem circ_retape {C : Γ.ι → Circ Wire} (hC : Poly Γ C) (s t : ℕ) :
    Poly Γ fun i => (C i).on (Wire.tapes (retape s t)) := by
  have h := Wire.polyU_tape (var (Γ := Γ) (P := fun i w => w ∈ (C i).wires))
  have further := ((const (List.replicate 2 ())).list_append h.un_units).enc
  have tape := h.enc.val_eq_nil.ite' (const (ofUnary s)) (h.enc.val_tl.val_eq_nil.ite' (const (ofUnary t)) further)
  refine hC.circ_on (wire_mk (tape.of_enc fun p => ?_) (Wire.polyU_pos var))
  rw [← List.replicate_add, enc_replicate_unit, add_comm 2]
  beta_reduce
  rcases p.2.1.tape with _ | _ | _ <;> rfl

@[poly] theorem tapeGate (hm : PolyU Γ m) (hn : PolyU Γ n) (c : BinaryTree) (s s' t : ℕ) :
    Poly Γ fun i => tapeGate c (m i) (n i) s s' t :=
  gate_xor (const c) hm ((map_range (f := fun _ k => [Wire.mk s k, ⟨s', k⟩]) hn
    ((wire_mk (const _) var).cons ((wire_mk (const _) var).cons nil))).list_flatten.congr
      fun _ => List.flatMap_def.symm) (map_range hn (wire_mk (const _) var))

@[poly] theorem load {w : ∀ i, Bits (n i)} (h : Poly Γ w) : Poly Γ fun i => load (w i) := h.list_of_bits.val_parse

end Poly

/-- The bits at the even and at the odd positions. -/
private def unmix (l : List Bool) : List Bool × List Bool := l.foldr (fun b p => (b :: p.2, p.1)) ([], [])

private theorem unmix_mix (L : ℕ) (u v : BinaryTree) : unmix (mix L u v) = (pad L u, pad L v) := by
  unfold unmix mix pad; induction List.range L <;> simp_all

private theorem Poly.unmix {Γ : Ctx} {l : Γ.ι → List Bool} (h : Poly Γ l) : Poly Γ fun i => unmix (l i) :=
  foldr_add (f := fun _ b p => (b :: p.2, p.1)) h (const _) ((var.fst.cons var.snd.snd).mk var.snd.fst) (.const 2)
    fun _ ⟨_, _⟩ b _ => by cases b <;> simp [QL.leafCount] <;> omega

/-- P01 Fact A.10 (a) on tapes: what is computed in polynomial time from two trees is computed from the bits that a gate
reads on the tapes that hold them. -/
theorem PolyT.mixed {κ : Type} {sz L : κ → ℕ} [Parts sz] {u v y : κ → BinaryTree}
    (h : PolyT ⟨κ, fun k => u k ⫶ v k, sz⟩ y) (hL : PBd ⟨κ, u, sz⟩ L)
    (fit : ∀ k, 2 * (u k).size ≤ L k + 1 ∧ 2 * (v k).size ≤ L k + 1) :
    PolyT ⟨κ, fun k => BinaryTree.bits (mix (L k) (u k) (v k)), sz⟩ fun k => BinaryTree.bits (y k).prefixCode := by
  let Δ : Ctx := ⟨κ, fun k => BinaryTree.bits (mix (L k) (u k) (v k)), sz⟩
  have length : PBd Δ fun k => L k * 2 := PBd.mul (show PBd Δ L from hL) (.const 2)
  have hl : Poly Δ fun k => mix (L k) (u k) (v k) :=
    ⟨(funext fun _ => enc_eq_list _ : _ = Δ.inp) ▸ Computes.inp,
      ((length.mul (.const 2)).add (.const 1)).of_le fun k => (leafCount_bits_le _).trans_eq (by simp [mix, mul_comm])⟩
  have huv : Poly Δ fun k => u k ⫶ v k :=
    (hl.unmix.fst.val_parse.val_cons hl.unmix.snd.val_parse).congr fun k => by
      rw [unmix_mix, parse_pad (fit k).1, parse_pad (fit k).2]
  exact PolyT.congr (Poly.val_prefixCode (Γ := Δ) (h.le ((Ctx.Le.refl (Γ := ⟨κ, _, sz⟩)).pull (π := fun k => k) huv.1)))
    fun _ => enc_eq_list _

end QL
