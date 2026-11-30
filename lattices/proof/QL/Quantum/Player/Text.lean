/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Stream
public import QL.Quantum.Ops.Streams
public import QL.Data.Index.Words

/-! # Orders are computed -/

public section

namespace QL

open Crypto QL.BinaryTree

namespace Poly

variable {Γ : Ctx}

@[poly] theorem order_gate {g : Γ.ι → Crypto.Gate} {ws : Γ.ι → List Spot} (hg : Poly Γ g) (hw : Poly Γ ws) :
    Poly Γ fun i => Order.gate (g i) (ws i) := by
  let digits (g : Crypto.Gate) := if g = .x then (false, false, true) else if g = .h then (false, true, false) else
    if g = .s then (false, true, true) else if g = .t then (true, false, false) else
    if g = .cnot then (true, false, true) else (true, true, false)
  have kind : Poly Γ fun i => digits (g i) := by unfold digits; poly
  exact ((const false).mk (kind.fst.mk (kind.snd.fst.mk (kind.snd.snd.mk hw)))).of_enc fun i => by cases g i <;> rfl

@[poly] theorem order_read {w : Γ.ι → Spot} (hw : Poly Γ w) : Poly Γ fun i => Order.read (w i) :=
  ((const false).mk ((const true).mk ((const true).mk ((const true).mk (hw.cons .nil))))).of_enc fun _ => rfl

@[poly] theorem order_fresh {k : Γ.ι → ℕ} (hk : Poly Γ k) : Poly Γ fun i => Order.fresh (k i) :=
  ((const true).mk ((const false).mk ((const false).mk ((const false).mk (((const true).mk hk).cons .nil))))).of_enc
    fun _ => rfl

theorem order_reads {o : Γ.ι → Order} (ho : Poly Γ o) : Poly Γ fun i => (o i).reads := by
  have digits : Poly Γ fun i => ((o i).kind.1, (o i).kind.2.1, (o i).kind.2.2.1, (o i).kind.2.2.2, (o i).wires) :=
    ho.of_enc fun _ => rfl
  refine Poly.congr (a := fun i => (o i).kind.2.1 && ((o i).kind.2.2.1 && (o i).kind.2.2.2))
    (digits.snd.fst.bool_and (digits.snd.snd.fst.bool_and digits.snd.snd.snd.fst)) fun i => ?_
  rcases o i with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> rfl

end Poly

theorem Stream.polyT_raw {Γ : Ctx} {b : Γ.ι → ℕ} {s : Γ.ι → List Bool} (hb : PolyU Γ b) (hs : Poly Γ s) (c r) :
    PolyT Γ fun i => raw ⟨b i, c, s i, r⟩ :=
  PolyT.cons hb ((PolyT.cons (Poly.const r) (Poly.const c)).cons (PolyT.congr hs fun _ => enc_bits _))

end QL
