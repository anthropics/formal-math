/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bennett.Sound

/-! # Bennett's construction: an oblivious statement as a circuit without garbage

Run the reversible version of the statement on ancillas, copy the result, run it backward. This file proves what the
circuit computes. -/

namespace Crypto.Lang

open Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {R : Ctx} {Q : List Shape} {s t : Shape} {m n : ℕ}

/-- There are no wires to pass. -/
@[expose] public def Modes.noWires : (R : Ctx) → Args (Var Q) ((classical R).qu [])
  | [] => .nil
  | _ :: R => noWires R

@[simp] public theorem Modes.toList_noWires (R : Ctx) : (noWires (Q := Q) R).toList Var.ix = [] := by
  induction R <;> simp [noWires, *]

namespace Stmt

variable (ξ : Θ.Lift Θ') {F : Θ'.QOracle} {O : (o : Ω) → BitVec (Θ.inW o) → BitVec (Θ.outW o)}

section
variable (S : Stmt Θ R [.data s] Q) (β : Modes R) (hβ : β.Valid [.data s]) (h : S.Oblivious ξ β) (z : Sz β.cl [] s.size)

/-- Run `S` from zero on ancillas, add by `K` a function of its result, undo `S`. -/
@[expose] public def compute (K : Circ Θ' β.cl [t, s.wires]) : Circ Θ' β.cl (t :: β.qu []) :=
  let A := (S.bennett ξ β hβ h false).insert β
  let zA : Sz β.cl [] (Shape.prod A.G .one).size := A.size.add (.lit 1)
  .compute (.prod (.prod A.G .one) s.wires) (zA.add ((z.mul (.lit wordBits)).cast s.size_wires.symm)) (by simp)
    (.split zA (.split A.size A.circ))
    (Circ.part (.snd zA) (K.on (.cons (.s .z) (.cons .z .nil)))).swap

variable {ξ S β hβ h z}

public theorem xors_compute (hO : ξ.Agree O F) {K : Circ Θ' β.cl [t, s.wires]} {c}
    {g : s.wires.Val Bool → t.Val Bool} (hK : K.Xors F c fun q => g q.1) :
    ∃ φ, (S.compute ξ β hβ h z K).Xors F c φ ∧ ∀ r v, β.cval r = c →
      (⟦S⟧ r (s.const 0, ())).eval O = some (v, ()) → φ (β.qval (T := []) () r) = g (s.enc v) := by
  have use {A} (z) : (Circ.part (.snd (a := A) z) (K.on (.cons (.s .z) (.cons .z .nil)))).swap.Xors
    (Q := _ :: β.qu []) F c
      fun q => g q.1.2 := ⟨(hK.rev.on.part _).swap, fun y q _ => by simp [hK.perm _ _ trivial]⟩
  refine ⟨_, (use _).compute (.of_plain _ _ (by simp [Circ.split])) fun _ => trivial, ?_⟩
  rintro r v rfl e
  simp only [Circ.perm_split]
  obtain ⟨_, e⟩ := (S.bennett_maps hβ hO h (ctl := false) (b := false) rfl e).insert_qval
  rw [Kind.enc_data, Shape.enc_zero] at e
  exact congrArg (fun y => g y.2.2.1) e

end

public theorem valid_oracle : Modes.Valid (.cons true (.classical R) : Modes (.vec m :: R)) [.vec n] :=
  ⟨fun | .z => fun _ => trivial | .s v => by simp, fun | .z => trivial⟩

end Stmt

end Crypto.Lang
