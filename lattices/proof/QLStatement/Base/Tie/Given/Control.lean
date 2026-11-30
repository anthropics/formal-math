/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Given.Scripts

/-! TRUSTED. A template is run step by step with copies of a given circuit; an algorithm with coherent calls is run
inside another one and «stopped when its time bound is reached». -/

public section

namespace QL

open Common Staged

namespace Common.Template

variable {G : Type} [Gates G] [Gates.Matrices G] {a o w r : ℕ} (𝓢 : Socket a o)

open Classical in
/-- A step on `w` qubits and `r` registers; a call is a copy of `𝓢` or of its inverse, the qubits
outside `outs` and the other registers being idle or controls. -/
@[expose] noncomputable def Step.staged :
    Step w r G → Staged ((Fin w → Bool) × (Fin r → 𝓢.W)) ((Fin w → Bool) × (Fin r → 𝓢.W))
  | .gate g => beside (step (g.operator.submatrix .ofFnLE .ofFnLE))
  | .call inv ins outs k =>
    through (fun p => ((fun i : {i // i ∉ outs} => p.1 i, fun j : {j // j ≠ k} => p.2 j),
      (fun j : Fin o => (outs.map p.1).getD j false, p.2 k))) <| onSnd fun rest =>
        let C := 𝓢.circuit fun j => (ins.map (Function.extend Subtype.val rest.1 fun _ => false)).getD j false
        bif inv then C.adj else C
  | .zero k t => map fun p => (Function.update p.1 t (p.1 t ^^ decide (p.2 k = 𝓢.zero)), p.2)
  | .swap c k k' => map fun p => (p.1, bif p.1 c then p.2 ∘ Equiv.swap k k' else p.2)

/-- The steps one after the other, each followed by `seen`. -/
@[expose] noncomputable def stages (seen : Staged ((Fin w → Bool) × (Fin r → 𝓢.W)) ((Fin w → Bool) × (Fin r → 𝓢.W))) :
    List (Step w r G) → Staged ((Fin w → Bool) × (Fin r → 𝓢.W)) ((Fin w → Bool) × (Fin r → 𝓢.W))
  | [] => map id
  | s :: l => s.staged 𝓢 ⨾ seen ⨾ stages seen l

/-- The template is run from `|0⟩` with copies of `𝓢`; after each step its qubits are seen, and nothing is left beside
them and the registers. Then the qubits are measured. -/
@[expose] noncomputable def trial (T : Template G) : Trial (List Bool) :=
  .born (map (fun _ => (fun _ => false, fun _ => 𝓢.zero)) ⨾
    stages 𝓢 (holdsBits (·.1) ⨾ cleanBut (·.1) (·.2)) T.steps) fun p => .ofFn p.1

/-- The steps `l` with copies of `𝓢` as a circuit on `a'` input qubits, `o'` output qubits and `n` others, numbered in
this order. After each step the others are seen, and nothing is left beside the qubits and the registers. -/
@[expose] noncomputable def socket {a' o' n : ℕ} (l : List (Step (a' + o' + n) r G)) : Socket a' o' where
  W := (Fin n → Bool) × (Fin r → 𝓢.W)
  zero := (fun _ => false, fun _ => 𝓢.zero)
  circuit x := through (fun p => (Fin.append (Fin.append x p.1) p.2.1, p.2.2))
    (stages 𝓢 (holdsBits (fun p i => p.1 (.natAdd _ i)) ⨾ cleanBut (·.1) (·.2)) l)

end Common.Template

/-- The text `t`, stopped («failure») at the call `q` if `price q` exceeds what is left of `N`; what is left is
recorded before each call. -/
@[expose] def Alg.paying {S : Interface} {α : Type} (price : S.Query → ℕ) (N : ℕ) (t : Alg S (Option α)) :
    Alg S (Option α) :=
  (t.hosted (fun q left => tick.bind fun _ => (note (enc left)).bind fun _ =>
    if left < price q then pure none else (ask q).bind fun y => pure (some (y, left - price q))) N).bind
      fun z => pure (z.bind (·.1))

/-- The program `P` in the format of `Coherent`, told `u` and given `x`; its templates, over the gates `H`, are run
with copies of the given circuit. It is stopped when it exceeds the bound for its steps, or when the sizes of the
templates add up to more than `N`. -/
@[expose] def Printed.clocked {α : Type} [Enc α] (γ : Type) [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α) (N : ℕ)
    (H : Type) [Gates H] [Gates.Matrices H] [Enc H] : Printed (Option γ) :=
  fun _ _ 𝓢 s => s = ⟨Ask (Template H) fun _ => List Bool, (P.clocked _ γ u x).paying (Sum.elim 0 Template.size) N,
    Sum.rec Trial.coins fun T => (T.trial 𝓢).map some⟩

end QL
