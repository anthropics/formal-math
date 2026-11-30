/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Universal

/-! TRUSTED; no machine here. Two circuits on common qubits; constants in the input register. -/

public section

namespace QL.Socket

open Staged

variable {a o A O : ℕ}

/-- `𝓢'` acts as `𝓢` does, its input being in the first input qubits. The map `e` places the output qubits and the
register of `𝓢`; the first `o` output qubits are kept. -/
@[expose] def SeenAs (𝓢 : Socket A O) (𝓢' : Socket a o) : Prop :=
  ∃ e : (Fin O → Bool) × 𝓢.W → (Fin o → Bool) × 𝓢'.W, e.Injective ∧
    e (fun _ => false, 𝓢.zero) = (fun _ => false, 𝓢'.zero) ∧ (∀ p k, (e p).1 k = (List.ofFn p.1).getD k false) ∧
    ∀ y p, (𝓢'.circuit y).mat.col (e p) = e.extend ((𝓢.circuit fun k => (List.ofFn y).getD k false).mat.col p) 0

/-- `c` is added to the first qubits of the input register, which become further qubits and hold these bits; then `𝓢`
is applied. -/
@[expose] noncomputable def fixed {n : ℕ} (𝓢 : Socket (n + a) o) (c : Fin n → Bool) : Socket a o :=
  ⟨(Fin n → Bool) × 𝓢.W, (fun _ => false, 𝓢.zero), fun y =>
    map (fun p => (p.1, fun i => p.2.1 i ^^ c i, p.2.2)) ⨾ holdsBits (·.2.1) ⨾
      map (fun p => ⟨p.2.1, p.1, p.2.2⟩) ⨾ ctl (fun b => 𝓢.circuit (Fin.append b y)) ⨾
        map fun p => (p.2.1, p.1, p.2.2)⟩

/-- The input is in the first `a` input qubits, the others hold zero; the first `o` output qubits are the output. -/
@[expose] noncomputable def narrowed (𝓢 : Socket A O) (a : ℕ) (ho : o ≤ O) : Socket a o :=
  ⟨({k : Fin O // ¬k < o} → Bool) × 𝓢.W, (fun _ => false, 𝓢.zero), fun y =>
    map (fun p => (fun k : Fin O => if h : k < o then p.1 ⟨k, h⟩ else p.2.1 ⟨k, h⟩, p.2.2)) ⨾
      𝓢.circuit (fun k => (List.ofFn y).getD k false) ⨾ map fun p => (p.1 ∘ .castLE ho, fun k => p.1 k, p.2)⟩

/-- `𝓢` on the first input and output qubits and on the first part of a register `W`; the rest is idle. -/
@[expose] noncomputable def spread (𝓢 : Socket a o) (ha : a ≤ A) (ho : o ≤ O) {W R : Type} (part : W ≃ 𝓢.W × R)
    (x : Fin A → Bool) : Staged ((Fin O → Bool) × W) ((Fin O → Bool) × W) :=
  map (fun p => ((p.1 ∘ .castLE ho, (part p.2).1), (fun k : {k : Fin O // ¬k < o} => p.1 k, (part p.2).2))) ⨾
    beside (𝓢.circuit (x ∘ .castLE ha)) ⨾
    map fun p => (fun k => if h : k < o then p.1.1 ⟨k, h⟩ else p.2.1 ⟨k, h⟩, part.symm (p.1.2, p.2.2))

end QL.Socket

/-- The first circuit of `𝓖` is `𝓣` and the second one is `𝓤`, both on the first input and output qubits. -/
@[expose] def QL.Universal.Given.Joins {a o a' o' A O : ℕ} (𝓖 : Given A O) (𝓣 : Socket a o) (𝓤 : Socket a' o') : Prop :=
  𝓖.toSocket.SeenAs 𝓣 ∧ ∃ C ∈ 𝓖.second, Socket.SeenAs ⟨𝓖.W, 𝓖.zero, C⟩ 𝓤

/-- The two circuits side by side: each acts on the first input and output qubits and on a register of its own. -/
@[expose] noncomputable def QL.Universal.Given.pair {a o a' o' : ℕ} (𝓣 : Socket a o) (𝓤 : Socket a' o') :
    Given (a + a') (o + o') :=
  ⟨⟨𝓤.W × 𝓣.W, (𝓤.zero, 𝓣.zero), 𝓣.spread (a.le_add_right a') (o.le_add_right o') (.prodComm ..)⟩,
    some (𝓤.spread (a'.le_add_left a) (o'.le_add_left o) (.refl _))⟩
