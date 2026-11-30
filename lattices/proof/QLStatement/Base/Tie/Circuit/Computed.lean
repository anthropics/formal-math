/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages

/-! TRUSTED; no machine here. Forms of printed circuits that recur in several papers: values that are computed into
fresh qubits, control a circuit and are uncomputed (paper 1, Convention A.9, Classical computations); regrouped
registers; rounds. -/

public section

namespace QL

open Staged

/-- The tree whose bits stand at the beginning of `b`, continued by zeros. There is exactly one; the bits of `b` behind
it are not seen. -/
@[expose] noncomputable def BinaryTree.spelt (b : List Bool) : BinaryTree :=
  @Classical.epsilon BinaryTree ⟨.nil⟩ fun v => ∀ i < v.prefixCode.length, v.prefixCode.getD i false = b.getD i false

namespace Staged

variable {A B K : Type}

/-- The register is regarded as a register `B`, on which `C` acts. -/
@[expose] noncomputable def through (f : A → B) (C : Staged B B) : Staged A A := map f ⨾ C ⨾ (map f).adj

/-- `C k`; qubits that hold `k` are used only as controls. -/
@[expose] def heldBy [Enc K] {A B : K → Type} (C : ∀ k, Staged (A k) (B k)) : Staged (Σ k, A k) (Σ k, B k) :=
  guarded (enc ·.1) (enc ·.1) (ctl C)

/-- The same for a register beside that of `k`, as in `onSnd`. -/
@[expose] noncomputable def controlled [Enc K] (C : K → Staged A B) : Staged (K × A) (K × B) :=
  map (fun p => ⟨p.1, p.2⟩) ⨾ heldBy C ⨾ map fun p => (p.1, p.2)

/-- `v` is computed into fresh qubits, controls `C`, is still held after `C`, and is uncomputed; that it is gone is
seen by a stage `clean` outside, where the registers on which `v` depends are active. -/
@[expose] noncomputable def given [Enc K] (v : K) (C : K → Staged A B) : Staged A B :=
  map (v, ·) ⨾ holds (fun x => enc x.1) ⨾ controlled C ⨾ holds (fun x => enc x.1) ⨾ (map (v, ·)).adj

/-- `C 0`, then `C 1`, …, then `C (n - 1)`. -/
@[expose] noncomputable def rounds (n : ℕ) (C : Fin n → Staged A A) : Staged A A :=
  iter (S := fun _ => A) (fun l => if h : l < n then C ⟨l, h⟩ else map id) n

/-- A classical step, after which some qubits hold `v`. -/
@[expose] noncomputable def writes [Enc K] (f : A → B) (v : B → K) : Staged A B := map f ⨾ holds fun b => enc (v b)

/-- Nothing is left beside the register, before and after `C`: what `C` or its inverse computes on the way is erased. -/
@[expose] def tidy [Enc A] [Enc B] (C : Staged A B) : Staged A B := clean enc ⨾ C ⨾ clean enc

/-- By now nothing is left on the qubits but bits of `v a` and what `rest a` and the controlling and the idle registers
determine. -/
@[expose] def cleanBut [Enc K] (v : A → K) (rest : A → B) : Staged A A :=
  only (fun a => (enc (v a)).bitAt) fun a a' => rest a = rest a'

/-- `v a` is computed from the register into fresh qubits and controls `C`; it is still held after `C`, and is
uncomputed as `v' b`, from the result. -/
@[expose]
noncomputable def computing [Enc K] [Enc A] [Enc B] (v : A → K) (v' : B → K) (C : K → Staged A B) : Staged A B :=
  tidy (writes (fun a => (v a, a)) (·.1) ⨾ controlled C ⨾ (writes (fun b => (v' b, b)) (·.1)).adj)

/-- The circuit `D` computes a value into fresh qubits, which control `C`; then `D` is undone, which is seen as in
`given` or, in a trial, as in `Trial.knowing`. -/
@[expose] noncomputable def givenBy (D : Staged Unit K) (C : K → Staged A B) : Staged A B :=
  map ((), ·) ⨾ onFst (fun _ => D) ⨾ onSnd C ⨾ (onFst fun _ => D).adj ⨾ (map ((), ·)).adj

/-- The circuits `D 0`, `D 1`, … one after the other: `D k` reads the `k` entries so far and writes a further one. -/
@[expose] noncomputable def appending (D : ℕ → List K → Staged Unit K) : ℕ → Staged Unit (List K)
  | 0 => map fun _ => []
  | k + 1 => appending D k ⨾ map (·, ()) ⨾ onSnd (D k) ⨾ map fun p => p.1 ++ [p.2]

end Staged

/-- The value `v` is computed into fresh qubits, controls the circuit `R`, is still held after `R`, and is uncomputed.
It is not among the bits that are kept; `Compiles` does not see this, `QuantumCircuit.CarriesOut` and
`InputTrial.Erased` do, at the end. -/
@[expose] noncomputable def Trial.knowing {K Y : Type} [Enc K] (v : K) (R : K → Trial Y) : Trial Y :=
  ⟨(R v).T, .map (⟨v, ·⟩) ⨾ holds (fun x => enc x.1) ⨾ heldBy (fun k => (R k).circuit) ⨾ holds (fun x => enc x.1) ⨾
    (Staged.map (⟨v, ·⟩)).adj, (R v).out, (R v).kept⟩

/-- The output is computed from that of `R` into qubits that keep it. -/
@[expose] def Trial.compute {Y Z : Type} [Enc Z] (R : Trial Y) (f : Y → Z) : Trial Z := (R.map f).shown enc

/-- The output `z` is computed into qubits that keep it. -/
@[expose] noncomputable def Trial.returning {Z : Type} [Enc Z] (z : Z) : Trial Z := (Trial.pure z).shown enc

/-- A classical loop over the first `n` members of `l`, each round on fresh qubits; the output is computed from the last
state, and the loop is undone (seen as in `knowing`). -/
@[expose] noncomputable def Trial.fold {ι σ Z : Type} [Enc σ] [Enc Z] (n : ℕ) (l : List ι) (f : σ → ι → σ) (s : σ)
    (out : σ → Z) : Trial Z :=
  let round k (states : List σ) := writes (fun _ => l[k]?.elim (states.getLastD s) (f (states.getLastD s))) id
  keeping (born (givenBy (appending round n) fun states => writes (fun _ => out (states.getLastD s)) id) id)

/-- `n` rounds, from the round `l` on. In a round the state `s` is computed and controls the circuit `M`; from its
output a value `a` is computed, and from this the next state `f`. All states but the last, and all values, are
uncomputed after the last round (seen as in `knowing`). -/
@[expose] noncomputable def Trial.rounds {σ : Type} {O A : ℕ → Type} [Enc σ] [∀ l, Enc (A l)] (M : ∀ l, σ → Trial (O l))
    (a : ∀ l, O l → A l) (f : ∀ l, σ → A l → σ) : (n l : ℕ) → σ → Trial σ
  | 0, _, s => returning s
  | n + 1, l, s => knowing s fun s => (M l s).bind fun o => knowing (a l o) fun x => rounds M a f n (l + 1) (f l s x)

end QL
