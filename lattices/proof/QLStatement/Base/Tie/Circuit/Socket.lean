/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages
public import Mathlib.Probability.Distributions.Uniform

/-! TRUSTED; no machine here. Printed circuits that call a given circuit; Born's rule. -/

public section

namespace QL

open Staged

/-! ## Circuits that call a given circuit

They act on registers of their own and on `r` registers `Fin r → W`, each for the qubits of the given circuit outside
its input and output. -/

namespace Staged

variable {A B K H W : Type} {r r' : ℕ}

/-- `C` on the first register; `H` is idle. -/
@[expose] noncomputable def beside (C : Staged A B) : Staged (A × H) (B × H) := onFst fun _ => C

/-- `C k`, controlled by a register with the content `k`. -/
@[expose] noncomputable def under {A B : K → Type} (C : ∀ k, Staged (A k × H) (B k × H)) :
    Staged ((Σ k, A k) × H) ((Σ k, B k) × H) :=
  map (fun p => ⟨p.1.1, p.1.2, p.2⟩) ⨾ ctl C ⨾ map fun p => (⟨p.1, p.2.1⟩, p.2.2)

/-- The same for registers whose types do not depend on `k`. -/
@[expose] noncomputable def guided (C : K → Staged (A × H) (B × H)) : Staged ((K × A) × H) ((K × B) × H) :=
  map (fun p => ⟨p.1.1, p.1.2, p.2⟩) ⨾ ctl C ⨾ map fun p => ((p.1, p.2.1), p.2.2)

/-- `C` on the registers `e k`; the others are idle. -/
@[expose] noncomputable def onRegs (e : Fin r ↪ Fin r') (C : Staged (A × (Fin r → W)) (B × (Fin r → W))) :
    Staged (A × (Fin r' → W)) (B × (Fin r' → W)) :=
  map (fun p => ((p.1, p.2 ∘ e), fun k : {k // k ∉ Set.range e} => p.2 k)) ⨾ beside C ⨾
    map fun p => (p.1.1, fun k => if h : k ∈ Set.range e then p.1.2 h.choose else p.2 ⟨k, h⟩)

end Staged

/-- The circuit `𝒟°` with `a` input and `o` output qubits: for each content of the input register, a circuit on the
output register and on a register `W` for the other qubits. -/
structure Socket (a o : ℕ) : Type 1 where
  W : Type
  /-- the basis state `|0⟩` of the register -/
  zero : W
  circuit : (Fin a → Bool) → Staged ((Fin o → Bool) × W) ((Fin o → Bool) × W)

/-- A coherent call on the input `x`, with one register. -/
@[expose] noncomputable def Socket.call {a o : ℕ} (𝓢 : Socket a o) (x : Fin a → Bool) :
    Staged ((Fin o → Bool) × (Fin 1 → 𝓢.W)) ((Fin o → Bool) × (Fin 1 → 𝓢.W)) :=
  map (fun p => (p.1, p.2 0)) ⨾ 𝓢.circuit x ⨾ map fun p => (p.1, fun _ => p.2)

/-- A circuit on fresh qubits and `r` registers, which is measured; as `Trial`, but without a list of the bits that may
stay: erasures are seen by the stages `clean` only. -/
structure Caller (W : Type) (r : ℕ) (Y : Type) : Type 1 where
  T : Type
  circuit : Staged (Unit × (Fin r → W)) (T × (Fin r → W))
  out : T → Y

namespace Caller

variable {W Y Z : Type} {r r' : ℕ}

/-- The circuit `C`; `out` reads the output off the outcome. -/
@[expose] def born {T : Type} (C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))) (out : T → Y) : Caller W r Y :=
  ⟨T, settled C, out⟩

/-- A circuit without calls; `R.kept` is forgotten. -/
@[expose] noncomputable def of (R : Trial Y) : Caller W 0 Y := ⟨R.T, beside R.circuit, R.out⟩

/-- A classical step on the output. -/
@[expose] def map (R : Caller W r Y) (f : Y → Z) : Caller W r Z := ⟨R.T, R.circuit, fun t => f (R.out t)⟩

/-- At this point some qubits hold the output. -/
@[expose]
def shown (R : Caller W r Y) (v : Y → BinaryTree) : Caller W r Y :=
  ⟨R.T, R.circuit ⨾ holds fun t => v (R.out t.1), R.out⟩

/-- A further circuit on fresh qubits and further registers, controlled by the output so far. -/
@[expose] noncomputable def bind (R : Caller W r Y) (L : Y → Caller W r' Z) : Caller W (r + r') Z :=
  ⟨Σ t, (L (R.out t)).T, onRegs (Fin.castAddEmb r') R.circuit ⨾ .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾
    under fun t => onRegs (Fin.natAddEmb r) (L (R.out t)).circuit, fun x => (L _).out x.2⟩

/-- The qubits after `l` rounds, and the output so far. -/
@[expose]
def states {S : ℕ → Type} (R : Caller W r (S 0)) (L : ∀ l, S l → Caller W r' (S (l + 1))) : ∀ l, Σ T : Type, T → S l
  | 0 => ⟨R.T, R.out⟩
  | l + 1 => ⟨Σ t, (L l ((states R L l).2 t)).T, fun x => (L l _).out x.2⟩

/-- The first `l` of `n` rounds; round `l` acts on fresh qubits and on the `l`-th block of further registers. -/
@[expose]
noncomputable def rounds {S : ℕ → Type} (R : Caller W r (S 0)) (L : ∀ l, S l → Caller W r' (S (l + 1))) (n : ℕ) :
    ∀ l, Staged (Unit × (Fin (r + n * r') → W)) ((states R L l).1 × (Fin (r + n * r') → W))
  | 0 => onRegs (Fin.castAddEmb _) R.circuit
  | l + 1 => rounds R L n l ⨾ if h : l < n then .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ under fun t => onRegs
      (((Function.Embedding.sectR ⟨l, h⟩ _).trans finProdFinEquiv.toEmbedding).trans (Fin.natAddEmb r))
        (L l ((states R L l).2 t)).circuit else step 0

/-- One further circuit in each of `n` rounds. -/
@[expose]
noncomputable def iter {S : ℕ → Type} (R : Caller W r (S 0)) (L : ∀ l, S l → Caller W r' (S (l + 1))) (n : ℕ) :
    Caller W (r + n * r') (S n) := ⟨(states R L n).1, rounds R L n n, (states R L n).2⟩

/-- The registers start in `|0⟩`. -/
@[expose] noncomputable def trial (R : Caller W r Y) (zero : W) : Trial Y :=
  { T := R.T × (Fin r → W), circuit := .map (fun _ => ((), fun _ => zero)) ⨾ R.circuit, out t := R.out t.1 }

end Caller

/-- On the inputs `code x`, `𝓢` is the unitary circuit that belongs to the circuits `R x` with measurements, as in
`Purifies`; `start` places the registers of `R x`. -/
@[expose] def Socket.ImplementsOn {a o r : ℕ} {W X : Type} (𝓢 : Socket a o) (code : X → Fin a → Bool)
    (R : X → Caller W r (Fin o → Bool)) (start : (Fin r → W) → 𝓢.W) : Prop :=
  ∃ (_ : Fintype 𝓢.W) (_ : DecidableEq 𝓢.W), ∃ lay, Compiles (unitaries _ _) 𝓢.circuit (fun x => (R x).circuit)
    (fun p => some (code p.1, fun _ => false, start p.2.2)) lay ∧
      ∀ x t y, lay ⟨x, t⟩ = some (code x, y) → y.1 = (R x).out t.1

/-- The same for all inputs. -/
@[expose] def Socket.Implements {a o r : ℕ} {W : Type} (𝓢 : Socket a o) (R : (Fin a → Bool) → Caller W r (Fin o → Bool))
    (start : (Fin r → W) → 𝓢.W) : Prop := 𝓢.ImplementsOn id R start

/-! ## Born's rule for printed circuits; fair bits and a run of a given circuit as circuits -/

namespace Trial

variable {Y : Type} (R : Trial Y)

/-- The amplitude of a basis state at the end. -/
@[expose] noncomputable def amp (t : R.T) : ℂ := R.circuit.mat t ()

open Classical in
/-- The output has the distribution `μ`. -/
@[expose] def HasLaw (μ : PMF Y) : Prop := ∀ y, μ y = ∑' t, if y = R.out t then .ofReal (‖R.amp t‖ ^ 2) else 0

/-- `n` fair bits: the Hadamard gate on each of `n` fresh qubits. -/
@[expose] noncomputable def coins (n : ℕ) : Trial (Fin n → Bool) := born (step (.of fun _ _ => (√2 : ℂ)⁻¹ ^ n)) id

end Trial

/-- A run on the input `x`: a call on a fresh output register, which is measured. -/
@[expose] noncomputable def Socket.run {a o : ℕ} (𝓢 : Socket a o) (x : Fin a → Bool) : Caller 𝓢.W 1 (Fin o → Bool) :=
  .born (beside (map fun _ _ => false) ⨾ 𝓢.call x) id

end QL
