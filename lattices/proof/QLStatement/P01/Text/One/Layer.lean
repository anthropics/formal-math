/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Echelon
public import QLStatement.Base.Tie.Circuit.Gates
public import QLStatement.Base.Tie.Circuit.Hadamard
public import QLStatement.P01.Text.One.Group

/-! TRUSTED; no machine here. Paper 1, Sections 4.1 and 32.1 to 32.5: the circuit for linear systems over `𝔽₂`,
registers on which a group acts, phase estimation, subgroup state conversion, the embedding into a group register and
preparation circuits. The elements of a group are bit strings. -/

public section

namespace QL

namespace Stab

open Matrix Staged Sieve F2 Ket

variable {m w n μ : ℕ} {Γ R : Type}

/-! ## Linear systems (proof of Lemma 32.2) -/

namespace RowForm

/-- A system `R y = b'`. -/
abbrev Sys (m w : ℕ) : Type := Matrix (Fin m) (Fin w) (ZMod 2) × V m

/-- The augmented matrix `[A | b]`. -/
@[expose] def augment (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Matrix (Fin m) (Fin (w + 1)) (ZMod 2) :=
  .of fun i => Fin.snoc (α := fun _ => ZMod 2) (A i) (b i)

/-- The echelon form `[R | b']` of `[A | b]`. -/
@[expose] noncomputable def echelon (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Sys m w :=
  ((echelonForm (augment A b)).submatrix id Fin.castSucc, (echelonForm (augment A b)).col (.last w))

/-- The column `c` has a pivot: the first nonzero entry of a row. -/
@[expose] def HasPivot (R : Matrix (Fin m) (Fin w) (ZMod 2)) (c : Fin w) : Prop := ∃ i, R.IsLeadingEntry i c

open Classical in
/-- The value of the unknown with the pivot of the row `i`, as the equation `i` determines it from the values `x c` of
the unknowns without a pivot. -/
@[expose] noncomputable def rowValue (E : Sys m w) (x : V w) (i : Fin m) : ZMod 2 :=
  E.2 i + ∑ c with ¬HasPivot E.1 c, E.1 i c * x c

/-- The vector with the entry `β i` in the column of the pivot of the row `i`, and `0` in the columns without a
pivot. -/
@[expose] noncomputable def place (R : Matrix (Fin m) (Fin w) (ZMod 2)) (β : V m) : V w :=
  (of fun c i => if R.IsLeadingEntry i c then 1 else 0) *ᵥ β

/-- The values of the unknowns with a pivot. -/
@[expose] noncomputable def values (E : Sys m w) (x : V w) : V w := place E.1 (rowValue E x)

end RowForm

open RowForm Classical in
/-- The circuit for the system `A y = b`, under the control `C`: the echelon form is computed; Hadamard gates on the
unknowns whose columns have no pivot; the values of the other unknowns; the echelon form is uncomputed. -/
@[expose] noncomputable def solveIf (C : Prop) (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Staged (V w) (V w) :=
  given (echelon A b) fun E =>
    (each w fun c => hadamardIf (C ∧ ¬HasPivot E.1 c)) ⨾
    tidy (writes (fun x => if C then x + values E x else x) id)

/-- The circuit of Lemma 32.2. -/
noncomputable abbrev solve (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Staged (V w) (V w) := solveIf True A b

/-! ## Registers (Definitions 4.1 and 32.3) -/

/-- The neutral element, products and inverses of a group whose elements are the strings of `n` bits
(Definition 32.13). -/
structure Strings (n : ℕ) : Type where
  one : V n
  mul : V n → V n → V n
  inv : V n → V n

/-- A representation on a register `R`: the circuit for `Δ(g)`, where `g : Γ` represents a group element. The
controlled action is `onSnd Δ`. -/
abbrev Action (Γ R : Type) : Type 1 := Γ → Staged R R

namespace Action

/-- Further qubits after the register, on which the group does not act. -/
@[expose] noncomputable def beside (Δ : Action Γ R) (Z : Type) : Action Γ (R × Z) := fun g => onFst fun _ => Δ g

/-- Further qubits before the register. -/
@[expose] noncomputable def after (Δ : Action Γ R) (Z : Type) : Action Γ (Z × R) := fun g => onSnd fun _ => Δ g

end Action

/-- The right regular representation `ϱ` (Definition 32.10). -/
@[expose] noncomputable def Strings.regular (S : Strings n) : Action (V n) (V n) := fun g =>
  tidy (writes (fun a => S.mul a (S.inv g)) id)

/-- Definition 32.3: the representation `∑ y, |y⟩⟨y| ⊗ Δ_y` controlled by `y`. -/
@[expose] noncomputable def Action.byBits [Enc Γ] (one : Γ) (Δ : Fin w → Action Γ R) : Action Γ (V w × (Fin w → R)) :=
  fun g => onSnd fun y => each w fun j => given (if y j = 1 then g else one) (Δ j)

/-! ## Phase estimation, conversion, embedding (Definition 32.7, Proposition 32.9, Definition 32.10) -/

/-- Phase estimation (Definition 32.7): Hadamard gates, `|z⟩|Ξ⟩ ↦ |z⟩ Δ(φ z) |Ξ⟩`, Hadamard gates; the first register is
the outcome. These are also operation 1 of Construction 4.3 and the unitary part of Definition 4.7. -/
@[expose] noncomputable def estimate [Enc Γ] (Δ : Action Γ R) (φ : V μ → Γ) : Staged (V μ × R) (V μ × R) :=
  (onFst fun _ => step (walsh μ) ⨾ clean enc) ⨾ (onSnd fun z => given (φ z) Δ) ⨾
    onFst fun _ => clean enc ⨾ step (walsh μ)

/-- The registers with the fresh qubits. -/
@[expose] def fresh (μ : ℕ) (x : Fin w → R) : Node w μ R := (0, fun j => (0, x j))

/-- By now what has been computed from `y` and the `η_j` is erased. -/
@[expose] def swept : Staged (Node w μ R) (Node w μ R) :=
  cleanBut (fun x => (x.1, fun j => (x.2 j).1)) fun x j => (x.2 j).2

/-- The representation controlled by `y`, on all these qubits (Construction 4.3, Proposition 32.9). -/
@[expose] noncomputable def Action.onNode [Enc Γ] (one : Γ) (μ : ℕ) (Δ : Fin w → Action Γ R) : Action Γ (Node w μ R) :=
  fun g => swept ⨾ byBits one (fun j => (Δ j).after (V μ)) g ⨾ swept

section
variable [Enc Γ] (φ : V μ → Γ) (Δ : Fin w → Action Γ R)

/-- Phase estimation on each register. -/
@[expose]
noncomputable def estimates : Staged (Node w μ R) (Node w μ R) := onSnd fun _ => each w fun j => estimate (Δ j) φ

/-- Construction 4.3 and Proposition 32.9 (a): phase estimation; the least relation `y(η)` is computed into the fresh
qubits. -/
@[expose] noncomputable def central : Staged (Node w μ R) (Node w μ R) :=
  estimates φ Δ ⨾ swept ⨾ writes (fun x => (x.1 + leastRel fun j => (x.2 j).1, x.2)) (·.1) ⨾ swept

/-- Proposition 32.9 (b): phase estimation; the superposition of the relations, after which what has been computed from
the outcomes `η_j` is erased; the inverse of phase estimation. -/
@[expose] noncomputable def normal : Staged (Node w μ R) (Node w μ R) :=
  estimates φ Δ ⨾ swept ⨾ (onFst fun x => solve (of fun j => (x j).1)ᵀ 0) ⨾ swept ⨾ (estimates φ Δ).adj

end

/-- Definition 32.10. The embedding of `Δ` into `ϱ ⊗ 1`: Hadamard gates on a fresh group register, then the controlled
action. -/
@[expose] noncomputable def embedding (Δ : Action (V n) R) : Staged R (V n × R) :=
  map (0, ·) ⨾ (onFst fun _ => step (walsh n) ⨾ clean enc) ⨾ onSnd Δ ⨾ onFst fun _ => clean enc

/-- Proof of Theorem 32.16, Step 1, after the `μ + d` preparation circuits: the operations of Proposition 32.9 (a) in
the case (Central) and those of (b) in the case (General), and the embedding of the representation controlled by `y`,
after which what has been computed from the group element, `y` and the `η_j` together is erased. -/
@[expose] noncomputable def conversion (one : V n) (isCentral : Bool) (d : ℕ) (φ : V μ → V n) (Δ : Action (V n) R) :
    Staged (Fin (μ + d) → R) (V n × Node (μ + d) μ R) :=
  map (fresh μ) ⨾ (if isCentral then central φ fun _ => Δ else normal φ fun _ => Δ) ⨾
    embedding (.onNode one μ fun _ => Δ) ⨾
    cleanBut (fun x => (x.1, x.2.1, fun j => (x.2.2 j).1)) fun x j => (x.2.2 j).2

/-! ## Preparation circuits (Definition 32.13) -/

/-- A unitary circuit on fresh qubits with a distinguished register `R`. -/
structure Preparation (R : Type) : Type 1 where
  /-- the other qubits -/
  Z : Type
  circuit : Staged Unit (R × Z)
  /-- what the other qubits hold -/
  code : Z → BinaryTree

/-- The circuit `P` on `w` sets of fresh qubits, then `V` on their distinguished registers. -/
@[expose]
noncomputable def Preparation.node {R' C : Type} [Enc C] (P : Preparation R) (w : ℕ)
    (V : Staged (Fin w → R) (R' × C)) : Preparation R' :=
  ⟨C × (Fin w → P.Z), map (fun _ _ => ()) ⨾ each w (fun _ => P.circuit) ⨾
    map (fun x => (fun j => (x j).1, fun j => (x j).2)) ⨾ (onFst fun _ => V) ⨾ map fun x => (x.1.1, x.1.2, x.2),
    fun x => enc (x.1, P.code ∘ x.2)⟩

end Stab

end QL
