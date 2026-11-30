/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import QLStatement.Base.Registers.Hiding

/-! TRUSTED; no machine here. Circuits as they are printed, and what it means to carry them out. -/

public section

namespace QL

/-! ## Stages

Circuits as they are printed: stages that act on typed registers; what it means that a sequence of segments carries them
out, one segment for each stage. -/

section

open Matrix

/-! ### Circuits -/

/-- A circuit from a register with the basis states `A` to one with the basis states `B`. -/
inductive Staged : Type → Type → Type 1
  /-- a printed step: the operator `U` is applied -/
  | step {A B : Type} (U : Matrix B A ℂ) : Staged A B
  /-- by now some qubits hold `v a` -/
  | holds {A : Type} (v : A → BinaryTree) : Staged A A
  /-- by now each qubit holds one of the bits `v a`, or it holds the same for all `a` that are `alike` -/
  | only {A : Type} (v : A → List Bool × ℕ → Bool) (alike : A → A → Prop) : Staged A A
  /-- the qubits that hold `v a` are measured -/
  | measured {A : Type} (v : A → BinaryTree) : Staged A A
  /-- one circuit after the other -/
  | seq {A B C : Type} (first : Staged A B) (second : Staged B C) : Staged A C
  /-- `C k`, controlled by a register with the content `k` -/
  | ctl {K : Type} {A B : K → Type} (C : ∀ k, Staged (A k) (B k)) : Staged (Σ k, A k) (Σ k, B k)
  /-- a copy of the circuit with the number `name` -/
  | named {A B : Type} (name : ℕ) (C : Staged A B) : Staged A B
  /-- `C` uses some qubits that hold `v a` before it, and `v' b` after it, only as controls -/
  | guarded {A B : Type} (v : A → BinaryTree) (v' : B → BinaryTree) (C : Staged A B) : Staged A B
  /-- the same circuit; after it, basis states of amplitude zero do not occur -/
  | settled {A B : Type} (C : Staged A B) : Staged A B

namespace Staged

variable {A B A' B' K : Type}

@[inherit_doc seq] scoped infixr:60 " ⨾ " => seq

open Classical in
/-- The classical step `|a⟩ ↦ |f a⟩`. -/
@[expose] noncomputable def map (f : A → B) : Staged A B := step (.of fun b a => if b = f a then 1 else 0)

/-- The inverse circuit. A measurement is kept as a mark; as an operator it is omitted (`mat`), so that this is the
inverse of the circuit without its measurements. -/
@[expose] def adj : {A B : Type} → Staged A B → Staged B A
  | _, _, step U => step Uᴴ
  | _, _, holds v => holds v
  | _, _, only v alike => only v alike
  | _, _, measured v => measured v
  | _, _, seq C D => seq D.adj C.adj
  | _, _, ctl C => ctl fun k => (C k).adj
  | _, _, named n C => named n C.adj
  | _, _, guarded v v' C => guarded v' v C.adj
  | _, _, settled C => settled C.adj

open Classical in
/-- The operator that the circuit applies if its measurements are omitted. The sums over the states between two stages
are finite in all printed circuits; an infinite one would count as zero. -/
@[expose] noncomputable def mat : {A B : Type} → Staged A B → Matrix B A ℂ
  | _, _, step U => U
  | _, _, holds _ | _, _, only .. | _, _, measured _ => 1
  | _, _, seq C D => .of fun c a => ∑ᶠ b, D.mat c b * C.mat b a
  | _, _, ctl C => blockDiagonal' fun k => (C k).mat
  | _, _, named _ C | _, _, guarded _ _ C | _, _, settled C => C.mat

/-- By now some qubits hold the bits `v a`, all of them, as one list. -/
@[expose] def holdsBits {n : ℕ} (v : A → Fin n → Bool) : Staged A A := holds fun a => enc (List.ofFn (v a))

/-- `C k` on the second register, controlled by the first. -/
@[expose] noncomputable def onSnd (C : K → Staged A B) : Staged (K × A) (K × B) :=
  map (fun p => ⟨p.1, p.2⟩) ⨾ ctl C ⨾ map fun p => (p.1, p.2)

/-- `C k` on the first register, controlled by the second. -/
@[expose] noncomputable def onFst (C : K → Staged A B) : Staged (A × K) (B × K) :=
  map (fun p => ⟨p.2, p.1⟩) ⨾ ctl C ⨾ map fun p => (p.2, p.1)

/-- `C ⊗ D` -/
@[expose] noncomputable def tensor (C : Staged A B) (D : Staged A' B') : Staged (A × A') (B × B') :=
  (onFst fun _ => C) ⨾ onSnd fun _ => D

/-- `V 0`, then `V 1`, …, then `V (n - 1)`. -/
@[expose] noncomputable def iter {S : ℕ → Type} (V : ∀ l, Staged (S l) (S (l + 1))) : ∀ n, Staged (S 0) (S n)
  | 0 => map id
  | n + 1 => iter V n ⨾ V n

/-- `C 0 ⊗ … ⊗ C (n - 1)` -/
@[expose] noncomputable def each : ∀ n, (Fin n → Staged A B) → Staged (Fin n → A) (Fin n → B)
  | 0, _ => map fun _ => nofun
  | n + 1, C => map (fun x => (x 0, Fin.tail x)) ⨾ tensor (C 0) (each n (Fin.tail C)) ⨾ map fun p => Fin.cons p.1 p.2

/-- The number of copies of the circuit `name`. -/
@[expose] noncomputable def count (name : ℕ) : {A B : Type} → Staged A B → ℕ∞
  | _, _, step _ | _, _, holds _ | _, _, only .. | _, _, measured _ => 0
  | _, _, seq C D => C.count name + D.count name
  | _, _, ctl C => ⨆ k, (C k).count name
  | _, _, named n C => (if n = name then 1 else 0) + C.count name
  | _, _, guarded _ _ C | _, _, settled C => C.count name

end Staged

open Staged in
/-- `⨂ j, C j` -/
@[expose] noncomputable def Staged.eachOf {J A B : Type} [Enumeration J] (C : J → Staged A B) :
    Staged (J → A) (J → B) :=
  map (fun x k => x (Enumeration.equiv J k)) ⨾ each _ (fun k => C (Enumeration.equiv J k)) ⨾
    map fun y j => y ((Enumeration.equiv J).symm j)

/-- The number of copies of the circuit `name` for those contents of the controls for which it is least; `count` is
the number for those for which it is greatest. It is not greater if the circuit has an output (`least_le_count`). -/
@[expose] noncomputable def Staged.least (name : ℕ) : {A B : Type} → Staged A B → ℕ∞
  | _, _, step _ | _, _, holds _ | _, _, only .. | _, _, measured _ => 0
  | _, _, seq C D => C.least name + D.least name
  | _, _, ctl C => ⨅ k, (C k).least name
  | _, _, named n C => (if n = name then 1 else 0) + C.least name
  | _, _, guarded _ _ C | _, _, settled C => C.least name

open Staged

/-- The subtree at the end of a path; `false` is «left». -/
@[expose] def BinaryTree.subtree (t : BinaryTree) (path : List Bool) : BinaryTree :=
  path.foldl (fun | .cons a b, right => bif right then b else a | .nil, _ => .nil) t

/-- The bit number `p.2` of the subtree at the end of the path `p.1`. -/
@[expose] def BinaryTree.bitAt (t : BinaryTree) (p : List Bool × ℕ) : Bool := (t.subtree p.1).prefixCode.getD p.2 false

/-- A circuit that starts from `|0⟩` and is measured; `out` reads the output off the outcome. What has been measured
on the way is used as a control only, so that these measurements may be deferred. -/
structure Trial (Y : Type) : Type 1 where
  T : Type
  circuit : Staged Unit T
  out : T → Y
  /-- the bits that qubits may still hold at the end; all else that was computed is to be erased -/
  kept : T → List Bool × ℕ → Bool := fun _ _ => false

namespace Trial

variable {Y Z : Type}

/-- The bits `a` and the bits `b`. -/
@[expose] def both (a b : List Bool × ℕ → Bool) : List Bool × ℕ → Bool
  | (right :: path, i) => (bif right then b else a) (path, i)
  | ([], _) => false

/-- The bits `c` stay on the qubits. -/
@[expose] def leaving (R : Trial Y) (c : R.T → List Bool × ℕ → Bool) : Trial Y := { R with kept := c }

/-- The output stays on the qubits. -/
@[expose] def keeping [Enc Y] (R : Trial Y) : Trial Y := R.leaving fun t => both (enc (R.out t)).bitAt (R.kept t)

/-- The circuit `C`; `out` reads the output off the outcome. -/
@[expose] def born {T : Type} (C : Staged Unit T) (out : T → Y) : Trial Y := { T, circuit := settled C, out }

/-- A classical step on the output. -/
@[expose] def map (R : Trial Y) (f : Y → Z) : Trial Z := { R with out t := f (R.out t) }

/-- At this point some qubits hold the output. -/
@[expose] def shown (R : Trial Y) (v : Y → BinaryTree) : Trial Y :=
  ⟨R.T, R.circuit ⨾ holds fun t => v (R.out t), R.out, fun t => both (v (R.out t)).bitAt (R.kept t)⟩

/-- At this point some qubits hold `v` of the output, and qubits that hold it are measured. -/
@[expose] def measured (R : Trial Y) (v : Y → BinaryTree) : Trial Y :=
  { R.shown v with circuit := (R.shown v).circuit ⨾ .measured fun t => v (R.out t) }

/-- No qubit; the output is `y`. -/
@[expose] noncomputable def pure (y : Y) : Trial Y := { T := Unit, circuit := .map id, out _ := y }

/-- A further circuit on fresh qubits, controlled by the output so far. -/
@[expose] noncomputable def bind (R : Trial Y) (L : Y → Trial Z) : Trial Z :=
  ⟨Σ t, (L (R.out t)).T, R.circuit ⨾ .map (⟨·, ()⟩) ⨾ ctl fun t => (L (R.out t)).circuit, fun x => (L _).out x.2,
    fun x => both (R.kept x.1) ((L _).kept x.2)⟩

/-- One further circuit in each round. -/
@[expose] noncomputable def iter {S : ℕ → Type} (R : Trial (S 0)) (L : ∀ l, S l → Trial (S (l + 1))) : ∀ n, Trial (S n)
  | 0 => R
  | n + 1 => (iter R L n).bind (L n)

/-- `R 0`, …, `R (n - 1)` on separate qubits; the outputs so far stay. -/
@[expose] noncomputable def each [Enc Y] : ∀ n, (Fin n → Trial Y) → Trial (Fin n → Y)
  | 0, _ => keeping (pure nofun)
  | n + 1, R => (each n (Fin.init R)).bind fun y => keeping ((R (.last n)).map (Fin.snoc (α := fun _ => Y) y))

end Trial

/-! ### Compilation -/

universe u

/-- By now nothing is left on the qubits but bits of `v a` and what the controlling and the idle registers determine:
what was computed from the register on the way has been erased. -/
@[expose] def Staged.clean {A : Type} (v : A → BinaryTree) : Staged A A := only (fun a => (v a).bitAt) ⊤

/-- A qubit `i` holds one of the bits `v a`, the same one for all `a`, or it holds the same for all `a` that are
`alike`; `bit y i` is what it holds in the basis state `y`. -/
@[expose] def Only {A Λ ι : Type} (bit : Λ → ι → Bool) (v : A → List Bool × ℕ → Bool) (alike : A → A → Prop)
    (lay : A → Option Λ) : Prop :=
  ∀ i, (∃ p, ∀ a, ∀ y ∈ lay a, bit y i = v a p) ∨
    ∀ a a', alike a a' → ∀ y ∈ lay a, ∀ y' ∈ lay a', bit y i = bit y' i

/-- How the basis states `a : A x` lie on the hardware, `x` being the content of the registers that control the circuit
or are idle; `none` for basis states that do not occur. -/
abbrev Layout (Λ : Type) {X : Type} (A : X → Type) : Type := (Σ x, A x) → Option Λ

open Classical in
/-- What carries circuits out: segments `P`, which act on basis states `Λ`. -/
structure Hardware (P : Type u) (Λ : Type) : Type (max u 1) where
  append : P → P → P
  /-- the segment is a copy of the circuit with this number; only circuits that are printed keep the number -/
  name : ℕ → P → P
  /-- the rule for `settled` may be used, as it may in all hardware that a statement names; proofs about inverse
  circuits pass through hardware without the rule -/
  settles : Prop := True
  /-- the segment applies `U x` -/
  applies : P → ∀ {X : Type} {A B : X → Type}, (∀ x, Matrix (B x) (A x) ℂ) → Layout Λ A → Layout Λ B → Prop
  /-- the segment does nothing, and `v a` can be read off the place of `a` -/
  shows : P → ∀ {A : Type}, (A → BinaryTree) → (A → Option Λ) → Prop
  /-- the segment does nothing, and the places are as in `Only` -/
  leaves : P → ∀ {A : Type}, (A → List Bool × ℕ → Bool) → (A → A → Prop) → (A → Option Λ) → Prop
  /-- the segment measures the qubits that hold `v x a`; unless said otherwise, the measurement is deferred -/
  measures : P → ∀ {X : Type} {A : X → Type}, (∀ x, A x → BinaryTree) → Layout Λ A → Layout Λ A → Prop :=
    fun p _ _ _ lay lay' => applies p (fun _ => 1) lay lay'
  /-- qubits that the segment uses only as controls hold `v a`; unless said otherwise, this is not seen -/
  guards : P → ∀ {A : Type}, (A → BinaryTree) → (A → Option Λ) → Prop := fun _ _ _ _ => True

open Classical in
/-- The segments carry out the stages, in their order; further segments may change how the basis states lie. Since they
may lie in any way, a classical step is seen by the stage `holds` or `only` that follows it. -/
inductive Compiles {P : Type u} {Λ : Type} (H : Hardware P Λ) : P → ∀ {X : Type} {A B : X → Type},
    (∀ x, Staged (A x) (B x)) → Layout Λ A → Layout Λ B → Prop
  | step {p X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'} :
      H.applies p U lay lay' → Compiles H p (fun x => step (U x)) lay lay'
  | holds {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay : Layout Λ A} :
      H.shows p (fun a : Σ x, A x => v a.1 a.2) lay → Compiles H p (fun x => holds (v x)) lay lay
  | only {p X} {A : X → Type} {v : ∀ x, A x → List Bool × ℕ → Bool} {alike : ∀ x, A x → A x → Prop}
      {lay : Layout Λ A} : H.leaves p (fun a : Σ x, A x => v a.1 a.2) (Sigma.Lex ⊥ alike) lay →
      Compiles H p (fun x => only (v x) (alike x)) lay lay
  | measured {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay' : Layout Λ A} :
      H.measures p v lay lay' → Compiles H p (fun x => measured (v x)) lay lay'
  | seq {p q X} {A B C : X → Type} {first : ∀ x, Staged (A x) (B x)} {second : ∀ x, Staged (B x) (C x)}
    {lay lay' lay''} :
      Compiles H p first lay lay' → Compiles H q second lay' lay'' →
      Compiles H (H.append p q) (fun x => first x ⨾ second x) lay lay''
  | ctl {p X} {K : X → Type} {A B : ∀ x, K x → Type} {C : ∀ x k, Staged (A x k) (B x k)}
      {lay : Layout Λ fun x => Σ k, A x k} {lay' : Layout Λ fun x => Σ k, B x k} :
      Compiles H p (fun y : Σ x, K x => C y.1 y.2) (fun a => lay ⟨a.1.1, a.1.2, a.2⟩)
        (fun b => lay' ⟨b.1.1, b.1.2, b.2⟩) → Compiles H p (fun x => ctl (C x)) lay lay'
  | named {p X n} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'} :
      Compiles H p C lay lay' → Compiles H (H.name n p) (fun x => named n (C x)) lay lay'
  | guarded {p X} {A B : X → Type} {v : ∀ x, A x → BinaryTree} {v' : ∀ x, B x → BinaryTree}
    {C : ∀ x, Staged (A x) (B x)}
      {lay : Layout Λ A} {lay' : Layout Λ B} : Compiles H p C lay lay' →
      H.guards p (fun a : Σ x, A x => v a.1 a.2) lay → H.guards p (fun b : Σ x, B x => v' b.1 b.2) lay' →
      Compiles H p (fun x => guarded (v x) (v' x) (C x)) lay lay'
  /-- the places of basis states that cannot occur, or whose amplitudes cancel, are forgotten -/
  | settled {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay part : Layout Λ A} {lay' part' : Layout Λ B} :
      H.settles → Compiles H p C lay lay' → (∀ a, part a = lay a ∨ part a = none) →
        (∀ b, part' b = lay' b ∨ part' b = none) →
      (∀ x a b, (C x).mat b a ≠ 0 → (part ⟨x, a⟩).isSome → (part' ⟨x, b⟩).isSome) →
      Compiles H p (fun x => settled (C x)) part part'
  /-- a segment before the stage moves the basis states and applies nothing -/
  | before {p q X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay' lay''} :
      H.applies p (fun _ => 1) lay lay' → Compiles H q C lay' lay'' → Compiles H (H.append p q) C lay lay''
  /-- a segment after the stage does the same -/
  | after {p q X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay' lay''} :
      Compiles H p C lay lay' → H.applies q (fun _ => 1) lay' lay'' → Compiles H (H.append p q) C lay lay''
  /-- nothing is asked of contents of the other registers that do not occur -/
  | occurring {p X X'} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay : Layout Λ A} {lay' : Layout Λ B}
      (φ : X' → X) (inj : φ.Injective) :
      Compiles H p (fun x => C (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) (fun b => lay' ⟨φ b.1, b.2⟩) →
      (∀ a, a.1 ∉ Set.range φ → lay a = none) → (∀ b, b.1 ∉ Set.range φ → lay' b = none) → Compiles H p C lay lay'

/-! ### The unitary circuit that belongs to a circuit on fresh qubits -/

/-- Unitary stages on all basis states `W` of some qubits, controlled by a register `K`. A stage `guarded` is not passed
on. -/
@[expose] def unitaries (K W : Type) [Fintype W] [DecidableEq W] : Hardware (K → Staged W W) (K × W) where
  append p q k := p k ⨾ q k
  name n p k := named n (p k)
  applies p _ _ _ U lay lay' := ∃ V : K → Matrix W W ℂ, p = (fun k => step (V k)) ∧ (∀ k, Ket.IsUnitary (V k)) ∧
    (∀ b b' l, lay' b = some l → lay' b' = some l → b = b') ∧ ∀ x a k w, lay ⟨x, a⟩ = some (k, w) →
      (∀ b, U x b a ≠ 0 → ∃ w', lay' ⟨x, b⟩ = some (k, w')) ∧
        (∀ b w', lay' ⟨x, b⟩ = some (k, w') → V k w' w = U x b a) ∧ ∀ w', V k w' w ≠ 0 → ∃ b, lay' ⟨x, b⟩ = some (k, w')
  shows p _ v lay := ∃ g : K → W → BinaryTree, p = (fun k => holds (g k)) ∧ ∀ a k w, lay a = some (k, w) → g k w = v a
  leaves p _ v alike lay := ∃ (g : K → W → List Bool × ℕ → Bool) (r : K → W → W → Prop),
    p = (fun k => only (g k) (r k)) ∧ Only (fun y => g y.1 y.2) v alike lay ∧
      ∀ a a' k w w', alike a a' → lay a = some (k, w) → lay a' = some (k, w') → r k w w'

/-- `V k` is the circuit `R k` as a unitary circuit `𝒞°` on qubits that start in the state `z`; `o k` reads the
output. (`Socket.ImplementsOn` is the form for circuits with calls and with registers for input and output.) -/
@[expose] def Purifies {K W Y : Type} [Fintype W] [DecidableEq W] (V : K → Staged W W) (z : W) (o : K → W → Y)
    (R : K → Trial Y) : Prop :=
  ∃ lay, Compiles (unitaries K W) V (fun k => (R k).circuit) (fun a => some (a.1, z)) lay ∧
    ∀ k t w, lay ⟨k, t⟩ = some (k, w) → o k w = (R k).out t

end

/-! ## How a value is read off numbered qubits -/

/-- The row `β` begins with the bits of the tree `v`; or `v` is the list of the first `n` bits of the row. -/
@[expose] def BinaryTree.ReadOff (v : BinaryTree) (β : ℕ → Bool) : Option ℕ → Prop
  | none => ∀ i < v.prefixCode.length, β i = v.prefixCode.getD i false
  | some n => v = enc ((List.range n).map β)

/-- In every basis state `x` that occurs, `v x` is read, always in the same way, off the row of the `len` qubits `a`,
`a + d`, `a + 2 d`, …, continued by zeros. These qubits are `spared`. -/
@[expose] def Holding {A : Type} {n : ℕ} (v : A → BinaryTree) (lay : A → Option (BitVec n)) (spared : ℕ → Prop := ⊤) :
    Prop :=
  ∃ (a d len : ℕ) (way : Option ℕ), 0 < d ∧ (∀ i < len, spared (a + d * i)) ∧ ∀ x, ∀ s ∈ lay x,
    (v x).ReadOff (fun i => decide (i < len) && s.getLsbD (a + d * i)) way

/-! ## Lists of operations on states

As hardware. -/

/-- Lists of operations, applied in their order: `run g` is what the operation `g` does to a state, and `bits y` is what
the qubits hold in the basis state `y`; `targets`, if given, says on which qubits an operation acts otherwise than as on
controls. Names are not seen. -/
@[expose] noncomputable def Hardware.inOrder {G Λ : Type} {n : ℕ} [DecidableEq Λ] (run : G → (Λ → ℂ) → Λ → ℂ)
    (bits : Λ → BitVec n) (targets : Option (G → Set (Fin n)) := none) : Hardware (List G) Λ where
  append := (· ++ ·)
  name _ l := l
  applies l _ _ B U lay lay' := (∀ b b' z, lay' b = some z → lay' b' = some z → b = b') ∧
    ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ (F : Finset (B x)) (z : B x → Λ), (∀ b, U x b a ≠ 0 → b ∈ F) ∧
      (∀ b ∈ F, lay' ⟨x, b⟩ = some (z b)) ∧
        l.foldl (fun ψ g => run g ψ) (Pi.single y 1) = ∑ b ∈ F, U x b a • Pi.single (z b) 1
  shows l _ v lay := l = [] ∧ Holding v fun x => (lay x).map bits
  leaves l _ v alike lay := l = [] ∧ Only (fun y => (bits y).getLsbD) v alike lay
  guards l _ v lay := ∀ T ∈ targets, Holding v (fun x => (lay x).map bits) fun q => ∀ g ∈ l, ∀ j ∈ T g, j.1 ≠ q

end QL
