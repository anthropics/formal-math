/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QLStatement.Base.Tie.Text.Laws
public import QL.Quantum.Ops.Finite

/-! # Circuits with calls to an unknown unitary operator (P03 Section 2.1, Definition 2.1)

A `HBox a o` is what a circuit without its measurements does: for each content `x` of its `a` input qubits, which are
only controls, a unitary operator on its `o` output qubits and its other qubits, the hidden register. A template is a
circuit on visible wires and on hidden registers that applies the box and its inverse; it does not depend on the box. -/

public section

namespace QL

open Crypto.Quantum Matrix Ket QL.BinaryTree

/-- A unitary operator with `a` controls, `o` output qubits and a hidden register with the basis `W`, which starts in
the state `adv`. -/
structure HBox (a o : ℕ) : Type 1 where
  W : Type
  [fin : Fintype W]
  [dec : DecidableEq W]
  /-- the basis state `|0⟩` of the hidden register -/
  zero : W
  V : (Fin a → Bool) → Matrix ((Fin o → Bool) × W) ((Fin o → Bool) × W) ℂ
  unitary : ∀ x, IsUnitary (V x)
  /-- the advice -/
  adv : W → ℂ
  nsq_adv : nsq adv = 1
  /-- the foreign gates of the templates that call the box -/
  env : HEnv := .trivial
  /-- a second subroutine on the same registers: the first one again unless another one is named -/
  alt : (Fin a → Bool) → {U : Matrix ((Fin o → Bool) × W) ((Fin o → Bool) × W) ℂ // IsUnitary U} :=
    fun x => ⟨V x, unitary x⟩

attribute [instance] HBox.fin HBox.dec

namespace HBox

variable {a o : ℕ} (β : HBox a o)

instance : Nonempty β.W := ⟨β.zero⟩

/-- No quantum advice. -/
@[expose] def Plain : Prop := β.adv = ket β.zero

/-- The foreign gates do nothing. -/
@[expose] def Native : Prop := β.env = .trivial

/-- The same box among the foreign gates `E`. -/
@[expose, reducible] def over (E : HEnv) : HBox a o := { β with env := E }

/-- There is one subroutine only. -/
@[expose] def Single : Prop := ∀ x, (β.alt x).1 = β.V x

/-- The two subroutines change places. -/
@[expose, reducible] def flip : HBox a o :=
  { β with V x := (β.alt x).1, unitary x := (β.alt x).2, alt x := ⟨β.V x, β.unitary x⟩ }

/-- The box with the first (`k = false`) or the second subroutine as its operator. -/
@[expose, reducible] def named (k : Bool) : HBox a o :=
  { β with V x := bif k then (β.alt x).1 else β.V x, unitary x := by cases k; exacts [β.unitary x, (β.alt x).2] }

@[simp] theorem named_false : β.named false = β := rfl

/-- The box or its inverse. -/
@[expose]
noncomputable def dir (inv : Bool) (x : Fin a → Bool) : Matrix ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W) ℂ :=
  bif inv then (β.V x)ᴴ else β.V x

/-- The distribution of the output of a run on the input `x`. -/
@[expose] noncomputable def law (x : Fin a → Bool) : PMF (Fin o → Bool) :=
  (born (β.V x *ᵥ tensorOfTwo (ket fun _ => false) β.adv)).map Prod.fst

end HBox

/-- The box that does nothing. -/
@[expose] noncomputable def HBox.idle {a o : ℕ} (E : HEnv := .trivial) : HBox a o where
  W := Unit
  zero := ()
  V _ := 1
  unitary _ := .one
  adv := Ket.ket ()
  nsq_adv := Ket.nsq_ket _
  env := E

/-- The box with nothing in it. -/
noncomputable abbrev HBox.empty (E : HEnv := .trivial) : HBox 0 0 := .idle E

/-- Whether templates may test a hidden register for zero and exchange hidden registers, which foreign gates they
may contain, and whether they may call the second subroutine. -/
class HMode : Type where
  allow : Prop
  ext : Foreign → Prop
  two : Prop

/-- Tests and exchanges are allowed, foreign gates are not; this is the mode unless another one is named. -/
instance (priority := low) HMode.all : HMode := ⟨True, fun _ => False, False⟩

/-- Templates that touch the hidden registers through calls only. -/
@[expose, reducible] def HMode.plain : HMode := ⟨False, fun _ => False, False⟩

/-- The mode with the foreign gates in `S`. -/
@[expose, reducible] def HMode.over (mode : HMode) (S : Foreign → Prop) : HMode := ⟨mode.allow, S, mode.two⟩

/-- The mode with two subroutines. -/
@[expose, reducible] def HMode.both (mode : HMode) : HMode := ⟨mode.allow, mode.ext, True⟩

/-- The foreign gates of templates as foreign gates of circuits. -/
@[reducible, expose] def HMode.extra (mode : HMode) (E : HEnv) : Extra := ⟨E, mode.ext⟩

/-- What `m` allows `m'` allows. -/
structure HMode.Le (m m' : HMode) : Prop where
  allow : m.allow → m'.allow
  ext : ∀ f, m.ext f → m'.ext f
  two : m.allow → m.two → m'.two

theorem HMode.Le.refl {mode : HMode} : mode.Le mode := ⟨id, fun _ => id, fun _ => id⟩

theorem HMode.le_both {mode : HMode} : mode.Le mode.both := ⟨id, fun _ => id, fun _ _ => trivial⟩

theorem HMode.le_over {mode : HMode} {S : Foreign → Prop} (h : ∀ f, mode.ext f → S f := by nofun) :
    mode.Le (mode.over S) := ⟨id, h, fun _ => id⟩

/-- Gates on visible wires `ι` and hidden registers `ρ`. -/
inductive HGate (ι ρ : Type) : Type
  | gate (g : Gate ι)
  /-- the first or the second subroutine of the box (`inv = false`) or its inverse -/
  | call (inv : Bool) (ins outs : List ι) (r : ρ) (second : Bool := false)
  /-- `t` is flipped if the register `r` holds zero -/
  | zero (r : ρ) (t : ι)
  /-- the registers are exchanged if `c` is one -/
  | swap (c : ι) (r r' : ρ)

/-- `Gate.ccx` as a gate of a template. -/
@[match_pattern]
abbrev HGate.ccx {ι ρ : Type} (cs : List ι) (t : ι) : HGate ι ρ := .gate (.ccx cs t)

/-- The amplitudes of the basis states of wires and registers. -/
abbrev HAmp (ι ρ W : Type) : Type := (ι → Bool) × (ρ → W) → ℂ

namespace HGate

variable {ι κ ρ σ : Type} {a o : ℕ}

/-- The gate on other wires and registers. -/
@[expose] def map (e : ι → κ) (f : ρ → σ) : HGate ι ρ → HGate κ σ
  | gate g => gate (g.map e)
  | call inv ins outs r k => call inv (ins.map e) (outs.map e) (f r) k
  | zero r t => zero (f r) (e t)
  | swap c r r' => swap (e c) (f r) (f r')

/-- The wires written are distinct and are not read; a call has `a` controls and `o` output wires; the mode allows the
gate. -/
@[expose] def WF [mode : HMode] [ph : Phase] (a o : ℕ) : HGate ι ρ → Prop
  | gate g => g.WF (al := .both mode.ext)
  | call _ ins outs _ k => (k → mode.allow ∧ mode.two) ∧ Gate.Ports a o ins outs
  | zero .. => mode.allow
  | swap _ r r' => mode.allow ∧ r ≠ r'

/-- The wires that are not only used as controls. -/
@[expose] def targets : HGate ι ρ → List ι
  | gate g => g.targets
  | call _ _ outs .. => outs
  | zero _ t => [t]
  | swap .. => []

/-- The inverse. -/
@[expose] def inv : HGate ι ρ → List (HGate ι ρ)
  | gate g => g.inv.map gate
  | call b ins outs r k => [call (!b) ins outs r k]
  | g => [g]

/-- Whether the inverse is applied, if the gate is a call. -/
@[expose] def flag : HGate ι ρ → Option Bool
  | call b .. => some b
  | _ => none

/-- The gate calls the second subroutine. -/
@[expose] def second : HGate ι ρ → Bool
  | call _ _ _ _ k => k
  | _ => false

/-- The direction and the register, if the gate is a call. -/
@[expose] def use : HGate ι ρ → Option (Bool × ρ)
  | call b _ _ r _ => some (b, r)
  | _ => none

/-- The registers that a gate names. -/
@[expose] def regs : HGate ι ρ → List ρ
  | .call _ _ _ r _ | .zero r _ => [r]
  | .swap _ r r' => [r, r']
  | _ => []

/-- The wires that a gate names. -/
@[expose] def named : HGate ι ρ → List ι
  | gate g => g.wires
  | call _ ins outs .. => ins ++ outs
  | zero _ t | swap t .. => [t]

/-- The steps that the gate takes, a call, a test for zero and an exchange of registers counting as one step besides the
wires that are named. -/
@[expose] def cost : HGate ι ρ → ℕ
  | gate g => g.cost
  | call _ ins outs .. => ins.length + outs.length + 1
  | _ => 1

/-- The gate is not a program of the tree machine. -/
@[expose] def Elem : HGate ι ρ → Prop
  | gate g => g.Elem
  | _ => True

open Gate (read put)

variable [DecidableEq ι] [DecidableEq ρ]

/-- The action of a gate. -/
@[expose] noncomputable def act (β : HBox a o) : HGate ι ρ → HAmp ι ρ β.W →ₗ[ℂ] HAmp ι ρ β.W
  | gate g => .pi fun p => .proj p.1 ∘ₗ g.act (ex := β.env) ∘ₗ .funLeft ℂ ℂ (·, p.2)
  | call b ins outs r k => .pi fun p => ∑ u : (Fin o → Bool) × β.W,
      (β.named k).dir b (read a ins p.1) (read o outs p.1, p.2 r) u •
        .proj (put outs u.1 p.1, Function.update p.2 r u.2)
  | zero r t => .funLeft ℂ ℂ fun p => (Function.update p.1 t (p.1 t ^^ decide (p.2 r = β.zero)), p.2)
  | swap c r r' => .funLeft ℂ ℂ fun p => (p.1, bif p.1 c then p.2 ∘ Equiv.swap r r' else p.2)

theorem act_ccx (β : HBox a o) (cs : List ι) (t : ι) : (ccx cs t : HGate ι ρ).act β =
    .funLeft ℂ ℂ fun p => (Function.update p.1 t (p.1 t ^^ cs.all p.1), p.2) := rfl

theorem act_call_single {β : HBox a o} (h : β.Single) (b) (ins outs : List ι) (r : ρ) (k) :
    (call b ins outs r).act β = (call b ins outs r k).act β := by
  cases k
  exacts [rfl, by simp only [act, HBox.dir, Bool.cond_true, Bool.cond_false, h _]]

end HGate

instance {ι ρ : Type} [Enc ι] [Enc ρ] : Enc (HGate ι ρ) := ⟨fun
  | .gate g => ofUnary 0 ⫶ enc g
  | .call b ins outs r k => ofUnary 1 ⫶ enc (b, ins, outs, r, k)
  | .zero r t => ofUnary 2 ⫶ enc (r, t)
  | .swap c r r' => ofUnary 3 ⫶ enc (c, r, r')⟩

/-- Templates: blocks of gates, each with the number of times (in binary) that it is repeated. -/
abbrev HCirc (ι ρ : Type) : Type := List (ℕ × List (HGate ι ρ))

namespace HCirc

variable {ι κ ρ σ : Type} {a o : ℕ}

/-- All gates, the first gate first. -/
@[expose] def unroll (C : HCirc ι ρ) : List (HGate ι ρ) := C.flatMap fun b => (List.replicate b.1 b.2).flatten

/-- A list of gates as a template. -/
@[expose] def of (l : List (HGate ι ρ)) : HCirc ι ρ := [(1, l)]

/-- A circuit as a template. -/
@[expose] def small (C : Circ ι) : HCirc ι ρ := of (C.map .gate)

/-- The template, `k` times. -/
@[expose] def rep (k : ℕ) (C : HCirc ι ρ) : HCirc ι ρ := [(k, C.unroll)]

/-- All gates that are written satisfy `P`. -/
@[expose] def All (C : HCirc ι ρ) (P : HGate ι ρ → Prop) : Prop := ∀ b ∈ C, ∀ g ∈ b.2, P g

/-- All gates are well formed. -/
@[expose] def WF [mode : HMode] [ph : Phase] (a o : ℕ) (C : HCirc ι ρ) : Prop := C.All (HGate.WF a o)

/-- The wires in `S` are only used as controls. -/
@[expose] def Reads (C : HCirc ι ρ) (S : ι → Prop) : Prop := C.All fun g => ∀ i ∈ g.targets, ¬S i

/-- The template on other wires and registers. -/
@[expose] def on (C : HCirc ι ρ) (e : ι → κ) (f : ρ → σ) : HCirc κ σ := C.map fun b => (b.1, b.2.map (HGate.map e f))

/-- The inverse. -/
@[expose] def adj (C : HCirc ι ρ) : HCirc ι ρ := C.reverse.map fun b => (b.1, b.2.reverse.flatMap HGate.inv)

/-- For the calls in turn, whether the inverse is applied. -/
@[expose] def flags (C : HCirc ι ρ) : List Bool := C.unroll.filterMap HGate.flag

/-- The directions and the registers of the calls in turn. -/
@[expose] def uses (C : HCirc ι ρ) : List (Bool × ρ) := C.unroll.filterMap HGate.use

/-- The number of copies of the box and of its inverse. -/
@[expose] def calls (C : HCirc ι ρ) : ℕ := C.flags.length

/-- The number of steps. -/
@[expose] def cost (C : HCirc ι ρ) : ℕ := (C.unroll.map HGate.cost).sum

variable [DecidableEq ι] [DecidableEq ρ]

/-- The action of a template. -/
@[expose] noncomputable def act (β : HBox a o) (C : HCirc ι ρ) : HAmp ι ρ β.W →ₗ[ℂ] HAmp ι ρ β.W :=
  C.unroll.foldr (fun g L => L ∘ₗ g.act β) .id

end HCirc

/-- A template to be run on `w` fresh qubits and `r` fresh registers. -/
structure HJob : Type where
  (w r : ℕ)
  gates : HCirc (Fin w) (Fin r)

namespace HJob

variable {a o : ℕ}

@[fields] instance : Enc HJob :=
  ⟨fun J => enc (UnaryNumber.mk J.w, UnaryNumber.mk J.r,
    J.gates.on (fun i => UnaryNumber.mk i) fun i => UnaryNumber.mk i)⟩

/-- All gates are well formed. -/
@[expose] def WF [mode : HMode] [ph : Phase] (a o : ℕ) (J : HJob) : Prop := J.gates.WF a o

/-- The number of coherent calls. -/
@[expose] def calls (J : HJob) : ℕ := J.gates.calls

/-- The steps: the preparation of a qubit or a register counts as one step, and so does a measurement. -/
@[expose] def cost (J : HJob) : ℕ := 2 * J.w + J.r + J.gates.cost

/-- The state before the measurement. -/
@[expose] noncomputable def state (β : HBox a o) (J : HJob) : HAmp (Fin J.w) (Fin J.r) β.W :=
  J.gates.act β (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv))

/-- The distribution of the outcome when the visible wires are measured. -/
@[expose]
noncomputable def law (β : HBox a o) (J : HJob) : PMF (List Bool) := (born (J.state β)).map fun p => List.ofFn p.1

/-- A circuit as a template without calls. -/
@[expose] def ofJob (J : Job) : HJob := ⟨J.w, 0, .small J.gates⟩

/-- One run of the box on `x`: the input is written, the box is applied; the output stands first. -/
@[expose] def once (o : ℕ) (x : List Bool) : HJob := ⟨o + x.length, 1, .of
  (((List.finRange x.length).filter (x.get ·)).map (fun k => .ccx [] (k.natAdd o)) ++
    [.call false ((List.finRange x.length).map (·.natAdd o)) ((List.finRange o).map (·.castAdd x.length)) 0])⟩

end HJob

/-- Run a template on fresh qubits and registers and measure the visible wires. -/
@[expose, reducible] def holeSig : Interface := ⟨HJob, fun _ => List Bool⟩

/-- Whatever is measured. -/
@[expose] def holeAns : AllowedAnswers holeSig := fun J l => l.length = J.w

/-- Born's rule. -/
@[expose] def holeLaws {a o : ℕ} (β : HBox a o) : Laws holeSig := fun J => {J.law β}

/-- Execute the template and read the output off the outcome. -/
@[expose]
def HJob.run {Y : Type} (J : HJob) (out : List Bool → Y) : Alg holeSig Y := .bind (.ask J) fun l => .pure (out l)

/-- A circuit is run. -/
@[expose] def Hole.circ (J : Job) : Alg holeSig (List Bool) := .ask (HJob.ofJob J)

/-- The box is run on `x`. -/
@[expose] def Hole.once (o : ℕ) (x : List Bool) : Alg holeSig (List Bool) := (HJob.once o x).run (·.take o)

/-- A template with `a'` input wires, `o'` output wires, `w` further wires and `r` registers: a circuit without
measurements that contains copies of a box. -/
structure HUnit (a' o' : ℕ) : Type where
  (w r : ℕ)
  gates : HCirc (Fin a' ⊕ Fin o' ⊕ Fin w) (Fin r)

namespace HUnit

variable {a o a' o' : ℕ}

@[fields] instance : Enc (HUnit a' o') :=
  ⟨fun T => enc (UnaryNumber.mk a', UnaryNumber.mk o', UnaryNumber.mk T.w, UnaryNumber.mk T.r,
  T.gates.on (Sum.map (fun i => UnaryNumber.mk i) (Sum.map (fun i => UnaryNumber.mk i) fun i => UnaryNumber.mk i))
    fun i => UnaryNumber.mk i)⟩

/-- The gates are well formed and the input wires are only used as controls. -/
structure WF [mode : HMode] [ph : Phase] (a o : ℕ) (T : HUnit a' o') : Prop where
  wf : T.gates.WF a o
  reads : T.gates.Reads (·.isLeft)

/-- The number of copies of the box. -/
@[expose] def calls (T : HUnit a' o') : ℕ := T.gates.calls

/-- The number of qubits, registers and steps. -/
@[expose] def cost (T : HUnit a' o') : ℕ := a' + o' + T.w + T.r + T.gates.cost

/-- What the template does on the input `x`. -/
@[expose] noncomputable def mat (T : HUnit a' o') (β : HBox a o) (x : Fin a' → Bool) :
    Matrix ((Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → β.W)) ((Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → β.W))
    ℂ :=
  .of fun p q => T.gates.act β (ket (Sum.elim x (Sum.elim q.1 q.2.1), q.2.2)) (Sum.elim x (Sum.elim p.1 p.2.1), p.2.2)

/-- The basis state with the inputs `x`. -/
@[expose]
def at' (T : HUnit a' o') {W : Type} (x : Fin a' → Bool) (p : (Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → W)) :
    (Fin a' ⊕ Fin o' ⊕ Fin T.w → Bool) × (Fin T.r → W) := (Sum.elim x (Sum.elim p.1 p.2.1), p.2.2)

end HUnit

/-- Input, output and other qubits, numbered in this order. -/
@[expose] def Hole.wires (a o w : ℕ) : Fin a ⊕ Fin o ⊕ Fin w ≃ Fin (a + o + w) where
  toFun := Sum.elim (fun i => ⟨i, by omega⟩) (Sum.elim (fun i => ⟨a + i, by omega⟩) fun i => ⟨a + o + i, by omega⟩)
  invFun i := if h : i < a then .inl ⟨i, h⟩ else if h' : i < a + o then .inr (.inl ⟨i - a, by omega⟩)
    else .inr (.inr ⟨i - (a + o), by omega⟩)
  left_inv := by rintro (i | i | i) <;> simp; omega
  right_inv i := by
    dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- The unit as a job: all wires are measured, in the order input, output, others. -/
@[expose] def HUnit.job {a o : ℕ} (T : HUnit a o) : HJob := ⟨a + o + T.w, T.r, T.gates.on (Hole.wires a o T.w) id⟩

/-- The job as a unit without inputs. -/
@[expose] def HJob.unit (J : HJob) : HUnit 0 J.w := ⟨0, J.r, J.gates.on (fun i => .inr (.inl i)) id⟩

end QL
