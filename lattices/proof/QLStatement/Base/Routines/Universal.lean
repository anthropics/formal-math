/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts

/-! TRUSTED. The proof of P02 Fact 19.2, which is P03 Fact 2.2, and its variant in the proof of P03 Lemma 18.8. The
unitary implementation of an algorithm that generates circuits with coherent calls. The classical computation is
reversible and oblivious, measurements are omitted, and what depends on the run is applied in every run, to a fixed
register: a copy of the given circuit, and one gate of each kind that is not classical. -/

public section

namespace QL.Universal

open Common Staged Matrix

/-- The given circuit, and possibly a second one on the same qubits. The sums over its register `W` are meant for
finitely many basis states, as those of a circuit (`QuantumCircuit.socket`) and of `Admits`. -/
structure Given (a o : ℕ) : Type 1 extends Socket a o where
  second : Option ((Fin a → Bool) → Staged ((Fin o → Bool) × W) ((Fin o → Bool) × W)) := none

variable {a o n : ℕ} {Y : Type} (𝓢 : Given a o)

/-- `n` qubits and `n` registers. -/
abbrev Block (n : ℕ) : Type := (Fin n → Bool) × (Fin n → 𝓢.W)

variable (a o) in
/-- The steps of `Template.Step`, with any operator in the place of a gate and with two circuits. An operator on the
qubits; a test whether the register `k` holds `|0⟩`; an exchange of two registers, controlled by a qubit; a call of a
given circuit or of its inverse, on the input that the qubits `ins` hold, with the output qubits `outs` and the register
`k`. `Plan.Obeys` bounds the operator: a round carries it out by a classical step and one gate of each kind. -/
inductive Op (n : ℕ) : Type
  | gate (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | zero (k t : Fin n)
  | swap (c k k' : Fin n)
  | call (second inv : Bool) (ins : Fin a → Fin n) (outs : Fin o → Fin n) (k : Fin n)

/-- The given circuit as one step. -/
@[expose]
noncomputable def fused (𝓢 : Socket a o) : Socket a o := ⟨𝓢.W, 𝓢.zero, fun x => named 0 (step (𝓢.circuit x).mat)⟩

/-- The first or the second circuit. -/
@[expose, reducible] def Given.callee (second : Bool) : Socket a o :=
  ⟨𝓢.W, 𝓢.zero, (𝓢.second.filter fun _ => second).getD 𝓢.circuit⟩

/-- A given circuit or its inverse. -/
@[expose] noncomputable def dir (second inv : Bool) (x : Fin a → Bool) :
    Matrix ((Fin o → Bool) × 𝓢.W) ((Fin o → Bool) × 𝓢.W) ℂ :=
  let U := ((𝓢.callee second).circuit x).mat
  bif inv then Uᴴ else U

/-- `𝓡` is `𝓢` or, if `any` holds, consists of as many circuits with any unitary operators. -/
@[expose] def Given.Admits (any : Prop) (𝓡 : Given a o) : Prop :=
  𝓡 = 𝓢 ∨ any ∧ 𝓡.second.isSome = 𝓢.second.isSome ∧ ∃ (_ : Fintype 𝓡.W) (_ : DecidableEq 𝓡.W),
    ∀ second x, Ket.IsUnitary (dir 𝓡 second false x)

open Classical in
/-- What an operation does to a state. -/
@[expose] noncomputable def Op.run : Op a o n → (Block 𝓢 n → ℂ) → Block 𝓢 n → ℂ
  | gate U, ψ, p => ∑ y, U p.1 y * ψ (y, p.2)
  | zero k t, ψ, p => ψ (Function.update p.1 t (p.1 t ^^ decide (p.2 k = 𝓢.zero)), p.2)
  | swap c k k', ψ, p => ψ (p.1, bif p.1 c then p.2 ∘ Equiv.swap k k' else p.2)
  | call second inv ins outs k, ψ, p => ∑ᶠ u, dir 𝓢 second inv (p.1 ∘ ins) (p.1 ∘ outs, p.2 k) u *
    ψ (Function.extend outs u.1 p.1, Function.update p.2 k u.2)

open Classical in
/-- Lists of operations. -/
@[expose] noncomputable def hardware (n : ℕ) : Hardware (List (Op a o n)) (Block 𝓢 n) :=
  .inOrder (·.run 𝓢) fun y => .ofFnLE y.1

variable (a o) in
/-- Operations, after which the first `w` qubits are read. -/
structure Job (n : ℕ) : Type where
  ops : List (Op a o n)
  w : ℕ

/-- From `|0⟩` the job, whose operations are unitary, carries out `R`, and `out` reads the output off the qubits. -/
@[expose] def Job.Runs (J : Job a o n) (out : List Bool → Y) (R : Trial Y) : Prop :=
  (∀ g ∈ J.ops, ∀ ψ, ∑ᶠ p, ‖g.run 𝓢 ψ p‖ ^ 2 = ∑ᶠ p, ‖ψ p‖ ^ 2) ∧
  ∃ lay, Compiles (hardware 𝓢 n) J.ops (fun _ : Unit => R.circuit) (fun _ => some (fun _ => false, fun _ => 𝓢.zero))
    lay ∧ ∀ t, ∀ y ∈ lay ⟨(), t⟩, out ((List.ofFn y.1).take J.w) = R.out t

/-- A call of `s` is seen as a job that carries out its circuit, with the bits that are read; records are seen. -/
@[expose] def seen (s : Script Y) (out : ∀ q, List Bool → s.S.Answer q) :
    Display s.S ((Job a o n × List Bool) ⊕ BinaryTree) :=
  ⟨fun q l y => l = [] ∧ y = none ∨ ∃ J b, l = [.inl (J, b)] ∧ J.Runs 𝓢 (out q) (s.circuit q) ∧ ∀ y' ∈ y, y' = out q b,
    fun v l y => l = [] ∧ y = none ∨ l = [.inr v]⟩

variable (next : List (List Bool) → Y ⊕ Job a o n) (marks : List (List Bool) → List BinaryTree)

/-- After the outcomes `u`, `next u` is the next job or the output, and `marks u` are the records before it: whatever is
read (the first `w` of the `n` qubits), this is an execution of `s`. -/
@[expose] def Plays (s : Script Y) : Prop := ∃ out, ∀ (l : List (Job a o n × List Bool)) y,
  (∀ i (h : i < l.length), next ((l.map Prod.snd).take i) = .inr l[i].1 ∧ l[i].2.length = min l[i].1.w n) →
    next (l.map Prod.snd) = .inl y → ∃ es, s.text.Shown (seen 𝓢 s out) es (some y) ∧ es.filterMap Sum.getLeft? = l ∧
      ∀ es₁ es₂, es = es₁ ++ es₂ → (∀ e ∈ es₂.head?, e.isLeft) →
        marks ((es₁.filterMap Sum.getLeft?).map Prod.snd) = es₁.filterMap Sum.getRight?

/-- A register is exchanged with a fresh one, or an operation is applied. -/
abbrev Step (a o n : ℕ) : Type := Fin n ⊕ Op a o n

/-- The outcomes so far and the number of steps of the present job that are done. -/
abbrev Cfg : Type := List (List Bool) × ℕ

/-- A copy of the first or the second circuit, or of its inverse: `(second, inv)`. -/
abbrev Copy : Type := Bool × Bool

/-- The copy that the step needs, if it is a call. -/
@[expose] def flag : Step a o n → Option Copy
  | .inr (.call second inv ..) => some (second, inv)
  | _ => none

/-- The step that is next; a job begins with the preparation of the registers. After a call one step is idle, so that
the copies that follow each other serve one call. -/
@[expose] noncomputable def cur (c : Cfg) : Option (Step a o n) :=
  (next c.1).elim (fun _ => none) fun J => ((List.finRange n).map .inl ++
    (J.ops.flatMap fun g => g :: if (flag (.inr g)).isSome then [.gate 1] else []).map .inr)[c.2]?

/-- The step that is carried out in a round that has the copy `σ`, or none. -/
@[expose] noncomputable def go (σ : Option Copy) (c : Cfg) : Option (Step a o n) := (cur next c).filter (flag · = σ)

/-- The job is done, the qubits are read. -/
@[expose] noncomputable def rd (c : Cfg) : Bool := (next c.1).isRight && (cur next c).isNone

/-- The next configuration, if the qubits hold `x`. -/
@[expose] noncomputable def nxt (σ : Option Copy) (c : Cfg) (x : Fin n → Bool) : Cfg :=
  if rd next c then (c.1 ++ [(List.ofFn x).take ((next c.1).elim (fun _ => 0) Job.w)], 0)
  else if (go next σ c).isSome then (c.1, c.2 + 1) else c

/-- The block, further output qubits and a further register. -/
abbrev Wide (n : ℕ) : Type := ((Fin n → Bool) × (Fin o → Bool)) × (Fin (n + 1) → 𝓢.W)

/-- A copy that is not needed acts on the further qubits and the further register. -/
@[expose] noncomputable def unused (σ : Option Copy) (Φ : Wide 𝓢 n → ℂ) (p : Wide 𝓢 n) : ℂ :=
  σ.elim (Φ p) fun k => ∑ᶠ u, dir 𝓢 k.1 k.2 (fun _ => false) (p.1.2, p.2 (Fin.last n)) u *
    Φ ((p.1.1, u.1), Function.update p.2 (Fin.last n) u.2)

/-- What a round does. -/
@[expose] noncomputable def effect (σ : Option Copy) : Option (Step a o n) → (Wide 𝓢 n → ℂ) → Wide 𝓢 n → ℂ
  | some (.inl k), Φ, p => Φ (p.1, p.2 ∘ Equiv.swap k.castSucc (Fin.last n))
  | some (.inr g), Φ, p => g.run 𝓢 (fun q => Φ ((q.1, p.1.2), Fin.snoc q.2 (p.2 (Fin.last n)))) (p.1.1, Fin.init p.2)
  | none, Φ, p => unused 𝓢 σ Φ p

variable (input : (Fin n → Bool) → Fin a → Bool)

/-- The copy `σ` on the further qubits and the further register, or none. -/
@[expose] noncomputable def copy (σ : Option Copy) : Staged (Wide 𝓢 n) (Wide 𝓢 n) :=
  σ.elim (beside (map id)) fun k => onRegs ⟨fun _ : Fin 1 => .last n, fun _ _ _ => Subsingleton.elim ..⟩
    (guided fun x => bif k.2 then ((𝓢.callee k.1).call (input x)).adj else (𝓢.callee k.1).call (input x))

/-- The copy that each round has. A block consists of `t` rounds without a copy and of rounds with copies; `t` rounds
without a copy follow the last block. Either there are `j` blocks, each with the circuit and then its inverse (proof of
Lemma 18.8), or the directions `p` of the calls do not depend on the run, and the block number `i` has the copy in the
direction `p[i]` (last sentence of the fact). If there are `two` circuits, the copies of the second one follow those of
the first one. A call waits for the next copy of its kind (`Plan.Obeys`), which may come before the block of its
number. -/
@[expose] def Schedule (two : Bool) (s : List (Option Copy)) : Prop := ∃ t,
  let block (l : List Bool) :=
    List.replicate t none ++ l.map (fun b => some (false, b)) ++ bif two then l.map fun b => some (true, b) else []
  (∃ j, s = (List.replicate j (block [false, true])).flatten ++ List.replicate t none) ∨
    ∃ p : List Bool, s = (p.flatMap fun b => block [b]) ++ List.replicate t none

open Classical in
/-- The operator touches the registers only by exchanging them and by testing whether they hold `|0⟩`. -/
@[expose] def Blind {A B : Type} {r : ℕ} (U : Matrix (B × (Fin r → 𝓢.W)) (A × (Fin r → 𝓢.W)) ℂ) : Prop :=
  ∃ κ : B → A → (Fin r → Prop) → Equiv.Perm (Fin r) → ℂ, ∀ q p,
    U q p = ∑ π : Equiv.Perm (Fin r), if p.2 = q.2 ∘ π then κ q.1 p.1 (q.2 · = 𝓢.zero) π else 0

open Classical in
/-- If `g` is a call, the copy serves it: `U` exchanges the output qubits and the register of the call with the further
ones, and the input is read from the qubits that the call names. -/
@[expose] def Serves (g : Option (Step a o n)) (U : Matrix (Wide 𝓢 n) (Wide 𝓢 n) ℂ) : Prop :=
  ∀ second inv ins outs k, g = some (.inr (.call second inv ins outs k)) → input = (· ∘ ins) ∧ ∀ p q, U p q =
    if q = ((Function.extend outs p.1.2 p.1.1, p.1.1 ∘ outs), p.2 ∘ Equiv.swap k.castSucc (.last n)) then 1 else 0

/-- A kind of gates: for each content of the controls an operator on `width` qubits, and the spare qubits, among `m`,
that stand in if no gate of this kind is due. -/
structure Kind (m : ℕ) : Type where
  controls : ℕ
  width : ℕ
  mat : (Fin controls → Bool) → Matrix (Fin width → Bool) (Fin width → Bool) ℂ
  idle : Fin width → Fin m

/-- Spare qubits, the qubits of the block, and a further register. -/
abbrev Visible (m n : ℕ) (O : Type) : Type := (Fin m → Bool) × (Fin n → Bool) × O

namespace Kind

variable {m : ℕ} {O H : Type} (K : Kind m)

/-- The controls and the other qubits of the gate, if it is due. -/
abbrev Wires (n : ℕ) : Type := Option ((Fin K.controls → Fin n) × (Fin K.width → Fin n))

/-- A blank register is exchanged with the qubits on which the gate acts if it is due, else with spare qubits. -/
@[expose] noncomputable def take : K.Wires n → Visible m n O → Visible m n O × (Fin K.width → Bool)
  | none, z => ((Function.extend K.idle (fun _ => false) z.1, z.2), z.1 ∘ K.idle)
  | some w, z => ((z.1, Function.extend w.2 (fun _ => false) z.2.1, z.2.2), z.2.1 ∘ w.2)

open Classical in
/-- «Applied in every run, to a fixed register»: the exchange, the gate on this register, which is seen before and
after it, and the exchange again. -/
@[expose] noncomputable def apply (w : K.Wires n) : Staged (Visible m n O × H) (Visible m n O × H) :=
  beside (writes (K.take w) (·.2)) ⨾
    guided (fun z => step (.of fun p q =>
      if p.2 = q.2 then K.mat (w.elim (fun _ => false) (z.2.1 ∘ ·.1)) p.1 q.1 else 0)) ⨾
    beside (writes (K.take w) (·.2)).adj

end Kind

/-- Fresh spare qubits; then one gate of each kind whose number is below the given one. -/
@[expose] noncomputable def applyAll {m k : ℕ} {O H : Type} (K : Fin k → Kind m) (w : ∀ i, (K i).Wires n) :
    ℕ → Staged (((Fin n → Bool) × O) × H) (Visible m n O × H)
  | 0 => beside (Staged.map (fun _ => false, ·))
  | i + 1 => applyAll K w i ⨾ if h : i < k then (K ⟨i, h⟩).apply (w ⟨i, h⟩) else beside (map id)

/-- What the first rounds of a circuit leave behind, if the round `l` leaves a register `E l`. -/
@[expose] def Junk (E : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | l + 1 => Junk E l × E l

/-- The parts of a circuit with `m` rounds. `C l` is the register for the configuration before the round `l`. The kinds
of gates do not depend on it; it names the qubits of the gate that is due. -/
structure Plan (Y : Type) (n m : ℕ) : Type 1 where
  C : ℕ → Type
  spare : ℕ
  kinds : ℕ
  kind : Fin kinds → Kind spare
  start : C 0
  read : ∀ l, C l → Bool
  move : ∀ l, C l → (Fin n → Bool) → C (l + 1)
  out : C m → Y
  marks : ∀ l, C l → List BinaryTree
  fore : ∀ l, C l → Wide 𝓢 n → Wide 𝓢 n
  input : ∀ l, C l → (Fin n → Bool) → Fin a → Bool
  back : ∀ l, C l → Wide 𝓢 n → Wide 𝓢 n
  wires : ∀ l, C l → ∀ i, (kind i).Wires n

namespace Plan

variable {𝓢} {m : ℕ} (P : Plan 𝓢 Y n m) (σ : ℕ → Option Copy)

/-- The spare qubits. -/
abbrev J : Type := Fin P.spare → Bool

/-- The kinds of gates, with their number and the number of spare qubits. -/
abbrev gates : Σ spare kinds : ℕ, Fin kinds → Kind spare := ⟨P.spare, P.kinds, P.kind⟩

open Classical in
/-- The classical step before the copy: a basis state comes from `fore l c` of it. -/
@[expose] noncomputable def pre (l : ℕ) (c : P.C l) : Matrix (Wide 𝓢 n) (Wide 𝓢 n) ℂ :=
  .of fun q p => if P.fore l c q = p then 1 else 0

open Classical in
/-- The classical step after the copy: a basis state comes from `back l c` of it. -/
@[expose] noncomputable def post (l : ℕ) (c : P.C l) : Matrix (Wide 𝓢 n) (Wide 𝓢 n) ℂ :=
  .of fun q p => if P.back l c q = p then 1 else 0

/-- Exchanges, the copy `σ l`, exchanges with a classical gate, and one gate of each kind, for the configuration `c`. -/
@[expose] noncomputable def core (l : ℕ) (c : P.C l) :
    Staged (Wide 𝓢 n) ((P.J × (Fin n → Bool) × (Fin o → Bool)) × (Fin (n + 1) → 𝓢.W)) :=
  step (P.pre l c) ⨾ copy 𝓢 (P.input l c) (σ l) ⨾ step (P.post l c) ⨾ applyAll P.kind (P.wires l c) P.kinds

/-- The registers hold the configurations `v l c` of `next`, and a round carries out the step that is due, a call by
means of the copy; the spare qubits are left in a state `κ`. -/
@[expose] def Obeys : Prop := ∃ v : ∀ l, P.C l → Cfg, v 0 P.start = ([], 0) ∧ (∀ l c, P.read l c = rd next (v l c)) ∧
  (∀ l c x, v (l + 1) (P.move l c x) = nxt next (σ l) (v l c) x) ∧ (∀ c, next (v m c).1 = .inl (P.out c)) ∧
  (∀ l c, P.marks l c = marks (v l c).1 ∧ Blind 𝓢 (P.pre l c) ∧ Blind 𝓢 (P.post l c)) ∧
  ∀ l < m, ∀ c, Serves 𝓢 (P.input l c) (go next (σ l) (v l c)) (P.pre l c) ∧ ∃ κ : P.J → ℂ, ∑ᶠ j, ‖κ j‖ ^ 2 = 1 ∧
    ∀ Φ p, ∑ᶠ q, (P.core σ l c).mat p q * Φ q = κ p.1.1 * effect 𝓢 (σ l) (go next (σ l) (v l c)) Φ (p.1.2, p.2)

/-- What the round `l` leaves behind: the configuration, the spare qubits, the qubits that are read, the further
qubits. -/
abbrev Left (l : ℕ) : Type := P.C l × P.J × (Fin n → Bool) × (Fin o → Bool)

/-- The old configuration is kept; if the job is done, the qubits are read and replaced by fresh ones. -/
@[expose] def turn (l : ℕ) : P.Left l → P.Left l × P.C (l + 1) × (Fin n → Bool)
  | (c, spare, qubits, further) =>
    let x := bif P.read l c then qubits else fun _ => false
    ((c, spare, x, further), P.move l c x, bif P.read l c then fun _ => false else qubits)

/-- The round `l`, on the block and one further register. At first some qubits hold the records so far and the content
of the qubits of the block. At the end nothing is left but the block, what the round leaves behind and the next
configuration; so what a job erases is erased. -/
@[expose] noncomputable def round (l : ℕ) : Staged ((P.C l × (Fin n → Bool)) × (Fin (n + 1) → 𝓢.W))
    ((P.Left l × P.C (l + 1) × (Fin n → Bool)) × (Fin (n + 1) → 𝓢.W)) :=
  let held p := ((P.marks l p.1, p.2), p)
  beside (writes held (·.1) ⨾ (map held).adj) ⨾
    beside (map fun p => (p.1, p.2, fun _ => false)) ⨾ guided (P.core σ l) ⨾
    beside (map (P.turn l) ⨾ cleanBut (·.2.2) fun p => (p.1, p.2.1))

/-- The registers of the block and the fixed register, which is the last one. -/
@[expose] def fixed (n m : ℕ) : Fin (n + 1) ↪ Fin (n + m + 1) :=
  ⟨fun k => ⟨if k.1 < n then k.1 else n + m, by split <;> omega⟩, fun k k' e => by
    have e : (if k.1 < n then k.1 else n + m) = if k'.1 < n then k'.1 else n + m := congrArg Fin.val e
    ext
    split_ifs at e <;> omega⟩

/-- The register `k` is exchanged with the fixed register. -/
@[expose] noncomputable def exchange {A W : Type} {r : ℕ} (k : Fin r) :
    Staged (A × (Fin (r + 1) → W)) (A × (Fin (r + 1) → W)) :=
  map fun p => (p.1, p.2 ∘ Equiv.swap k.castSucc (.last r))

/-- The first `l` rounds. The further register is the fixed one; a fresh register is put in its place before each round
and taken out afterward. -/
@[expose] noncomputable def rounds : ∀ l, Staged (Unit × (Fin (n + m + 1) → 𝓢.W))
    ((Junk P.Left l × P.C l × (Fin n → Bool)) × (Fin (n + m + 1) → 𝓢.W))
  | 0 => beside (map fun _ => ((), P.start, fun _ => false))
  | l + 1 => rounds l ⨾ if h : l < m then
    guided (fun _ => exchange (.natAdd n ⟨l, h⟩) ⨾ onRegs (fixed n m) (P.round σ l) ⨾ exchange (.natAdd n ⟨l, h⟩)) ⨾
      beside (map (Equiv.prodAssoc ..).symm) else step 0

/-- All rounds; then some qubits hold all records, and the last configuration gives the output. -/
@[expose] noncomputable def caller : Caller 𝓢.W (n + m + 1) Y :=
  ((Caller.born (P.rounds σ m) fun p => (P.marks m p.2.1, P.out p.2.1)).shown fun y => enc y.1).map Prod.snd

end Plan

/-- «Applied to a fixed register»: all calls among the written steps name one register. The stages do not see this, for
an exchange of registers that does not depend on the run may be a renaming. -/
@[expose] def OnFixed {G : Type} [Gates G] {w r : ℕ} (l : List (Template.Step w r G)) : Prop :=
  ∃ fixed : ℕ, ∀ inv ins outs k, .call inv ins outs k ∈ l → k.1 = fixed

end Universal

/-- `𝓢'` is the unitary implementation of the algorithms `P x`, which call the circuits `𝓢`: the input register holds
`code x`, and `read x` reads the output register, on which `write x` spells the output. If `any` holds, the jobs treat
`𝓢` as a black box: they carry out `P x 𝓡` whatever unitary circuits `𝓡` stand in the calls. The list of the copies,
with `true` for an inverse, satisfies `copies`; unless this is given, the number of copies is bounded by the clause
on the template that carries `𝓢'`. The kinds of gates are the same for all inputs. -/
@[expose]
def Universal.Implements {X : Type} {Y : X → Type} (code : X → List Bool) (read : ∀ x, List Bool → Y x) {a o a' o' : ℕ}
    (P : ∀ x, Universal.Given a o → Script (Y x) → Prop) (𝓢 : Universal.Given a o) (𝓢' : Socket a' o')
    (any : Prop := True) (copies : List Bool → Prop := ⊤) : Prop :=
  ∃ (n : ℕ) (l : List (Option Copy)) (plan : ∀ x, Universal.Plan 𝓢 (Y x) n l.length)
    (write : ∀ x, Y x → Fin o' → Bool) (start : _ → 𝓢'.W), let σ := (l.getD · none)
    (Universal.Schedule 𝓢.second.isSome l ∧ copies (l.reduceOption.map Prod.snd) ∧
      ∀ x x', (plan x).gates = (plan x').gates) ∧
    (∀ x, ∃ next marks, (plan x).Obeys next marks σ ∧
      ∀ 𝓡, 𝓢.Admits any 𝓡 → ∃ s, P x 𝓡 s ∧ Universal.Plays 𝓡 next marks s) ∧
    (∀ x c, read x (.ofFn (write x ((plan x).out c))) = (plan x).out c) ∧ start (fun _ => 𝓢.zero) = 𝓢'.zero ∧
    𝓢'.ImplementsOn (fun x k => (code x).getD k false) (fun x => ((plan x).caller σ).map (write x)) start

/-- The same for one given circuit. -/
@[expose] def implementing {X : Type} {Y : X → Type} (code : X → List Bool) (read : ∀ x, List Bool → Y x)
    (P : ∀ x, Printed (Y x)) (any : Prop := True) (copies : List Bool → Prop := ⊤) : Construction :=
  fun _ _ 𝓢 _ _ 𝓢' =>
    Universal.Implements code read (fun x 𝓡 => P x (Universal.fused 𝓡.toSocket)) ⟨𝓢, none⟩ 𝓢' any copies

/-- The unitary implementation of the algorithm `P` for the inputs with `ok`; the input register has room for them. -/
@[expose] def implementation {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (P : ∀ x, Printed (Option (O x)))
    (ok : I → Prop) (copies : List Bool → Prop := ⊤) : Construction :=
  fun _ _ 𝓢 a' _ 𝓢' => (∀ x, ok x → (bitsOf x).length ≤ a') ∧
    implementing (fun x : Subtype ok => bitsOf x.1) (fun _ => Common.reading) (P ·.1) True copies 𝓢 𝓢'

end QL
