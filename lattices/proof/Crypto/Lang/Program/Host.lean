/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Layout
public import Crypto.Lang.Compile
public import Crypto.Comp.Compose
public import Crypto.Machine.Host
import Crypto.Lang.Behaves
import Crypto.Util.ByRecursor
import Crypto.Lang.Tactic

/-! # Running a program and answering its oracle calls

A host runs its guest on an input, output and query area in memory. It answers a name by a statement, or hands one of
its own names on in its place. -/

namespace Crypto.Lang

open Asm ITree Crypto.Comp
open Prog (Store)

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {k b : ℕ}

/-- A size that needs no computation: a literal or a variable. -/
public inductive SizeArg (R : Ctx) : ℕ → Type where
  | lit (k : ℕ) : SizeArg R k
  | var {k : ℕ} (v : Var R (.nat k)) : SizeArg R k

eager_def
/-- As an operand. -/
@[expose] public def SizeArg.op (E : Env) : {k : ℕ} → SizeArg R k → AOp
  | k, lit _ => .lit k
  | _, var v => E.size v.ix

/-- The steps for pointing at an answer and for returning. -/
@[expose] public def Src.returnSteps (z : Src R W (.vec k)) (E : Env) (A : Bounds) : ℕ :=
  (z.ret E).cost (A.upTo z.demand.peak) z.demand.addend + 1

/-- How a classical name with queries of `a` bits and answers of `b` bits is bound. -/
public inductive Clause (Θ : QSig Ω Ξ) (R W : Ctx) (Q : List Shape) (a b : ℕ) : Type 1 where
  /-- the answer is found at `answer` after `action` -/
  | protected code (action : Stmt Θ R W Q) {n : ℕ} (answer : Src R W (.vec n)) (fits : words b ≤ n := by simp)
  /-- the name `o` of the host is handed on -/
  | protected same (o : Ω) (inW : a = Θ.inW o := by rfl) (outW : Θ.outW o = b := by rfl)

namespace Clause

variable {a : ℕ} (E : Env) (A : Bounds) (p : Prices Ω Ξ)

/-- The answer to `x` in the state `w`; an action starts in the state `asked`, which holds the query. -/
@[expose, simp] public noncomputable def den (r : R.Val) (x : BitVec a) (w asked : W.Val) :
    Clause Θ R W Q a b → Comp Θ (BitVec b × W.Val)
  | .code S z _ => (⟦S⟧ r asked).map fun w' => (bitsOfWords _ (z.get r w' w'), w')
  | .same o inW outW => .ask (.call o) (x.cast inW) fun y => .done (y.cast outW, w)

/-- The price of the calls that are made for an answer. -/
@[expose, simp] public def calls : Clause Θ R W Q a b → ℕ
  | .code S .. => S.calls p
  | .same o .. => p (.inl o)

/-- The stack needed. -/
@[expose, simp] public def stack : Clause Θ R W Q a b → ℕ
  | .code S .. => S.stack
  | .same .. => 0

/-- The binding in the text. -/
@[expose] public def binding : Clause Θ R W Q a b → Code Ω Ξ (.binding false)
  | .code S z _ => .code (.seq (S.code E) (z.ret E).code)
  | .same o .. => .same o

/-- What an answer costs the host. -/
@[expose, simp] public def price : Clause Θ R W Q a b → ℕ
  | .code S z _ => S.cost p E A + z.returnSteps E A
  | .same o .. => p (.inl o)

end Clause

/-- A host for guests over the names of `ar` that read `ℓ` words and return `m`; its classical answers may use the
wires `Q`. -/
public structure Host (ar : Arity Ω' Ξ') (Θ : QSig Ω Ξ) (R W : Ctx) (ℓ m : ℕ) (Q : List Shape := []) : Type 1 where
  {q : ℕ}
  /-- the guest's input -/
  input : Var W (.vec ℓ)
  /-- where its result is written -/
  output : Var W (.vec m)
  /-- where its queries are written -/
  query : Var W (.vec q)
  consecutive : output.ix = input.ix + 1 ∧ query.ix = output.ix + 1 := by exact ⟨rfl, rfl⟩
  inWords : SizeArg R ℓ := by size_arg
  outWords : SizeArg R m := by size_arg
  inLen : ∀ o, SizeArg R (ar.inLen o) := by size_arg
  outLen : ∀ o, SizeArg R (ar.outLen o) := by size_arg
  fits : ∀ o, words (ar.inLen o) ≤ q := by
    intro o; (first | (rcases o with _ | _ | _) | cases o) <;> index_bound
  call : ∀ o, Clause Θ R W Q (ar.inLen o) (ar.outLen o)
  /-- a coherent call is served on the qubits of its query and of its answer -/
  qcall : ∀ x, Stmt Θ R W [.block (ar.inLen (ar.emb x)) (ar.outLen (ar.emb x))] := fun _ => .skip

namespace Host

variable {ar : Arity Ω' Ξ'} {ℓ m : ℕ} (H : Host ar Θ R W ℓ m Q)

/-! ## Meaning -/

/-- The state with the query `x` written at the start of the query area. -/
@[expose] public def receive {a : ℕ} (x : BitVec a) (w : W.Val) : W.Val :=
  H.query.set w (splice 0 (H.query.get w) (wordsOfBits (words a) x))

/-- What the guest is answered. -/
@[expose, simps] public noncomputable def handler (r : R.Val) : Handler ar.qsig Θ W.Val where
  own := numQubits Q
  call o x w := (H.call o).den r x w (H.receive x w)
  qcall x w := place id (ar.blockWidth x) (ar.blockWidth x + numQubits Q) (⟦H.qcall x⟧ r w)

/-- The run of a guest that behaves as `t` on `k` qubits that are there. -/
@[expose] public noncomputable def denOn (k : ℕ) (t : List Word → Comp ar.qsig (Fin m → Word)) (r : R.Val)
    (w : W.Val) : Comp Θ W.Val :=
  (simulate (H.handler r) k (t (List.ofFn (H.input.get w))) w).map fun x => H.output.set x.2 x.1

/-- The run on `k` fresh qubits. -/
@[expose] public noncomputable def den (k : ℕ) (t : List Word → Comp ar.qsig (Fin m → Word)) (r : R.Val) (w : W.Val) :
    Comp Θ W.Val :=
  withQubits k (H.denOn k t r w)

/-- The price of the calls that answer a call. -/
@[expose] public def callPrice (p : Prices Ω Ξ) : Prices Ω' Ξ' :=
  Sum.elim (fun o => (H.call o).calls p) fun x => (H.qcall x).calls p

section
variable {r : R.Val} {w : W.Val} {t : List Word → Comp ar.qsig (Fin m → Word)}

public theorem den_zero : H.den 0 t r w = H.denOn 0 t r w := by simp [den, withQubits]

public theorem scoped_handler (r : R.Val) : (H.handler r).Scoped := by
  refine ⟨fun o x w => ?_, fun x w => Scoped.rename (isPlacement_placement (fun _ _ _ _ => id)
    fun _ h => Nat.lt_add_right _ h) (by simpa using (H.qcall x).isScoped r w), fun _ _ => rfl⟩
  rw [handler_call]
  cases H.call o
  exacts [scopedFrom_map.2 (Stmt.isScoped ..), fun _ => rfl]

public theorem callsLe_call (p : Prices Ω Ξ) (o x) : ((H.handler r).call o x w).CallsLe p (H.callPrice p (.inl o)) := by
  simp only [handler_call, callPrice, Sum.elim_inl]
  cases H.call o
  exacts [all_map.2 (Stmt.calls_le ..), .ask ⟨0⟩ fun _ => .done le_rfl]

public theorem callsLe_qcall (p : Prices Ω Ξ) (x) : ((H.handler r).qcall x w).CallsLe p (H.callPrice p (.inr x)) := by
  simpa [CallsLe, callPrice] using (H.qcall x).calls_le p r w

end

/-! ## Code and bounds -/

variable (E : Env) (A : Bounds) (p : Prices Ω Ξ)

/-- The environment of the coherent answers. -/
public abbrev qenv : Env := { E with Q := [.mem (.lit 0)] }

/-- The frame of a guest on `k` qubits with parameter `lv`. -/
public abbrev frame (k lv : AOp) : Frame := ⟨H.inWords.op E, H.outWords.op E, k, lv⟩

eager_def
/-- The widths, bindings and frame. -/
@[expose] public def site (k lv : AOp) : Asm.Site Ω Ξ Ω' Ξ' where
  wid o := ((H.inLen o).op E, (H.outLen o).op E)
  emb := ar.emb
  h o := (H.call o).binding E
  hq x := .code (.seq ((H.qcall x).code (qenv E)) (.atom (.aset 0 (.lit 0))))
  frame := H.frame E k lv

/-- The address of the input. -/
public abbrev base : AOp := (H.input.loc E.W).base

/-- The bindings hand on what the clauses hand on. -/
public theorem avoids_site (k lv : AOp) {n : Ω → Prop} (kept : ∀ o o' hi ho, H.call o = .same o' hi ho → ¬n o') :
    (∀ o, ((H.site E k lv).h o).Avoids (Q = []) n) ∧ ∀ x, ((H.site E k lv).hq x).HandsNone := by
  refine ⟨fun o => ?_, by simp [site, Stmt.handsNone_code]⟩
  simp only [site]
  cases e : H.call o
  exacts [⟨(Stmt.avoids_code ..).mono id le_top, by simp⟩, kept _ _ _ _ e]

/-- With a classical guest and without wires the code is classical. -/
public theorem classical_run [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (h : Q = []) (lv b : AOp)
    {G : Prog Ω' Ξ'} (cl : G.Classical) : ((H.site E (.lit 0) lv).run G b).Classical :=
  .host rfl cl fun o => ((H.avoids_site E _ lv fun _ _ _ _ _ => id).1 o).mono (fun _ => h) le_rfl

/-- The three areas are adjacent; `k`, `lv` hold the guest's qubit count and parameter. -/
public structure Ready (E : Env) (C : Store) (k lv : AOp) (k' lv' : ℕ) : Prop where
  output : (H.output.loc E.W).base.eval C.aregs = (H.base E).eval C.aregs + ℓ
  query : (H.query.loc E.W).base.eval C.aregs = (H.base E).eval C.aregs + ℓ + m
  qubits : k.eval C.aregs = k'
  param : lv.eval C.aregs = lv'

/-- What a call costs the host. -/
@[expose] public def price : Prices Ω' Ξ' :=
  Sum.elim (fun o => (H.call o).price E A p)
    fun x => (H.qcall x).cost p (qenv E) { A with wires := ar.blockWidth x } + 2

/-- What an answer costs beyond `c` is covered by the weight `v` of the calls made for it and by the fall of the
potential `φ`. Its steps may depend on the states in which it starts and ends. -/
@[expose] public def CoversCall {a : ℕ} (c : ℕ) (v : Prices Ω Ξ) (φ : W.Val → ℕ) : Clause Θ R W Q a b → Prop
  | .code S z _ => ∃ B, Realizes Q S.code ⟦S⟧ S.stack S.hosted B ∧ ∀ r (x : BitVec a) w es w',
      (⟦S⟧ r (H.receive x w)).Path es w' →
        B E A p r (H.receive x w) w' + z.returnSteps E A + φ w' ≤ φ w + c + Trace.weight (Eff.count v) es
  | .same o .. => p (.inl o) ≤ c + v (.inl o)

/-- The same for all answers. -/
public structure Covers (c : Prices Ω' Ξ') (v : Prices Ω Ξ := 0) (φ : W.Val → ℕ := 0) : Prop where
  call : ∀ o, H.CoversCall E A p (c (.inl o)) v φ (H.call o)
  qcall : ∀ x r w es w', (⟦H.qcall x⟧ r w).Path es w' →
    H.price E A p (.inr x) + φ w' ≤ φ w + c (.inr x) + Trace.weight (Eff.count v) es

/-- The stack needed. -/
@[expose] public def stack [Fintype Ω'] [Fintype Ξ'] : ℕ :=
  max (Finset.univ.sup fun o => (H.call o).stack) (Finset.univ.sup fun x => (H.qcall x).stack)

public theorem stack_call_le [Fintype Ω'] [Fintype Ξ'] (o) : (H.call o).stack ≤ H.stack :=
  le_max_of_le_left (Finset.le_sup (f := fun o => (H.call o).stack) (Finset.mem_univ o))

public theorem stack_qcall_le [Fintype Ω'] [Fintype Ξ'] (x) : (H.qcall x).stack ≤ H.stack :=
  le_max_of_le_right (Finset.le_sup (f := fun x => (H.qcall x).stack) (Finset.mem_univ x))

end Host

end Crypto.Lang
