/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Env
public import Crypto.Asm.Runs
public import Crypto.Comp.Behaves
public import Mathlib.Data.Erased
import Crypto.Util.ByRecursor
public import Crypto.Asm.Work

/-! # Statements and their meaning

`Stmt Θ R W Q` reads `R`, reads and writes `W`, acts on the wires `Q` and asks the oracles `Θ`. Its meaning is a
computation on the qubits of `Q`, numbered in order, that returns the new value of `W`. -/

namespace Crypto.Lang

open Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- From a store that represents `r`, `w`, the code behaves as `den r w` within the bounds. -/
@[expose] public def Realizes {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} (Q : List Shape) (code : Env → Code Ω Ξ)
    (den : R.Val → W.Val → Comp Θ W.Val) (stack : ℕ) (hosted : ℕ∞)
    (cost : Env → Bounds → Prices Ω Ξ → R.Val → W.Val → W.Val → ℕ) : Prop :=
  ∀ E A p wd C r w, E.Models C stack A wd Q r w →
    (code E).Runs Θ p ⟨E.writes C stack W, hosted⟩ wd C
      (Comp.place (window C Q E.Q) (numQubits Q) wd (den r w))
      fun w' C' n => W.Holds E.W C' w' ∧ n ≤ cost E A p r w w'

/-- Code given with its meaning, its bounds and the proof that it meets them. -/
public structure Prim (Θ : QSig Ω Ξ) (R W : Ctx) (Q : List Shape) : Type 1 where
  code : Env → Code Ω Ξ
  den : Erased (R.Val → W.Val → Comp Θ W.Val)
  cost : Env → Bounds → Prices Ω Ξ → ℕ
  calls : Prices Ω Ξ → ℕ
  stack : ℕ := 0
  hosted : ℕ∞ := 0
  /-- the qubits it adds to those in scope -/
  ancillas : ℕ := 0
  realizes : Realizes Q code den.out stack hosted fun E A p _ _ _ => cost E A p
  behaves : ∀ r w, (den.out r w).Behaves (numQubits Q) (Q = []) calls ancillas
  avoids : ∀ E, (code E).Avoids (Q = []) ⊤ := by intro; simp
  /-- a count of elementary operations, for asymptotic bounds -/
  work : Work ℕ∞ := ⊤
  /-- a bound on the naturals it handles -/
  peak : ℕ := 0
  cost_le : ∀ E A p T, E.Q.length = Q.length → A.Within T stack ancillas → peak ≤ T →
    cost E A p ≤ work.steps T + calls p := by simp [Work.steps]

/-- Statements. -/
public inductive Stmt (Θ : QSig Ω Ξ) : Ctx → Ctx → List Shape → Type 1 where
  | skip {R W Q} : Stmt Θ R W Q
  | seq {R W Q} (s t : Stmt Θ R W Q) : Stmt Θ R W Q
  | set {R W Q k} (p : Place R W W k) (e : Exp R W k) : Stmt Θ R W Q
  | ite {R W Q} (c : Cond R W) (s t : Stmt Θ R W Q) : Stmt Θ R W Q
  /-- `s` on the first variable as an index below `k` if it is one, else `t` -/
  | narrow {R W Q m k} (z : Sz (.idx m :: R) W k) (s : Stmt Θ (.idx k :: R) W Q) (t : Stmt Θ (.idx m :: R) W Q) :
      Stmt Θ (.idx m :: R) W Q
  /-- a read-only local variable -/
  | letR {R W Q k} (e : Exp R W k) (s : Stmt Θ (k :: R) W Q) : Stmt Θ R W Q
  /-- a writable local variable -/
  | letW {R W Q k} (e : Exp R W k) (s : Stmt Θ R (k :: W) Q) : Stmt Θ R W Q
  /-- a procedure call, by reference -/
  | invoke {R W Q R' W' Q'} (σ : Actuals R W Q R' W' Q') (h : ∀ r w, σ.Apart r w) (s : Stmt Θ R' W' Q') :
      Stmt Θ R W Q
  /-- `n` rounds, each a call, or those before the first of whose arguments `stop` holds; the indices in the arguments
  are evaluated before the loop -/
  | each {R W Q R' W' Q' n} (count : Sz R W n) (σ : LoopArgs R W Q n R' W' Q') (h : ∀ r w i, (σ.at i).Apart r w)
      (s : Stmt Θ R' W' Q') (stop : Option (Cond R' W') := none) : Stmt Θ R W Q
  /-- ask `o` the first component; the answer replaces the second; no code computes `za`, `zb` -/
  | call {R W Q a b} (o : Ω) (p : Place R W W (.data (.block a b)))
      (ha : a = words (Θ.inW o) := by rfl) (hb : b = words (Θ.outW o) := by rfl)
      (za : Sz R W (Θ.inW o) := by exact .lit _) (zb : Sz R W (Θ.outW o) := by exact .lit _) : Stmt Θ R W Q
  | gate {R W Q} (g : Gate) (q : Fin g.numQubits → Wires R W Q .one)
      (h : ∀ r w, Function.Injective fun j => (q j).first r w) : Stmt Θ R W Q
  /-- ask `o` in superposition on the wires `x ‖ y` -/
  | qcall {R W Q s} (o : Ξ) (q : Wires R W Q s) (h : s.size = Θ.block o) (pos : 0 < s.size) : Stmt Θ R W Q
  | measure {R W Q} (p : Place R W W .word) (q : Wires R W Q .one) : Stmt Θ R W Q
  /-- new wires in state zero, discarded afterward; not where no variable holds wires -/
  | fresh {R W Q} (s : Shape) (z : Sz R W s.size) (pos : 0 < s.size) (h : Q ≠ []) (t : Stmt Θ R W (s :: Q)) :
      Stmt Θ R W Q
  | prim {R W Q} (P : Prim Θ R W Q) : Stmt Θ R W Q

variable {R W R' W' : Ctx} {Q Q' : List Shape}

/-- The call of `d` in state `w`, the indices in the arguments being evaluated at `w₀`. -/
@[expose] public def Actuals.run (σ : Actuals R W Q R' W' Q') (d : R'.Val → W'.Val → Comp Θ W'.Val) (r : R.Val)
    (w₀ w : W.Val) : Comp Θ W.Val :=
  (Comp.place (σ.q.window r w₀) (numQubits Q') (numQubits Q)
    (d (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w)))).map fun x => σ.w.put r w₀ x w

/-- The callee's condition `c` holds of the arguments in state `w`. -/
public abbrev Actuals.test (σ : Actuals R W Q R' W' Q') (c : Cond R' W') (r : R.Val) (w₀ w : W.Val) : Prop :=
  c.eval (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w))

export Comp (withFresh)

namespace Stmt

/-- The first variable is below `z`. -/
@[expose] public def belowCond {m k : ℕ} (z : Sz (.idx m :: R) W k) : Cond (.idx m :: R) W :=
  .lt ⟨.idx (.r .z), fun _ _ => ⟨trivial, trivial⟩⟩ ⟨z.e, fun r w => ⟨(z.ok r w).1, trivial⟩⟩

by_recursor
/-- The meaning. -/
@[expose] public noncomputable def den : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → R.Val → W.Val → Comp Θ W.Val
  | _, _, _, skip, _, w => .done w
  | _, _, _, seq s t, r, w => (s.den r w).bind (t.den r)
  | _, _, _, set p e, r, w => .done (p.put r w w (e.eval r w))
  | _, _, _, ite c s t, r, w => if c.eval r w then s.den r w else t.den r w
  | _, _, _, narrow (k := k) _ s t, r, w => if h : r.1.1 < k then s.den (⟨r.1.1, h⟩, r.2) w else t.den r w
  | _, _, _, letR e s, r, w => s.den (e.eval r w, r) w
  | _, _, _, letW e s, r, w => (s.den r (e.eval r w, w)).map (·.2)
  | _, _, _, invoke σ _ s, r, w => σ.run s.den r w w
  | _, _, _, each _ σ _ s stop, r, w =>
    stop.elim forM (fun c => forUntil fun i => (σ.at i).test c r w) (fun i => (σ.at i).run s.den r w) w
  | _, _, _, call o p .., r, w => .ask (.call o) (bitsOfWords _ (p.get r w w).1) fun a =>
      .done (p.put r w w ((p.get r w w).1, wordsOfBits _ a))
  | _, _, _, gate g q _, r, w => .ask (.gate g) (fun j => (q j).first r w) fun _ => .done w
  | _, _, _, qcall o q _ _, r, w => .ask (.qcall o) (fun j => q.first r w + j) fun _ => .done w
  | _, _, _, measure p q, r, w => .ask .measure (q.first r w) fun b => .done (p.put r w w (bitW b))
  | _, _, Q, fresh s _ _ _ t, r, w => withFresh s.size (numQubits Q) (t.den r w)
  | _, _, _, prim P, r, w => P.den.out r w
termination_by structural _ _ _ s => s

by_recursor
/-- A bound on the sum of the prices `p` of the oracle calls of a run. -/
@[expose] public def calls (p : Prices Ω Ξ) : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → ℕ
  | _, _, _, seq s t => s.calls p + t.calls p
  | _, _, _, ite _ s t | _, _, _, narrow _ s t => max (s.calls p) (t.calls p)
  | _, _, _, letR _ s | _, _, _, letW _ s | _, _, _, invoke _ _ s | _, _, _, fresh _ _ _ _ s => s.calls p
  | _, _, _, each (n := n) _ _ _ s _ => n * s.calls p
  | _, _, _, call o .. => p (.inl o)
  | _, _, _, qcall o .. => p (.inr o)
  | _, _, _, prim P => P.calls p
  | _, _, _, skip | _, _, _, set .. | _, _, _, gate .. | _, _, _, measure .. => 0
termination_by structural _ _ _ s => s

by_recursor
/-- The number of qubits it adds to those in scope. -/
@[expose] public def ancillas : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → ℕ
  | _, _, _, skip | _, _, _, set .. | _, _, _, call .. | _, _, _, gate .. | _, _, _, qcall .. | _, _, _, measure .. => 0
  | _, _, _, seq s t | _, _, _, ite _ s t | _, _, _, narrow _ s t => max s.ancillas t.ancillas
  | _, _, _, letR _ s | _, _, _, letW _ s | _, _, _, invoke _ _ s | _, _, _, each _ _ _ s _ => s.ancillas
  | _, _, _, fresh s _ _ _ t => s.size + t.ancillas
  | _, _, _, prim P => P.ancillas
termination_by structural _ _ _ s => s

/-- The statements in order. -/
@[expose] public def seqs : List (Stmt Θ R W Q) → Stmt Θ R W Q
  | [] => skip
  | [s] => s
  | s :: l => seq s (seqs l)

/-- A gate on one qubit. -/
@[expose] public def gate₁ (g : Gate) (hg : g.numQubits = 1) (a : Wires R W Q .one) : Stmt Θ R W Q :=
  gate g (fun _ => a) fun _ _ i j _ => Fin.ext (by omega)

/-- `b := b ⊕ a` -/
@[expose] public def cnot (a b : Wires R W Q .one) (h : ∀ r w, [a.span r w, b.span r w].Pairwise Span.Apart) :
    Stmt Θ R W Q :=
  gate .cnot ![a, b] fun r w => Wires.injective_of_apart (h r w)

/-- `c := c ⊕ a b` -/
@[expose] public def ccx (a b c : Wires R W Q .one)
    (h : ∀ r w, [a.span r w, b.span r w, c.span r w].Pairwise Span.Apart) : Stmt Θ R W Q :=
  gate .ccx ![a, b, c] fun r w => Wires.injective_of_apart (h r w)

end Stmt

@[inherit_doc] scoped notation:max (priority := high) "⟦" s "⟧" => Stmt.den s

end Crypto.Lang
