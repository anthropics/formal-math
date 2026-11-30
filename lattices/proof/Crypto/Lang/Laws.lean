/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Stmt
public meta import Crypto.Lang.Tactic
public import CryptoMeta.IndexBound
public import Crypto.Words.Word

/-! # Laws of the meaning of statements

`simp only [den]` runs a statement forward: each instruction is evaluated on the state its predecessor left. Loops
become `forM`, or `Fin.foldl` when their body has no effect. -/

namespace Crypto.Lang

open ITree

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {k : Kind} {n : ℕ}

attribute [den, side] Var.get Ref.get Ix.eval Idx.val Shape.size Kind.size numQubits Var.first Wires.first Path.offset
  Step.offset Args.map ReadArg.at PlaceArg.at WireArg.at Walk.at LoopArgs.at_r LoopArgs.at_w LoopArgs.at_q dir
  Nat.mul_one Nat.add_zero Nat.zero_add

attribute [den] Var.set Step.get Step.put Path.get Path.put Place.get Place.put Place.path_get Place.path_put
  Src.get WExp.eval Exp.eval Cond.eval Op.eval Args.val Args.put Args.window Shape.const Fin.eta
  ITree.bind_assoc ITree.map_bind ITree.bind_map ITree.map_map bind_done_comp ITree.map_id' Comp.rename_id
  forM_done forUntil_const Fin.rev_rev
  Shape.Iso.symm_hom Shape.Iso.symm_inv Shape.Iso.refl_hom Shape.Iso.refl_inv Shape.Iso.cast_hom Shape.Iso.cast_inv
  Shape.Iso.chunk_hom Shape.Iso.chunk_inv Shape.Iso.split_hom Shape.Iso.split_inv
  Shape.Iso.vec_hom Shape.Iso.vec_inv Shape.Iso.prod_hom Shape.Iso.prod_inv

attribute [side] Actuals.Apart Span.Apart Place.span Src.span Wires.span Place.var Place.sub Wires.var Wires.sub
  Var.ix Args.toList List.reduceOption_cons_of_some List.reduceOption_cons_of_none List.reduceOption_nil
  Ix.WF List.pairwise_cons List.Pairwise.nil List.forall_mem_cons List.not_mem_nil Option.mem_def Option.some.injEq
  forall_eq' Fin.val_rev and_true true_and implies_true false_implies IsEmpty.forall_iff

/-- Proves apartness of arguments, bounds on indices and sizes by linear arithmetic. -/
scoped macro "side_condition" : tactic => `(tactic| (intros; simp only [side, reduceCtorEq] <;> index_bound))

@[den] public theorem Shape.val_one {α : Type} : Shape.one.Val α = α := rfl

@[den] public theorem Shape.val_vec {α : Type} (s : Shape) : (Shape.vec n s).Val α = (Fin n → s.Val α) := rfl

@[den] public theorem Shape.val_prod {α : Type} (s t : Shape) : (s.prod t).Val α = (s.Val α × t.Val α) := rfl

/-! ## Statements

The laws about computations are not marked as definitional: the kernel would otherwise evaluate whole programs when it
checks a step. -/

namespace Stmt

variable (r : R.Val) (w : W.Val)

@[simp, den] public theorem den_skip : ⟦(skip : Stmt Θ R W Q)⟧ r w = .done w := (rfl)

@[simp, den] public theorem den_seq (s t : Stmt Θ R W Q) : ⟦seq s t⟧ r w = (⟦s⟧ r w).bind (⟦t⟧ r) := (rfl)

@[simp, den] public theorem den_set (p : Place R W W k) (e : Exp R W k) :
    ⟦(set p e : Stmt Θ R W Q)⟧ r w = .done (p.put r w w (e.eval r w)) := (rfl)

@[simp, den] public theorem den_ite (c : Cond R W) (s t : Stmt Θ R W Q) :
    ⟦ite c s t⟧ r w = if c.eval r w then ⟦s⟧ r w else ⟦t⟧ r w := (rfl)

@[simp, den] public theorem den_narrow {m k : ℕ} (z) (s : Stmt Θ (.idx k :: R) W Q) (t : Stmt Θ (.idx m :: R) W Q)
    (r w) : ⟦narrow z s t⟧ r w = if h : r.1.1 < k then ⟦s⟧ (⟨r.1.1, h⟩, r.2) w else ⟦t⟧ r w := (rfl)

@[simp, den] public theorem den_letR (e : Exp R W k) (s : Stmt Θ (k :: R) W Q) :
    ⟦letR e s⟧ r w = ⟦s⟧ (e.eval r w, r) w := (rfl)

@[simp, den] public theorem den_letW (e : Exp R W k) (s : Stmt Θ R (k :: W) Q) :
    ⟦letW e s⟧ r w = (⟦s⟧ r (e.eval r w, w)).map (·.2) := (rfl)

@[simp, den] public theorem den_invoke (σ : Actuals R W Q R' W' Q') (h) (s : Stmt Θ R' W' Q') :
    ⟦invoke σ h s⟧ r w = σ.run ⟦s⟧ r w w := (rfl)

@[simp, den] public theorem den_each (c : Sz R W n) (σ : LoopArgs R W Q n R' W' Q') (h) (s : Stmt Θ R' W' Q') :
    ⟦each c σ h s⟧ r w = forM (fun i w' => (σ.at i).run ⟦s⟧ r w w') w := (rfl)

@[simp, den] public theorem den_eachUntil (c : Sz R W n) (σ : LoopArgs R W Q n R' W' Q') (h) (s : Stmt Θ R' W' Q')
    (t : Cond R' W') : ⟦each c σ h s t⟧ r w = forUntil
      (fun i w' => t.eval ((σ.at i).r.val (Src.get r w w')) ((σ.at i).w.val (Place.get r w w')))
      (fun i w' => (σ.at i).run ⟦s⟧ r w w') w := (rfl)

@[simp, den] public theorem den_call {a b : ℕ} (o : Ω) (p : Place R W W (.data (.block a b)))
    (ha hb za zb) : ⟦(call o p ha hb za zb : Stmt Θ R W Q)⟧ r w =
      .ask (.call o) (bitsOfWords _ (p.get r w w).1) fun x =>
        .done (p.put r w w ((p.get r w w).1, wordsOfBits _ x)) := (rfl)

@[simp, den] public theorem den_gate (g : Gate) (q : Fin g.numQubits → Wires R W Q .one) (h) :
    ⟦(gate g q h : Stmt Θ R W Q)⟧ r w = .ask (.gate g) (fun j => (q j).first r w) fun _ => .done w := (rfl)

@[simp, den] public theorem den_gate₁ (g : Gate) (hg) (a : Wires R W Q .one) :
    ⟦(gate₁ g hg a : Stmt Θ R W Q)⟧ r w = .ask (.gate g) (fun _ => a.first r w) fun _ => .done w := rfl

@[simp, den] public theorem den_cnot (a b : Wires R W Q .one) (h) :
    ⟦(cnot a b h : Stmt Θ R W Q)⟧ r w = .ask (.gate .cnot) ![a.first r w, b.first r w] fun _ => .done w := by
  rw [cnot, den_gate]; congr; funext j; fin_cases j <;> rfl

@[simp, den] public theorem den_ccx (a b c : Wires R W Q .one) (h) : ⟦(ccx a b c h : Stmt Θ R W Q)⟧ r w =
    .ask (.gate .ccx) ![a.first r w, b.first r w, c.first r w] fun _ => .done w := by
  rw [ccx, den_gate]; congr; funext j; fin_cases j <;> rfl

@[simp, den] public theorem den_qcall {s : Shape} (o : Ξ) (q : Wires R W Q s) (h pos) :
    ⟦(qcall o q h pos : Stmt Θ R W Q)⟧ r w = .ask (.qcall o) (fun j => q.first r w + j) fun _ => .done w := (rfl)

@[simp, den] public theorem den_measure (p : Place R W W .word) (q : Wires R W Q .one) :
    ⟦(measure p q : Stmt Θ R W Q)⟧ r w =
      .ask .measure (q.first r w) fun b => .done (p.put r w w (bitW b)) := (rfl)

@[simp, den] public theorem den_fresh (s : Shape) (z pos h) (t : Stmt Θ R W (s :: Q)) :
    ⟦fresh s z pos h t⟧ r w = withFresh s.size (numQubits Q) (⟦t⟧ r w) := (rfl)

@[simp, den] public theorem den_prim (P : Prim Θ R W Q) : ⟦prim P⟧ r w = P.den.out r w := (rfl)

@[simp, den] public theorem den_seqs_cons (s : Stmt Θ R W Q) (l : List (Stmt Θ R W Q)) :
    ⟦seqs (s :: l)⟧ r w = (⟦s⟧ r w).bind (⟦seqs l⟧ r) := by
  cases l
  · exact (bind_done _).symm
  · rfl

/-- The copies of an unrolled loop mean a loop. -/
@[den] public theorem den_seqs_ofFn (f : Fin n → Stmt Θ R W Q) :
    ⟦seqs (List.ofFn f)⟧ r w = forM (fun i w => ⟦f i⟧ r w) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, den_seqs_cons, forM_succ]; exact congrArg _ (funext (ih · _))

end Stmt

/-! ## Truth values and conditions -/

section

open scoped Crypto.Lang.Parser.Attr

variable (r : R.Val) (w : W.Val)

@[den ↓] public theorem WExp.eval_eq (x y : WExp R W) :
    (op .eq x y).eval r w = bitW (x.eval r w == y.eval r w) := by
  simp [bitW, Op.eval]

@[den ↓] public theorem WExp.eval_ult (x y : WExp R W) :
    (op .ult x y).eval r w = bitW ((x.eval r w).ult (y.eval r w)) := by
  simp [bitW, Op.eval, BitVec.ult]

namespace Cond

@[den ↓] public theorem eval_zero (e : WExp R W) : (zero e).eval r w = true ↔ e.eval r w = 0 := decide_eq_true_iff

@[den ↓ high] public theorem eval_ult (x y : WExp R W) :
    (zero (.op .ult x y)).eval r w = true ↔ ¬x.eval r w < y.eval r w := by
  simp [Op.eval, BitVec.lt_def]

@[den ↓] public theorem eval_eq (x y : AnyNum R W) : (eq x y).eval r w = true ↔ x.e.eval r w = y.e.eval r w :=
  decide_eq_true_iff

@[den ↓] public theorem eval_lt (x y : AnyNum R W) : (lt x y).eval r w = true ↔ x.e.eval r w < y.e.eval r w :=
  decide_eq_true_iff

@[den ↓] public theorem eval_not (c : Cond R W) : (not c).eval r w = true ↔ ¬c.eval r w = true := by simp

end Cond

end

/-! ## Computations -/

attribute [simp, den] Erased.out_mk

@[simp, den] public theorem Actuals.run_eq (σ : Actuals R W Q R' W' Q') (d : R'.Val → W'.Val → Comp Θ W'.Val) (r w₀ w) :
    σ.run d r w₀ w = (Comp.place (σ.q.window r w₀) (numQubits Q') (numQubits Q)
      (d (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w)))).map fun x => σ.w.put r w₀ x w := (rfl)

section
variable {α : Type} (a : α)

attribute [den] done_bind ask_bind map_done map_ask

@[den] public theorem den_rename_done (ρ : ℕ → ℕ) : Comp.rename ρ (done a : Comp Θ α) = done a := (rfl)

end

public section

/-- After a computation that is stuck, evaluates the next statement on an unknown state. -/
dsimproc [simp, den] bindDen (ITree.bind _ (Stmt.den _ _)) := fun e => do
  let .app first k := e | return .continue
  unless k.isAppOfArity ``Stmt.den 8 do return .continue
  unless ← Lean.Meta.isConstructorApp k.appFn!.appArg! do return .continue
  return .visit (Lean.mkApp first (← Lean.Meta.etaExpand k))

end

attribute [den] Comp.placement_zero Comp.place_zero Comp.rename_call ite_done dite_done Comp.eval_done Comp.eval_call
  Comp.eval_bind Comp.eval_map Comp.eval_rename Option.bind_some Option.map_some

end Crypto.Lang
