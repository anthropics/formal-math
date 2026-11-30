/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basis
public import Crypto.Lang.Stmt
public meta import Crypto.Lang.Tactic
import Crypto.Util.ByRecursor

/-! # Circuits

`Circ Θ R Q` acts on the wires `Q`, may read the classical variables `R` and may ask the coherent oracles of `Θ`.
Circuits are the statements without writable variables, measurements and classical calls (`toStmt`). A
circuit has a syntactic adjoint (`adj`) and, if it has no Hadamard or phase gate, permutes the basis states (`perm`). -/

/-- The action of a classical gate on the bits `a`. -/
@[expose] public def Crypto.Gate.perm {A : Type} : (g : Gate) → (Fin g.numQubits → Lens A Bool) → A → A
  | .x, a, q => (a 0).put q (!(a 0).get q)
  | .cnot, a, q => (a 1).put q ((a 1).get q ^^ (a 0).get q)
  | .ccx, a, q => (a 2).put q ((a 2).get q ^^ ((a 0).get q && (a 1).get q))
  | _, _, q => q

namespace Crypto.Lang

variable {Ω Ξ : Type}

/-- Circuits. -/
public inductive Circ (Θ : QSig Ω Ξ) : Ctx → List Shape → Type 1 where
  | skip {R Q} : Circ Θ R Q
  | seq {R Q} (C D : Circ Θ R Q) : Circ Θ R Q
  | gate {R Q} (g : Gate) (q : Fin g.numQubits → Wires R [] Q .one)
      (inj : ∀ r w, Function.Injective fun j => (q j).first r w) : Circ Θ R Q
  | qcall {R Q s} (o : Ξ) (q : Wires R [] Q s) (size : s.size = Θ.block o) (pos : 0 < s.size) : Circ Θ R Q
  | ite {R Q} (c : Cond R []) (C D : Circ Θ R Q) : Circ Θ R Q
  | letR {R Q k} (e : Exp R [] k) (C : Circ Θ (k :: R) Q) : Circ Θ R Q
  | invoke {R Q R' Q'} (σ : Actuals R [] Q R' [] Q') (apart : ∀ r w, σ.Apart r w) (C : Circ Θ R' Q') : Circ Θ R Q
  | each {R Q R' Q' n} (count : Sz R [] n) (σ : LoopArgs R [] Q n R' [] Q') (apart : ∀ r w i, (σ.at i).Apart r w)
      (C : Circ Θ R' Q') : Circ Θ R Q
  /-- ancillas: new wires in state zero, which `C` must restore (`Clean`) -/
  | anc {R Q} (s : Shape) (z : Sz R [] s.size) (pos : 0 < s.size) (ne : Q ≠ []) (C : Circ Θ R (s :: Q)) :
      Circ Θ R Q

variable {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {n : ℕ}

/-! ## Loops run backward -/

/-- The entries are visited in the opposite order. -/
@[expose] public def Walk.rev {k₀ : Kind} : {k : Kind} → Walk R W n k₀ k → Walk R W n k₀ k
  | _, fix p => fix p
  | _, cur up p z => cur (!up) p z

by_recursor
@[inherit_doc Walk.rev, expose] public def ReadArg.rev : {k : Kind} → ReadArg R W n k → ReadArg R W n k
  | _, fix p => fix p
  | _, inR a => inR ⟨a.v, a.walk.rev⟩
  | _, inW a => inW ⟨a.v, a.walk.rev⟩
  | _, index up small fits => index (!up) small fits

/-- The arguments of the loop with its rounds in the opposite order. -/
@[expose] public def LoopArgs.rev (σ : LoopArgs R W Q n R' W' Q') : LoopArgs R W Q n R' W' Q' :=
  ⟨σ.r.map ReadArg.rev, σ.w.map fun a => ⟨a.v, a.walk.rev⟩, σ.q.map fun a => ⟨a.v, a.walk.rev⟩⟩

theorem dir_not (up : Bool) (i : Fin n) : dir (!up) i = dir up i.rev := by cases up <;> simp

theorem Walk.rev_at {k₀ k : Kind} (a : Walk R W n k₀ k) (i : Fin n) : a.rev.at i = a.at i.rev := by
  cases a <;> simp only [rev, Walk.at, Stride.at, dir_not]

@[simp] public theorem LoopArgs.rev_at (σ : LoopArgs R W Q n R' W' Q') (i : Fin n) : σ.rev.at i = σ.at i.rev := by
  unfold LoopArgs.at rev
  congr 1 <;> refine Args.map_map _ fun _ a => ?_
  · rcases a with _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ <;> simp only [ReadArg.rev, ReadArg.at, PlaceArg.at, Walk.rev_at, dir_not]
  all_goals cases a; simp only [PlaceArg.at, WireArg.at, Walk.rev_at]

/-! ## Embedding and adjoint -/

/-- The values of the read arguments of a call from a circuit. -/
public abbrev Actuals.read (σ : Actuals R [] Q R' [] Q') (r : R.Val) : R'.Val := σ.r.val (Src.get r .nil .nil)

attribute [den] Actuals.read Function.update_eq_self

/-- Circuits without oracles. -/
public abbrev Circ₀ : Ctx → List Shape → Type 1 := Circ noOracle

/-- The call of `f` on a basis state. -/
@[expose, simp, den] public def Actuals.perm (σ : Actuals R [] Q R' [] Q') (f : R'.Val → Basis Q' → Basis Q')
    (r : R.Val) (q : Basis Q) : Basis Q :=
  σ.q.putBits r .nil q (f (σ.read r) (σ.q.getBits r .nil q))

namespace Circ

/-- The circuits in order. -/
@[expose] public def seqs : List (Circ Θ R Q) → Circ Θ R Q
  | [] => skip
  | [C] => C
  | C :: l => seq C (seqs l)

by_recursor
/-- The circuit as a statement. -/
@[expose] public def toStmt : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → Stmt Θ R [] Q
  | _, _, skip => .skip
  | _, _, seq C D => .seq C.toStmt D.toStmt
  | _, _, gate g q h => .gate g q h
  | _, _, qcall o q h pos => .qcall o q h pos
  | _, _, ite c C D => .ite c C.toStmt D.toStmt
  | _, _, letR e C => .letR e C.toStmt
  | _, _, invoke σ a C => .invoke σ a C.toStmt
  | _, _, each c σ a C => .each c σ a C.toStmt
  | _, _, anc s z pos ne C => .fresh s z pos ne C.toStmt
termination_by structural _ _ C => C

/-- A gate on one qubit. -/
@[expose] public def gate₁ (g : Gate) (hg : g.numQubits = 1) (a : Wires R [] Q .one) : Circ Θ R Q :=
  gate g (fun _ => a) fun _ _ i j _ => Fin.ext (by omega)

/-- `a := ¬a` -/
public abbrev x (a : Wires R [] Q .one) : Circ Θ R Q := gate₁ .x rfl a

/-- `|1⟩ ↦ exp (2πi k / 8) |1⟩` -/
@[expose] public def phase (k : ℕ) (a : Wires R [] Q .one) : Circ Θ R Q :=
  seqs (.replicate (k / 2) (gate₁ .s rfl a) ++ .replicate (k % 2) (gate₁ .t rfl a))

/-- `b := b ⊕ a` -/
@[expose] public def cnot (a b : Wires R [] Q .one) (h : ∀ r w, [a.span r w, b.span r w].Pairwise Span.Apart) :
    Circ Θ R Q :=
  gate .cnot ![a, b] fun r w => Wires.injective_of_apart (h r w)

/-- `c := c ⊕ a b` -/
@[expose] public def ccx (a b c : Wires R [] Q .one)
    (h : ∀ r w, [a.span r w, b.span r w, c.span r w].Pairwise Span.Apart) : Circ Θ R Q :=
  gate .ccx ![a, b, c] fun r w => Wires.injective_of_apart (h r w)

/-- The inverse of a gate. -/
@[expose] public def adjGate : (g : Gate) → (q : Fin g.numQubits → Wires R [] Q .one) →
    (∀ r w, Function.Injective fun j => (q j).first r w) → Circ Θ R Q
  | .s, q, _ => phase 6 (q 0)
  | .t, q, _ => phase 7 (q 0)
  | .x, q, h => gate .x q h
  | .h, q, h => gate .h q h
  | .cnot, q, h => gate .cnot q h
  | .ccx, q, h => gate .ccx q h

by_recursor
/-- The adjoint: the inverse gates in the opposite order. -/
@[expose] public def adj : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → Circ Θ R Q
  | _, _, seq C D => seq D.adj C.adj
  | _, _, gate g q h => adjGate g q h
  | _, _, ite c C D => ite c C.adj D.adj
  | _, _, letR e C => letR e C.adj
  | _, _, invoke σ a C => invoke σ a C.adj
  | _, _, each c σ a C => each c σ.rev (fun r w i => σ.rev_at i ▸ a r w i.rev) C.adj
  | _, _, anc s z pos ne C => anc s z pos ne C.adj
  | _, _, skip => skip
  | _, _, qcall o q h pos => qcall o q h pos
termination_by structural _ _ C => C

/-- `C`, then `D`, then the adjoint of `C`. -/
@[expose] public def conj (C D : Circ Θ R Q) : Circ Θ R Q := seq C (seq D C.adj)

by_recursor
/-- No Hadamard or phase gate, and no ancillas unless they are allowed. -/
@[expose, simp] public def permutes : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → (ancillas : Bool := true) → Bool
  | _, _, gate g .., _ => g = .x || g = .cnot || g = .ccx
  | _, _, seq C D, a | _, _, ite _ C D, a => C.permutes a && D.permutes a
  | _, _, letR _ C, a | _, _, invoke _ _ C, a | _, _, each _ _ _ C, a => C.permutes a
  | _, _, anc _ _ _ _ C, a => a && C.permutes a
  | _, _, skip, _ | _, _, qcall .., _ => true
termination_by structural _ _ C => C

/-- Classical and without ancillas. -/
@[simp] public abbrev plain (C : Circ Θ R Q) : Bool := C.permutes false

@[simp] public theorem permutes_adj (C : Circ Θ R Q) (a : Bool) : C.adj.permutes a = C.permutes a := by
  induction C with
  | gate g => cases g <;> rfl
  | _ => simp [adj, Bool.and_comm, *]

@[simp] public theorem plain_seqs (l : List (Circ Θ R Q)) : (seqs l).plain = l.all plain := by
  induction l with
  | nil => rfl
  | cons C l ih => cases l; exacts [by simp [seqs], congrArg (C.plain && ·) ih]

public theorem permutes_of_plain {C : Circ Θ R Q} (h : C.plain) : C.permutes := by
  induction C <;> simp_all

@[simp] public theorem calls_adj (C : Circ Θ R Q) (p : Prices Ω Ξ) : C.adj.toStmt.calls p = C.toStmt.calls p := by
  induction C with
  | gate g => cases g <;> rfl
  | _ => simp [adj, toStmt, Stmt.calls, Nat.add_comm, *]

/-! ## The action on basis states -/

variable (F : Θ.QOracle)

by_recursor
/-- The image of a basis state, the oracles being `F`; Hadamard and phase gates are skipped. -/
@[expose] public def perm : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → R.Val → Basis Q → Basis Q
  | _, _, skip, _, q => q
  | _, _, seq C D, r, q => D.perm r (C.perm r q)
  | _, _, gate g a _, r, q => g.perm (fun j => (a j).lens r ()) q
  | _, _, qcall (s := s) o a _ _, r, q => a.put r .nil q (s.query (F o) (a.get r .nil q))
  | _, _, ite c C D, r, q => if c.eval r .nil then C.perm r q else D.perm r q
  | _, _, letR e C, r, q => C.perm (e.eval r .nil, r) q
  | _, _, invoke σ _ C, r, q => σ.perm C.perm r q
  | _, _, each (n := n) _ σ _ C, r, q => Fin.foldl n (fun q i => (σ.at i).perm C.perm r q) q
  | _, _, anc s _ _ _ C, r, q => (C.perm r (s.zero, q)).2
termination_by structural _ _ C => C

section
variable (r : R.Val) (q : Basis Q) (C D : Circ Θ R Q) (a b c : Wires R [] Q .one)

@[simp, den] public theorem perm_skip : skip.perm F r q = q := rfl
@[simp, den] public theorem perm_seq : (seq C D).perm F r q = D.perm F r (C.perm F r q) := rfl
@[simp, den] public theorem perm_x : (x a).perm F r q = a.put r .nil q (!a.get r .nil q) := rfl
@[simp, den] public theorem perm_cnot (h) :
    (cnot a b h).perm F r q = b.put r .nil q (b.get r .nil q ^^ a.get r .nil q) := rfl
@[simp, den] public theorem perm_ccx (h) : (ccx a b c h).perm F r q =
    c.put r .nil q (c.get r .nil q ^^ (a.get r .nil q && b.get r .nil q)) := rfl
@[simp, den] public theorem perm_qcall {s} (o) (a : Wires R [] Q s) (h pos) : (qcall o a h pos).perm F r q =
    a.put r .nil q (s.query (F o) (a.get r .nil q)) := rfl
@[simp, den] public theorem perm_ite (c : Cond R []) :
    (ite c C D).perm F r q = if c.eval r .nil then C.perm F r q else D.perm F r q := rfl
@[simp, den] public theorem perm_letR {k : Kind} (e : Exp R [] k) (C : Circ Θ (k :: R) Q) :
    (letR e C).perm F r q = C.perm F (e.eval r .nil, r) q := rfl
@[simp, den] public theorem perm_invoke (σ : Actuals R [] Q R' [] Q') (a) (C : Circ Θ R' Q') :
    (invoke σ a C).perm F r q = σ.perm (C.perm F) r q := rfl
@[simp, den] public theorem perm_each (c : Sz R [] n) (σ : LoopArgs R [] Q n R' [] Q') (a) (C : Circ Θ R' Q') :
    (each c σ a C).perm F r q = Fin.foldl n (fun q i => (σ.at i).perm (C.perm F) r q) q := rfl
@[simp, den] public theorem perm_anc (s z pos ne) (C : Circ Θ R (s :: Q)) :
    (anc s z pos ne C).perm F r q = (C.perm F r (s.zero, q)).2 := rfl
@[simp, den] public theorem perm_seqs_nil : (seqs []).perm F r q = q := rfl
@[simp, den] public theorem perm_seqs_cons (l : List (Circ Θ R Q)) :
    (seqs (C :: l)).perm F r q = (seqs l).perm F r (C.perm F r q) := by cases l <;> rfl

end

/-! ## Circuits without oracles -/

by_recursor
/-- A circuit without oracles as a circuit over `Θ`. -/
@[expose] public def lift : {R : Ctx} → {Q : List Shape} → Circ₀ R Q → Circ Θ R Q
  | _, _, skip => skip
  | _, _, seq C D => seq C.lift D.lift
  | _, _, gate g q h => gate g q h
  | _, _, qcall o .. => o.elim
  | _, _, ite c C D => ite c C.lift D.lift
  | _, _, letR e C => letR e C.lift
  | _, _, invoke σ a C => invoke σ a C.lift
  | _, _, each c σ a C => each c σ a C.lift
  | _, _, anc s z pos ne C => anc s z pos ne C.lift
termination_by structural _ _ C => C

variable (C : Circ₀ R Q)

public theorem perm_lift (F₀) : C.lift.perm F = C.perm F₀ := by
  induction C with
  | qcall o => exact o.elim
  | _ => funext r q; simp [lift, perm, *]

@[simp] public theorem plain_lift : (C.lift (Θ := Θ)).plain = C.plain := by
  induction C with
  | qcall o => exact o.elim
  | _ => simp [lift, *]

end Circ

end Crypto.Lang
