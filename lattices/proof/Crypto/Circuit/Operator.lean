/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basic
import Crypto.Quantum.Gate
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Crypto.Util.ByRecursor

/-! # The operator of a circuit

`C.op F r` acts on the amplitudes of the basis states of the wires. It is unitary when the ancillas are restored
(`Clean`), its adjoint is the operator of `C.adj`, and without Hadamard and phase gates it permutes the basis. -/

namespace Crypto

open Matrix Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R R' W : Ctx} {Q Q' : List Shape} {n : ℕ}

namespace Lang

/-- Operators on the wires `Q`. -/
public abbrev Operator (Q : List Shape) : Type := Matrix (Basis Q) (Basis Q) ℂ

/-- The primitive eighth root of unity `exp (2πi / 8)`. -/
@[expose] public noncomputable def ω₈ : ℂ := ⟨√2 / 2, √2 / 2⟩

@[simp] public theorem ω₈_sq : ω₈ ^ 2 = Complex.I := by
  have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  apply Complex.ext <;> simp [ω₈, sq]
  linarith

@[simp] public theorem ω₈_pow_four : ω₈ ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul]; simp

theorem star_ω₈_mul : star ω₈ * ω₈ = 1 := by
  have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  apply Complex.ext <;> simp [ω₈]
  all_goals linarith

/-- The phase `c` on `|1⟩`. -/
@[expose] public def phaseOp (c : ℂ) : Operator [.one] := diagonal fun u => bif u.1 then c else 1

@[simp] public theorem phaseOp_conjTranspose (c : ℂ) : (phaseOp c)ᴴ = phaseOp (star c) := by
  simp only [phaseOp, diagonal_conjTranspose]; congr 1; ext ⟨_ | _, _⟩ <;> simp

end Lang

/-- The wires of a gate. -/
@[expose, reducible] public def Gate.wires : Gate → List Shape
  | .cnot => [.one, .one]
  | .ccx => [.one, .one, .one]
  | .x | .h | .s | .t => [.one]

/-- The operator of a gate on its wires. -/
@[expose] public noncomputable def Gate.op : (g : Gate) → Operator g.wires
  | .x => funMatrix fun q => (!q.1, ())
  | .cnot => funMatrix fun q => (q.1, q.2.1 ^^ q.1, ())
  | .ccx => funMatrix fun q => (q.1, q.2.1, q.2.2.1 ^^ (q.1 && q.2.1), ())
  | .h => .of fun u v => if u.1 && v.1 then -(√2 : ℂ)⁻¹ else (√2 : ℂ)⁻¹
  | .s => phaseOp .I
  | .t => phaseOp ω₈

/-- The operands of a gate as an argument list. -/
@[expose] public def Gate.args : (g : Gate) → (Fin g.numQubits → Wires R W Q .one) → Args (Wires R W Q) g.wires
  | .cnot, q => .cons (q 0) (.cons (q 1) .nil)
  | .ccx, q => .cons (q 0) (.cons (q 1) (.cons (q 2) .nil))
  | .x, q | .h, q | .s, q | .t, q => .cons (q 0) .nil

public theorem Gate.distinct_args {g : Gate} {q : Fin g.numQubits → Wires R W Q .one} {r w}
    (h : Function.Injective fun j => (q j).first r w) : (g.args q).Distinct r w := by
  cases g <;> simp [Gate.args, Args.Distinct, -Span.Apart, Wires.apart_iff, Function.Injective,
    Fin.forall_fin_succ] at h ⊢ <;> omega

namespace Lang

theorem gate_conjTranspose {g : Gate} (hs : g ≠ .s) (ht : g ≠ .t) : g.opᴴ = g.op := by
  have inv {Q} {f : Basis Q → Basis Q} (h : f.Involutive) : (funMatrix f)ᴴ = funMatrix f := funMatrix_conjTranspose h h
  cases g
  case s | t => contradiction
  case h => ext u v; simp [Gate.op, apply_ite star, and_comm]
  all_goals exact inv fun _ => by simp only [Bool.not_not, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]; rfl

/-- The operator on bit strings. -/
@[expose] public def Operator.toBits (U : Operator Q) : Matrix (BitVec (numQubits Q)) (BitVec (numQubits Q)) ℂ :=
  U.submatrix (Basis.equiv Q) (Basis.equiv Q)

namespace Operator

@[simp] public theorem toBits_one : toBits (1 : Operator Q) = 1 := submatrix_one_equiv _

@[simp] public theorem toBits_mul (U V : Operator Q) : toBits (U * V) = toBits U * toBits V :=
  (submatrix_mul_equiv ..).symm

public theorem toBits_mulVec (U : Operator Q) (ψ : Basis Q → ℂ) :
    toBits U *ᵥ (ψ ∘ Basis.equiv Q) = (U *ᵥ ψ) ∘ Basis.equiv Q := by
  rw [toBits, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

public theorem toBits_funMatrix {π : Basis Q → Basis Q} {f : BitVec (numQubits Q) → BitVec (numQubits Q)}
    (h : ∀ x, Basis.equiv Q (f x) = π (Basis.equiv Q x)) : toBits (funMatrix π) = funMatrix f := by
  ext; simp [toBits, funMatrix_apply, ← h]

/-- The operator of a gate is the machine's matrix. -/
public theorem toBits_gate (g : Gate) : toBits g.op ≍ g.mat := by
  cases g <;> refine heq_of_eq (Matrix.ext fun x y => ?_)
  case h | s | t =>
    rcases x.eq_zero_or_eq_one with rfl | rfl <;> rcases y.eq_zero_or_eq_one with rfl | rfl <;>
      simp [toBits, Basis.equiv, Gate.mat, Gate.op, phaseOp, Basis.cons_eq_iff, ω₈]
  all_goals
    rw [Gate.op, toBits_funMatrix]
    · rfl
    · decide

end Operator

theorem gate_unitary (g : Gate) : g.opᴴ * g.op = 1 := by
  have unitary : g.op.toBitsᴴ * g.op.toBits = 1 := by
    have mat := Operator.toBits_gate g
    cases g <;> exact eq_of_heq mat ▸ gate_mat_unitary _
  rw [Operator.toBits, conjTranspose_submatrix, submatrix_mul_equiv] at unitary
  simpa using congrArg (submatrix · (Basis.equiv _).symm (Basis.equiv _).symm) unitary

/-- The call of the operators `U`. -/
@[expose] public def Actuals.op (σ : Actuals R [] Q R' [] Q') (r : R.Val) (h : σ.Apart r ())
    (U : R'.Val → Operator Q') : Operator Q :=
  (Args.Distinct.lens h.2.1).lift (U (σ.read r))

/-- New wires in state zero. -/
public abbrev Shape.alloc (s : Shape) (Q : List Shape) : Matrix (Basis (s :: Q)) (Basis Q) ℂ :=
  funMatrix fun q => (s.zero, q)

theorem Shape.alloc_isometry (s : Shape) : (s.alloc Q)ᴴ * s.alloc Q = 1 :=
  funMatrix_isometry (Prod.mk_right_injective _)

namespace Circ

variable (F : Θ.QOracle)

/-- The operator, the oracles being `F`; for `anc`, the block `⟨0|C|0⟩`. -/
@[expose] public noncomputable def op : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → R.Val → Operator Q
  | _, _, skip, _ => 1
  | _, _, seq C D, r => D.op r * C.op r
  | _, _, gate g _ h, r => (Gate.distinct_args (h r ())).lens.lift g.op
  | _, _, qcall o q h pos, r => funMatrix ((qcall o q h pos).perm F r)
  | _, _, ite c C D, r => if c.eval r .nil then C.op r else D.op r
  | _, _, letR e C, r => C.op (e.eval r .nil, r)
  | _, _, invoke σ a C, r => σ.op r (a r ()) C.op
  | _, _, each _ σ a C, r => prodRev fun i => (σ.at i).op r (a r () i) C.op
  | _, Q, anc s _ _ _ C, r => (s.alloc Q)ᴴ * C.op r * s.alloc Q
termination_by structural _ _ C => C

by_recursor
/-- Every ancilla is returned to zero. -/
@[expose, simp] public def Clean : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → R.Val → Prop
  | _, _, seq C D, r => C.Clean r ∧ D.Clean r
  | _, _, ite c C D, r => if c.eval r .nil then C.Clean r else D.Clean r
  | _, _, letR e C, r => C.Clean (e.eval r .nil, r)
  | _, _, invoke σ _ C, r => C.Clean (σ.read r)
  | _, _, each _ σ _ C, r => ∀ i, C.Clean ((σ.at i).read r)
  | _, _, anc s _ _ _ C, r => C.Clean r ∧ ∀ q y, y.1 ≠ s.zero → C.op F r y (s.zero, q) = 0
  | _, _, skip, _ | _, _, gate .., _ | _, _, qcall .., _ => True
termination_by structural _ _ C => C

variable {F} {r : R.Val} {C D : Circ Θ R Q}

@[simp] public theorem op_skip : (skip : Circ Θ R Q).op F r = 1 := rfl
@[simp] public theorem op_seq : (seq C D).op F r = D.op F r * C.op F r := rfl
@[simp] public theorem op_ite (c : Cond R []) : (ite c C D).op F r = if c.eval r .nil then C.op F r else D.op F r := rfl
@[simp] public theorem op_letR {k : Kind} (e : Exp R [] k) (C : Circ Θ (k :: R) Q) :
    (letR e C).op F r = C.op F (e.eval r .nil, r) := rfl
@[simp] public theorem op_invoke (σ : Actuals R [] Q R' [] Q') (a) (C : Circ Θ R' Q') :
    (invoke σ a C).op F r = σ.op r (a r ()) (C.op F) := rfl
@[simp] public theorem op_each (c : Sz R [] n) (σ : LoopArgs R [] Q n R' [] Q') (a) (C : Circ Θ R' Q') :
    (each c σ a C).op F r = prodRev fun i => (σ.at i).op r (a r () i) (C.op F) := rfl

@[simp] public theorem op_seqs_nil : (seqs [] : Circ Θ R Q).op F r = 1 := rfl
@[simp] public theorem op_seqs_cons (l : List (Circ Θ R Q)) : (seqs (C :: l)).op F r = (seqs l).op F r * C.op F r := by
  cases l; exacts [(Matrix.one_mul _).symm, rfl]

theorem op_phase (k : ℕ) (a : Wires R [] Q .one) :
    (phase k a).op F r = diagonal fun q => bif a.get r .nil q then ω₈ ^ k else 1 := by
  let D (c : ℂ) : Operator Q := diagonal fun q => bif a.get r .nil q then c else 1
  have rep {C : Circ Θ R Q} {c d l} (hC : C.op F r = D c) (hl : (seqs l).op F r = D d) (n) :
      (seqs (.replicate n C ++ l)).op F r = D (d * c ^ n) := by
    induction n with
    | zero => simpa using hl
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, op_seqs_cons, ih, hC, diagonal_mul_diagonal]
      congr 1; ext q; cases a.get r .nil q <;> simp [pow_succ, mul_assoc]
  have := rep (C := gate₁ .s rfl a) (Lens.lift_diagonal ..) (rep (C := gate₁ .t rfl a) (l := []) (d := 1)
    (Lens.lift_diagonal ..) (by simp [D]) (k % 2)) (k / 2)
  rwa [List.append_nil, one_mul, ← ω₈_sq, ← pow_mul, ← pow_add, Nat.mod_add_div] at this

/-! ## Adjoint and unitarity -/

theorem qcall_involutive {s} (o) (q : Wires R [] Q s) (h pos) : ((qcall o q h pos).perm F r).Involutive := fun _ => by
  simp [Shape.query_query ((Nat.le_add_right ..).trans h.ge)]

@[simp] public theorem op_adj : C.adj.op F r = (C.op F r)ᴴ := by
  induction C with
  | gate g q h =>
    have inv (k) : ω₈ ^ (7 * k) = star (ω₈ ^ k) := by
      rw [star_pow, pow_mul, ← one_mul (ω₈ ^ 7), ← star_ω₈_mul, mul_assoc, ← pow_succ', show 7 + 1 = 4 * 2 from rfl,
        pow_mul, ω₈_pow_four, neg_one_sq, mul_one]
    cases g <;> simp only [adj, adjGate, op_phase, op, Lens.lift_conjTranspose]
    case s =>
      rw [show ω₈ ^ 6 = star .I by rw [show 6 = 4 + 2 from rfl, pow_add]; simp, Gate.op, phaseOp_conjTranspose, phaseOp,
        Lens.lift_diagonal]; rfl
    case t => rw [inv 1, pow_one, Gate.op, phaseOp_conjTranspose, phaseOp, Lens.lift_diagonal]; rfl
    all_goals rw [gate_conjTranspose (by decide) (by decide)]
  | qcall o q h pos => exact (funMatrix_conjTranspose (qcall_involutive o q h pos) (qcall_involutive o q h pos)).symm
  | ite c _ _ ih ih' => simp only [adj, op, ih, ih', apply_ite conjTranspose]
  | each _ σ _ _ ih => simp [adj, Actuals.op, prodRev_conjTranspose, ih]
  | _ => simp [adj, op, Actuals.op, Matrix.mul_assoc, *]

/-- A clean use of ancillas maps `|0⟩ ⊗ ψ` to `|0⟩ ⊗ V ψ`, where `V = ⟨0|U|0⟩`. -/
public theorem mul_alloc_iff {s : Shape} {U : Operator (s :: Q)} :
    U * s.alloc Q = s.alloc Q * ((s.alloc Q)ᴴ * U * s.alloc Q) ↔ ∀ q y, y.1 ≠ s.zero → U y (s.zero, q) = 0 := by
  have off {y : Basis (s :: Q)} (h : y.1 ≠ s.zero) (V : Operator Q) (q) : (s.alloc Q * V) y q = 0 :=
    funMatrix_mulVec_of_ne (fun _ e => h (congrArg Prod.fst e)) fun a => V a q
  refine ⟨fun h q y hy => by rw [← mul_funMatrix_apply (fun q => (s.zero, q)) U, h, off hy], fun h => ?_⟩
  ext ⟨a, y⟩ q
  obtain rfl | ha := eq_or_ne a s.zero
  · refine ((conjTranspose_funMatrix_mul _ _ y q).symm.trans ?_).trans (conjTranspose_funMatrix_mul _ _ y q)
    rw [← Matrix.mul_assoc _ (s.alloc Q), s.alloc_isometry, Matrix.one_mul, Matrix.mul_assoc]
  · rw [off ha, mul_funMatrix_apply, h _ _ ha]

theorem block_eq {s : Shape} {U : Operator (s :: Q)} {V : Operator Q} (h : U * s.alloc Q = s.alloc Q * V) :
    (s.alloc Q)ᴴ * U * s.alloc Q = V := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, s.alloc_isometry, Matrix.one_mul]

theorem unitary_block {s : Shape} {U : Operator (s :: Q)} {V : Operator Q} (hU : Uᴴ * U = 1)
    (h : U * s.alloc Q = s.alloc Q * V) : Vᴴ * V = 1 :=
  calc Vᴴ * V = (s.alloc Q * V)ᴴ * (s.alloc Q * V) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ V, s.alloc_isometry, Matrix.one_mul]
    _ = 1 := by
        rw [← h, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU, Matrix.one_mul, s.alloc_isometry]

theorem adj_block {s : Shape} {U : Operator (s :: Q)} {V : Operator Q} (hU : Uᴴ * U = 1)
    (h : U * s.alloc Q = s.alloc Q * V) : Uᴴ * s.alloc Q = s.alloc Q * Vᴴ := by
  rw [← Matrix.mul_one (Uᴴ * _), ← mul_eq_one_comm.1 (unitary_block hU h), ← Matrix.mul_assoc, Matrix.mul_assoc _ _ V,
    ← h, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The rule for ancillas. -/
theorem clean_anc {s z pos ne} {C : Circ Θ R (s :: Q)} {V : Operator Q} (hC : C.Clean F r)
    (h : C.op F r * s.alloc Q = s.alloc Q * V) : (anc s z pos ne C).Clean F r ∧ (anc s z pos ne C).op F r = V :=
  ⟨⟨hC, mul_alloc_iff.1 (by rwa [block_eq h])⟩, block_eq h⟩

public theorem Clean.unitary (h : C.Clean F r) : (C.op F r)ᴴ * C.op F r = 1 := by
  induction C with
  | skip => simp
  | seq _ _ ih ih' => exact Quantum.mul_isometry (ih' h.2) (ih h.1)
  | gate g => exact Lens.lift_unitary _ (gate_unitary g)
  | qcall o q e pos => exact funMatrix_isometry (qcall_involutive o q e pos).injective
  | ite c _ _ ih ih' => rw [op]; revert h; rw [Clean]; split; exacts [ih, ih']
  | letR _ _ ih => exact ih h
  | invoke _ _ _ ih => exact Lens.lift_unitary _ (ih h)
  | each _ σ a _ ih => exact prodRev_unitary fun i => Lens.lift_unitary _ (ih (h i))
  | anc s _ _ _ C ih => exact unitary_block (ih h.1) (mul_alloc_iff.2 h.2)

public theorem Clean.adj (h : C.Clean F r) : C.adj.Clean F r := by
  induction C with
  | seq _ _ ih ih' => exact ⟨ih' h.2, ih h.1⟩
  | ite c _ _ ih ih' => revert h; rw [Circ.adj, Clean, Clean]; split; exacts [ih, ih']
  | letR _ _ ih | invoke _ _ _ ih => exact ih h
  | each _ σ _ _ ih => exact fun i => σ.rev_at i ▸ ih (h _)
  | anc s z pos ne C ih => exact (clean_anc (ih h.1) (op_adj ▸ adj_block h.1.unitary (mul_alloc_iff.2 h.2))).1
  | gate g => cases g <;> simp [Circ.adj, adjGate, phase, seqs, gate₁, List.replicate]
  | _ => trivial

/-! ## Classical circuits -/

/-- A circuit that permutes the basis and restores its ancillas. -/
public structure Reversible (F : Θ.QOracle) (C : Circ Θ R Q) (r : R.Val) : Prop where
  permutes : C.permutes
  clean : C.Clean F r

namespace Reversible

public theorem op_eq (h : C.Reversible F r) : C.op F r = funMatrix (C.perm F r) := by
  obtain ⟨hc, h⟩ := h
  induction C with
  | skip | qcall => rfl
  | gate g q =>
    cases g
    case h | s | t => cases hc
    all_goals exact (Lens.lift_funMatrix ..).trans (congrArg _ (funext fun _ => by
      simp [Lens.modify, Gate.args, perm, Gate.perm]))
  | seq _ _ ih ih' =>
    simp only [Circ.permutes, Bool.and_eq_true] at hc; rw [op, ih hc.1 h.1, ih' hc.2 h.2, funMatrix_mul]; rfl
  | ite c C D ih ih' =>
    simp only [Circ.permutes, Bool.and_eq_true] at hc
    rename_i r
    revert h; rw [op, Clean, funext fun q => perm_ite F r q C D c]; split; exacts [ih hc.1, ih' hc.2]
  | letR _ _ ih => exact ih hc h
  | invoke _ _ _ ih => rw [op, Actuals.op, ih hc h, Lens.lift_funMatrix]; rfl
  | each _ σ _ _ ih => simp only [op, Actuals.op, fun i => ih hc (h i), Lens.lift_funMatrix, prodRev_funMatrix]; rfl
  | anc s _ _ _ C ih =>
    refine block_eq ?_
    rw [ih hc h.1, funMatrix_mul, funMatrix_mul]
    refine congrArg _ (funext fun q => Prod.ext (by_contra fun e => ?_) rfl)
    simpa [ih hc h.1, funMatrix_apply] using h.2 q _ e

variable (F r) in
public theorem of_plain (h : C.plain) : C.Reversible F r := by
  refine ⟨permutes_of_plain h, ?_⟩
  induction C <;> simp_all

public theorem adj (h : C.Reversible F r) : C.adj.Reversible F r := ⟨by simpa using h.1, h.2.adj⟩

@[simp] public theorem perm_adj_perm (h : C.Reversible F r) (q : Basis Q) : C.adj.perm F r (C.perm F r q) = q := by
  have := h.2.unitary
  rw [← op_adj, h.adj.op_eq, h.op_eq, funMatrix_mul, ← funMatrix_id] at this
  exact congrFun (funMatrix_injective this) q

public theorem seq (h : C.Reversible F r) (h' : D.Reversible F r) : (seq C D).Reversible F r :=
  ⟨by simp [h.1, h'.1], h.2, h'.2⟩

public theorem conj (h : C.Reversible F r) (h' : D.Reversible F r) : (C.conj D).Reversible F r := h.seq (h'.seq h.adj)

/-- The rule for conjugation: `K` maps the image of `q` under `G` to that of `q'`. -/
public theorem perm_conj {G K : Circ Θ R Q} (h : G.Reversible F r) {q q' : Basis Q}
    (e : K.perm F r (G.perm F r q) = G.perm F r q') : (G.conj K).perm F r q = q' := by
  rw [Circ.conj, perm_seq, perm_seq, e, h.perm_adj_perm]

public theorem invoke {σ : Actuals R [] Q R' [] Q'} {a} {C : Circ Θ R' Q'} (h : C.Reversible F (σ.read r)) :
    (invoke σ a C).Reversible F r := ⟨h.1, h.2⟩

public theorem letR {k : Kind} {e : Exp R [] k} {C : Circ Θ (k :: R) Q}
    (h : C.Reversible F (e.eval r .nil, r)) : (letR e C).Reversible F r := ⟨h.1, h.2⟩

public theorem anc {s z pos ne} {C : Circ Θ R (s :: Q)} (h : C.Reversible F r)
    (zero : ∀ q, (C.perm F r (s.zero, q)).1 = s.zero) : (anc s z pos ne C).Reversible F r :=
  ⟨h.1, h.2, fun q y hy => by rw [h.op_eq, funMatrix_apply,
    ite_eq_right fun e => hy ((congrArg Prod.fst e).trans (zero q))]⟩

end Reversible

end Circ

end Lang

end Crypto
