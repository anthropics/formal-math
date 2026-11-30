/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.CircuitToMachine.Gates
public import Crypto.Circuit.Bitwise
public import Crypto.World.Approx
import Crypto.Circuit.Approximation
import Crypto.Circuit.Query

/-! # A coherent query answered by a described circuit

The query is copied to new wires, the circuit is applied, wire 0 is added to the answer, the circuit and the copy are
undone. If the circuit gives the wrong bit with probability at most `η²`, this is the oracle up to `4η`, in the sense of
`Approx` (Bennett, Bernstein, Brassard, Vazirani, *Strengths and weaknesses of quantum computing*, 1997). -/

namespace Crypto.Complexity.Oracles

open Matrix Quantum ITree Crypto.Comp Crypto.Lang CircuitToMachine

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle}

/-! ## The procedure -/

/-- The query added to the first wires of `q`. -/
circuit copyIn {a w : ℕ} (h : a ≤ w) (size a) (wire q : vec (w + 3)) (wire z : vec a × vec 1) :=
  Circ.xorVec q[0 ..+ a] z.1

/-- Wire 0 of `q` added to the answer. -/
circuit copyOut {a w : ℕ} (size a) (wire q : vec (w + 3)) (wire z : vec a × vec 1) :=
  Circ.xorVec z.2 q[0 ..+ 1]

/-- Compute, copy, uncompute. -/
proc conjugate {a w B : ℕ} (h : a ≤ w) (size a w B) (in d : vec B) (wire q : vec (w + 3))
    (wire z : vec a × vec 1) :=
  copyIn h q z
  applyGates d q
  copyOut q z
  undoGates d q
  copyIn h q z

/-- Compute, copy and uncompute on new wires. -/
public proc answerCoherently {a w B : ℕ} (h : a ≤ w) (size a w B) (in d : vec B) (wire z : vec a × vec 1) :=
  fresh q : vec (w + 3) do
    conjugate h d q z

/-- Answering takes polynomial time. -/
public theorem poly_answerCoherently {Θ : ℕ → QSig Ω Ξ} {a w B : ℕ → ℕ} (h : ∀ n, a n ≤ w n) (hw : PolyBd w)
    (hB : PolyBd B) : Stmt.Poly fun n => answerCoherently (Θ := Θ n) (B := B n) (h n) := by
  have := hw.of_le h
  have := poly_applyGates (Θ := Θ) hw hB
  have := poly_undoGates (Θ := Θ) hw hB
  have : PolyBd fun n => [Shape.block (a n) 1].length := .const 1
  poly_stmt

variable {a w B : ℕ}

/-- The query on the first wires. -/
def loaded (w : ℕ) (x : Fin a → Bool) : Fin (w + 3) → Bool := fun j => (List.ofFn x).getD j false

theorem perm_copyIn (h : a ≤ w) (q x y) : (copyIn h).perm F {} (q, (x, y), ()) =
    (fun j => q j ^^ loaded w x j, (x, y), ()) := by
  run_proc [copyIn]
  congr 1; funext j
  by_cases e : j < a <;> simp [splice, slice, loaded, e]

theorem perm_copyOut (q : Fin (w + 3) → Bool) (x : Fin a → Bool) (y) : copyOut.perm F {} (q, (x, y), ()) =
    (q, (x, fun j => y j ^^ q 0), ()) := by
  run_proc [copyOut]
  congr 3; funext j
  simp [Fin.fin_one_eq_zero j, slice]

/-- The first of two variables as a register. -/
def first : Lens (Basis [.bits (w + 3), .block a 1]) (Basis [.bits (w + 3)]) :=
  ⟨fun q => (q.1, ()), fun q y => (y.1, q.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

variable {d : Fin B → Word} {C : QCirc} {rest : List Word}

/-! ## Its operator -/

variable (F) in
/-- The operator of `copyIn`. -/
noncomputable abbrev copy (h : a ≤ w) : Operator [.bits (w + 3), .block a 1] := funMatrix ((copyIn h).perm F {})

variable (F w a) in
/-- The operator of `copyOut`. -/
noncomputable abbrev answer : Operator [.bits (w + 3), .block a 1] := funMatrix (copyOut.perm F {})

variable (a C) in
/-- The operator of the circuit, on the new wires. -/
noncomputable abbrev compute (hC : C.width ≤ w) : Operator [.bits (w + 3), .block a 1] := first.lift (register C hC)

theorem appliesOn_conjugate (hd : List.ofFn d = C.words ++ rest) (hC : C.width ≤ w) (h : a ≤ w) :
    AppliesOn F [.bits (w + 3), .block a 1] (⟦conjugate h⟧ { d } ())
      (copy F h * (compute a C hC)ᴴ * answer F a w * compute a C hC * copy F h) () := by
  have plain {C : Circ Θ [.nat a] _} (h : C.plain) :
      AppliesOn F [.bits (w + 3), .block a 1] (⟦C.toStmt⟧ {} ()) (funMatrix (C.perm F {})) () :=
    (Circ.Reversible.of_plain F _ h).appliesOn
  refine ActsOn.congr (AppliesOn.bind (.invoke (plain (C := copyIn h) rfl)) <|
    AppliesOn.bind (.invoke (appliesOn_applyGates hd hC)) <| AppliesOn.bind (.invoke (plain (C := copyOut) rfl)) <|
      AppliesOn.bind (.invoke (appliesOn_undoGates hd hC)) (.invoke (plain (C := copyIn h) rfl))) (fun _ => ?_)
    fun _ => rfl
  simp only [Lens.lift_funMatrix, first.lift_conjTranspose]
  rfl

theorem injective_copyOut : (copyOut (a := a) (w := w) |>.perm F {}).Injective :=
  Function.Involutive.injective fun ⟨q, ⟨x, y⟩, ()⟩ => by rw [perm_copyOut, perm_copyOut]; simp

theorem isometry_copy (h : a ≤ w) : (copy F h)ᴴ * copy F h = 1 :=
  funMatrix_isometry (Function.Involutive.injective fun ⟨q, ⟨x, y⟩, ()⟩ => by rw [perm_copyIn, perm_copyIn]; simp)

theorem isometry_compute (hC : C.width ≤ w) : (compute a C hC)ᴴ * compute a C hC = 1 :=
  Lens.lift_unitary _ (Lens.lift_unitary _ (QCirc.operator_isometry _))

/-- Undoing the circuit and the copy keeps norms. -/
theorem isometry_undo (hC : C.width ≤ w) (h : a ≤ w) :
    (copy F h * (compute a C hC)ᴴ)ᴴ * (copy F h * (compute a C hC)ᴴ) = 1 :=
  mul_isometry (isometry_copy h) (by rw [conjTranspose_conjTranspose, mul_eq_one_comm, isometry_compute])

/-! ## A circuit that errs

The circuit only reads a copy of the query, so the wrong answers weigh at most the largest error. -/

variable {f : BitVec a → BitVec 1} {η : ℝ}

/-- The value of `f` added to the answer. -/
def addValue (w : ℕ) (f : BitVec a → BitVec 1) (u : Basis [.bits (w + 3), .block a 1]) :
    Basis [.bits (w + 3), .block a 1] :=
  (u.1, (Shape.block a 1).query f u.2.1, ())

theorem addValue_involutive : (addValue w f).Involutive := fun ⟨q, z, ()⟩ => by simp [addValue]

theorem addValue_mul_lift (U : Operator [.bits (w + 3)]) :
    funMatrix (addValue w f) * first.lift U = first.lift U * funMatrix (addValue w f) :=
  (Lens.lift_mul_funMatrix first (L' := first) (E := addValue w f) (E' := addValue w f) (e := id) (e' := id)
    (fun _ => rfl) (fun _ _ => rfl) ((Matrix.mul_one U).trans (Matrix.one_mul U).symm)).symm

/-- New wires that hold a copy of the query. -/
abbrev loading (w a : ℕ) : Matrix (Basis [.bits (w + 3), .block a 1]) (Basis [.block a 1]) ℂ :=
  funMatrix fun z => (loaded w z.1.1, z)

/-- After loading the query and applying the circuit, wrong answers weigh at most the error. -/
theorem knorm_wrong_le (hC : C.width ≤ w) (pos : 0 < C.width) (hη : 0 ≤ η)
    (right : ∀ x, 1 - η ^ 2 ≤ C.prob (List.ofFn x) ((f (toBV x)).getLsbD 0)) (ψ : Basis [.block a 1] → ℂ) :
    knorm (fun u : Basis [.bits (w + 3), .block a 1] => if u.1 0 ≠ (f (toBV u.2.1.1)).getLsbD 0 then
      (compute a C hC *ᵥ loading w a *ᵥ ψ) u else 0) ≤ η * knorm ψ := by
  have amplitude (q z) : (compute a C hC *ᵥ loading w a *ᵥ ψ) (q, z) =
      (register C hC *ᵥ Pi.single (loaded w z.1.1, ()) 1) (q, ()) * ψ z := by
    rw [Lens.lift_mulVec, mulVec_single_one]
    refine (Finset.sum_eq_single (loaded w z.1.1, ()) (fun b _ hb => ?_) (by simp)).trans
      (congrArg _ (funMatrix_mulVec_apply (fun _ _ e => (Prod.mk.inj e).2) ψ z))
    refine mul_eq_zero_of_right _ (funMatrix_mulVec_of_ne (fun z' e => hb (Prod.ext ?_ rfl)) ψ)
    exact (show z = z' from (Prod.mk.inj e).2) ▸ (Prod.mk.inj e).1
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hη (knorm_nonneg _))).2
  rw [mul_pow, ← nsq_eq_sq_knorm, ← nsq_eq_sq_knorm, nsq, nsq, Basis.sum_cons, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (((sum_register hC pos (q := loaded w z.1.1) (fun _ => rfl) _).trans (C.prob_not ..)).trans_le
      (sub_le_comm.1 (right z.1.1))) (sq_nonneg _))
  rw [Basis.sum_cons, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [amplitude, Basis.sum_nil]
  cases bit : q 0 <;> cases (f (toBV z.1.1)).getLsbD 0 <;> simp [mul_pow, bit]

/-- The copy on new wires loads them. -/
theorem copy_mul_alloc (h : a ≤ w) : copy F h * Shape.alloc _ _ = loading w a := by
  rw [funMatrix_mul]; exact congrArg _ (funext fun ⟨⟨x, y⟩, ()⟩ => by simp [perm_copyIn])

/-- The oracle is the same procedure with the true value added in the middle. -/
theorem alloc_mul_query (hC : C.width ≤ w) (h : a ≤ w) : Shape.alloc _ _ * Operator.query f =
    copy F h * (compute a C hC)ᴴ * funMatrix (addValue w f) * compute a C hC * loading w a := by
  rw [Matrix.mul_assoc _ (funMatrix _), addValue_mul_lift, ← Matrix.mul_assoc _ _ (funMatrix (addValue w f)),
    Matrix.mul_assoc (copy F h), isometry_compute, Matrix.mul_one, funMatrix_mul, funMatrix_mul, funMatrix_mul]
  exact congrArg _ (funext fun ⟨⟨x, y⟩, ()⟩ => by rw [addValue, Shape.query_block, perm_copyIn]; simp)

variable (hC : C.width ≤ w) (h : a ≤ w) (pos : 0 < C.width) (hη : 0 ≤ η)
  (right : ∀ x, 1 - η ^ 2 ≤ C.prob (List.ofFn x) ((f (toBV x)).getLsbD 0))
include pos hη right

/-- The two differ only on wrong answers. -/
theorem knorm_sub_query_le (ψ) :
    knorm ((copy F h * (compute a C hC)ᴴ * answer F a w * compute a C hC * copy F h * Shape.alloc _ _ -
      Shape.alloc _ _ * Operator.query f) *ᵥ ψ) ≤ 2 * η * knorm ψ := by
  rw [Matrix.mul_assoc _ _ (Shape.alloc (.bits _) _), copy_mul_alloc, alloc_mul_query (F := F) hC h, ← Matrix.sub_mul,
    ← Matrix.sub_mul, ← Matrix.mul_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    knorm_mulVec_of_isometry _ (isometry_undo hC h), mul_assoc]
  refine (knorm_funMatrix_sub_le injective_copyOut addValue_involutive.injective (fun ⟨q, ⟨x, y⟩, ()⟩ good => ?_)
    _).trans (mul_le_mul_of_nonneg_left (knorm_wrong_le hC pos hη right ψ) zero_le_two)
  simp [perm_copyOut, addValue, show q 0 = _ from not_not.1 good, Fin.fin_one_eq_zero]

include hC in
/-- A circuit that computes `f` with error `η²` answers as the oracle `f` up to `4η`. -/
public theorem near_answerCoherently (hd : List.ofFn d = C.words ++ rest) :
    Approx (4 * η) (a + 1) (fun _ _ => True) (close F (⟦answerCoherently h⟧ ((), (), (), d, ()) ())) (query f) := by
  have oracle := Operator.toBits_query (Q := []) (s := .block a 1) (by simp) f ▸
    Acts.qcall f (fun j => by simpa using j.2) Fin.val_injective ()
  have near := AppliesOn.near_withFresh (L := .query f) (u := query f)
    ((appliesOn_conjugate (F := F) hd hC h).map fun _ => ()) oracle
    (mul_isometry (mul_isometry (mul_isometry (isometry_undo hC h) (funMatrix_isometry injective_copyOut))
      (isometry_compute hC)) (isometry_copy h))
    (funMatrix_isometry (Function.Involutive.injective fun ⟨z, ()⟩ => by simp)) (by positivity)
    (knorm_sub_query_le hC h pos hη right)
  run_proc [answerCoherently]
  rw [place, placement_congr (win' := id) fun j _ => show _ = j by split_ifs <;> omega, placement_id, rename_id]
  simp only [Lang.numQubits, Shape.size, Nat.mul_one, Nat.add_zero, ← mul_assoc] at near
  exact near.mono (fun _ _ => id) (by norm_num)

end Crypto.Complexity.Oracles
