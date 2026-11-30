/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Gate
public import Crypto.Circuit.Bitwise
public import Crypto.Circuit.Xor
public import Crypto.Circuit.Register
public import Crypto.Lang.Formers.While

/-! # The gates of a job on wires chosen by rows of classical words

A wire of the register is named by the row that has 1 at its place and 0 elsewhere; a list of wires by the list of
these rows, filled up with zero rows. -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Matrix

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle} {n : ℕ}

/-- The row that names a wire, or none. -/
@[expose] def hot (o : Option (Fin n)) : Fin n → Word := fun j => bitW (o = some j)

/-- The rows that name a list of wires. -/
@[expose] def rowsOf (l : List (Fin n)) : Fin n → Fin n → Word := fun j => hot l[j]?

/-- An operator on the bits of the register. -/
abbrev onReg (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Operator [.bits n] := (Basis.head (.bits n) []).lift U

/-- A Hadamard gate on the wires named. -/
@[expose] circuit applyH {n : ℕ} (size n) (in row : vec n) (wire D : vec n) :=
  for b in row, d in D do
    if b ≠ 0 then H d

/-- A T gate on the wires named. -/
@[expose] circuit applyT {n : ℕ} (size n) (in row : vec n) (wire D : vec n) :=
  for b in row, d in D do
    if b ≠ 0 then T d

/-- Adds to `x` the wires of `D` named. -/
@[expose] circuit gatherRow {n : ℕ} (size n) (in row : vec n) (wire x : qubit) (wire D : vec n) :=
  for b in row, d in D do
    if b ≠ 0 then CNOT d x

/-- Adds `y` to the wires of `D` named. -/
@[expose] circuit scatterRow {n : ℕ} (size n) (in row : vec n) (wire D : vec n) (wire y : qubit) :=
  for b in row, d in D do
    if b ≠ 0 then CNOT y d

/-- Adds to each wire of `X` the wire of `D` that its row names. -/
@[expose] circuit gather {n : ℕ} (size n) (in rows : vec n (vec n)) (wire X D : vec n) :=
  for row in rows, x in X do gatherRow row x D

/-- Adds each wire of `Y` to the wire of `D` that its row names. -/
@[expose] circuit scatter {n : ℕ} (size n) (in rows : vec n (vec n)) (wire D Y : vec n) :=
  for row in rows, y in Y do scatterRow row D y

/-- The kind of a list of rows. -/
abbrev Rows (n : ℕ) : Kind := .data (.vec n (.vec n .one))

/-- A call of `C` on two of three registers. -/
@[expose] def onTwo {R R' : Lang.Ctx} {s : Shape} (C : Circ Θ R' [s, s]) (ρ : Args (Var R) R') (a b : Var [s, s, s] s)
    (h : a.ix ≠ b.ix := by simp) : Circ Θ R [s, s, s] :=
  .invoke ⟨ρ.srcs, .nil, .cons (.var a) (.cons (.var b) .nil)⟩
    (fun r w => (Args.distinct_wires (σ := .cons a (.cons b .nil)) (by simpa using h) r w).apart) C

/-- The wires named by `ins` are copied, `U` computes from them, the result is added to the wires named by `outs`, and
the first two steps are undone. The classical variables: `ins`, `outs`, the size, then those of `U`. -/
@[expose] def xorGate {R : Lang.Ctx} (pos : 0 < n) (U : Circ Θ R [.bits n, .bits n]) :
    Circ Θ (Rows n :: Rows n :: .nat n :: R) [.bits n] :=
  let A := onTwo gather (.cons (.s (.s .z)) (.cons .z .nil)) (.s .z) (.s (.s .z))
  let V := onTwo U ((((Args.vars R).map .s).map .s).map .s) .z (.s .z)
  .anc (.bits n) (Sz.var (.s (.s .z))).cells (by simpa) nofun <|
    .anc (.bits n) (Sz.var (.s (.s .z))).cells (by simpa) nofun <|
      .seq A (.seq V (.seq (onTwo scatter (.cons (.s (.s .z)) (.cons (.s .z) .nil)) (.s (.s .z)) .z) (.seq V A)))

/-! ## One-wire gates -/

theorem clean_applyH (r) : (applyH (n := n)).Clean F r := fun _ => by simp [Circ.gate₁]

theorem clean_applyT (r) : (applyT (n := n)).Clean F r := fun _ => by simp [Circ.gate₁]

/-- A product in which all factors but one are 1. -/
private theorem prodRev_single {M : Type} [Monoid M] (i : Fin n) (U : M) {A : Fin n → M}
    (h : ∀ j, A j = if i = j then U else 1) : prodRev A = U := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [prodRev_succ]
    induction i using Fin.cases with
    | zero => simp [h, prodRev, (Fin.succ_ne_zero _).symm]
    | succ i =>
      rw [ih i fun j => by simp [h], h]
      simp [Fin.succ_ne_zero]

private theorem hot_eq_zero {o : Option (Fin n)} {i : Fin n} : hot o i = 0 ↔ o ≠ some i := by
  simp [hot]

/-- Of operators applied where the row of wire `i` is not zero, only the one at `i` acts. -/
private theorem prodRev_hot {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (i : Fin n)
    (L : Fin n → Lens X Y) (U : Fin n → Matrix Y Y ℂ) :
    (prodRev fun j => (L j).lift (if (!decide (hot (some i) j = 0)) = true then U j else 1)) = (L i).lift (U i) := by
  refine prodRev_single i _ fun j => ?_
  obtain rfl | ne := eq_or_ne i j
  · simp [hot]
  · simp [hot, ne]

theorem op_applyH (i : Fin n) : applyH.op F ((), hot (some i), ()) = onReg (Gate.h i).op := by
  let hadamard : Matrix Bool Bool ℂ := .of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1
  have machine_gate : Crypto.Gate.h.op = (Basis.head .one []).lift hadamard := by
    ext ⟨_ | _, ⟨⟩⟩ ⟨_ | _, ⟨⟩⟩ <;> simp [Crypto.Gate.op, Lens.lift_apply, hadamard]
  have job_gate : (Gate.h i).op = (Lens.coord i).lift hadamard := by
    ext y x
    simp [Gate.op, Lens.lift_apply, hadamard, Lens.coord, Function.eq_update_iff]
  refine (prodRev_hot i _ _).trans ?_
  simp only [Circ.gate₁, Circ.op, machine_gate, job_gate, onReg, ← Lens.lift_comp]
  rfl

theorem op_applyT (i : Fin n) : applyT.op F ((), hot (some i), ()) = onReg (Gate.t i).op := by
  refine (prodRev_hot i _ _).trans ?_
  simp only [Circ.gate₁, Circ.op, Crypto.Gate.op, phaseOp, Gate.op, onReg, Lens.lift_diagonal]
  rfl

/-! ## Copying wires in and out -/

private theorem perm_gatherRow (o : Option (Fin n)) (x : Bool) (D : Fin n → Bool) :
    gatherRow.perm F ((), hot o, ()) (x, D, ()) = (x ^^ (o.map D).getD false, D, ()) := by
  run_proc [gatherRow, hot_eq_zero]
  let added (k : ℕ) : Bool := ((o.filter (·.1 < k)).map D).getD false
  have added_zero : added 0 = false := by cases o <;> simp [added]
  have added_all : added n = (o.map D).getD false := by cases o <;> simp [added, Option.filter]
  rw [← added_all]
  refine foldl_eq (fun k => (x ^^ added k, D, ())) (by simp [added_zero]) fun i => ?_
  rcases o with _ | j
  · simp [added]
  · obtain rfl | ne := eq_or_ne j i
    · simp [added, Option.filter]
    · have before_iff : j.1 < i + 1 ↔ j.1 < i := by grind
      simp only [added, Option.filter, before_iff]
      simp [ne]

private theorem perm_scatterRow (o : Option (Fin n)) (D : Fin n → Bool) (y : Bool) :
    scatterRow.perm F ((), hot o, ()) (D, y, ()) = (fun i => D i ^^ (decide (o = some i) && y), y, ()) := by
  run_proc [scatterRow, hot_eq_zero]
  refine foldl_entry (·, y, ()) (fun i b => b ^^ (decide (o = some i) && y)) (fun _ i => ?_) D
  by_cases o = some i <;> simp [*]

private theorem xors_gather (l : List (Fin n)) :
    gather.Xors F ((), rowsOf l, ()) fun q j => (l.map q.1).getD j false := by
  refine ⟨.of_plain _ _ rfl, fun X ⟨D, ()⟩ _ => ?_⟩
  run_proc [gather, rowsOf]
  refine foldl_entry (·, D, ()) (fun i b => b ^^ (l.map D).getD i false) (fun X i => ?_) X
  rw [perm_gatherRow l[i]? (X i) D]
  simp

private theorem xors_scatter {l : List (Fin n)} (hl : l.Nodup) (hn : l.length ≤ n) : scatter.Xors F ((), rowsOf l, ())
    fun q i => decide (i ∈ l) && (List.ofFn q.1).getD (l.idxOf i) false := by
  refine ⟨.of_plain _ _ rfl, fun D ⟨Y, ()⟩ _ => ?_⟩
  run_proc [scatter, rowsOf]
  let after (k : ℕ) (i : Fin n) : Bool :=
    D i ^^ (decide (i ∈ l ∧ l.idxOf i < k) && (List.ofFn Y).getD (l.idxOf i) false)
  have all_done (i : Fin n) : (i ∈ l ∧ l.idxOf i < n) ↔ i ∈ l :=
    and_iff_left_of_imp fun h => (List.idxOf_lt_length_of_mem h).trans_le hn
  refine (foldl_eq (fun k => (after k, Y, ())) (by simp [after]) fun j => ?_).trans (by simp only [after, all_done])
  rw [perm_scatterRow l[j]? _ (Y j)]
  refine Prod.ext (funext fun i => ?_) (by simp)
  by_cases named : l[j.1]? = some i
  · obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 named
    simp [after, hl.idxOf_getElem, h]
  · have place_ne (h : i ∈ l) : l.idxOf i ≠ j := fun e => named (e ▸ List.getElem?_idxOf h)
    have before_iff : (i ∈ l ∧ l.idxOf i < j + 1) ↔ (i ∈ l ∧ l.idxOf i < j) := by grind
    simp only [after, before_iff]
    simp [named]

/-! ## A classical function added to wires -/

/-- The variables after the first three have the values after the first three. -/
private theorem val_tail {R : Lang.Ctx} {k k' k'' : Kind} (r : Ctx.Val (k :: k' :: k'' :: R)) :
    ((((Args.vars R).map .s).map .s).map (B := Var (k :: k' :: k'' :: R)) .s).srcs.val
      (Src.get (W := []) r .nil .nil) = r.2.2.2 := by
  have val_succ {Γ R : Lang.Ctx} {k : Kind} (σ : Args (Var R) Γ) (r : Ctx.Val (k :: R)) :
      (σ.map (B := Var (k :: R)) .s).srcs.val (Src.get (W := []) r .nil .nil) =
        σ.srcs.val (Src.get (W := []) r.2 .nil .nil) := by induction σ <;> simp [*]
  simp only [val_succ]
  exact Args.val_same ..

private theorem perm_onTwo {R R' : Lang.Ctx} {s : Shape} (C : Circ Θ R' [s, s]) (ρ : Args (Var R) R')
    (a b : Var [s, s, s] s) (h r q) : (onTwo C ρ a b h).perm F r q =
      have y := C.perm F (ρ.srcs.val (Src.get (W := []) r .nil .nil)) (a.get q, b.get q, ())
      b.set (a.set q y.1) y.2.1 := rfl

/-- A circuit that returns two scratch registers to zero computes `g` on the third. -/
private theorem anc_anc {R : Lang.Ctx} {s : Shape} {z z' p p' e e'} {C : Circ Θ R [s, s, s]} {r : R.Val}
    {g : s.Val Bool → s.Val Bool} (hC : C.Reversible F r) (h₀ : ∀ u x, (C.perm F r (s.zero, u, x, ())).1 = s.zero)
    (h : ∀ x, C.perm F r (s.zero, s.zero, x, ()) = (s.zero, s.zero, g x, ())) :
    (Circ.anc s z p e (.anc s z' p' e' C)).Reversible F r ∧
      ∀ x, (Circ.anc s z p e (.anc s z' p' e' C)).perm F r (x, ()) = (g x, ()) := by
  have inner : (Circ.anc s z' p' e' C).Reversible F r := .anc hC fun ⟨u, x, ()⟩ => h₀ u x
  exact ⟨.anc inner fun ⟨x, ()⟩ => congrArg (·.2.1) (h x), fun x => congrArg (·.2.2) (h x)⟩

variable {R : Lang.Ctx} {pos : 0 < n} {U : Circ Θ R [.bits n, .bits n]} {r : R.Val} {f : (Fin n → Bool) → Fin n → Bool}
  {c : BinaryTree} {fuel : ℕ} {ins outs : List (Fin n)} (hU : U.Xors F r fun q => f q.1)
  (hf : ∀ x : List Bool, x.length = ins.length → ∀ j, f (fun j => x.getD j false) j = (answer c fuel x).getD j false)
  (wf : (Gate.xor c fuel ins outs).WF) (hn : outs.length ≤ n)
include hU hf wf hn

private theorem reversible_xorGate : (xorGate pos U).Reversible F (rowsOf ins, rowsOf outs, (), r) ∧
    ∀ x, (xorGate pos U).perm F (rowsOf ins, rowsOf outs, (), r) (x, ()) = (Gate.flip c fuel ins outs x, ()) := by
  have gathers : gather.Xors F ((), rowsOf ins, ()) _ := xors_gather ins
  have scatters : scatter.Xors F ((), rowsOf outs, ()) _ := xors_scatter wf.1 hn
  have ins_kept (x) : ins.map (Gate.flip c fuel ins outs x) = ins.map x :=
    List.map_congr_left fun i hi => by simp [Gate.flip, show i ∉ outs from fun h => wf.2 hi h]
  have outs_flipped (x : Fin n → Bool) :
      (fun i => x i ^^ (decide (i ∈ outs) &&
        (List.ofFn (f fun j => (ins.map x).getD j false)).getD (outs.idxOf i) false)) =
          Gate.flip c fuel ins outs x := by
    funext i
    by_cases h : i ∈ outs
    · have lt : outs.idxOf i < n := (List.idxOf_lt_length_of_mem h).trans_le hn
      rw [Gate.flip, ← hf (ins.map x) (by simp) ⟨_, lt⟩]
      simp [lt]
    · simp [Gate.flip, h]
  have tail : _ = r := val_tail (k := Rows n) (k' := Rows n) (k'' := .nat n) (rowsOf ins, rowsOf outs, (), r)
  have U_rev : U.Reversible F _ := tail.symm ▸ hU.rev
  refine anc_anc ?reversible (fun u x => ?first) fun x => ?both
  case reversible =>
    exact .seq (.invoke gathers.rev) <| .seq (.invoke U_rev) <| .seq (.invoke scatters.rev) <|
      .seq (.invoke U_rev) (.invoke gathers.rev)
  all_goals
    simp [perm_onTwo, tail, gathers.perm _ _ trivial, hU.perm _ _ trivial, scatters.perm _ _ trivial,
      -List.getD_eq_getElem?_getD, outs_flipped, ins_kept]

theorem clean_xorGate : (xorGate pos U).Clean F (rowsOf ins, rowsOf outs, (), r) :=
  (reversible_xorGate hU hf wf hn).1.clean

theorem op_xorGate :
    (xorGate pos U).op F (rowsOf ins, rowsOf outs, (), r) = onReg (Gate.xor c fuel ins outs).op := by
  rw [(reversible_xorGate hU hf wf hn).1.op_eq, Gate.op, onReg, Lens.lift_funMatrix]
  exact congrArg _ (funext fun ⟨x, ()⟩ => (reversible_xorGate hU hf wf hn).2 x)

end QL.Machine
