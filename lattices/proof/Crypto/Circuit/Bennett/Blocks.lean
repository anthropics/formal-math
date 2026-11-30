/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bitwise
public import Crypto.Circuit.Words
public import Crypto.Circuit.Xor

/-! # Building blocks of the reversible compiler: assignment, guarded blocks, oracle calls -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R : Ctx} {Q : List Shape} {a b c s t G G' : Shape} {m n : ℕ}

namespace Circ

/-- `C` computes a value and garbage in the first variable; `D` combines the value with `p`. -/
@[expose] public def store (z : Sz R [] a.size) (C : Circ Θ R (a :: G :: Q)) (p : Wires R [] Q t)
    (D : Circ Θ R [a, t, b]) : Circ Θ R (.prod a G :: b :: Q) :=
  seq (C.subst (.cons (.sub (.var .z) .fst) (.cons (.sub (.var .z) (.snd z)) (.inputs ..))) (distinct [_, _]))
    (D.subst (.cons (.sub (.var .z) .fst) (.cons p.up.up (.cons (.var (.s .z)) .nil)))
      fun _ _ => by simp [Args.Distinct])

/-- `C` computes a value and garbage in the first variable; `D` has the value as a variable. -/
@[expose] public def declare (z : Sz R [] a.size) (z' : Sz R [] (Shape.prod a G).size) (C : Circ Θ R (a :: G :: Q))
    (D : Circ Θ R (G' :: b :: a :: Q)) : Circ Θ R (.prod (.prod a G) G' :: b :: Q) :=
  let x := Wires.sub (.var .z) .fst
  seq (C.subst (.cons (x.sub .fst) (.cons (x.sub (.snd z)) (.inputs ..))) (distinct [_, _]))
    (D.subst (.cons (.sub (.var .z) (.snd z')) (.cons (.var (.s .z)) (.cons (x.sub .fst) (.inputs ..))))
      (distinct [_, _, _]))

/-- `g := g ⊕ x` if `move`, then `x := x ⊕ c g` (`x ⊕ g` unless `ctl`) -/
@[expose] public circuit updateVec {n : ℕ} (move ctl : Bool) (size n) (wire g x : vec n) (wire c : qubit) :=
  if ctl then
    for b in g, a in x do
      if move then CNOT a b
      CCX c b a
  else
    for b in g, a in x do
      if move then CNOT a b
      CNOT b a

/-- `x := y` where `c` is set (everywhere unless `ctl`), the zero word `g` becoming `x ⊕ y` -/
@[expose] public circuit copyWord (ctl : Bool) (wire g y x : vec wordBits) (wire c : qubit) :=
  if ctl then
    for b in g, a in x, d in y do
      CNOT d b; CNOT a b; CCX c b a
  else
    for b in g, a in x, d in y do
      CNOT d b; CNOT a b; CNOT b a

variable (ne : t ≠ .one) (z : Sz R [] t.size)

/-- A circuit on two registers applied to the cells of two variables. -/
@[expose] public def onCells (C : Circ Θ [.nat t.size] (.bits t.size :: .bits t.size :: Q)) : Circ Θ R (t :: t :: Q) :=
  (sized z C).subst (.cons (.sub (.var .z) (.iso (t.flatten ne))) (.cons (.sub (.var (.s .z)) (.iso (t.flatten ne)))
    (.inputs ..))) (distinct [_, _])

/-- `y := y ⊕ x` on `y, x`. -/
@[expose] public def xorCells : Circ Θ R [t, t] := onCells ne z xorVec

/-- On `g, x, c`: `x := g`, `g := g ⊕ x` if `move`, else `x := x ⊕ g`; under `c` if `ctl`. -/
@[expose] public def update (move ctl : Bool) : Circ Θ R [t, t, .one] := onCells ne z (updateVec move ctl)

/-- `T` computes `t`; `C` runs under `t ∧ c`, `D` under `¬t ∧ c` (without `c` unless `ctl`). -/
@[expose] public def branch (ctl : Bool) (z : Sz R [] (Shape.prod .one G).size) (T : Circ Θ R (.one :: s :: Q))
    (C : Circ Θ R (G :: .one :: Q)) (D : Circ Θ R (G' :: .one :: Q)) :
    Circ Θ R (.prod (.prod .one s) (.prod (.prod .one G) (.prod .one G')) :: .one :: Q) :=
  let x := Wires.sub (.var .z) .fst; let y := Wires.sub (.var .z) (.snd (.lit _))
  let u := y.sub .fst; let v := y.sub (.snd z)
  let both (p : Wires R [] _ .one)
    (h : ∀ r w, [(x.sub .fst).span r w, (Wires.var (.s .z)).span r w, p.span r w].Pairwise Span.Apart) :=
    if ctl then ccx (x.sub .fst) (.var (.s .z)) p h
    else cnot (x.sub .fst) p fun r w => (h r w).sublist (by simp)
  seqs [T.subst (.cons (x.sub .fst) (.cons (x.sub (.snd (.lit _))) (.inputs ..))) (distinct [_, _]),
    both (u.sub .fst) (by simp +zetaDelta),
    C.subst (.cons (u.sub (.snd (.lit _))) (.cons (u.sub .fst) (.inputs ..))) (distinct [_, _]),
    Circ.x (x.sub .fst), both (v.sub .fst) (by simp +zetaDelta [Nat.add_assoc]),
    D.subst (.cons (v.sub (.snd (.lit _))) (.cons (v.sub .fst) (.inputs ..))) (distinct [_, _])]

/-- `u := u ⊕ x`, the bits of `x` filling the words of `u` from the lowest on. -/
@[expose] public circuit xorToWords {a n : ℕ} (h : a ≤ n * 64 := by index_bound) (size a)
    (wire u : vec n (vec 64)) (wire x : vec a) :=
  xorVec (view (Shape.Iso.chunk n 64 .one).symm u)[0 ..+ a] x

/-- `y := y ⊕` the low bits of the words `u` -/
@[expose] public circuit xorOfWords {b n : ℕ} (h : b ≤ n * 64 := by index_bound) (size b)
    (wire y : vec b) (wire u : vec n (vec 64)) :=
  xorVec y (view (Shape.Iso.chunk n 64 .one).symm u)[0 ..+ b]

/-- Copy the query from the words `p`, ask `o`, copy the answer to the second variable. -/
@[expose] public def askWords (o : Ξ) (pos : 0 < Θ.block o) (ha : Θ.a o ≤ m * 64) (hb : Θ.b o ≤ n * 64)
    (za : Sz R [] (Θ.a o)) (zb : Sz R [] (Θ.b o)) (p : Wires R [] Q (.vec m .qword)) :
    Circ Θ R (.block (Θ.a o) (Θ.b o) :: .vec n .qword :: Q) :=
  seqs [(part .fst (onWires₁ p (sized za (xorOfWords ha)))).skip₁,
    qcall o (.sub (.var .z) (.sized (za.cells.add zb.cells))) (by simp) (by simpa using pos),
    part (.snd za.cells) ((sized zb (xorToWords hb)).on (.cons (.s .z) (.cons .z .nil)))]

variable (F : Θ.QOracle) (r : R.Val)

public theorem perm_declare (z z') (C : Circ Θ R (a :: G :: Q)) (D : Circ Θ R (G' :: b :: a :: Q)) (q) :
    (declare z z' C D).perm F r q =
      let x := C.perm F r (q.1.1.1, q.1.1.2, q.2.2); let y := D.perm F r (q.1.2, q.2.1, x.1, x.2.2)
      (((y.2.2.1, x.2.1), y.1), y.2.1, y.2.2.2) := by
  simp [declare]

public theorem perm_store (z) (C : Circ Θ R (a :: G :: Q)) (p : Wires R [] Q t) (D : Circ Θ R [a, t, b]) (q) :
    (store z C p D).perm F r q =
      let x := C.perm F r (q.1.1, q.1.2, q.2.2); let y := D.perm F r (x.1, p.get r .nil x.2.2, q.2.1, ())
      ((y.1, x.2.1), y.2.2.1, p.put r .nil x.2.2 y.2.1) := by
  simp [store]

theorem perm_updateVec (move ctl : Bool) (r) (g x : Fin n → Bool) (c : Bool) :
    (updateVec move ctl).perm F r (g, x, c, ()) =
    (fun i => g i ^^ (move && x i), fun i => x i ^^ ((!ctl || c) && (g i ^^ (move && x i))), c, ()) := by
  have pairs (f) := foldl_entry (f := f) (fun p : Fin n → Bool × Bool => (fun i => (p i).1, fun i => (p i).2, c, ()))
    (fun _ p => (p.1 ^^ (move && p.2), p.2 ^^ ((!ctl || c) && (p.1 ^^ (move && p.2))))) (y := fun i => (g i, x i))
  cases move <;> cases ctl <;> refine pairs _ fun _ _ => ?_ <;>
    run_proc [Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd)] <;> simp

public theorem perm_copyWord (ctl : Bool) (r) (x y : Fin wordBits → Bool) (c : Bool) :
    (copyWord ctl).perm F r (fun _ => false, y, x, c, ()) =
      (fun i => y i ^^ x i, y, if !ctl || c then y else x, c, ()) := by
  have pairs (f) := foldl_entry (f := f)
    (fun p : Fin wordBits → Bool × Bool => (fun i => (p i).1, y, fun i => (p i).2, c, ()))
    (fun i p => (p.1 ^^ y i ^^ p.2, p.2 ^^ ((!ctl || c) && (p.1 ^^ y i ^^ p.2)))) (y := fun i => (false, x i))
  cases ctl <;> refine (pairs _ fun _ _ => ?_).trans (by cases c <;> simp [Bool.xor_left_comm (x _)]) <;>
    run_proc [Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd),
      Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.true_and]

theorem perm_onCells (C : Circ Θ [.nat t.size] (.bits t.size :: .bits t.size :: Q)) (q) : (onCells ne z C).perm F r q =
    let y := C.perm F {} (t.cell q.1, t.cell q.2.1, q.2.2); (t.ofCells y.1, t.ofCells y.2.1, y.2.2) := by
  simp [onCells, Shape.flatten]

@[simp] public theorem perm_xorCells (q : Basis [t, t]) :
    (xorCells ne z).perm F r q = (t.xor q.1 q.2.1, q.2.1, ()) := by
  obtain ⟨y, x, ⟨⟩⟩ := q
  simp only [xorCells, perm_onCells, perm_xorVec]
  exact Prod.ext (Shape.ofCells_eq fun _ => (Shape.cell_xor ..).symm) (Prod.ext (Shape.ofCells_cell _) rfl)

@[simp] public theorem perm_update (move ctl : Bool) (q : Basis [t, t, .one]) : (update ne z move ctl).perm F r q =
    (if move then t.xor q.1 q.2.1 else q.1,
      if !ctl || q.2.2.1 then if move then q.1 else t.xor q.2.1 q.1 else q.2.1, q.2.2.1, ()) := by
  obtain ⟨g, x, c, ⟨⟩⟩ := q
  simp only [update, perm_onCells, perm_updateVec]
  refine Prod.ext (Shape.ofCells_eq ?_) (Prod.ext (Shape.ofCells_eq fun i => ?_) rfl) <;> cases move <;>
    cases (!ctl || c) <;> simp [Shape.cell_xor, Bool.xor_left_comm (t.cell x _)]

public theorem perm_branch (ctl : Bool) (z) (T : Circ Θ R (.one :: s :: Q)) (C : Circ Θ R (G :: .one :: Q))
    (D : Circ Θ R (G' :: .one :: Q)) (e g g') (c : Bool) (q) :
    (branch ctl z T C D).perm F r (((false, e), (false, g), (false, g')), c, q) =
      let x := T.perm F r (false, e, q); let y := C.perm F r (g, x.1 && (!ctl || c), x.2.2)
      let y' := D.perm F r (g', !x.1 && (!ctl || c), y.2.2)
      (((!x.1, x.2.1), (y.2.1, y.1), (y'.2.1, y'.1)), c, y'.2.2) := by
  cases ctl <;> simp [branch]

variable {F} in
theorem xors_xorToWords {a : ℕ} (h : a ≤ n * 64) :
    (xorToWords h).Xors F {} fun q j => ofBV 64 (wordsOfBits n (toBV q.1) j) :=
  ⟨.of_plain _ _ rfl, fun u ⟨x, _⟩ _ => by
    run_proc [xorToWords]
    congr 1; funext j i
    have key (k : Fin (n * 64)) (h : k = 64 * j.1 + i) : u k.divNat k.modNat = u j i := by
      congr 1 <;> ext <;> simp <;> index_bound
    by_cases e : 64 * j.1 + i < a <;> simp [splice, slice, e, key, Nat.add_comm i.1]⟩

variable {F} in
theorem xors_xorOfWords {b : ℕ} (h : b ≤ n * 64) :
    (xorOfWords h).Xors F {} fun q => ofBV b (bitsOfWords b fun j => toBV (q.1 j)) :=
  ⟨.of_plain _ _ rfl, fun y ⟨u, _⟩ _ => by
    run_proc [xorOfWords, Shape.Iso.hom_inv, Shape.Iso.inv_hom]
    congr 1; funext i
    simp [slice, testBit_natOfWords, Nat.mod_lt, Nat.div_lt_of_lt_mul (i.2.trans_le (Nat.mul_comm .. ▸ h))]
    rfl⟩

public theorem perm_askWords (o : Ξ) (pos ha hb za zb) (p : Wires R [] Q (.vec m .qword)) {q : Basis Q}
    {x : Fin m → Word} (hx : p.get r .nil q = (Shape.bits m).enc x) :
    ∃ g, (askWords (n := n) o pos ha hb za zb p).perm F r (Shape.zero _, Shape.zero _, q) =
      (g, (Shape.bits n).enc (wordsOfBits n (F o (bitsOfWords _ x))), q) := by
  have e : (toBV fun i : Fin (Θ.a o) => (natOfWords x).testBit i) = bitsOfWords _ x := by ext j hj; simp
  refine ⟨_, Prod.ext rfl ?_⟩
  simp [askWords, (xors_xorOfWords ha).perm _ _ trivial, (xors_xorToWords hb).perm _ _ trivial, hx, e]
  refine Prod.ext (funext₂ fun i j => ?_) (hx ▸ p.put_get q :)
  by_cases h : 64 * i.1 + j.1 < Θ.b o <;> simp [h, show j.1 < 64 from j.2, Nat.le_of_not_lt]

@[simp] public theorem plain_update (move ctl) : (update ne z move ctl : Circ Θ R _).plain := by
  cases move <;> cases ctl <;> rfl

end Circ

end Crypto.Lang
