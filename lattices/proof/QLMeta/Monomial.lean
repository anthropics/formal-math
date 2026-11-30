/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # The arithmetic of monomials

The evaluation of the bounds of named programs spends its time here. What the operations mean is in `QL/Poly/Bound`. -/

public section

namespace QL

/-- The exponents of a size and of its number of digits. -/
structure Power where
  lin : Nat
  log : Nat
deriving @[expose] DecidableEq

namespace Power

variable (e f : Power)

/-- The degree, the number of digits counting as the size. -/
@[expose, inline] def deg : Nat := e.lin + e.log

/-- The exponents of the power `c`. -/
@[expose, inline] def times (c : Nat) : Power := ⟨e.lin * c, e.log * c⟩

/-- The number of digits. -/
@[expose] def digits : Power := ⟨0, 1⟩

/-- A measure by which bounds are chosen; the degree counts eightfold. -/
@[expose, inline] def weight : Nat := 8 * e.deg + e.lin

instance (n : Nat) : OfNat Power n := ⟨⟨n, 0⟩⟩
@[always_inline] instance : Add Power := ⟨fun e f => ⟨e.lin + f.lin, e.log + f.log⟩⟩
@[always_inline] instance : Max Power := ⟨fun e f => ⟨max e.lin f.lin, max e.deg f.deg - max e.lin f.lin⟩⟩
instance : LE Power := ⟨fun e f => e.lin ≤ f.lin ∧ e.deg ≤ f.deg⟩
@[always_inline] instance : DecidableLE Power := fun e f => inferInstanceAs (Decidable (e.lin ≤ f.lin ∧ e.deg ≤ f.deg))

end Power

/-- The exponents at the sizes; the last one applies to the sum of the remaining sizes. -/
abbrev Monomial : Type := List Power

namespace Monomial

/-- Two lists of exponents combined by `f`, the last exponent of the shorter one being repeated. -/
@[expose, specialize] def join (f : Power → Power → Power) : Monomial → Monomial → Monomial
  | [], b => b
  | a, [] => a
  | [s], b => b.map (f s)
  | a, [t] => a.map (f · t)
  | a :: b :: r, c :: d :: u => f a c :: join f (b :: r) (d :: u)

/-- A test that the value of `a` is at most that of `b` at all sizes. -/
@[expose] def ble : Monomial → Monomial → Bool
  | a, [] => a.sum ≤ 0
  | a, [t] => a.sum ≤ t
  | [], _ => true
  | [s], c :: d :: u => s ≤ c && ble [s] (d :: u)
  | a :: b :: r, c :: d :: u => a ≤ c && ble (b :: r) (d :: u)

/-- One more monomial, unless another one bounds it; those that it bounds are left out. -/
@[expose] def put (a : Monomial) (B : List Monomial) : List Monomial :=
  if a.all (·.deg = 0) || B.any (ble a) then B else a :: B.filter (!ble · a)

/-- Without the monomials that another one bounds. -/
@[expose] def maximal (A : List Monomial) : List Monomial := A.foldr put []

/-- The number of monomials that are kept. -/
@[expose] def room : Nat := 256

/-- The degree of the join of two monomials. -/
@[expose] def joinDeg : Monomial → Monomial → Nat
  | [], b => b.sum.deg
  | a, [] => a.sum.deg
  | [s], b => b.foldl (fun n t => n + max s.deg t.deg) 0
  | a, [t] => a.foldl (fun n s => n + max s.deg t.deg) 0
  | a :: b :: r, c :: d :: u => max a.deg c.deg + joinDeg (b :: r) (d :: u)

/-- The monomial of `B` whose join with `a` loses the fewest degrees. -/
@[expose] def closest (a : Monomial) (B : List Monomial) : Monomial :=
  (B.foldl (fun best b => let loss := 2 * joinDeg a b - b.sum.deg
    if best.all (loss < ·.1) then some (loss, b) else best) none).elim a (·.2)

/-- One more monomial is bounded; if there is no room, it is joined with the closest one. -/
@[expose] def absorb (a : Monomial) (B : List Monomial) : List Monomial :=
  if B.length < room || B.any (ble a) then put a B else put (join max a (closest a B)) B

/-- In increasing order of weights. -/
@[expose] def sorted (A : List Monomial) : List Monomial :=
  ((A.map fun a => (a.sum.weight, a)).mergeSort (·.1 ≤ ·.1)).map (·.2)

/-- Few monomials that bound the given ones; those of large degree, which bound others, are taken first. -/
@[expose] def prune (A : List Monomial) : List Monomial := (sorted A).foldr absorb []

/-- Few monomials that bound those of two lists: the shorter list is put into the longer one, and then the monomials of
the smallest degrees are absorbed by the others. -/
@[expose] def union (A B : List Monomial) : List Monomial :=
  let C := if A.length ≤ B.length then A.foldr put B else B.foldr put A
  if C.length ≤ room then C else
    let (low, high) := (sorted C).splitAt (C.length - room)
    low.foldr absorb high

/-- Monomials that bound the products of the monomials of two lists. -/
@[expose] def products (A B : List Monomial) : List Monomial :=
  if A = [] then B else if B = [] then A else prune (A.flatMap fun a => B.map (join (· + ·) a))

end Monomial

end QL
