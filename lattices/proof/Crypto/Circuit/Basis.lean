/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Products
public import Crypto.Lang.Syntax.Window
public import Crypto.Words.BitVec
import Crypto.Util.ByRecursor
meta import Crypto.Lang.Tactic

/-! # Basis states of wires

A context of wires holds one bit in each cell of each shape. Wire places and argument lists are lenses on these
states, and the states are the bit strings of the right length. -/

namespace Crypto.Lang

variable {α : Type} {R W : Ctx} {Q Q' : List Shape} {s t : Shape}

namespace Shape

public instance fintype [Fintype α] : (s : Shape) → Fintype (s.Val α)
  | one => ‹_›
  | vec _ s => letI := s.fintype; inferInstanceAs (Fintype (_ → _))
  | prod s t => letI := s.fintype; letI := t.fintype; inferInstanceAs (Fintype (_ × _))

public instance decEq [DecidableEq α] : (s : Shape) → DecidableEq (s.Val α)
  | one => ‹_›
  | vec _ s => letI := s.decEq; inferInstanceAs (DecidableEq (_ → _))
  | prod s t => letI := s.decEq; letI := t.decEq; inferInstanceAs (DecidableEq (_ × _))

/-- All bits zero. -/
public abbrev zero (s : Shape) : s.Val Bool := s.const false

/-- The bitwise sum. -/
@[expose, simp, den] public def xor : (s : Shape) → s.Val Bool → s.Val Bool → s.Val Bool
  | one, x, y => Bool.xor x y
  | vec _ s, x, y => fun i => s.xor (x i) (y i)
  | prod s t, x, y => (s.xor x.1 y.1, t.xor x.2 y.2)

@[simp] public theorem xor_zero (x : s.Val Bool) : s.xor x s.zero = x := by
  induction s <;> simp [*]

public theorem xor_comm (x y : s.Val Bool) : s.xor x y = s.xor y x := by
  induction s with
  | one => exact Bool.xor_comm ..
  | vec _ _ ih => exact funext fun _ => ih ..
  | prod _ _ ih ih' => exact Prod.ext (ih ..) (ih' ..)

public theorem xor_assoc (x y z : s.Val Bool) : s.xor (s.xor x y) z = s.xor x (s.xor y z) := by
  induction s <;> simp [*]

@[simp] public theorem zero_xor (x : s.Val Bool) : s.xor s.zero x = x := by rw [xor_comm, xor_zero]

public theorem flat_xor (x y : s.Val Bool) {j : ℕ} (h : j < s.size) :
    s.flat false (s.xor x y) j = (s.flat false x j ^^ s.flat false y j) := by
  have (f g : ℕ → Bool) (a) : s.xor (s.read f a) (s.read g a) = s.read (fun j => f j ^^ g j) a := by
    clear h x y; induction s generalizing a <;> simp [*]
  conv_lhs => rw [← read_flat (d := false) x, ← read_flat (d := false) y, this, flat_read h, Nat.zero_add]

public theorem ofCells_cell (x : s.Val Bool) : s.ofCells (s.cell x) = x :=
  ext_flat false fun _ h => by rw [flat_ofCells _ _ h, cell_eq_flat false]

public theorem ofCells_eq {f} {x : s.Val Bool} (h : ∀ i, f i = s.cell x i) : s.ofCells f = x :=
  funext h ▸ ofCells_cell x

public theorem cell_xor (x y : t.Val Bool) (i) : t.cell (t.xor x y) i = (t.cell x i ^^ t.cell y i) := by
  simp only [cell_eq_flat false, flat_xor _ _ i.2]

end Shape

/-- `x ‖ y ↦ x ‖ y ⊕ f x` on the cells of a shape. -/
@[expose] public def Shape.query (s : Shape) {a b : ℕ} (f : BitVec a → BitVec b) (q : s.Val Bool) : s.Val Bool :=
  s.read (fun j => s.flat false q j ^^ (a ≤ j && (f (toBV fun i => s.flat false q i)).getLsbD (j - a))) 0

public theorem Shape.query_query {a b : ℕ} (h : a ≤ s.size) (f : BitVec a → BitVec b) (q : s.Val Bool) :
    s.query f (s.query f q) = q := by
  have e : (fun i : Fin a => s.flat false (s.query f q) i) = fun i : Fin a => s.flat false q i :=
    funext fun i => by simp [query, flat_read (i.2.trans_le h), i.2.not_ge]
  refine ext_flat false fun j hj => ?_
  rw [query, e]; simp [query, flat_read hj]

@[simp, den] public theorem Shape.query_block {a b : ℕ} (f : BitVec a → BitVec b) (q : (block a b).Val Bool) :
    (block a b).query f q = (q.1, fun j => q.2 j ^^ (f (toBV q.1)).getLsbD j) :=
  Prod.ext (funext fun i => by simp [query, flat, i.2.not_ge]) (funext fun j => by simp [query, flat])

/-- The basis states of the wires `Q`. -/
public abbrev Basis : List Shape → Type := Tuple (Shape.Val Bool)

namespace Basis

public instance fintype : (Q : List Shape) → Fintype (Basis Q)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: Q => letI := fintype Q; inferInstanceAs (Fintype (_ × _))

public instance decEq : (Q : List Shape) → DecidableEq (Basis Q)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: Q => letI := decEq Q; inferInstanceAs (DecidableEq (_ × _))

public theorem cons_eq_iff {x y : Basis (s :: Q)} : x = y ↔ x.1 = y.1 ∧ x.2 = y.2 := Prod.ext_iff

public theorem sum_cons {M : Type} [AddCommMonoid M] (f : Basis (s :: Q) → M) : ∑ x, f x = ∑ a, ∑ x, f (a, x) :=
  Fintype.sum_prod_type _

public theorem sum_nil {M : Type} [AddCommMonoid M] (f : Basis [] → M) :
    ∑ x, f x = f () := Fintype.sum_unique (ι := Unit) _

/-- The state whose wire `j` holds `f (a + j)`. -/
@[expose, simp] public def read (f : ℕ → Bool) : (Q : List Shape) → (a : ℕ) → Basis Q
  | [], _ => ()
  | s :: Q, a => (s.read f a, read f Q (a + s.size))

/-- The bit on wire `j`. -/
@[expose] public def bit : {Q : List Shape} → Basis Q → ℕ → Bool
  | [], _, _ => false
  | s :: _, x, j => if j < s.size then s.flat false x.1 j else bit x.2 (j - s.size)

public theorem bit_read {f : ℕ → Bool} {a j : ℕ} (h : j < numQubits Q) : (read f Q a).bit j = f (a + j) := by
  induction Q generalizing a j with
  | nil => cases h
  | cons s Q ih =>
    rw [bit, read]; split
    · exact Shape.flat_read ‹_›
    · rw [numQubits] at h; rw [ih (by omega)]; congr 1; omega

public theorem ext {x y : Basis Q} (h : ∀ j < numQubits Q, x.bit j = y.bit j) : x = y := by
  induction Q with
  | nil => rfl
  | cons s Q ih =>
    exact Prod.ext (Shape.ext_flat false fun j hj => by simpa [bit, hj] using h j (Nat.lt_add_right _ hj))
      (ih fun j hj => by simpa [bit] using h _ (Nat.add_lt_add_left hj s.size))

/-- The basis states as bit strings, wire `j` being bit `j`. -/
@[expose] public def equiv (Q : List Shape) : BitVec (numQubits Q) ≃ Basis Q where
  toFun x := read x.getLsbD Q 0
  invFun x := toBV fun j => x.bit j
  left_inv x := by ext j h; simp [bit_read h, h]
  right_inv x := ext fun j h => by simp [bit_read h, h]

@[simp] public theorem bit_equiv (x : BitVec (numQubits Q)) {j : ℕ} (h : j < numQubits Q) :
    (equiv Q x).bit j = x[j] := by
  simp [equiv, bit_read h, h]

/-- All wires zero. -/
@[expose, simp] public def zero : (Q : List Shape) → Basis Q
  | [] => ()
  | s :: Q => (s.zero, zero Q)

public theorem equiv_zero (Q : List Shape) : equiv Q 0 = zero Q := by
  refine ext fun j hj => (bit_equiv _ hj).trans ?_
  induction Q generalizing j with
  | nil => cases hj
  | cons s Q ih =>
    rw [zero, bit]; split
    · simp [Shape.flat_const, *]
    · simpa using ih _ (by rw [numQubits] at hj; omega)

/-- The first variable. -/
@[expose, simps] public def head (s : Shape) (Q : List Shape) : Lens (Basis (s :: Q)) (s.Val Bool) :=
  ⟨Prod.fst, fun q y => (y, q.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The first `m` wires of a register, as a bit string. -/
@[expose, simps] public def low {m N : ℕ} (h : m ≤ N) : Lens (Basis [.bits N]) (BitVec m) where
  get q := toBV fun i => q.1 (i.castLE h)
  put q y := (fun j => if j < m then y.getLsbD j else q.1 j, ())
  get_put q y := by ext; simp
  put_get q := Prod.ext (funext fun j => by by_cases hj : j < m <;> simp [hj]) rfl
  put_put q y z := Prod.ext (funext fun j => by by_cases hj : j < m <;> simp [hj]) rfl

end Basis

/-! ## Variables, places and arguments -/

variable (r : R.Val) (w : W.Val)

namespace Wires

by_recursor
/-- The bits on the wires. -/
@[expose, simp, den] public def get (x : Basis Q) : Wires R W Q s → s.Val Bool
  | ⟨v, p⟩ => p.get r w (v.get x)

by_recursor
/-- The state with the bits on the wires replaced. -/
@[expose, simp, den] public def put (x : Basis Q) : Wires R W Q s → s.Val Bool → Basis Q
  | ⟨v, p⟩, y => v.set x (p.put r w (v.get x) y)

variable (x : Basis Q) (p : Wires R W Q s)

@[simp, den] public theorem path_get : p.path.get r w (p.v.get x) = p.get r w x := rfl

@[simp, den] public theorem path_put (y) : p.v.set x (p.path.put r w (p.v.get x) y) = p.put r w x y := rfl

end Wires

/-- The callee's state. -/
public abbrev Args.getBits (x : Basis Q) (σ : Args (Wires R W Q) Q') : Basis Q' := σ.val (Wires.get r w x)

/-- The caller's state with the callee's written back. -/
@[expose, simp, den] public def Args.putBits : {Q' : List Shape} → Args (Wires R W Q) Q' → Basis Q → Basis Q' → Basis Q
  | _, nil, x, _ => x
  | _, cons p σ, x, y => σ.putBits (p.put r w x y.1) y.2

variable {r w}

theorem Var.flat_getBits (v : Var Q s) (x : Basis Q) {j : ℕ} (h : j < s.size) :
    s.flat false (v.get x) j = x.bit (v.first + j) := by
  induction v <;> simp [Basis.bit, Nat.add_assoc, *]

theorem Var.bit_setBits (v : Var Q s) (x : Basis Q) (y : s.Val Bool) (j : ℕ) : Basis.bit (v.set x y) j =
    if v.first ≤ j ∧ j < v.first + s.size then s.flat false y (j - v.first) else x.bit j := by
  induction v generalizing j with
  | z => simp only [Var.set, Basis.bit, first]; split <;> simp [*]
  | s v ih => simp only [Var.set, Basis.bit, first, ih, Nat.sub_sub]; split_ifs <;> first | rfl | omega

/-- The bit in cell `j` of data. -/
def Kind.bit : (k : Kind) → k.ValOf Bool → ℕ → Bool
  | data s, x, j => s.flat false x j
  | _, _, _ => false

public theorem Wires.flat_get (p : Wires R W Q s) (x : Basis Q) {j : ℕ} (h : j < s.size) :
    s.flat false (p.get r w x) j = x.bit (p.first r w + j) := by
  have := p.offset_add_le (r := r) (w := w)
  rw [first, Nat.add_assoc, ← p.v.flat_getBits x (by omega)]
  exact p.path.flat_get (φ := Kind.bit) (c := id) (fun _ _ _ => rfl) _ h

public theorem Wires.bit_put (p : Wires R W Q s) (x : Basis Q) (y : s.Val Bool) (j : ℕ) : (p.put r w x y).bit j =
    if p.first r w ≤ j ∧ j < p.first r w + s.size then s.flat false y (j - p.first r w) else x.bit j := by
  have := p.offset_add_le (r := r) (w := w)
  rw [put, Var.bit_setBits, first]
  split
  · refine (p.path.flat_put (φ := Kind.bit) (c := id) (fun _ _ _ => rfl) _ _ (show _ < p.shape.size by omega)).trans ?_
    rw [Kind.bit, Kind.bit, Kind.size, Var.flat_getBits _ _ (by omega), Nat.sub_sub]
    exact if_congr (by omega) rfl (congrArg _ (by omega))
  · exact (ite_eq_right (by omega)).symm

namespace Wires

variable (p : Wires R W Q s) (x : Basis Q) (y y' : s.Val Bool)

@[simp] public theorem get_put : p.get r w (p.put r w x y) = y :=
  Shape.ext_flat false fun j hj => by rw [p.flat_get _ hj, p.bit_put, ite_eq_left (by omega), Nat.add_sub_cancel_left]

@[simp] public theorem put_get : p.put r w x (p.get r w x) = x := Basis.ext fun j _ => by
    rw [p.bit_put]; split
    · rw [p.flat_get _ (by omega)]; congr 1; omega
    · rfl

@[simp] public theorem put_put : p.put r w (p.put r w x y) y' = p.put r w x y' :=
  Basis.ext fun j _ => by simp only [p.bit_put]; split <;> rfl

/-- The wires as a part of the state. -/
@[expose, simps] public def lens (r : R.Val) (w : W.Val) : Lens (Basis Q) (s.Val Bool) :=
  ⟨fun x => p.get r w x, fun x => p.put r w x, p.get_put, p.put_get, p.put_put⟩

end Wires

namespace Args

variable (σ : Args (Wires R W Q) Q')

public theorem bit_getBits (x : Basis Q) {j : ℕ} (h : j < numQubits Q') :
    (σ.getBits r w x).bit j = x.bit (σ.window r w j) := by
  induction σ generalizing j with
  | nil => cases h
  | cons p σ ih =>
    simp only [getBits, Basis.bit, window]; split
    · exact p.flat_get x ‹_›
    · exact ih (by rw [numQubits] at h; omega)

public theorem bit_putBits_of_ne (x : Basis Q) (y : Basis Q') {j : ℕ} (h : ∀ i < numQubits Q', σ.window r w i ≠ j) :
    (σ.putBits r w x y).bit j = x.bit j := by
  induction σ generalizing x with
  | nil => rfl
  | @cons s _ p σ ih =>
    rw [putBits, ih _ _ fun i hi => by simpa using h (s.size + i) (by simpa), p.bit_put, ite_eq_right fun hj => ?_]
    exact h (j - p.first r w) (by rw [numQubits]; omega) (by rw [window, ite_eq_left (by omega)]; omega)

variable {σ}

public theorem Distinct.bit_putBits (h : σ.Distinct r w) (x : Basis Q) (y : Basis Q') {j : ℕ} (hj : j < numQubits Q') :
    (σ.putBits r w x y).bit (σ.window r w j) = y.bit j := by
  induction σ generalizing x j with
  | nil => cases hj
  | cons p σ ih =>
    simp only [putBits, window, Basis.bit]; split
    · rw [bit_putBits_of_ne _ _ _ fun _ hi => h.window_ne hi ‹_›, p.bit_put, ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    · exact ih (List.pairwise_cons.1 h).2 _ _ (by rw [numQubits] at hj; omega)

/-- States that agree on the wires of `σ` and off them. -/
public theorem ext_window {x y : Basis Q} (on : ∀ i < numQubits Q', x.bit (σ.window r w i) = y.bit (σ.window r w i))
    (off : ∀ j < numQubits Q, (∀ i < numQubits Q', σ.window r w i ≠ j) → x.bit j = y.bit j) : x = y :=
  Basis.ext fun j hj => by
    by_contra e
    exact e (off j hj fun i hi e' => e (e' ▸ on i hi))

/-- The callee's wires as a part of the caller's. -/
@[expose, simps] public def Distinct.lens (h : σ.Distinct r w) : Lens (Basis Q) (Basis Q') where
  get x := σ.getBits r w x
  put := σ.putBits r w
  get_put x y := Basis.ext fun j hj => by rw [σ.bit_getBits _ hj, h.bit_putBits _ _ hj]
  put_get x := ext_window (fun i hi => by rw [h.bit_putBits _ _ hi, σ.bit_getBits _ hi])
    fun _ _ => σ.bit_putBits_of_ne _ _
  put_put x y y' := ext_window (σ := σ) (r := r) (w := w) (fun i hi => by simp only [h.bit_putBits _ _ hi])
    fun _ _ hj => by simp only [σ.bit_putBits_of_ne _ _ hj]

end Args

end Crypto.Lang
