/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Shapes: the layouts of arrays of words or of qubits -/

namespace Crypto.Lang

/-- An entry of block `i` lies below the end of the blocks. -/
public theorem mul_add_lt {i j a b : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b :=
  (Nat.add_lt_add_left hj _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right b hi)

public theorem slice_end_le {o l n : ℕ} (h : o + l ≤ n) (z : ℕ) : o * z + l * z ≤ n * z :=
  Nat.add_mul .. ▸ Nat.mul_le_mul_right z h

public theorem elem_end_le {i n : ℕ} (h : i < n) (z : ℕ) : i * z + z ≤ n * z :=
  Nat.succ_mul .. ▸ Nat.mul_le_mul_right z h

/-- A layout of cells: one cell, `n` copies of a layout, or two layouts in a row. -/
public inductive Shape : Type where
  | one
  | vec (n : ℕ) (s : Shape)
  | prod (a b : Shape)

namespace Shape

/-- `n` single cells. -/
public abbrev bits (n : ℕ) : Shape := vec n one

/-- The cells `x ‖ y` of a query and its answer. -/
public abbrev block (a b : ℕ) : Shape := prod (bits a) (bits b)

/-- The values of a shape whose cells hold elements of `α`. -/
@[expose, implicit_reducible] public def Val (α : Type) : Shape → Type
  | one => α
  | vec n s => Fin n → s.Val α
  | prod a b => a.Val α × b.Val α

/-- The number of cells. -/
@[expose, simp, implicit_reducible] public def size : Shape → ℕ
  | one => 1
  | vec n s => n * s.size
  | prod a b => a.size + b.size

variable {α : Type}

/-- The value laid out in `f` from position `a` on. -/
@[expose, simp] public def read (f : ℕ → α) : (s : Shape) → (a : ℕ) → s.Val α
  | one, a => f a
  | vec _ s, a => fun i => s.read f (a + i * s.size)
  | prod s t, a => (s.read f a, t.read f (a + s.size))

/-- The value with `x` in every cell. -/
@[expose, simp] public def const (x : α) : (s : Shape) → s.Val α
  | one => x
  | vec _ s => fun _ => s.const x
  | prod s t => (s.const x, t.const x)

/-- The content of cell `j` of a value (`d` past the end). -/
@[expose] public def flat (d : α) : (s : Shape) → s.Val α → ℕ → α
  | one, x, _ => x
  | vec n s, x, j => if h : j / s.size < n then s.flat d (x ⟨_, h⟩) (j % s.size) else d
  | prod s t, x, j => if j < s.size then s.flat d x.1 j else t.flat d x.2 (j - s.size)

/-- Two shapes with the same cells in the same order; a single cell corresponds only to itself. -/
public structure Iso (s t : Shape) : Type 1 where
  /-- the same cells, viewed at `t` -/
  hom : {α : Type} → s.Val α → t.Val α
  /-- the same cells, viewed at `s` -/
  inv : {α : Type} → t.Val α → s.Val α
  size_eq : s.size = t.size
  hom_read : ∀ {α : Type} (f : ℕ → α) (a : ℕ), hom (s.read f a) = t.read f a
  inv_read : ∀ {α : Type} (f : ℕ → α) (a : ℕ), inv (t.read f a) = s.read f a
  one_iff : s = one ↔ t = one := by simp

namespace Iso

variable {s t s' t' : Shape}

/-- The inverse view. -/
@[expose, simps] public def symm (e : Iso s t) : Iso t s :=
  ⟨e.inv, e.hom, e.size_eq.symm, e.inv_read, e.hom_read, e.one_iff.symm⟩

/-- The identity view. -/
@[expose, simps] public def refl (s : Shape) : Iso s s := ⟨id, id, rfl, fun _ _ => rfl, fun _ _ => rfl, .rfl⟩

/-- A vector at an equal length. -/
@[expose, simps] public def cast {m n : ℕ} (h : m = n) (s : Shape) : Iso (vec m s) (vec n s) where
  hom x i := x (i.cast h.symm)
  inv x i := x (i.cast h)
  size_eq := h ▸ rfl
  hom_read _ _ := rfl
  inv_read _ _ := rfl

/-- A vector of `a * b` entries as `a` blocks of `b`. -/
@[expose, simps] public def chunk (a b : ℕ) (s : Shape) : Iso (vec (a * b) s) (vec a (vec b s)) where
  hom x i j := x (finProdFinEquiv (i, j))
  inv x k := x k.divNat k.modNat
  size_eq := Nat.mul_assoc ..
  hom_read f p := by
    funext i j; simp only [read, size, finProdFinEquiv_apply_val]; congr 1
    rw [Nat.add_mul, Nat.mul_comm b, Nat.mul_assoc]; omega
  inv_read f p := by
    funext k; simp only [read, size, Fin.coe_divNat, Fin.coe_modNat]; congr 1
    rw [Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']

/-- A vector of `a + b` entries as its first `a` and its last `b`. -/
@[expose, simps] public def split (a b : ℕ) (s : Shape) : Iso (vec (a + b) s) (prod (vec a s) (vec b s)) where
  hom x := (fun i => x (i.castAdd b), fun i => x (i.natAdd a))
  inv x := Fin.append x.1 x.2
  size_eq := Nat.add_mul ..
  hom_read f p := by simp [Nat.add_mul, Nat.add_assoc]
  inv_read f p := by
    funext k; induction k using Fin.addCases <;> simp [Nat.add_mul, Nat.add_assoc]

/-- A view of each entry. -/
@[expose, simps] public def vec (n : ℕ) (e : Iso s t) : Iso (vec n s) (vec n t) where
  hom x i := e.hom (x i)
  inv x i := e.inv (x i)
  size_eq := by simp [e.size_eq]
  hom_read f p := by simp [e.hom_read, e.size_eq]
  inv_read f p := by simp [e.inv_read, e.size_eq]

/-- A view of each component. -/
@[expose, simps] public def prod (e : Iso s t) (e' : Iso s' t') : Iso (prod s s') (prod t t') where
  hom x := (e.hom x.1, e'.hom x.2)
  inv x := (e.inv x.1, e'.inv x.2)
  size_eq := by simp [e.size_eq, e'.size_eq]
  hom_read f p := by simp [e.hom_read, e'.hom_read, e.size_eq]
  inv_read f p := by simp [e.inv_read, e'.inv_read, e.size_eq]

end Iso

/-! ## Cells -/

variable {f g : ℕ → α} {d : α}

public theorem read_congr {s : Shape} {a b : ℕ} (h : ∀ j < s.size, f (a + j) = g (b + j)) :
    s.read f a = s.read g b := by
  induction s generalizing a b with
  | one => exact h 0 Nat.one_pos
  | vec n s ih => exact funext fun i => ih fun j hj => by simpa [Nat.add_assoc] using h _ (mul_add_lt i.2 hj)
  | prod s t ih ih' =>
    exact Prod.ext (ih fun j hj => h j (Nat.lt_add_right _ hj))
      (ih' fun j hj => by simpa [Nat.add_assoc] using h _ (Nat.add_lt_add_left hj s.size))

public theorem flat_read {s : Shape} {a j : ℕ} (h : j < s.size) : s.flat d (s.read f a) j = f (a + j) := by
  induction s generalizing a j with
  | one => obtain rfl : j = 0 := by simpa using h
           rfl
  | vec n s ih =>
    have hs : 0 < s.size := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
    rw [flat, dite_eq_left (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ h)), read, ih (Nat.mod_lt _ hs), Nat.add_assoc,
      Nat.div_add_mod']
  | prod s t ih ih' =>
    rw [flat, read]; split
    · exact ih ‹_›
    · rw [size] at h; rw [ih' (by omega)]; congr 1; omega

public theorem read_flat {s : Shape} (x : s.Val α) : s.read (s.flat d x) 0 = x := by
  induction s with
  | one => rfl
  | vec n s ih =>
    funext i
    refine (read_congr fun j hj => ?_).trans (ih (x i))
    have e : (i * s.size + j) / s.size = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    simp [flat, e, Nat.mod_eq_of_lt hj]
  | prod s t ih ih' =>
    exact Prod.ext ((read_congr fun j hj => by simp [flat, hj]).trans (ih x.1))
      ((read_congr fun j hj => by simp [flat]).trans (ih' x.2))

/-- A value is determined by its cells. -/
public theorem ext_flat (d : α) {s : Shape} {x y : s.Val α} (h : ∀ j < s.size, s.flat d x j = s.flat d y j) :
    x = y := by
  rw [← read_flat (d := d) x, ← read_flat (d := d) y]
  exact read_congr (by simpa using h)

public theorem flat_const {s : Shape} (x : α) {j : ℕ} (h : j < s.size) : s.flat d (s.const x) j = x := by
  have : s.const x = s.read (fun _ => x) 0 := by
    generalize 0 = a; clear h
    induction s generalizing a with
    | one => rfl
    | vec _ _ ih => exact funext fun _ => ih _
    | prod _ _ ih ih' => exact Prod.ext (ih _) (ih' _)
  rw [this, flat_read h]

@[simp] public theorem Iso.inv_hom {s t : Shape} (e : s.Iso t) [Inhabited α] (x : s.Val α) : e.inv (e.hom x) = x := by
  rw [← read_flat (d := default) x, e.hom_read, e.inv_read]

@[simp] public theorem Iso.hom_inv {s t : Shape} (e : s.Iso t) [Inhabited α] (x : t.Val α) : e.hom (e.inv x) = x :=
  e.symm.inv_hom x

variable {s : Shape}

/-- Cell `j`. -/
@[expose] public def cell : (s : Shape) → s.Val α → Fin s.size → α
  | one, x, _ => x
  | vec _ s, x, j => s.cell (x j.divNat) j.modNat
  | prod s t, x, j => j.addCases (s.cell x.1) (t.cell x.2)

/-- The value with the given cells. -/
@[expose] public def ofCells : (s : Shape) → (Fin s.size → α) → s.Val α
  | one, f => f ⟨0, Nat.one_pos⟩
  | vec _ s, f => fun i => s.ofCells fun j => f (finProdFinEquiv (i, j))
  | prod s t, f => (s.ofCells fun j => f (j.castAdd _), t.ofCells fun j => f (j.natAdd _))

theorem cell_read (f : ℕ → α) (a : ℕ) (j : Fin s.size) : s.cell (s.read f a) j = f (a + j) := by
  induction s generalizing a with
  | one => obtain ⟨_ | _, h⟩ := j; exacts [rfl, nomatch h]
  | vec n s ih => simp [cell, ih, Nat.add_assoc, Nat.div_add_mod']
  | prod s t ih ih' => induction j using Fin.addCases <;> simp [cell, ih, ih', Nat.add_assoc]

theorem ofCells_add (f : ℕ → α) (a : ℕ) : s.ofCells (fun j => f (a + j)) = s.read f a := by
  induction s generalizing a with
  | one => rfl
  | vec n s ih => funext i; simp only [ofCells, read, ← ih, finProdFinEquiv_apply_val]; congr; funext j; grind
  | prod s t ih ih' => simp [ofCells, ← ih, ← ih', Nat.add_assoc]

/-- A shape that is not a single cell as the vector of its cells. -/
@[expose, simps] public def flatten (s : Shape) (h : s ≠ one) : s.Iso (vec s.size one) where
  hom := s.cell
  inv := s.ofCells
  size_eq := (Nat.mul_one _).symm
  hom_read f a := funext fun j => by simp [cell_read]
  inv_read f a := by rw [← ofCells_add (s := s)]; simp
  one_iff := by simp [h]

public theorem cell_eq_flat (d : α) (x : s.Val α) (j : Fin s.size) : s.cell x j = s.flat d x j := by
  conv_lhs => rw [← read_flat (d := d) x, cell_read, Nat.zero_add]

public theorem flat_ofCells (d : α) (f : Fin s.size → α) {j : ℕ} (h : j < s.size) :
    s.flat d (s.ofCells f) j = f ⟨j, h⟩ := by
  have := ofCells_add (s := s) (fun j => if h : j < s.size then f ⟨j, h⟩ else d) 0
  simp only [Nat.zero_add, Fin.is_lt, dite_true] at this
  rw [this, flat_read h]; simp [h]

end Shape

/-! ## Slices of vectors -/

variable {α : Type} {n : ℕ}

/-- The `l` entries of `f` from `o` on. -/
@[expose] public def slice (o l : ℕ) (h : o + l ≤ n) (f : Fin n → α) : Fin l → α := fun j => f ⟨o + j, by omega⟩

/-- `f` with its `l` entries from `o` on replaced by `g`. -/
@[expose] public def splice (o : ℕ) {l : ℕ} (f : Fin n → α) (g : Fin l → α) : Fin n → α :=
  fun j => if h : o ≤ j ∧ j < o + l then g ⟨j - o, by omega⟩ else f j

variable {o l : ℕ} (h : o + l ≤ n) (x : Fin n → α)

@[simp] public theorem splice_slice : splice o x (slice o l h x) = x := by
  funext j; simp only [splice, slice]; split <;> congr; omega

/-- Writing an entry of a slice is writing an entry of the vector. -/
public theorem splice_update_slice (i : Fin l) (a : α) :
    splice o x (Function.update (slice o l h x) i a) = Function.update x ⟨o + i, by omega⟩ a := by
  funext j; grind [splice, slice]

end Crypto.Lang
