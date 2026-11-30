/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Formulas.Flips
public import CryptoConsistency.MachineToCircuit.Plans.Plan
public import Crypto.Util.Omega

/-! # Grids of formulas

A `Grid` has, in each row, one formula for each element of a finite type. The leaves are read from wires that are
affine in round and row. Each formula lies in a stretch of wires of the same length, so that the wire of its value is
affine too (`Grid.wireAt`). -/

namespace Crypto.Complexity.Plans

open Formulas

variable {n t r : ℕ}

/-- A flip on forms is an item. -/
public theorem Item.eval_raw (f : Flip Affine) : Item.eval n t r f.raw = (f.map (Affine.eval n t r)).raw := by
  cases f <;> rfl

/-- `rows` rows of one formula for each element of `J`, of size at most `span + 1`, and the wires of the leaves. -/
public structure Grid (J L : Type) : Type where
  rows : LenExpr
  span : ℕ
  leaf : L → Affine
  formula : J → Formula L
  fits : ∀ j, (formula j).size ≤ span + 1

namespace Grid

variable {J L : Type} [Fintype J]

/-- The first wire of the stretch for `j` in row `r`, when stretches of `s + 1` wires are laid from wire `b`. -/
@[expose] public noncomputable def wire (s b r : ℕ) (j : J) : ℕ :=
  b + Fintype.card J * (s + 1) * r + (s + 1) * Fintype.equivFin J j

theorem wire_add_le {s b r m : ℕ} (h : r < m) (j : J) :
    wire s b r j + (s + 1) ≤ b + Fintype.card J * (s + 1) * m := by
  have := Nat.mul_le_mul_left (Fintype.card J * (s + 1)) h
  have := Nat.mul_le_mul_left (s + 1) (Fintype.equivFin J j).2
  unfold wire; nlinarith

/-- The wires of the first `m` rows lie below row `m`. -/
public theorem wire_lt {s b r m : ℕ} (h : r < m) (j : J) : wire s b r j < b + Fintype.card J * (s + 1) * m :=
  (Nat.lt_add_of_pos_right s.succ_pos).trans_le (wire_add_le h j)

/-- The wires of a row lie from its start on. -/
public theorem le_wire (s b r : ℕ) (j : J) : b + Fintype.card J * (s + 1) * r ≤ wire s b r j := Nat.le_add_right ..

/-- Rows may be counted from a later one. -/
public theorem wire_add (s b k r : ℕ) (j : J) : wire s b (k + r) j = wire s (b + Fintype.card J * (s + 1) * k) r j := by
  simp only [wire, Nat.mul_add]; omega

/-- `wire` as a form in round and row, for stretches laid from wire `c + a·t`. -/
@[expose] public noncomputable def wireAt (s : ℕ) (c a : LenExpr) (j : J) : Affine :=
  ⟨.add c (.const (wire s 0 0 j)), a, .const (Fintype.card J * (s + 1))⟩

/-- The form gives the wire. -/
@[simp] public theorem eval_wireAt (s : ℕ) (c a : LenExpr) (j : J) :
    (wireAt s c a j).eval n t r = wire s (c.eval n + a.eval n * t) r j := by
  simp only [wireAt, wire, Affine.eval, LenExpr.eval]; omega

variable (G : Grid J L)

/-- The wires of a row. -/
public abbrev stride : ℕ := Fintype.card J * (G.span + 1)

/-- The wires of the grid. -/
public abbrev size : LenExpr := .mul (.const G.stride) G.rows

/-- The elements of `J` in the order of their stretches. -/
@[expose] public noncomputable def order (J : Type) [Fintype J] : List J := .ofFn (Fintype.equivFin J).symm

/-- The rows and places, in the order of their stretches. -/
public noncomputable abbrev cells (n : ℕ) : List (ℕ × J) :=
  (List.range (G.rows.eval n)).flatMap fun r => (order J).map (r, ·)

/-- The flips of the formulas in round `t`, laid from wire `b`. -/
@[expose] public noncomputable def flips (n t b : ℕ) : List (Flip ℕ) :=
  (G.cells n).flatMap fun p => (G.formula p.2).flips (fun l => (G.leaf l).eval n t p.1) (wire G.span b p.1 p.2)

/-- The loop that lays them from wire `c + a·t`. -/
@[expose] public noncomputable def loop (c a : LenExpr) : Rows :=
  ⟨G.rows, (order J).flatMap fun j =>
    ((G.formula j).flipsBy Affine.add G.leaf (wireAt G.span c a j)).map Flip.raw⟩

/-- In round `t` all leaves lie below wire `b`. -/
public abbrev ReadsBelow (n t b : ℕ) : Prop := ∀ r < G.rows.eval n, ∀ l, (G.leaf l).eval n t r < b

variable {G} {b : ℕ}

theorem forall_mem_cells {p : ℕ × J → Prop} : (∀ q ∈ G.cells n, p q) ↔ ∀ r < G.rows.eval n, ∀ j, p (r, j) := by
  simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, order, List.forall_mem_ofFn_iff,
    (Fintype.equivFin J).symm.surjective.forall]

theorem inside : ∀ p ∈ G.cells n,
    b ≤ wire G.span b p.1 p.2 ∧ wire G.span b p.1 p.2 + (G.formula p.2).size ≤ b + G.size.eval n :=
  forall_mem_cells.2 fun _ hr j =>
    ⟨le_of_add_le_left (le_wire ..), (Nat.add_le_add_left (G.fits j) _).trans (wire_add_le hr j)⟩

theorem ordered :
    (G.cells n).Pairwise fun p q => wire G.span b p.1 p.2 + (G.formula p.2).size ≤ wire G.span b q.1 q.2 := by
  refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, List.pairwise_lt_range.imp fun {r r'} lt => ?_⟩
  · refine List.pairwise_map.2 (List.pairwise_ofFn.2 fun i i' lt => ?_)
    have := Nat.mul_le_mul_left (G.span + 1) (Nat.succ_le_of_lt lt)
    have := G.fits ((Fintype.equivFin J).symm i)
    simp only [wire, Equiv.apply_symm_apply, Nat.mul_succ] at *; omega
  · exact List.forall_mem_map.2 fun j _ => List.forall_mem_map.2 fun j' _ =>
      (Nat.add_le_add_left (G.fits j) _).trans (le_add_right (wire_add_le lt j))

variable (h : G.ReadsBelow n t b)
include h

theorem reads : ∀ p ∈ G.cells n, ∀ l, (G.leaf l).eval n t p.1 < b := forall_mem_cells.2 fun r hr _ => h r hr

/-- The flips fit all wires that include those of the grid. -/
public theorem fits_flips {lo N : ℕ} (low : lo ≤ b) (high : b + G.size.eval n ≤ N) :
    ∀ f ∈ G.flips n t b, Gates.Fits lo N f.raw :=
  List.forall_mem_flatMap.2 fun p hp f hf => have ⟨above, below⟩ := inside p hp
    (Formula.fits_flips _ (fun l => (reads h p hp l).trans_le above) (below.trans high) f hf).mono (low.trans above)
      le_rfl

/-- On zero wires the grid writes only its own wires, and each value stands on the first wire of its stretch. -/
public theorem run_flips {V : ℕ → Bool} (zero : ZeroFrom b V) : let V' := (G.flips n t b).foldl Flip.run V
    Confined b (b + G.size.eval n) V V' ∧ ∀ r < G.rows.eval n, ∀ j,
      V' (wire G.span b r j) = (G.formula j).evalBy fun l => V ((G.leaf l).eval n t r) :=
  (Formula.run_flatMap_flips (reads h) (Nat.le_add_right ..) inside ordered zero).imp_right forall_mem_cells.1

omit h in
variable (G) in
/-- The loop unrolls to the flips of the formulas. -/
public theorem unroll_loop (c a : LenExpr) :
    (G.loop c a).unroll n t = (G.flips n t (c.eval n + a.eval n * t)).map Flip.raw := by
  simp only [loop, flips, Loop.unroll, List.flatMap_assoc, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun j _ => ?_
  simp only [Item.eval_raw, ← List.map_eq_flatMap]
  rw [← Function.comp_def Flip.raw, ← List.map_map, Formula.map_flipsBy fun a k => a.eval_add .., eval_wireAt]

end Grid

end Crypto.Complexity.Plans
