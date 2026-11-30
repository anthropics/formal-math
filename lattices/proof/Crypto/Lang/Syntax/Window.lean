/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Placement
public import Crypto.Lang.Syntax.Cells

/-! # The qubits of wire arguments -/

namespace Crypto.Lang

variable {R W R' W' : Ctx} {Q Q' : List Shape} {r : R.Val} {w : W.Val} {s t : Shape}

theorem Var.first_add_le (v : Var Q s) : v.first + s.size ≤ numQubits Q := by
  induction v with
  | z => simp
  | s => simp; omega

theorem Var.first_add_size_le (u : Var Q s) (v : Var Q t) (h : u.ix < v.ix) : u.first + s.size ≤ v.first := by
  induction u generalizing t with
  | z => cases v <;> simp_all
  | s u ih => cases v with
    | z => simp at h
    | s v => have := ih v (by simpa using h); simp only [first]; omega

theorem Var.first_eq (u : Var Q s) (v : Var Q t) (h : u.ix = v.ix) : u.first = v.first := by
  obtain ⟨rfl, rfl⟩ := u.eq_of_ix_eq v h; rfl

namespace Wires

public theorem offset_add_le (p : Wires R W Q s) : p.path.offset r w + s.size ≤ p.shape.size := p.path.offset_add_le

public theorem first_add_le (p : Wires R W Q s) : p.first r w + s.size ≤ numQubits Q := by
  have := p.offset_add_le (r := r) (w := w); have := p.v.first_add_le; rw [first]; omega

/-- Wires are apart as parts of their variables if and only if they are distinct. -/
public theorem apart_iff {p : Wires R W Q s} {q : Wires R W Q t} : (p.span r w).Apart (q.span r w) ↔
    p.first r w + s.size ≤ q.first r w ∨ q.first r w + t.size ≤ p.first r w := by
  have := p.offset_add_le (r := r) (w := w); have := q.offset_add_le (r := r) (w := w)
  have := p.v.first_add_size_le q.v; have := q.v.first_add_size_le p.v; have := p.v.first_eq q.v
  rw [first, first]; simp only [Span.Apart] at *; omega

public theorem injective_of_apart {n : ℕ} {q : Fin n → Wires R W Q .one}
    (h : (List.ofFn fun j => (q j).span r w).Pairwise Span.Apart) : Function.Injective fun j => (q j).first r w :=
  Function.injective_iff_pairwise_ne.2 <| .of_lt fun _ _ lt e => by
    have := apart_iff.1 (List.pairwise_ofFn.1 h lt); simp at this e; omega

end Wires

public theorem exists_wire {j : ℕ} (h : j < numQubits Q) : ∃ s, ∃ v : Var Q s, ∃ j' < s.size, j = v.first + j' := by
  induction Q generalizing j with
  | nil => cases h
  | cons s Q ih =>
    by_cases hj : j < s.size
    · exact ⟨s, .z, j, hj, by simp⟩
    · obtain ⟨_, v, j', h', e⟩ := ih (j := j - s.size) (by simp at h; omega)
      exact ⟨_, .s v, j', h', by simp; omega⟩

namespace Args

variable (σ : Args (Wires R W Q) Q')

public theorem window_first (v : Var Q' s) {j : ℕ} (h : j < s.size) :
    σ.window r w (v.first + j) = (σ.get v).first r w + j := by
  induction v <;> cases σ <;> simp [*, Nat.add_assoc]

public theorem window_lt {j : ℕ} (h : j < numQubits Q') : σ.window r w j < numQubits Q := by
  obtain ⟨_, v, j, hj, rfl⟩ := exists_wire h
  have := (σ.get v).first_add_le (r := r) (w := w)
  rw [σ.window_first v hj]; omega

/-- The wires are distinct. -/
public abbrev Distinct (r : R.Val) (w : W.Val) : Prop := (σ.toList (Wires.span r w)).Pairwise Span.Apart

variable {σ}

public theorem Distinct.window_ne {p : Wires R W Q s} (h : (cons p σ).Distinct r w) {i j : ℕ} (hi : i < numQubits Q')
    (hj : j < s.size) : σ.window r w i ≠ p.first r w + j := by
  obtain ⟨_, v, i, hi', rfl⟩ := exists_wire hi
  have := Wires.apart_iff.1 ((List.pairwise_cons.1 h).1 _ (σ.mem_toList.2 ⟨_, v, rfl⟩))
  rw [σ.window_first v hi']; omega

public theorem Distinct.window_inj (h : σ.Distinct r w) {i j : ℕ} (hi : i < numQubits Q') (hj : j < numQubits Q')
    (e : σ.window r w i = σ.window r w j) : i = j := by
  induction σ generalizing i j with
  | nil => cases hi
  | cons p σ ih =>
    simp only [window, numQubits] at e hi hj
    split at e <;> split at e
    · omega
    · exact (h.window_ne (by omega) ‹_› e.symm).elim
    · exact (h.window_ne (by omega) ‹_› e).elim
    · have := ih (List.pairwise_cons.1 h).2 (by omega) (by omega) e; omega

public theorem Distinct.isPlacement (h : σ.Distinct r w) :
    Comp.IsPlacement (numQubits Q') (numQubits Q) (Comp.placement (σ.window r w) (numQubits Q') (numQubits Q)) :=
  Comp.isPlacement_placement (fun _ hi _ hj => h.window_inj hi hj) fun _ => σ.window_lt

end Args

public theorem Actuals.Apart.isPlacement {σ : Actuals R W Q R' W' Q'} (h : σ.Apart r w) :
    Comp.IsPlacement (numQubits Q') (numQubits Q) (Comp.placement (σ.q.window r w) (numQubits Q') (numQubits Q)) :=
  Args.Distinct.isPlacement h.2.1

end Crypto.Lang
