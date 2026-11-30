/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Micro
public import QL.Host.Oblivious.BitOracle
import Mathlib.Algebra.Order.Star.Basic

/-! # The universal procedure: a program of the tree machine on a string of bits -/

public section

namespace QL.Machine

open Crypto Crypto.Lang QL.BinaryTree

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M n : ℕ}

/-- In a copy of the given heap, `fuel` steps `e₁` from the first `len` bits of `x` and the program `c`. -/
@[expose] proc univOf (M n : ℕ) (e₁ : Code Θ M) (in x : vec n) (in c : vec M) (in fuel len : vec n) (in top₀ : vec M)
    (in A₀ B₀ : vec M (vec M)) (size M n) (var y : vec n) using Θ :=
  var top : vec M
  var A : vec M (vec M)
  var B : vec M (vec M)
  var s : vec M
  var t : vec M
  var u : vec M
  copyMem M top₀ A₀ B₀
  alloc M c s u
  pushBits M n len x t
  alloc M t u s
  repeatOf M n e₁ fuel s
  get A s t
  readBits M n t A B y

/-- The classical arguments: program, the two masks, the heap, the sizes. -/
abbrev RU (M n : ℕ) : Ctx :=
  [.vec M, .vec n, .vec n, .vec M, .data (.vec M (.vec M .one)), .data (.vec M (.vec M .one)), .nat M, .nat n]

/-- The distinct parts of the step. -/
@[expose] def stepParts : List TreeEx := stepEx.parts.eraseDups

theorem length_stepParts : stepParts.length = 71 := by decide +kernel

/-- The step is its own last part. -/
@[expose] def stepLast : Fin stepParts.length := ⟨70, length_stepParts ▸ by decide⟩

theorem does_step : Does (micro (Θ := Θ) M stepParts stepLast) 71 (stepEx.eval ·) := by
  have last_eq : stepParts[stepLast] = stepEx := by decide +kernel
  have sorted : Sorted stepParts := by decide +kernel
  exact length_stepParts ▸ last_eq ▸ does_micro sorted stepLast

/-- The universal procedure. -/
@[expose] def univ (M n : ℕ) : Stmt Θ (.vec n :: RU M n) [.vec n] [] := univOf M n (micro M stepParts stepLast)

variable {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {ξ : Θ.Lift Θ'}

private theorem obl_univOf {e₁ : Code Θ M} (h : e₁.Oblivious ξ (.cons false (.cons true .nil))) :
    (univOf M n e₁).Oblivious ξ (.cons true (.classical (RU M n))) := by
  simp [univOf, obl_rounds _ h]

theorem obl_univ : (univ (Θ := Θ) M n).Oblivious ξ (.cons true (.classical (RU M n))) := obl_univOf (obl_microOf ..)

/-- The first `k` of `n` places. -/
abbrev mask (n k : ℕ) : Fin n → Word := fun j => bitW (j < k)

theorem filter_mask_ne_zero (n k : ℕ) : (List.finRange n).filter (mask n k · ≠ 0) = (List.finRange n).take k := by
  have sorted : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
  refine (sorted.filter _).eq_of_mem_iff (sorted.sublist (List.take_sublist ..)) fun j => ?_
  simp [List.mem_take_iff_getElem, bitW, Fin.ext_iff]

theorem filter_mask (x : Fin n → Word) (k : ℕ) :
    ((List.finRange n).filter (mask n k · ≠ 0)).map (fun j => decide (x j ≠ 0)) =
      (List.ofFn fun j => decide (x j ≠ 0)).take k := by
  rw [filter_mask_ne_zero, List.ofFn_eq_map, List.map_take]

/-- The law: with room for `n` steps, `univ` returns the answer of the program. -/
theorem den_univ {m : Mem.Val M} {g : Heap} {c : Fin M → Word} {P : BinaryTree} (h : Good m g) (hc : g.Pts c P)
    (room : g.top + 72 * n + 2 ≤ M) {fuel len : ℕ} (hf : fuel ≤ n) (x y : Fin n → Word) :
    ⟦univ (Θ := Θ) M n⟧ (x, c, fun j => bitW (j.1 < fuel), fun j => bitW (j.1 < len), m.top, m.A, m.B, (), (), ())
      (y, ()) = .done (fun j => bitW ((answer P fuel ((List.ofFn fun i => decide (x i ≠ 0)).take len)).getD j false),
        ()) := by
  obtain ⟨u, m₁, g₁, frames, good₁, ext₁, hu⟩ := h.alloc (Θ := Θ) hc g.pts_nil (by omega) fun _ => 0
  have used₁ : g₁.top ≤ g.top + 1 := ext₁.le'
  obtain ⟨t, m₂, g₂, pushes, good₂, ext₂, ht⟩ :=
    good₁.pushBits (Θ := Θ) (mask n len) x (by omega) fun _ => 0
  have used₂ : g₂.top ≤ g₁.top + (n + 1) := ext₂.le'
  obtain ⟨s, m₃, g₃, pairs, good₃, ext₃, hs⟩ := good₂.alloc (Θ := Θ) ht (hu.mono ext₂) (by omega) fun _ => 0
  have used₃ : g₃.top ≤ g₂.top + 1 := ext₃.le'
  obtain ⟨s', m₄, g₄, steps, good₄, -, hs'⟩ :=
    (does_step (Θ := Θ)).rounds (mask n fuel) good₃ hs (by omega)
  obtain ⟨a, _, gets, ha, -⟩ := good₄.get (Θ := Θ) hs'
  have count_fuel : (List.finRange n).countP (mask n fuel · ≠ 0) = fuel := by
    rw [List.countP_eq_length_filter, filter_mask_ne_zero, List.length_take, List.length_finRange, min_eq_left hf]
  rw [iterate_stepEx, hd_cons, count_fuel, filter_mask] at ha
  have reads := good₄.readBits (Θ := Θ) ha y
  have copies := den_copyMem (Θ := Θ) m { top := fun _ => 0, A := fun _ _ => 0, B := fun _ _ => 0 }
  have parts (m : Mem.Val M) : m = { top := m.top, A := m.A, B := m.B } := rfl
  rw [parts m] at copies frames
  rw [parts m₁] at frames pushes
  rw [parts m₂] at pushes pairs
  rw [parts m₃] at pairs steps
  rw [parts m₄] at steps
  dsimp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at copies frames pushes pairs steps gets reads ⊢
  run_proc [univ, univOf, copies, frames, pushes, pairs, steps, gets, reads, answer]

/-- The universal circuit: it adds to the first register the answer of the program on the bits of the second. -/
@[expose] def univCirc (Θ : QSig Ω Ξ) (M n : ℕ) (pos : 0 < n) : Circ Θ (RU M n) [.bits n, .bits n] :=
  let z : Sz (RU M n) [] n := .var (.s (.s (.s (.s (.s (.s (.s .z)))))))
  (univ (Θ := Θ) M n).bitOracle (fun _ => none) obl_univ z z pos

/-- With room for `n` steps, the circuit adds the answer of the program. -/
theorem xors_univCirc {m : Mem.Val M} {g : Heap} {c : Fin M → Word} {P : BinaryTree} (h : Good m g) (hc : g.Pts c P)
    (room : g.top + 72 * n + 2 ≤ M) {fuel len : ℕ} (hf : fuel ≤ n) (pos : 0 < n) (F : Θ.QOracle) :
    (univCirc Θ M n pos).Xors F
      (c, fun j => bitW (j.1 < fuel), fun j => bitW (j.1 < len), m.top, m.A, m.B, (), (), ())
      fun q j => (answer P fuel ((List.ofFn q.1).take len)).getD j false := by
  refine Stmt.xors_bitOracle (O := fun _ _ => 0) (R := RU M n) (pos := pos) nofun
    (r := (c, fun j => bitW (j.1 < fuel), fun j => bitW (j.1 < len), m.top, m.A, m.B, (), (), ()))
    (f := fun x j => (answer P fuel ((List.ofFn x).take len)).getD j false) fun x =>
      ⟨_, congrArg _ (den_univ h hc room hf ..), fun j => ?_⟩
  simp only [decide_bitW_ne_zero]
  cases List.getD _ _ _ <;> rfl

/-- The universal circuit has one text. -/
theorem code_univCirc (Θ Θ' : QSig Ω Ξ) (M n M' n' pos pos' E) :
    (univCirc Θ M n pos).toStmt.code E = (univCirc Θ' M' n' pos').toStmt.code E := by kernel_rfl

end QL.Machine
