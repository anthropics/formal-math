/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Heap

/-! # Numbers and lists of numbers read from the heap -/

public section

namespace QL.Machine

open Crypto Crypto.Lang QL.BinaryTree

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M n : ℕ}

/-- `p := tl p` -/
@[expose] proc advance (M : ℕ) (size M) (in B : vec M (vec M)) (var p : vec M) :=
  var t : vec M
  get B p t
  copy t p

/-- `y j := [j < un p]` -/
@[expose] proc toMask (M n : ℕ) (size M n) (in p : vec M) (in B : vec M (vec M)) (var y : vec n) :=
  var q : vec M
  copy p q
  round : for b in y do
    var c : word := 0
    test q c
    b := c &&& 1
    advance M B q

/-- `y j := [j = un p]` -/
@[expose] proc toHot (M n : ℕ) (size M n) (in p : vec M) (in B : vec M (vec M)) (var y : vec n) :=
  toMask M n p B y
  var was : word := 1
  for b in y do
    let u : word := b
    b := was &&& (u ^^^ 1)
    was := u

/-- Row `j` marks the number at place `j` of the list `p`; it is zero past the end. -/
@[expose] proc toRows (M n : ℕ) (size M n) (in p : vec M) (in A B : vec M (vec M)) (var y : vec n (vec n)) :=
  var q : vec M
  copy p q
  round : for row in y do
    var t : vec M
    var c : word := 0
    get A q t
    toHot M n t B row
    test q c
    if c = 0 then row := 0
    advance M B q

variable {g : Heap} {m : Mem.Val M} {p : Fin M → Word} {v : BinaryTree}

theorem Good.advance (h : Good m g) (hp : g.Pts p v) :
    ∃ p', ⟦advance (Θ := Θ) M⟧ { B := m.B } { p } = .done { p := p' } ∧ g.Pts p' v.tl := by
  obtain ⟨a, b, gets, -, hb⟩ := h.get (Θ := Θ) hp
  exact ⟨b, by run_proc [Machine.advance, fun out => (gets out).2], hb⟩

/-- The pointers met on a walk down the right spine. -/
theorem Good.walk (h : Good m g) (hp : g.Pts p v) : ∃ q : ℕ → Fin M → Word, q 0 = p ∧ ∀ j, g.Pts (q j) (tl^[j] v) ∧
    ⟦Machine.advance (Θ := Θ) M⟧ { B := m.B } { p := q j } = .done { p := q (j + 1) } := by
  choose next runs points using fun j (p : {p : Fin M → Word // g.Pts p (tl^[j] v)}) => h.advance (Θ := Θ) p.2
  let q (j : ℕ) : {p : Fin M → Word // g.Pts p (tl^[j] v)} :=
    j.rec ⟨p, hp⟩ fun j p => ⟨next j p, Function.iterate_succ_apply' tl j v ▸ points j p⟩
  exact ⟨fun j => (q j).1, rfl, fun j => ⟨(q j).2, runs j (q j)⟩⟩

theorem Good.toMask (h : Good m g) (hp : g.Pts p v) (y : Fin n → Word) :
    ⟦toMask (Θ := Θ) M n⟧ { p, B := m.B } { y } = .done { y := fun j => bitW (j < v.un) } := by
  obtain ⟨q, rfl, hq⟩ := h.walk (Θ := Θ) hp
  run_proc [Machine.toMask]
  rw [forM_pass (x := y) (y := fun j => bitW (j < v.un)) (fun z i => (q i, z, ())) rfl ?round]
  case round =>
    intro i z _
    run_proc [Machine.toMask.round, h.test (hq i).1, (hq i).2, iterate_tl_eq_nil]
    by_cases past : v.un ≤ i <;> simp [past, Nat.not_le.1, Nat.not_lt.2, bitW]
    rfl
  rfl

theorem Good.toHot (h : Good m g) (hp : g.Pts p v) (y : Fin n → Word) :
    ⟦toHot (Θ := Θ) M n⟧ { p, B := m.B } { y } = .done { y := fun j => bitW (j = v.un) } := by
  run_proc [Machine.toHot, h.toMask hp]
  let was (k : ℕ) : Word := bitW (k ≤ v.un)
  let marks (k : ℕ) (j : Fin n) : Word := if j < k then bitW (j = v.un) else bitW (j < v.un)
  rw [foldl_eq (fun k => (was k, marks k, ())) (by simp [was, marks, bitW]) ?round]
  case round =>
    intro i
    have one_eq : (1 : Word) = bitW true := rfl
    simp only [was, marks, lt_irrefl, ite_false, one_eq, bitW_xor, bitW_and]
    refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) rfl)
    obtain rfl | ne := eq_or_ne j i
    · simp
      congr 1
      grind
    · simp [ne]
      grind
  simp [marks]

theorem Good.toRows (h : Good m g) (hp : g.Pts p v) (y : Fin n → Fin n → Word) :
    ⟦toRows (Θ := Θ) M n⟧ { p, A := m.A, B := m.B } { y } =
      .done { y := fun j i => bitW (j < v.un ∧ i = (tl^[j] v).hd.un) } := by
  obtain ⟨q, rfl, hq⟩ := h.walk (Θ := Θ) hp
  run_proc [Machine.toRows]
  let rows (j i : Fin n) : Word := bitW (j < v.un ∧ i = (tl^[j] v).hd.un)
  rw [forM_pass (x := y) (y := rows) (fun z i => (q i, z, ())) rfl ?round]
  case round =>
    intro i z _
    obtain ⟨points, advances⟩ := hq i
    obtain ⟨a, _, gets, ha, -⟩ := h.get (Θ := Θ) points
    obtain ⟨gets, -⟩ := forall_and.1 gets
    by_cases past : v.un ≤ i
    all_goals
      run_proc [Machine.toRows.round, h.test points, advances, iterate_tl_eq_nil, gets, h.toHot ha, past, ite_true,
        ite_false, allOnes_ne_zero]
      simp [rows, past, Nat.not_le.1, Nat.not_lt.2, bitW]
  rfl

end QL.Machine
