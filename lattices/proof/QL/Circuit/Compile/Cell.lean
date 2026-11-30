/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Enc
public import QL.Circuit.Boolean

/-! # Straight-line programs on trees as NAND circuits

A line of the program makes a tree from the trees of earlier lines. In the circuit, line `k` of `K` has `K` cells; the
cell `t` is true if the tree of line `k` was made by the line `t` (line 0 makes `nil`, every other such line joins two
trees). A cell is a chain of NAND gates for `¬i ∨ ⋁ₛ (aₛ ∧ bₛ)`, followed by the negation. -/

public section

namespace QL.Compile

open Circuit QL.BinaryTree

/-- Gate `j` of cells with `F` terms each. -/
@[expose] def cellGate (F : ℕ) (init : ℕ → Wire) (term : ℕ → ℕ → Wire × Wire) (j : ℕ) : BinaryGate × List Wire :=
  (BinaryGate.nand, if j % 3 = 0 then [(term (j / 3 / F) (j / 3 % F)).1, (term (j / 3 / F) (j / 3 % F)).2]
    else if j % 3 = 1 then [if j / 3 % F = 0 then init (j / 3 / F) else .gate (j - 2), .gate (j - 1)]
    else [.gate (j - 1), .gate (j - 1)])

theorem cellGate_below {F N n : ℕ} {init : ℕ → Wire} {term : ℕ → ℕ → Wire × Wire}
    (hb : ∀ q < N, ∀ s < F, (init q).Below n (q * F * 3) ∧ (term q s).1.Below n (q * F * 3) ∧
      (term q s).2.Below n (q * F * 3))
    {j : ℕ} (h : j < N * F * 3) : ∀ w ∈ (cellGate F init term j).2, w.Below n j := by
  have hF : 0 < F := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have := hb (j / 3 / F) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)) _ (Nat.mod_lt (j / 3) hF)
  have le : j / 3 / F * F * 3 ≤ j := by have := Nat.div_mul_le_self (j / 3) F; omega
  simp only [cellGate]
  split_ifs <;> simp [this.1.mono le_rfl le, this.2.1.mono le_rfl le, this.2.2.mono le_rfl le] <;>
    simp only [Wire.Below] <;> omega

/-- The last two gates of cell `q`. -/
theorem value_cell {F N : ℕ} {init term fan} {C : BoolCircuit} (wf : C.WellFormed fan)
    (hC : C.gates = (List.range (N * F * 3)).map (cellGate F init term)) (x : List Bool)
    {V : Wire → Bool} (hV : V = Wire.value _root_.id x (C.values (Circuit.binary false BinaryGate.value) _root_.id x))
    {q : ℕ} (hq : q < N) (hF : 0 < F) :
    (V (.gate ((q + 1) * F * 3 - 2)) ↔ V (init q) = false ∨ ∃ s < F, V (term q s).1 ∧ V (term q s).2) ∧
      V (.gate ((q + 1) * F * 3 - 1)) = !V (.gate ((q + 1) * F * 3 - 2)) := by
  have one {j} (h : j < N * F * 3) :
      V (.gate j) = Circuit.binary false BinaryGate.value BinaryGate.nand ((cellGate F init term j).2.map V) := by
    simpa [hC, hV, cellGate] using wf.value_gate (op := Circuit.binary false BinaryGate.value) (cst := _root_.id)
      (x := x) (j := j) (by simpa [hC])
  have all s (hs : s < F) :
      (V (.gate ((q * F + s) * 3 + 1)) ↔ V (init q) = false ∨ ∃ r ≤ s, V (term q r).1 ∧ V (term q r).2) ∧
      V (.gate ((q * F + s) * 3 + 2)) = !V (.gate ((q * F + s) * 3 + 1)) := by
    induction s using Nat.strong_induction_on with | _ s ih => ?_
    have lt : q * F + s < N * F := by nlinarith
    have d : (q * F + s) / F = q := by rw [add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hs, zero_add]
    have m : (q * F + s) % F = s := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
    have e₀ := one (j := (q * F + s) * 3) (by omega)
    have e₁ := one (j := (q * F + s) * 3 + 1) (by omega)
    have e₂ := one (j := (q * F + s) * 3 + 2) (by omega)
    have d₁ : ((q * F + s) * 3 + 1) / 3 = q * F + s := by omega
    simp [cellGate, d, m, d₁] at e₀ e₁ e₂
    refine ⟨?_, e₂⟩
    rw [e₁, e₀]
    rcases s with _ | s
    · simp
    · have := ih s (by omega) (by omega)
      rw [show (q * F + (s + 1)) * 3 - 1 = (q * F + s) * 3 + 2 by omega]
      simp [this.1, this.2, Nat.le_add_one_iff, or_and_right, exists_or, or_assoc]
  obtain ⟨F, rfl⟩ := Nat.exists_eq_add_one.2 hF
  simpa [Nat.lt_add_one_iff, add_mul, show q * (F + 1) * 3 + F * 3 + 3 - 2 = q * (F + 1) * 3 + F * 3 + 1 by omega,
    show q * (F + 1) * 3 + F * 3 + 3 - 1 = q * (F + 1) * 3 + F * 3 + 2 by omega, ← add_assoc] using all F (by omega)

/-- A line: an input bit, or an operation on the trees of the lines with the given numbers. -/
inductive Line : Type
  | input (i : ℕ)
  | nil
  | hd (a : ℕ)
  | tl (a : ℕ)
  | join (a b : ℕ)
  | ifNil (c a b : ℕ)
  deriving @[expose] DecidableEq

namespace Line

/-- The tree that a line makes, for the input `x` and the trees `V` of the lines. -/
@[expose] def sem (x : List Bool) (V : ℕ → BinaryTree) : Line → BinaryTree
  | input i => bit (x.getD i false)
  | nil => .nil
  | hd a => (V a).hd
  | tl a => (V a).tl
  | join a b => V a ⫶ V b
  | ifNil c a b => if V c = .nil then V a else V b

/-- The lines that are read. -/
@[expose] def operands : Line → List ℕ
  | input _ | nil => []
  | hd a | tl a => [a]
  | join a b => [a, b]
  | ifNil c a b => [c, a, b]

/-- The lines of the two subtrees, for a line that joins; else the line of `nil`. -/
@[expose] def halves : Line → ℕ × ℕ
  | join a b => (a, b)
  | _ => (0, 0)

end Line

/-- Line `k`. -/
@[expose] def line (L : List Line) (k : ℕ) : Line := L.getD k .nil

/-- For line `k`: cell `t` of line `j`, or its negation. -/
@[expose] def cell (K k j t : ℕ) (negated : Bool) : Wire :=
  if j < k then .gate ((j * K + t + 1) * K * 3 - bif negated then 1 else 2) else .const false

/-- The start of the chain of cell `t` of line `k`. -/
@[expose] def init (n k t : ℕ) : Line → Wire
  | .input i => if t = 0 then slot n i else .const true
  | .nil => .const (t ≠ 0)
  | .join .. => .const (t ≠ k)
  | _ => .const true

/-- Term `s` of cell `t` of line `k`; `h` is line `s`. -/
@[expose] def term (n K k t s : ℕ) (h : Line) : Line → Wire × Wire
  | .input i => (slot n i, .const (t = 1))
  | .hd a => (cell K k a s false, cell K k h.halves.1 t false)
  | .tl a => (cell K k a s false, cell K k h.halves.2 t false)
  | .ifNil c a b => if s = 0 then (cell K k c 0 false, cell K k a t false) else (cell K k c 0 true, cell K k b t false)
  | _ => (.const false, .const false)

/-- The circuit of the program `L` on `n` input bits; it tells for the lines `o` whether their trees differ from
`nil`. -/
@[expose] def grid (n : ℕ) (L : List Line) (o : List ℕ) : BoolCircuit :=
  ⟨n, (List.range (L.length * L.length * L.length * 3)).map (cellGate L.length
    (fun q => init n (q / L.length) (q % L.length) (line L (q / L.length)))
    fun q s => term n L.length (q / L.length) (q % L.length) s (line L s) (line L (q / L.length))),
    o.map fun k => cell L.length L.length k 0 true⟩

variable {n : ℕ} {L : List Line} {o : List ℕ}

theorem cell_below {K k j t N : ℕ} {b} (ht : t < K) (hN : k * K ≤ N) : (cell K k j t b).Below n (N * K * 3) := by
  unfold cell; split
  · have : (j * K + t + 1) * K ≤ N * K := Nat.mul_le_mul_right _ (by nlinarith)
    have : 0 < (j * K + t + 1) * K := Nat.mul_pos (by omega) (by omega)
    cases b <;> simp only [Wire.Below, Bool.cond_true, Bool.cond_false] <;> omega
  · trivial

theorem grid_below : ∀ q < L.length * L.length, ∀ s < L.length,
    (init n (q / L.length) (q % L.length) (line L (q / L.length))).Below n (q * L.length * 3) ∧
    (term n L.length (q / L.length) (q % L.length) s (line L s) (line L (q / L.length))).1.Below n (q * L.length * 3) ∧
    (term n L.length (q / L.length) (q % L.length) s (line L s) (line L (q / L.length))).2.Below n
      (q * L.length * 3) := by
  intro q _ s hs
  have i (j N) : (slot n j).Below n N := below_slot n j
  have c (b N) : (Wire.const b).Below n N := trivial
  have d := Nat.div_mul_le_self q L.length
  have m := Nat.mod_lt q (Nat.zero_lt_of_lt hs)
  cases line L (q / L.length) <;> simp only [init, term] <;> (try split_ifs) <;>
    simp only [i, c, cell_below hs d, cell_below m d, cell_below (Nat.zero_lt_of_lt hs) d, and_self]

theorem grid_has : (grid n L o).Has n o.length := by
  refine ⟨⟨fun j h => ⟨?_, ?_⟩, ?_⟩, rfl, by simp [grid]⟩
  · simp only [grid, List.getElem_map, cellGate]; split_ifs <;> rfl
  · simpa [grid] using cellGate_below grid_below (by simpa [grid] using h)
  · simp only [grid, List.forall_mem_map, List.length_map, List.length_range]
    intro k _
    rcases Nat.eq_zero_or_pos L.length with h | h
    · simp [cell, h, Wire.Below]
    · exact cell_below h le_rfl

theorem grid_isNand : (grid n L o).IsNand := by simp [All, grid, cellGate]

theorem card_grid : (grid n L o).card = L.length ^ 3 * 3 := by simp [grid, card, pow_succ]

/-- The trees `V` are those of the lines, whose operands come earlier. -/
structure Runs (x : List Bool) (L : List Line) (V : ℕ → BinaryTree) : Prop where
  two : 2 ≤ L.length
  zero : line L 0 = .nil
  one : line L 1 = .join 0 0
  sem : ∀ k < L.length, V k = (line L k).sem x V
  lt : ∀ k < L.length, ∀ a ∈ (line L k).operands, a < k

section
variable {x : List Bool} {V : ℕ → BinaryTree} {W : Wire → Bool} {k p t : ℕ}

/-- Line `p` makes a tree: it is the line of `nil`, or it joins two trees. -/
private def Makes (L : List Line) (p : ℕ) : Prop := p = 0 ∨ ∃ a b, line L p = .join a b

private theorem Runs.tree_zero (h : Runs x L V) : V 0 = nil := by
  simp [h.sem 0 (h.two.trans_lt' two_pos), h.zero, Line.sem]

private theorem Runs.tree_one (h : Runs x L V) : V 1 = nil ⫶ nil := by
  simp [h.sem 1 h.two, h.one, Line.sem, h.tree_zero]

private theorem Runs.halves (h : Runs x L V) (hp : p < L.length) (made : Makes L p) :
    ((V p).hd = V (line L p).halves.1 ∧ (line L p).halves.1 ≤ p) ∧
      ((V p).tl = V (line L p).halves.2 ∧ (line L p).halves.2 ≤ p) ∧ (V p = nil ↔ p = 0) := by
  obtain rfl | ⟨a, b, e⟩ := made
  · simp [h.zero, h.tree_zero, Line.halves]
  · have := h.lt p hp
    simp [h.sem p hp, Line.sem, Line.halves, Line.operands, e] at this ⊢
    omega

variable (hW : W = Wire.value _root_.id x ((grid n L o).values (Circuit.binary false BinaryGate.value) _root_.id x))
include hW

/-- Cell `t` of line `k`, and its negation. -/
private theorem grid_cell (hk : k < L.length) (ht : t < L.length) :
    (W (.gate ((k * L.length + t + 1) * L.length * 3 - 2)) ↔ W (init n k t (line L k)) = false ∨ ∃ s < L.length,
      W (term n L.length k t s (line L s) (line L k)).1 ∧ W (term n L.length k t s (line L s) (line L k)).2) ∧
    W (.gate ((k * L.length + t + 1) * L.length * 3 - 1)) =
      !W (.gate ((k * L.length + t + 1) * L.length * 3 - 2)) := by
  have := value_cell (C := grid n L o) grid_has.wellFormed rfl x hW (q := k * L.length + t) (by nlinarith) (by omega)
  rwa [show (k * L.length + t) / L.length = k by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add],
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht] at this

/-- Among the cells of line `k`, the one of the line that made its tree is true, and no other. -/
private theorem grid_marks (h : Runs x L V) (hx : x.length = n) (hk : k < L.length) : ∃ p ≤ k, V p = V k ∧ Makes L p ∧
    ∀ t < L.length, (W (.gate ((k * L.length + t + 1) * L.length * 3 - 2)) ↔ t = p) := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have two := h.two
  have const (b) : W (.const b) = b := hW ▸ rfl
  have inp (i) : W (slot n i) = x.getD i false := by simpa [hW] using value_slot (cst := _root_.id) hx [] i
  have old {j} (hj : j < k) : ∃ p ≤ j, V p = V j ∧ Makes L p ∧
      (∀ t < L.length, (W (cell L.length k j t false) ↔ t = p)) ∧ (W (cell L.length k j 0 true) ↔ p ≠ 0) := by
    obtain ⟨p, le, same, made, marks⟩ := ih j hj (by omega)
    refine ⟨p, le, same, made, by simpa [cell, hj] using marks, ?_⟩
    rw [cell, ite_eq_left hj, Bool.cond_true, (grid_cell hW (k := j) (t := 0) (by omega) (by omega)).2,
      Bool.not_eq_true', ← Bool.not_eq_true, marks 0 (by omega), eq_comm]
  have part (field : Line → ℕ) (f : BinaryTree → BinaryTree)
      (hf : ∀ {p}, p < L.length → Makes L p → f (V p) = V (field (line L p)) ∧ field (line L p) ≤ p) {j} (hj : j < k) :
      ∃ q ≤ k, V q = f (V j) ∧ Makes L q ∧ ∀ t < L.length,
        (∃ s < L.length, W (cell L.length k j s false) ∧ W (cell L.length k (field (line L s)) t false)) ↔ t = q := by
    obtain ⟨p, le, same, made, on, -⟩ := old hj
    obtain ⟨value, earlier⟩ := hf (by omega) made
    obtain ⟨q, le', same', made', on', -⟩ := old (j := field (line L p)) (by omega)
    refine ⟨q, by omega, by rw [same', ← same, value], made', fun t ht => ⟨fun ⟨s, hs, a, b⟩ => ?_, fun e => ?_⟩⟩
    · exact (on' t ht).1 ((on s hs).1 a ▸ b)
    · exact ⟨p, by omega, (on p (by omega)).2 rfl, (on' t ht).2 e⟩
  have branch {a b c} (ha : a < k) (hb : b < k) (hc : c < k) : ∃ q ≤ k, V q = (if V a = nil then V b else V c) ∧
      Makes L q ∧ ∀ t < L.length, (∃ s < L.length,
        (if s = 0 then W (cell L.length k a 0 false) else W (cell L.length k a 0 true)) = true ∧
        (if s = 0 then W (cell L.length k b t false) else W (cell L.length k c t false)) = true) ↔ t = q := by
    obtain ⟨p, le, same, made, on, off⟩ := old ha
    have isNil : V a = nil ↔ p = 0 := same ▸ (h.halves (by omega) made).2.2
    by_cases z : p = 0
    · obtain ⟨q, le', same', made', on', -⟩ := old hb
      refine ⟨q, by omega, by simp [same', isNil, z], made', fun t ht => ?_⟩
      simp +contextual [apply_ite (· = true), on 0 (by omega), off, z, on' t ht, show 0 < L.length by omega]
    · obtain ⟨q, le', same', made', on', -⟩ := old hc
      refine ⟨q, by omega, by simp [same', isNil, z], made', fun t ht => ?_⟩
      simp only [apply_ite (· = true), on 0 (by omega), off, on' t ht]
      refine ⟨fun ⟨s, _, test, value⟩ => ?_, fun e => ⟨1, two, z, e⟩⟩
      split_ifs at test value
      exacts [absurd test.symm z, value]
  have lt := h.lt k hk
  have sem := h.sem k hk
  have pos i : line L k = .input i → 1 ≤ k := fun e => Nat.pos_of_ne_zero fun e' => by simp [e', h.zero] at e
  simp +contextual only [fun t ht => (grid_cell hW hk (t := t) ht).1]
  clear ih hW
  generalize hg : line L k = g at lt sem pos ⊢
  cases g <;> simp [Line.sem, Line.operands, init, term, const, inp] at lt sem pos ⊢
  case input i =>
    cases e : x[i]?.getD false <;> rw [e] at sem
    · exact ⟨0, by omega, h.tree_zero.trans sem.symm, .inl rfl, fun t _ => by split <;> simp [*]⟩
    · refine ⟨1, pos, h.tree_one.trans sem.symm, .inr ⟨_, _, h.one⟩, fun t ht => ?_⟩
      split <;> simp [*]
      exact fun _ => ⟨t, ht⟩
  case nil => exact ⟨0, by omega, h.tree_zero.trans sem.symm, .inl rfl, fun _ _ => .rfl⟩
  case hd => exact sem ▸ part (·.halves.1) hd (fun hp made => (h.halves hp made).1) lt
  case tl => exact sem ▸ part (·.halves.2) tl (fun hp made => (h.halves hp made).2.1) lt
  case join => exact ⟨k, le_rfl, rfl, .inr ⟨_, _, hg⟩, fun _ _ => .rfl⟩
  case ifNil => simpa only [sem, apply_ite Prod.fst, apply_ite Prod.snd, apply_ite W] using branch lt.1 lt.2.1 lt.2.2

end

theorem eval_grid {x : List Bool} {V : ℕ → BinaryTree} (h : Runs x L V) (hx : x.length = n)
    (ho : ∀ k ∈ o, k < L.length) :
    (grid n L o).eval x = o.map fun k => decide (V k ≠ nil) := by
  refine List.map_map.trans (List.map_congr_left fun k hk => ?_)
  have lt := ho k hk
  obtain ⟨p, le, same, made, marks⟩ := grid_marks (o := o) rfl h hx lt
  have first := (marks 0 (by omega)).trans (eq_comm.trans (same ▸ (h.halves (p := p) (by omega) made).2.2).symm)
  simp only [Function.comp, cell, ite_eq_left lt, Bool.cond_true, (grid_cell (o := o) rfl lt (by omega : 0 < _)).2]
  exact Bool.eq_iff_iff.2 (by simp [← first])

end QL.Compile
