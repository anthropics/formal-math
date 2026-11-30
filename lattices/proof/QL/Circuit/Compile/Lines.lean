/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Compile.Cell
public import QL.Tree.Ex
public import QL.Tree.Prefix
import QL.Data.Basic.Compare
import QL.Comb.List.Basic

/-! # A run of the tree machine as a straight-line program

The program has rounds of 79 lines. A round evaluates the same 78 expressions at `bit ⫶ state` and takes one of them as
the next state. -/

public section

namespace QL.Compile

open QL.BinaryTree

/-- The expression at the right subtree. -/
abbrev under : TreeEx → TreeEx := TreeEx.subst (.tl .self)

/-- `push false` -/
@[expose] def pushNil : TreeEx := under (.cons .nil .self)

/-- `push true` -/
@[expose] def pushJoin : TreeEx := under (.cons (.cons (.hd .self) (.hd (.tl .self))) (.tl (.tl .self)))

/-- The bit is put before the list on top. -/
@[expose] def prepend : TreeEx := .cons (.cons (.hd .self) (under (.hd .self))) (under (.tl .self))

/-- What a round can do. -/
@[expose] def acts : List TreeEx := [pushNil, pushJoin, prepend, under stepEx, under (.hd .self), under (.tl .self)]

/-- All parts of these expressions. -/
@[expose]
def parts : List TreeEx := ([TreeEx.nil, .cons .nil .nil, .hd .self, .self] ++ acts.flatMap TreeEx.parts).eraseDups

theorem length_parts : parts.length = 78 := by decide +kernel

/-- The place among the parts. -/
@[expose] def spot (e : TreeEx) : ℕ := parts.idxOf e

/-- The operation on the places of the operands. -/
@[expose] def place : TreeEx → Line
  | .self | .nil => .nil
  | .hd e => .hd (spot e)
  | .tl e => .tl (spot e)
  | .cons a b => .join (spot a) (spot b)
  | .ifNil c a b => .ifNil (spot c) (spot a) (spot b)

/-- The operands are counted from the line `k` on. -/
@[expose] def Line.shift (k : ℕ) : Line → Line
  | .input i => .input i
  | .nil => .nil
  | .hd a => .hd (k + a)
  | .tl a => .tl (k + a)
  | .join a b => .join (k + a) (k + b)
  | .ifNil c a b => .ifNil (k + c) (k + a) (k + b)

/-- The lines of a round, counted from its first line. -/
@[expose] def table : List Line := parts.map place

/-- Line `j` of the round that begins at line `b`, takes the part `g.1` as the next state and reads the input bit
`g.2`. -/
@[expose] def roundLine (b j : ℕ) (g : ℕ × ℕ) : Line :=
  if j = 2 then .input g.2 else if j = 3 then .join (b + 2) (b - 1) else if j = 78 then .ifNil 0 (b + g.1) (b + g.1)
  else (line table j).shift b

/-- The program of the rounds `R`. -/
@[expose] def lines (R : List (ℕ × ℕ)) : List Line :=
  (List.range (R.length * 79)).map fun k => roundLine (k / 79 * 79) (k % 79) (R.getD (k / 79) (0, 0))

/-- What a round does to the state. -/
@[expose] def run (x : List Bool) (s : BinaryTree) (g : ℕ × ℕ) : BinaryTree :=
  (parts.getD g.1 .nil).eval (bit (x.getD g.2 false) ⫶ s)

/-- The trees of the lines. -/
@[expose] def trees (x : List Bool) (R : List (ℕ × ℕ)) (k : ℕ) : BinaryTree :=
  if k % 79 = 78 then (R.take (k / 79 + 1)).foldl (run x) nil
  else run x ((R.take (k / 79)).foldl (run x) nil) (k % 79, (R.getD (k / 79) (0, 0)).2)

theorem parts_sorted :
    ∀ j < 78, j ≠ 3 → j ≠ 2 → parts.getD j .nil ≠ .self ∧ ∀ a ∈ (place (parts.getD j .nil)).operands, a < j := by
  decide +kernel

theorem getD_spot {e : TreeEx} (h : spot e < 78) : parts.getD (spot e) .nil = e := by
  rw [← length_parts] at h
  simp [spot, show parts.idxOf e < parts.length from h]

theorem spot_lt : ∀ e ∈ acts, spot e < 78 := by decide +kernel

section
variable {x : List Bool} {R : List (ℕ × ℕ)} {r j : ℕ}

private theorem line_table (h : j < 78) : line table j = place (parts.getD j .nil) := by
  rw [← length_parts] at h
  simp [line, table, h]

private theorem line_lines (hr : r < R.length) (hj : j < 79) :
    line (lines R) (r * 79 + j) = roundLine (r * 79) j R[r] := by
  simp [line, lines, show r * 79 + j < R.length * 79 by omega, show (r * 79 + j) / 79 = r by omega,
    show (r * 79 + j) % 79 = j by omega, hr]

/-- A line inside round `r` holds the value of its part at the state before the round. -/
private theorem trees_inside (hr : r < R.length) (hj : j < 78) :
    trees x R (r * 79 + j) = run x ((R.take r).foldl (run x) nil) (j, R[r].2) := by
  simp [trees, show (r * 79 + j) / 79 = r by omega, show (r * 79 + j) % 79 = j by omega, hj.ne, hr]

/-- The line before round `r` holds the state. -/
private theorem trees_before : trees x R (r * 79 - 1) = (R.take r).foldl (run x) nil := by
  rcases r with _ | r
  · have first : parts.getD 0 .nil = .nil := by decide +kernel
    simp only [trees, run, zero_mul, Nat.zero_sub, Nat.zero_mod, first]
    rfl
  · simp [trees, show ((r + 1) * 79 - 1) / 79 = r by omega, show ((r + 1) * 79 - 1) % 79 = 78 by omega]

/-- Each line has the tree that it describes, and its operands come earlier. -/
private theorem sem_roundLine (hR : ∀ g ∈ R, g.1 < 78) (hr : r < R.length) (hj : j < 79) {g : Line}
    (hg : g = roundLine (r * 79) j R[r]) :
    trees x R (r * 79 + j) = g.sem x (trees x R) ∧ ∀ a ∈ g.operands, a < r * 79 + j := by
  have bitPart : parts.getD 2 .nil = .hd .self := by decide +kernel
  have selfPart : parts.getD 3 .nil = .self := by decide +kernel
  rw [hg, roundLine]
  split_ifs with input state last
  · simp only [input, trees_inside hr, run, bitPart, Line.sem, Nat.reduceLT]
    simp [TreeEx.eval, Line.operands]
  · simp only [state, trees_inside hr, run, bitPart, selfPart, Line.sem, Nat.reduceLT, trees_before]
    simp [TreeEx.eval, Line.operands]
    omega
  · have chosen := hR _ (List.getElem_mem hr)
    simp only [last, trees_inside hr chosen, Line.sem]
    rw [trees, ite_eq_left (by omega), show (r * 79 + 78) / 79 = r by omega, List.take_succ_eq_append_getElem hr,
      List.foldl_append]
    simp [Line.operands]
    omega
  · have inside : j < 78 := by omega
    obtain ⟨ne, lt⟩ := parts_sorted j inside state input
    have arg e (he : spot e < j) :
        trees x R (r * 79 + spot e) = e.eval (bit (x.getD (R[r]'hr).2 false) ⫶ (R.take r).foldl (run x) nil) := by
      rw [trees_inside hr (he.trans inside), run, getD_spot (he.trans inside)]
    rw [trees_inside hr inside, line_table inside, run]
    generalize parts.getD j .nil = e at *
    cases e <;> simp [place, Line.operands] at ne lt <;>
      simp [place, Line.shift, Line.operands, Line.sem, TreeEx.eval, arg, lt]

end

theorem runs_lines (x : List Bool) {R : List (ℕ × ℕ)} (ne : R ≠ []) (hR : ∀ g ∈ R, g.1 < 78) :
    Runs x (lines R) (trees x R) := by
  have pos := List.length_pos_iff.2 ne
  have len : (lines R).length = R.length * 79 := by simp [lines]
  have each k (hk : k < (lines R).length) := Nat.div_add_mod' k 79 ▸ sem_roundLine (x := x) (r := k / 79) (j := k % 79)
    hR (by omega) (by omega) (line_lines (by omega) (by omega))
  refine ⟨by omega, (line_lines (r := 0) (j := 0) pos (by decide)).trans ?_,
    (line_lines (r := 0) (j := 1) pos (by decide)).trans ?_, fun k hk => (each k hk).1, fun k hk => (each k hk).2⟩
  · have : line table 0 = .nil := by decide +kernel
    simp [roundLine, this, Line.shift]
  · have : line table 1 = .join 0 0 := by decide +kernel
    simp [roundLine, this, Line.shift]

/-- The rounds: build `c`, read the input, `T` steps, go through the result. -/
@[expose] def rounds (c : BinaryTree) (T n m : ℕ) : List (ℕ × ℕ) :=
  (c.prefixCode.reverse.map fun b => (if b = true then spot pushJoin else spot pushNil, 0)) ++ [(spot pushNil, 0)] ++
    ((List.range n).reverse.map (spot prepend, ·)) ++ List.replicate T (spot (under stepEx), 0) ++
    [(spot (under (.hd .self)), 0)] ++ List.replicate m (spot (under (.tl .self)), 0)

theorem length_rounds (c : BinaryTree) (T n m : ℕ) : (rounds c T n m).length = 2 * c.size + 1 + n + T + m := by
  have := c.length_prefixCode
  simp [rounds]
  omega

theorem lt_of_mem_rounds {c : BinaryTree} {T n m : ℕ} {g : ℕ × ℕ} (h : g ∈ rounds c T n m) : g.1 < 78 ∧ g.2 ≤ n := by
  simp only [rounds, List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton] at h
  have places := spot_lt
  obtain ((((⟨_ | _, -, rfl⟩ | rfl) | ⟨_, lt, rfl⟩) | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩ := h <;> simp_all [acts, le_of_lt]

section
variable {x : List Bool} {s : BinaryTree} {e : TreeEx} {i : ℕ}

private theorem run_spot (h : e ∈ acts := by simp [acts]) :
    run x s (spot e, i) = e.eval (bit (x.getD i false) ⫶ s) := by rw [run, getD_spot (spot_lt e h)]

private theorem run_under (h : under e ∈ acts := by simp [acts]) : run x s (spot (under e), i) = e.eval s :=
  (run_spot h).trans (TreeEx.eval_subst ..)

private theorem run_push (b : Bool) : run x s (if b = true then spot pushJoin else spot pushNil, i) = push b s := by
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact run_spot

private theorem run_prepend : run x s (spot prepend, i) = (bit (x.getD i false) ⫶ s.hd) ⫶ s.tl := run_spot

end

theorem state_rounds (c : BinaryTree) (T m : ℕ) {x : List Bool} {j : ℕ} (hj : j ≤ m) :
    ((rounds c T x.length m).take (2 * c.size + 1 + x.length + T + j)).foldl (run x) nil =
      tl^[j] (step^[T] (BinaryTree.bits x, c ⫶ nil)).1 := by
  have cut : (rounds c T x.length m).take (2 * c.size + 1 + x.length + T + j) = rounds c T x.length j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← length_rounds, rounds.eq_1 _ _ _ (j + d), List.replicate_add, ← List.append_assoc]
    exact List.take_left
  have build (l : List Bool) : (l.reverse.map fun b =>
      (if b = true then spot pushJoin else spot pushNil, 0)).foldl (run x) nil = l.foldr push nil := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih, run_push, -List.map_reverse]
  have read (k : BinaryTree) (l : List ℕ) :
      (l.reverse.map (spot prepend, ·)).foldl (run x) (nil ⫶ k) =
        BinaryTree.bits (l.map (x.getD · false)) ⫶ k := by
    induction l <;> simp [run_prepend, -List.map_reverse, *]
  have again (a i f) (h : ∀ s, run x s (spot a, 0) = f s) (s) :
      (List.replicate i (spot a, 0)).foldl (run x) s = f^[i] s := by
    induction i generalizing s <;> simp [List.replicate, *]
  have input : (List.range x.length).map (x.getD · false) = x := List.map_getD_range_length
  rw [cut]
  simp only [rounds, List.foldl_append, build, foldr_push_prefixCode, List.foldl_cons, List.foldl_nil]
  rw [run_under, again _ _ tl fun _ => run_under, again _ _ (stepEx.eval ·) fun _ => run_under, run_spot]
  simp only [pushNil, TreeEx.eval_subst, TreeEx.eval, tl_cons, read, input, iterate_stepEx, hd_cons]

/-- The lines that hold the entries of the result. -/
@[expose] def outLines (c : BinaryTree) (T n m : ℕ) : List ℕ :=
  (List.range m).map fun j => (2 * c.size + 1 + n + T + j) * 79 + spot (under (.hd .self))

theorem eval_rounds (c : BinaryTree) (T m : ℕ) (x : List Bool) :
    (grid x.length (lines (rounds c T x.length m)) (outLines c T x.length m)).eval x =
      (List.range m).map ((answer c T x).getD · false) := by
  have := spot_lt (under (.hd .self)) (by simp [acts])
  rw [eval_grid (runs_lines x (by simp [rounds]) fun _ h => (lt_of_mem_rounds h).1) rfl ?_, outLines, List.map_map]
  · refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, trees, answer, getD_unbits, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt this), this.ne, ite_false,
      show ∀ r, (r * 79 + spot (under (.hd .self))) / 79 = r by omega, state_rounds c T m (List.mem_range.1 hj).le]
    rw [run_under]
    rfl
  · simp only [outLines, List.forall_mem_map, List.mem_range, lines, List.length_map, List.length_range, length_rounds]
    omega

end QL.Compile
