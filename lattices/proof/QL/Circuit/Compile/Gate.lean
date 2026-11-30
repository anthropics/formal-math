/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Compile.Basic
import QL.Comb.List.Basic

/-! # A gate of the compiled circuit is computed from its number -/

public section

namespace QL

open QL.BinaryTree Compile

/-- Line `k` of the program of the rounds `R`. -/
@[expose] def Compile.lineAt (R : List (ℕ × ℕ)) (k : ℕ) : Line :=
  if k < R.length * 79 then roundLine (k / 79 * 79) (k % 79) (R.getD (k / 79) (0, 0)) else .nil

/-- The operands of gate `j` of the circuit of the rounds `R`. -/
@[expose] def Compile.operandsAt (n : ℕ) (R : List (ℕ × ℕ)) (j : ℕ) : List Circuit.Wire :=
  let K := R.length * 79
  (cellGate K (fun q => init n (q / K) (q % K) (lineAt R (q / K)))
    (fun q s => term n K (q / K) (q % K) s (lineAt R s) (lineAt R (q / K))) j).2

/-- The operands of gate `j` of `compile c T n m`. -/
@[expose] def compile.operands (c : BinaryTree) (T n m j : ℕ) : List Circuit.Wire := operandsAt n (rounds c T n m) j

/-- Output `i` of `compile c T n m`. -/
@[expose] def compile.output (c : BinaryTree) (T n m i : ℕ) : Circuit.Wire :=
  let K := (2 * c.size + 1 + n + T + m) * 79
  cell K K ((2 * c.size + 1 + n + T + i) * 79 + spot (under (.hd .self))) 0 true

theorem compile.gates_eq (c : BinaryTree) (T n m : ℕ) : (compile c T n m).gates =
    (List.range (compile c T n m).card).map fun j => (.nand, operands c T n m j) := by
  have at_eq (R) : line (lines R) = lineAt R := funext fun k => by
    by_cases h : k < R.length * 79 <;> simp [line, lines, lineAt, h]
  have count (R) : (lines R).length = R.length * 79 := by simp [lines]
  simp only [compile, grid, Circuit.card, List.length_map, List.length_range, at_eq, count]
  rfl

theorem compile.outputs_eq (c : BinaryTree) (T n m : ℕ) :
    (compile c T n m).outputs = (List.range m).map (output c T n m) := by
  simp [compile, grid, outLines, lines, length_rounds, output, Function.comp_def]

variable {Γ : Ctx} {c : Γ.ι → BinaryTree} {T n m j : Γ.ι → ℕ}

attribute [local irreducible] table in
private theorem poly_lineAt {R : Γ.ι → List (ℕ × ℕ)} (hn : Poly Γ n) (hR : Poly Γ R)
    (low : ∀ i, ∀ g ∈ R i, g.1 ≤ 78 ∧ g.2 ≤ n i) (hj : Poly Γ j) : Poly Γ fun i => lineAt (R i) (j i) := by
  have round : Poly Γ fun i => (R i).getD (j i / 79) (0, 0) := .resize_small (by poly)
    ((Small.nat_le (Poly.const 78)).prod (Small.nat_le hn)) fun i => List.getD_of_forall (low i) (by simp) _
  poly [lineAt]

private theorem poly_operandsAt {R : Γ.ι → List (ℕ × ℕ)} (hn : Poly Γ n) (hR : Poly Γ R)
    (low : ∀ i, ∀ g ∈ R i, g.1 ≤ 78 ∧ g.2 ≤ n i) (hj : Poly Γ j) : Poly Γ fun i => operandsAt (n i) (R i) (j i) := by
  have lines : Poly (Γ.all fun _ => ℕ) fun p => lineAt (R p.1) p.2.1 :=
    poly_lineAt hn.weaken hR.weaken (fun p => low p.1) .var
  have operands : Poly Γ fun i => let K := (R i).length * 79; let q := j i / 3 / K; let s := j i / 3 % K
      term (n i) K (q / K) (q % K) s (lineAt (R i) s) (lineAt (R i) (q / K)) := by poly
  refine .ite ?_ (operands.weakenSub.fst.cons (operands.weakenSub.snd.cons .nil)) ?_ <;> poly

@[poly] theorem Poly.compile_operands (hc : Poly Γ c) (hT : PolyU Γ T) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hj : Poly Γ j) : Poly Γ fun i => compile.operands (c i) (T i) (n i) (m i) (j i) := by
  have all : Poly Γ fun i => rounds (c i) (T i) (n i) (m i) := by poly [rounds]
  exact all.share fun all => poly_operandsAt hn.toPoly.weaken all
    (fun _ _ h => (lt_of_mem_rounds h).imp_left le_of_lt) hj.weaken

@[poly] theorem Poly.compile_output (hc : Poly Γ c) (hT : PolyU Γ T) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hj : Poly Γ j) : Poly Γ fun i => compile.output (c i) (T i) (n i) (m i) (j i) := by
  have code : Poly Γ fun i => (c i).size := hc.un_leafCount.toPoly
  have := hT.toPoly
  have := hn.toPoly
  have := hm.toPoly
  poly [compile.output]

end QL
