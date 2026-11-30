/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartThreeRounding

/-! # Paper 1: the algorithms of Sections 19 and 22 and of Proposition 21.14, of named programs -/

namespace QL.Part3

open Machine

extract within_rankOne within_root

same within_rankOne within_root

/-- The program that executes a code of the tree machine, and the number from which its constants are formed. -/
def computer (R : BinaryTree) : Tape.Source × ℕ from exists_computesBy R

/-- The codes and their exponents for `c_s`: 19.3, 19.5, 19.6, 19.7, (Square root), 22.18, 22.19, 22.6. -/
def codes (cs : ℕ) : Fin 8 → BinaryTree × ℕ :=
  ![within_rounding.xdata cs, within_orders.xdata cs, within_squareRoot.xdata cs, within_rankOne.xdata cs,
    within_root.xdata cs, within_sketch.xdata, within_lowRank.xdata cs, within_quadric.xdata cs]

/-- The programs. -/
def rounder (i : Fin 8) : Tape.Source × ℕ := computer (codes 0 i).1

/-- Their constant. -/
def rounderConst (cs : ℕ) : ℕ := ∑ i, computesConst (rounder i).2 cs (codes cs i).2

/-- The entries are read off a vector of variables, so that the data are not evaluated. -/
private theorem entries (cs : ℕ) : codes cs 0 = within_rounding.xdata cs ∧ codes cs 1 = within_orders.xdata cs ∧
    codes cs 2 = within_squareRoot.xdata cs ∧ codes cs 3 = within_rankOne.xdata cs ∧
    codes cs 4 = within_root.xdata cs ∧ codes cs 5 = within_sketch.xdata ∧ codes cs 6 = within_lowRank.xdata cs ∧
    codes cs 7 = within_quadric.xdata cs :=
  have read {v : Fin 8 → BinaryTree × ℕ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇} (e : v = ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]) :
      v 0 = a₀ ∧ v 1 = a₁ ∧ v 2 = a₂ ∧ v 3 = a₃ ∧ v 4 = a₄ ∧ v 5 = a₅ ∧ v 6 = a₆ ∧ v 7 = a₇ :=
    e ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  read (codes.eq_1 cs)

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {X : ι → ℕ} {x : ∀ i, α i}
  {t : ∀ i, Alg SamplingAndCoins (β i)}

private theorem computer_spec (pos : ∀ i, 0 < X i) (R : BinaryTree) :
    ∀ cs A C, computesConst (computer R).2 cs A ≤ C → Within X x t cs A R →
    ∀ i, ComputesBy (computer R).1.oracle cs C (X i) (x i) (t i) := by named

private theorem rounder_spec (pos : ∀ i, 0 < X i) {cs : ℕ} {n : Fin 8} {d₀ d : BinaryTree × ℕ}
    (first : codes 0 n = d₀) (entry : codes cs n = d) (fixed : d₀.1 = d.1) (h : Within X x t cs d.2 d.1) (i) :
    ComputesBy (rounder n).1.oracle cs (rounderConst cs) (X i) (x i) (t i) := by
  subst first entry
  have le : computesConst (rounder n).2 cs (codes cs n).2 ≤ rounderConst cs := by
    rw [rounderConst]
    exact Finset.single_le_sum (f := fun n => computesConst (rounder n).2 cs (codes cs n).2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
  rw [← fixed] at h
  rw [rounder] at le ⊢
  exact computer_spec pos _ cs _ _ le h i

end

private theorem sketch_within (cs : ℕ) : Within (fun y : ToSketch => y.x.factor)
    (fun y => (y.x.data, y.x.C, y.n, y.b, y.B)) (fun y => y.x.C.sketch y.n y.b y.B) cs within_sketch.xdata.2
    within_sketch.xdata.1 := by named

/-- Proposition 19.3, Lemma 19.5, Corollary 19.6, Proposition 19.7, Proposition 21.14, Lemma 22.18, Proposition 22.19,
Proposition 22.6, with (Rank one) and (Square root) of Proposition 17.9: ONE program for each, whatever `c_s` is. -/
theorem runBy_named : RunBy (fun i => (rounder i).1.oracle) rounderConst where
  rounding cs k r n S a c lift A ε m ρ majorized data le :=
    rounder_spec (fun _ => one_pos) (entries 0).1 (entries cs).1
      (within_rounding.xdata.same1 0 cs (.top ..)).fst.out (within_rounding.xby cs)
      ⟨k, r, n, S, a, c, lift, A, ε, m, ρ, majorized, data, le⟩
  orders cs x _ _ B G _ _ given _ :=
    rounder_spec (fun _ => one_pos) (entries 0).2.1 (entries cs).2.1
      (within_orders.xdata.same1 0 cs (.top ..)).fst.out (within_orders.xby cs)
      ⟨x, B, G, given⟩
  squareRoot cs x X given _ :=
    rounder_spec (fun _ => one_pos) (entries 0).2.2.1 (entries cs).2.2.1
      (within_squareRoot.xdata.same1 0 cs (.top ..)).fst.out (within_squareRoot.xby cs)
      ⟨x, X, given⟩
  rankOne cs k ι _ _ _ _ _ _ L :=
    rounder_spec (fun _ => one_pos) (entries 0).2.2.2.1 (entries cs).2.2.2.1
      (within_rankOne.xdata.same1 0 cs (.top ..)).fst.out
      (within_rankOne.xby cs Unit (fun _ => k) (fun _ => ι) _ _ _ _ (fun _ => ‹_›) _ fun _ => L) ()
  root cs k δ U ν c two_le ne majorized :=
    rounder_spec (fun _ => by positivity) (entries 0).2.2.2.2.1 (entries cs).2.2.2.2.1
      (within_root.xdata.same1 0 cs (.top ..)).fst.out (within_root.xby cs)
      ⟨k, δ, U, ν, c, two_le, ne, majorized⟩
  sketch cs x b B n pos lower upper near :=
    rounder_spec (·.x.factor_pos) (entries 0).2.2.2.2.2.1 (entries cs).2.2.2.2.2.1
      (.refl within_sketch.xdata.1) (sketch_within cs)
      ⟨x, b, B, n, pos, lower, upper, near⟩
  lowRank cs x lam G Ψ K₀ as ρ given :=
    rounder_spec (·.x.factor_pos) (entries 0).2.2.2.2.2.2.1 (entries cs).2.2.2.2.2.2.1
      (within_lowRank.xdata.same1 0 cs (.top ..)).fst.out (within_lowRank.xby cs)
      ⟨x, lam, G, Ψ, K₀, as, ρ, given⟩
  quadric cs x c as given :=
    rounder_spec (·.x.factor_pos) (entries 0).2.2.2.2.2.2.2 (entries cs).2.2.2.2.2.2.2
      (within_quadric.xdata.same1 0 cs (.top ..)).fst.out (within_quadric.xby cs)
      ⟨x, c, as, given⟩
  gaussian := ModuleLattices.gaussianExists

end QL.Part3

#named
