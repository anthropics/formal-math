/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.App.Functions
import QL.LinAlg.Positive.Factor
public import QL.P01.Pair.Reduced

/-! # The data of Theorem 34.3; the functions `F` and `F'` (Sections 34.1, 34.2) -/

public section

namespace QL.Pair

open Matrix Real
open scoped Pointwise

variable {ι : Type} [Fintype ι] {r ν : ℕ}

noncomputable instance : Sines := ⟨fun _ _ _ _ _ => inferInstance⟩

namespace Input

variable (D : Input ι r)

/-- `L / M` -/
abbrev V : Type := Cls D.L D.M

variable (sSq : ℚ)

noncomputable instance (i : Fin r) : HasApp (D.varpi sSq i) :=
  inferInstanceAs (HasApp (sSq * exp (-π * (quad D.S (D.S.bilin.gramSchmidt D.e' i) * sSq : ℚ))))

section
variable [Sines]

/-- `G'` and the rounds for the string of a basis state … -/
@[expose] noncomputable def rounds (l : Label D.V r ν) : Matrix (Fin ν) (Fin ν) ℚ × List (Round ν ι) :=
  let G' := (ratM l.hnf)ᵀ * l.gram * ratM l.hnf
  (G', (List.finRange r).scanl (recoverStep D.S (planes D.S D.e') sSq G')
    (0, fun j => (comb l.cls l.hnf j).rep D.S D.e'))

/-- … and `F'` (`Input.Data.backward_toStr`). -/
@[expose] noncomputable def recover (l : Label D.V r ν) : Fin ν → ι → ℚ := ((D.rounds sSq l).2.getLastD 0).2

/-- `y^i` from `y^(i-1)` -/
private noncomputable def next (G' : Matrix (Fin ν) (Fin ν) ℚ) (y : Fin ν → ι → ℚ) (i : Fin r) : Fin ν → ι → ℚ :=
  (recoverStep D.S (planes D.S D.e') sSq G' (0, y) i).2

private theorem recover_eq_foldl (l : Label D.V r ν) : D.recover sSq l = (List.finRange r).foldl
    (D.next sSq ((ratM l.hnf)ᵀ * l.gram * ratM l.hnf)) fun j => (comb l.cls l.hnf j).rep D.S D.e' := by
  simp only [recover, rounds, List.getLastD_eq_getLast?, List.getLast?_scanl, Option.getD_some]
  exact (List.foldl_hom Prod.snd fun _ _ => rfl).symm

end

variable {D sSq}

/-- Proof of 34.6: `|x - q - z| < 1/2`, so `z` is the integer nearest to `x - q`. -/
private theorem ceil_eq {x q : ℚ} {X : ℝ} {z : ℤ} (near : |x - X| ≤ 2⁻¹ ^ 3) (approx : |X - (q + z : ℚ)| < 3 / 8) :
    ⌈x - q - 1 / 2⌉ = z := by
  have close_real : |(x : ℝ) - (q + z : ℚ)| < 1 / 2 := by linarith [abs_sub_le (x : ℝ) X (q + z : ℚ)]
  have close : |x - (q + z)| < 1 / 2 := by
    rw [← Rat.cast_lt (K := ℝ)]
    simpa using close_real
  obtain ⟨lower, upper⟩ := abs_lt.1 close
  exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩

/-- Proof of 34.6, one round: if `b(y_j, ẽ'_i) = q_j + z_j` for all `j`, then `α_j = z_j`. -/
private theorem next_eq [Sines] (hS : D.S.IsSymm) {Y : Fin ν → D.L} {y : Fin ν → ι → ℚ} {i : Fin r} {z : Fin ν → ℤ}
    (shift : ∀ j, D.S.bilin (Y j) (D.S.bilin.gramSchmidt D.e' i) = D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' i) + z j)
    (approx : ∀ j, D.Approx sSq Y i j) :
    D.next sSq (gramOn D.S.bilin (vecs Y)) y i = fun j => y j + z j • D.S.bilin.dualFamily D.e' i := by
  have sines (j) : sin (2 * π * (D.S.bilin (Y j) (D.S.bilin.gramSchmidt D.e' i) : ℚ)) =
      sin (2 * π * (D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' i) : ℚ)) := by
    rw [shift, Rat.cast_add, Rat.cast_intCast, mul_add, mul_comm _ (z j : ℝ), sin_add_int_mul_two_pi]
  funext j
  have near : D.Approx sSq Y i j := approx j
  simp only [Approx, sines, one_div] at near
  rw [hS.bilin_comm (D.S.bilin.gramSchmidt D.e' i), shift] at near
  exact congrArg (fun α : ℤ => y j + α • D.S.bilin.dualFamily D.e' i)
    (ceil_eq (HasApp.spec (self := Sines.mean ..) 3) near)

/-- The coordinates `z_l` with `l < k`. -/
private def below (z : Fin r → ℤ) (k : ℕ) : Fin r → ℤ := fun l => if l < k then z l else 0

private theorem below_zero (z : Fin r → ℤ) : below z 0 = 0 := by
  ext l
  simp [below]

private theorem below_succ (z : Fin r → ℤ) (i : Fin r) : below z (i + 1) = below z i + Pi.single i (z i) := by
  ext l
  simp only [below, Pi.add_apply, Pi.single_apply]
  grind

private theorem below_self (z : Fin r → ℤ) : below z r = z := by
  ext l
  simp [below]

namespace Ok

variable {R₁Sq RMSq : ℝ} (h : D.Ok R₁Sq RMSq)
include h

theorem le_L : D.M ≤ D.L := h.le.trans (Submodule.smul_le_self_of_tower ..)

theorem isLevel : IsLevel (quot D.L D.M) ∧ kernel (quot D.L D.M) ≤ (4 : ℤ) • D.L := by
  have latL : D.L.IsLattice ℚ := h.latL
  have latM : D.M.IsLattice ℚ := h.latM
  exact ⟨isLevel_quot, (kernel_quot h.le_L).trans_le h.le⟩

theorem isBasis_dual : IsBasis (D.S.bilin.dualFamily D.b') (sharp D.S D.M) ℚ :=
  have := h.latM
  isBasis_sharp_dualFam h.posDef h.basis'

theorem isShortBasis_e : IsShortBasis D.S D.L D.v R₁Sq D.e := h.frame.shortFrom h.posDef h.basis

theorem isShortBasis_e' : IsShortBasis D.S (sharp D.S D.M) D.v' RMSq D.e' :=
  h.frame'.shortFrom h.posDef h.isBasis_dual

omit h in
/-- PAPER. Theorem 34.3: `(e_i)` and `(e'_i)` are size-reduced bases of `L` and `M^♯`. -/
theorem sizeReduced (h : D.Ok R₁Sq RMSq) : (IsBasis D.e D.L ℚ ∧ IsSizeReduced (gramOn D.S.bilin D.e)) ∧
    IsBasis D.e' (sharp D.S D.M) ℚ ∧ IsSizeReduced (gramOn D.S.bilin D.e') :=
  ⟨⟨h.isShortBasis_e.basis, h.isShortBasis_e.reduced⟩, h.isShortBasis_e'.basis, h.isShortBasis_e'.reduced⟩

theorem isBasis_e : IsBasis D.e D.L ℚ := h.isShortBasis_e.basis

theorem isBasis_e' : IsBasis D.e' (sharp D.S D.M) ℚ := h.isShortBasis_e'.basis

private theorem isBasis_dualFam : IsBasis (D.S.bilin.dualFamily D.e') D.M ℚ := by
  have latM : D.M.IsLattice ℚ := h.latM
  exact Pair.isBasis_dualFam h.posDef h.isBasis_e'

variable [Sines]

/-- Proof of 34.6, first sentence: `ψ(y_j) = ∑ 𝖼_i T_ij` and `G' = Gram(Y)`. -/
private theorem recover_label {Y : Fin ν → D.L} (hY : Spans Y) :
    D.recover sSq (label D.S D.Ω (quot D.L D.M) (split r Y)) =
      (List.finRange r).foldl (D.next sSq (gramOn D.S.bilin (vecs Y))) fun j => reducedAt D.S D.e' 0 (Y j) := by
  have latL : D.L.IsLattice ℚ := h.latL
  have latM : D.M.IsLattice ℚ := h.latM
  obtain ⟨-, comb_eq⟩ := split_spec h.frame.card hY
  have classes : comb (fun i => quot D.L D.M ((split r Y).1 i)) (split r Y).2 = fun j => quot D.L D.M (Y j) :=
    (map_comb ..).trans (congrArg _ comb_eq)
  simp only [recover_eq_foldl, label, ← gram_comb, comb_eq, classes, Cls.rep_quot h.posDef h.isBasis_e' h.le_L]

variable (sSq)

/-- Proof of Lemma 34.6, on the labels of basis states; the lemma on strings is `samplesRecovered`. -/
theorem recover_eq {sStar : ℝ} {Y : Fin ν → D.L} (hY : Y ∈ tuples D.L D.S sStar ν) (ha : ∀ i j, D.Approx sSq Y i j) :
    D.recover sSq (label D.S D.Ω (quot D.L D.M) (split r Y)) = vecs Y := by
  have latM : D.M.IsLattice ℚ := h.latM
  set y₀ : Fin ν → ι → ℚ := fun j => reducedAt D.S D.e' 0 (Y j) with hy₀
  have diff_mem (j) : Y j - y₀ j ∈ D.M := neg_sub (y₀ j) (Y j) ▸ neg_mem (reducedAt_spec h.posDef h.isBasis_e' 0 _).1
  choose z hz using fun j => h.isBasis_dualFam.mem_iff.1 (diff_mem j)
  let y (k : ℕ) (j : Fin ν) : ι → ℚ := y₀ j + latticePoint (D.S.bilin.dualFamily D.e') (below (z j) k)
  have shift (i : Fin r) (j) : D.S.bilin (Y j) (D.S.bilin.gramSchmidt D.e' i) =
      D.S.bilin (y i j) (D.S.bilin.gramSchmidt D.e' i) + z j i := by
    have rest : Y j - y i j = latticePoint (D.S.bilin.dualFamily D.e') (z j - below (z j) i) := by
      rw [map_sub, hz, sub_sub]
    rw [← sub_eq_iff_eq_add', ← LinearMap.map_sub₂, rest,
      pair_latPoint_gs h.posDef h.isBasis_e'.indep fun l (lt : (l : ℕ) < i) => by simp [below, lt]]
    simp [below]
  have round (i : Fin r) : D.next sSq (gramOn D.S.bilin (vecs Y)) (y i) i = y (i + 1) := by
    rw [next_eq h.posDef.isSymm (shift i) (ha i)]
    simp only [y, below_succ, map_add, Fintype.linearCombination_apply_single, add_assoc]
  rw [h.recover_label hY.1, ← hy₀]
  have start : y₀ = y 0 := by simp [y, below_zero]
  have stop : y r = vecs Y := by simp [y, below_self, hz]
  exact (List.foldl_finRange_induction (fun k x => x = y k) start fun i _ e => e ▸ round i).trans stop

theorem recover_mem (l : Label D.V r ν) (j : Fin ν) : D.recover sSq l j ∈ D.L := by
  have latM : D.M.IsLattice ℚ := h.latM
  rw [recover_eq_foldl]
  refine List.foldl_finRange_induction (fun _ (y : Fin ν → ι → ℚ) => ∀ j, y j ∈ D.L) (fun j => ?_)
    (fun i y mem j => ?_) j
  · exact Cls.rep_mem h.posDef h.isBasis_e' h.le_L _
  · exact add_mem (mem j) (D.L.smul_mem _ (h.le_L (h.isBasis_dualFam.mem i)))

end Ok

end Input

end QL.Pair
