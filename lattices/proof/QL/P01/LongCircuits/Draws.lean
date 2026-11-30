/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Gather
import QL.Num.Round.Log
public import QLStatement.P01.Text.One.Inputs

/-! # The hypotheses and the distribution of Proposition 7.3 as the trusted statements have them -/

public section

namespace QL.IntLat

open Matrix Sampler

/-- The matrix `H⁻¹ G` of the operator `A`, over the rationals and over the reals. -/
theorem quotient_eq {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin m) (Fin m) ℚ) :
    (H⁻¹ * G.map (↑) : Matrix _ _ ℚ).map (↑) = (matR H)⁻¹ * realM G := by
  rw [(Matrix.inv_map_ringHom _)]
  ext
  simp [mul_apply]

/-- (7.1). -/
private theorem width_iff {q : Draw} (form : Matrix.PosDef q.G) (posDef : q.H.PosDef) (pos : 0 < q.ε)
    (le : q.ε ≤ 1 / 2) : let A : Matrix _ _ ℝ := (q.H⁻¹ * q.G.map (↑) : Matrix _ _ ℚ).map (↑)
    Width (realM q.G) (q.H.map (↑)) √q.sSq (2 * Real.log (8 / q.ε)) ↔
      √A.trace + √(4 * Real.log (8 / q.ε) * sSup (spectrum ℝ A)) ≤ √(2 * Real.pi) * √q.sSq := by
  rw [quotient_eq]
  exact width_log_iff (posDef_realM form) (Matrix.posDef_map_ratCast_iff.2 posDef) (by num) (by num)

theorem IsDraw.valid {q : Draw} (h : IsDraw q) (hm : 1 ≤ q.m) : q.Valid :=
  ⟨hm, h.form, h.posDef, h.short, h.width_pos, h.pos, h.le, (width_iff h.form h.posDef h.pos h.le).2 h.width⟩

theorem _root_.QL.Sampler.Draw.Valid.isDraw {q : Draw} (h : q.Valid) : IsDraw q :=
  ⟨h.form, h.short, h.posDef, h.sSq_pos, h.eps_pos, h.eps_le,
    (width_iff h.form h.posDef h.eps_pos h.eps_le).1 h.width⟩

/-- `D_{Λ*,s,c}` as the trusted statement has it. -/
theorem pr_law {q : Draw} (posDef : q.H.PosDef) (pos : 0 < q.sSq) (S : Set (Fin q.m → ℤ)) :
    q.law.prob S = drawProb q S := by
  have hH : (q.H.map (↑) : Matrix _ _ ℝ).PosDef := Matrix.posDef_map_ratCast_iff.2 posDef
  have sq_pos : (0 : ℝ) < q.sSq := Rat.cast_pos.2 pos
  have width_pos := Real.sqrt_pos.2 sq_pos
  have scaled : ((q.sSq • q.H).map (↑) : Matrix _ _ ℝ) = √q.sSq ^ 2 • q.H.map (↑) := by
    ext
    simp [sq_pos.le]
  have exponent (n : Fin q.m → ℤ) : quad (q.H.map (↑) : Matrix _ _ ℝ)⁻¹ (fun i => n i - q.c i) / √q.sSq ^ 2 =
      ((ratV n - q.c) ⬝ᵥ q.H⁻¹ *ᵥ (ratV n - q.c) / q.sSq : ℚ) := by
    rw [Real.sq_sqrt sq_pos.le, ← quad_apply, Rat.cast_div, ← Rat.coe_castHom, Matrix.inv_map_ringHom, ← quad_map]
    exact congrArg (quad _ · / _) (funext fun i => by simp)
  rw [Draw.law, scaled, dualLaw_smul hH width_pos, pr_gaussianLaw (gaussSummable_ints hH width_pos _)]
  simp only [drawProb, exponent, gaussianShare]

/-- PAPER. Section 7.1: an element `y` of `Λ*` is represented by the integers `⟨y, e_i⟩`, and `drawProb` is the
distribution of these integers under `D_{Λ*,s,c}`. -/
theorem drawProb_eq {q : Draw} (posDef : q.H.PosDef) (pos : 0 < q.sSq) {c : Fin q.m → ℝ}
    (center : ∀ i, (matR q.H).bilin c (Pi.single i 1) = q.c i) (S : Set (Fin q.m → ℤ)) :
    (∀ n : Fin q.m → ℤ, ∃! y : Sampler.sharp (matR q.H), ∀ i, (matR q.H).bilin y (Pi.single i 1) = n i) ∧
      drawProb q S =
        (widthLaw (matR q.H) √q.sSq c).prob {y | ∃ n ∈ S, ∀ i, (matR q.H).bilin y (Pi.single i 1) = n i} := by
  have hH : (matR q.H).PosDef := Matrix.posDef_map_ratCast_iff.2 posDef
  have sq_pos : (0 : ℝ) < q.sSq := Rat.cast_pos.2 pos
  have entry (y i) : (matR q.H).bilin y (Pi.single i 1) = (matR q.H *ᵥ y) i := by
    rw [hH.isSymm.bilin_comm, bilin_apply, single_one_dotProduct]
  have spells (y : Sampler.sharp (matR q.H)) (n : Fin q.m → ℤ) :
      (∀ i, (matR q.H).bilin y (Pi.single i 1) = n i) ↔ ints y = n := by
    simp only [entry, ← cast_ints, Int.cast_inj, funext_iff]
  simp only [spells, exists_eq_right']
  refine ⟨(ints_bijective hH).existsUnique, ?_⟩
  have law := map_ints_widthLaw hH (Real.sqrt_pos.2 sq_pos) c
  have scaled : √q.sSq ^ 2 • matR q.H = (q.sSq • q.H).map (↑) := by
    ext
    simp [sq_pos.le]
  rw [scaled, show matR q.H *ᵥ c = fun i => (q.c i : ℝ) from funext fun i => (entry c i).symm.trans (center i)] at law
  rw [← pr_law posDef pos, Draw.law, ← law, PMF.pr_map]
  rfl

end QL.IntLat
