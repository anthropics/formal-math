/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Finite.Points
import QL.Close.Short.FP
import QL.P03.Quotient.Frame
public import QL.Host.Stacks.Plain

/-! # Paper 3: Lemma A.2 on the trusted machine, and witnesses for the hypotheses of Proposition 11.4 and Lemma A.2 -/

public section

namespace QL.P03

open Machine

/-- The objects that are listed in Definition A.1. -/
private structure Objects : Type where
  (n p : ℕ)
  e : Est n

/-- No assumption. P03 Lemma A.2 on the machine. -/
theorem exists_finiteVersions : ∃ᵈ (s : Source) (C : ℕ) (d : ℕ), FiniteVersions s.plain C d := by
  have objects := Poly.given (x := fun I : Objects => (I.e, UnaryNumber.mk I.p))
  obtain ⟨d, length⟩ := (PolyU.bd (Est.polyU_len objects.fst objects.snd)).exists_le
  have input :=
    Poly.given (x := fun I : Σ I : Objects, Fin (I.e.finite I.p).len → Bool => (I.1.e, UnaryNumber.mk I.1.p, I.2))
  have brisk :=
    Est.brisk_finiteText (S := fun _ => noInterface) (ans := fun _ => ⊤) input.fst input.snd.fst input.snd.snd
  obtain ⟨s, C, H⟩ := brisk.exists_fp fun I => (I.1.e.always_finiteText I.1.p I.2).sure _
  obtain ⟨⟨time, maps⟩, executes⟩ := H C le_rfl
  refine ⟨s, C, d, time, inferInstance, fun n p e t valid => ⟨valid.isFinite, ?_, fun ω => ?_⟩⟩
  · exact (length ⟨n, p, e⟩).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf _) _) _)
  · exact ⟨executes ⟨⟨n, p, e⟩, ω⟩, maps ⟨⟨n, p, e⟩, ω⟩⟩

/-! ## The hypotheses can be satisfied -/

/-- The pair `(Id, ∅)` of rank one. -/
private abbrev unitRep : Rep ℚ 1 := ⟨1, one_pos, le_rfl, 1, []⟩

private theorem gram_unitRep : unitRep.gram 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim ..
  simp [Rep.gram, Rep.D, Rep.dAll]

private theorem bounded_unitRep {h : ℕ} (sizeB : leafCount (1 : Matrix (Fin 1) (Fin 1) ℚ) ≤ h)
    (sizeU : leafCount unitRep.U ≤ h) (sizeW : leafCount unitRep.W ≤ h) (sizeτ : leafCount (1 : ℚ) ≤ h) :
    Bounded 1 1 unitRep h := by
  have one_le : (1 : ℚ) ≤ 2 ^ h := one_le_pow₀ one_le_two
  have eigen : EigenIn (1 : Matrix (Fin 1) (Fin 1) ℚ) (2 ^ h)⁻¹ (2 ^ h) := by
    have scaled {x y : ℚ} (le : x ≤ y) : (y • (1 : Matrix (Fin 1) (Fin 1) ℚ) - x • 1).PosSemidef :=
      sub_smul y x (1 : Matrix (Fin 1) (Fin 1) ℚ) ▸ Matrix.PosSemidef.one.smul (sub_nonneg.2 le)
    exact ⟨by simpa only [one_smul] using scaled (inv_le_one_of_one_le₀ one_le),
      by simpa only [one_smul] using scaled one_le⟩
  refine ⟨by simp [Rep.Valid], Nat.zero_le _, by rwa [gram_unitRep], sizeB, sizeU, sizeW, sizeτ, fun i => ?_⟩
  simpa [Matrix.one_apply, Subsingleton.elim i 0] using one_le

/-- The hypotheses of Proposition 11.4 hold for the lattice `ℤ` with `τ = 1`, `J = 1` and `ζ = 0.7`. -/
theorem exists_site : ∃ hψ, Site (1 : RatMatrix 1 1) 1 1 hψ (.start ℚ one_pos) ∧
    (Rep.start ℚ one_pos).Mid (1 : RatMatrix 1 1) 1 fun _ => 0.7 := by
  have data : Data (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 := ⟨by simp, one_pos⟩
  have bounded := bounded_unitRep (h := max (max _ _) (max _ _)) (le_max_of_le_left (le_max_left ..))
    (le_max_of_le_left (le_max_right ..)) (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
  have normSq : ‖unitRep.zeta 1 1 fun _ => 0.7‖ ^ 2 = 0.49 := by
    rw [Rep.normSq_zeta data bounded.valid, gram_unitRep]
    norm_num [quad_apply, dotProduct]
  exact ⟨_, ⟨data, bounded, le_rfl⟩, normSq.ge.trans' (by norm_num), normSq.le.trans (by norm_num)⟩

/-- The hypotheses of Lemma A.2 hold for both estimators, in the same situation. -/
theorem exists_valid (p : ℕ) (gradient : Bool) : ∃ (e : Est 1) (t : e.V), e.Valid p t ∧ e.kind.isLeft = gradient := by
  obtain ⟨_, site, mid⟩ := exists_site
  have valid (kind) := Est.Valid.mk (e := ⟨1, 1, 1, 1, _, unitRep, fun _ => 0.7, kind⟩) (p := p) (t := 0) site.data
    site.bounded le_rfl le_rfl mid.1 mid.2
  cases gradient
  · exact ⟨_, _, valid (.inr (true, 0)) fun i => by simp, rfl⟩
  · exact ⟨_, _, valid (.inl 1) one_ne_zero, rfl⟩

end QL.P03
