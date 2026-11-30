/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.SharpEnds.Close
public import QLStatement.P01.Side.Overview
import QL.Analysis.Asymp.Tactic.Rules
public import QL.P01.Claims.Numbers.Ranks
public import QL.P01.Text.Abstract
public import QL.P01.Sharp.Circuit.Trusted
import QL.P01.Twostep.Correct
import QL.P01.Claims.SharpFirst
import QL.Num.Logs.Basic
import QL.P01.Twostep.BarnesWall
import QL.P01.Decode.Trusted
import QL.Lattice.Euclid.Sub.Primitive

/-! # Claims of the abstract and of the Overview that join statements of several sections

The statements on programs are closed for the named programs in `QL/Named/Overview`. -/

public section

namespace QL.Text

open Real Filter Matrix

/-! ## The running times are quasi-polynomial in the rank -/

private theorem quasiPoly_two_rpow (c j : ℕ) : QuasiPoly atTop fun m => 2 ^ (c * logb 2 m ^ j) := by
  exact ⟨j + 1, by asymp⟩

/-- PAPER. P01 abstract: the bounds for the numbers of steps are quasi-polynomial in the rank `m` over `ℤ` and
polynomial in the input length `β`. They are `T(m, β)` in Parts 1 and 4, with a factor `k^(lg m)`, `k ≤ m`, for ideals;
`T_k(m, β)`, `k ≤ m + 1`, `k^(lg m) T₁(m, β)` for ideals and `m^(12 lg m) β^C` in Part 5; `quasiSteps` for module
lattices of ring degree `2^a ≤ m` and rank at most `a^b`, the factor of `β^C` in `SolvesPlainAt`, and `steps` for rank
two (`NTRULine`). -/
theorem quasiPoly_bounds (C b : ℕ) : ∃ Q : ℕ → ℝ, QuasiPoly atTop Q ∧ ∀ m, 2 ≤ m →
    (∀ β, IntLat.TT C m β ≤ Q m * β ^ C) ∧ (∀ k ≤ m, ∀ β, NumberFields.printedSteps C m k β ≤ Q m * β ^ C) ∧
    (∀ k ≤ m + 1, ∀ β, Iso.T C k m β ≤ Q m * β ^ C) ∧
    (∀ k ≤ m, ∀ β, (k : ℝ) ^ logb 2 m * Iso.T C 1 m β ≤ Q m * β ^ C) ∧ (m : ℝ) ^ (12 * logb 2 m) ≤ Q m ∧
    ∀ a, 2 ^ a ≤ m → (∀ κ, ModuleLattices.quasiSteps C b a κ ≤ Q m * (64 * κ) ^ C) ∧
      2 ^ (400 * C * a ^ (8 * b + 2)) ≤ Q m ∧ ∀ κ, 1 ≤ a → ModuleLattices.steps C (2 ^ a) 2 κ ≤ Q m * (64 * κ) ^ C := by
  refine ⟨_, quasiPoly_two_rpow (17 + 576 * C ^ 3) (8 * b + 2), fun m hm => ?_⟩
  have one_le := one_le_logb_natCast hm
  have sq_le : logb 2 m ^ 2 ≤ logb 2 m ^ (8 * b + 2) := pow_le_pow_right₀ one_le (by omega)
  have main {x : ℝ} (hx : x ≤ (m : ℝ) ^ (17 * logb 2 m)) :
      x ≤ 2 ^ ((17 + 576 * C ^ 3 : ℕ) * logb 2 m ^ (8 * b + 2)) := hx.trans (by logs)
  have lglg_le : logb 2 (logb 2 (4 * m)) ≤ 3 * logb 2 m := by logs
  refine ⟨fun β => ?_, fun k hk β => ?_, fun k hk β => ?_, fun k hk β => ?_, main (by logs), fun a ha => ?_⟩
  · exact mul_le_mul_of_nonneg_right (main (by logs)) (by positivity)
  · rw [NumberFields.printedSteps, IntLat.TT, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (main (by logs)) (by positivity)
  · rw [Iso.T]
    refine mul_le_mul_of_nonneg_right (main ?_) (by positivity)
    split_ifs <;> logs [(k : ℝ) ≤ m ^ 2]
  · rw [Sharp.T_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (main (by logs)) (by positivity)
  have degree : (a : ℝ) ≤ logb 2 m := by logs
  have le_cube : (C : ℝ) ≤ C ^ 3 := mod_cast Nat.le_self_pow three_ne_zero C
  have power {e : ℕ} {x : ℝ} (hx : x ≤ 576 * C ^ 3) (he : e ≤ x * logb 2 m ^ (8 * b + 2)) :
      (2 : ℝ) ^ e ≤ 2 ^ ((17 + 576 * C ^ 3 : ℕ) * logb 2 m ^ (8 * b + 2)) := by
    rw [← rpow_natCast 2]
    refine rpow_le_rpow_of_exponent_le one_le_two (he.trans ?_)
    push_cast
    gcongr
    linarith
  have modules (κ : ℕ) : ModuleLattices.quasiSteps C b a κ ≤
      2 ^ ((17 + 576 * C ^ 3 : ℕ) * logb 2 m ^ (8 * b + 2)) * (64 * κ) ^ C := by
    refine mul_le_mul_of_nonneg_right (power le_rfl ?_) (by positivity)
    push_cast
    gcongr
  refine ⟨modules, power (x := 400 * C) (by linarith) ?_, fun κ pos =>
    (ModuleLattices.steps_le_quasiSteps (k := 1) κ pos (Nat.one_le_pow _ _ pos) le_rfl).trans (modules κ)⟩
  push_cast
  gcongr

/-! ## Conventions -/

open Pair in
/-- An even unimodular lattice of positive rank is not isometric to a sublattice of any `ℤ^κ`. -/
private theorem not_isIsometry_of_even {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix ι ι ℚ} {X : Submodule ℤ (ι → ℚ)} (hS : S.PosDef) (unimodular : Pair.sharp S X = X)
    (even : ∀ x ∈ X, ∃ n : ℤ, quad S x = 2 * n) {Λ : Submodule ℤ (κ → ℚ)} (hΛ : Λ ≤ integerVectors κ)
    (g : Matrix κ ι ℚ) : ¬ IsIsometry S X 1 Λ g := by
  classical
  rintro ⟨form, rfl⟩
  rw [Matrix.mul_one] at form
  have row (j : κ) : g j = 0 := by
    obtain ⟨y, represents⟩ : ∃ y, y ᵥ* S = g j := vecMul_surjective_iff_isUnit.2 hS.isUnit _
    have coord (x) : S.bilin y x = (g *ᵥ x) j := by rw [bilin_apply, dotProduct_mulVec, represents]; rfl
    have mem : y ∈ X := unimodular.le (Pair.mem_sharp.2 fun x hx => by
      obtain ⟨n, hn⟩ := hΛ (mulVec_mem_act hx) j
      exact ⟨n, (coord x).trans hn⟩)
    obtain ⟨n, hn⟩ := even y mem
    have sq_le : (g *ᵥ y) j * (g *ᵥ y) j ≤ quad S y := by
      rw [← form, quad_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg ((g *ᵥ y) i)) (Finset.mem_univ j)
    rw [← coord, bilin_self, hn] at sq_le
    obtain rfl : n = 0 := by
      have : 2 * n * (2 * n) ≤ 2 * n := by exact_mod_cast sq_le
      nlinarith
    obtain rfl : y = 0 := by_contra fun ne => (hS.quad_pos ne).ne' (by simpa using hn)
    rw [← represents, zero_vecMul]
  obtain rfl : g = 0 := funext row
  exact hS.det_pos.ne' (by simp [← form])

open Pair in
/-- PAPER. P01 Overview, «Results»: an integral lattice need not be isometric to a sublattice of `ℤ^m`; some integral
lattice (the proof takes `E₈`) is isometric to no sublattice of `ℤ^m`, whatever `m`. -/
theorem exists_integral_not_sublattice : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : Matrix ι ι ℚ)
    (X : Submodule ℤ (ι → ℚ)), S.PosDef ∧ X.IsLattice ℚ ∧ X ≤ Pair.sharp S X ∧
      ∀ m, ∀ Λ ≤ ℤ^m, ∀ g, ¬ IsIsometry S X 1 Λ g :=
  have ⟨_, unimodular, even⟩ := BW.even_unimodular_three
  ⟨_, _, inferInstance, BW.form 3, BW.lat 3, BW.posDef_form, inferInstance, unimodular.ge,
    fun _ _ => not_isIsometry_of_even BW.posDef_form unimodular even⟩

/-! ## The tables -/

section Tables

open Crypto ModuleLattices

variable {P V : Prog Empty Empty} {C e : ℕ}

/-- From Theorem B (b) and (c). -/
theorem linearFactors {P' C'} (sivp : SIVP P C) (cvp : CVP P' C') : LinearFactors P C P' C' :=
  fun Λ _ hκ => ⟨sivp.factor Λ hκ, fun τ => cvp.factor Λ τ hκ⟩

/-- From Theorem A and Corollary 24.8. -/
theorem certificate_of_bounded_rank [Part3.Apps] (h : Verifier V C) : CertifiesBoundedRank V C := by
  refine ⟨h.time, fun k₀ Λ hk Y => ⟨fun filtration => ?_, fun not w => h.only Λ Y w not⟩⟩
  obtain ⟨w, short, accepts⟩ := h.certificate Λ Y filtration
  refine ⟨w, short.trans ?_, accepts⟩
  have rank : Λ.k * Λ.n < (bitsOf Λ.data).length :=
    calc Λ.k * Λ.n < leafCount Λ.G :=
          Λ.rank ▸ (Enumeration.card_fin _).ge.trans_lt (card_lt_leafCount (δ := fun _ => Fin Λ.r → ℚ) Λ.G)
      _ ≤ leafCount Λ.data := Nat.le_add_right ..
      _ ≤ _ := leafCount_le_length_bitsOf _
  have pos := Nat.mul_pos Λ.one_le Λ.one_le_n
  generalize (bitsOf Λ.data).length = β at rank ⊢
  calc (2 * Λ.k * Λ.n) ^ (C * Λ.k ^ 2) * β ^ C ≤ (β ^ 2) ^ (C * k₀ ^ 2) * β ^ C := by gcongr <;> nlinarith
    _ = _ := by ring

open Iso IntLat in
/-- From Theorem 38.3 (b). -/
theorem decodes_of_short [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] (h : ListDecodes P C) :
    DecodesGivenShort P C := by
  refine ⟨h, fun q t hm ⟨form, short, pos, le⟩ hR κ input given => ?_⟩
  have gs := short.isGsDual form
  have one_le : (1 : ℚ) ≤ 12 * q.r := by exact_mod_cast (by omega : 1 ≤ 12 * q.r)
  have valid : IsDualInput q :=
    ⟨hm, form, hR ▸ one_le_pow₀ one_le, hR.le, hR ▸ (isFrame_sharp_iff form).2 ⟨gs.det_ne, gs.short⟩, pos, le⟩
  have returns := (h.choose_spec q 0 t valid le_rfl (by norm_num) κ input given).2
  refine returns.mono (by simp [dualSteps, hR, T, Sharp.kForm]) le_rfl
    fun μ ⟨sure, likely⟩ => ⟨?_, by simpa using likely⟩
  exact Program.Succeeds.imp sure fun _ listed => by simpa using listed.2

open Iso IntLat in
/-- From Theorem 31.7 (b) and (c). -/
theorem isometries_of_barnesWall [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method]
    [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method] [∀ n, (Pair.classBasisTask n).Method]
    [∀ n, (Pair.spanningTask n).Method] (h : AllIsometries P C) : MatchesBarnesWall P C := by
  refine h.imp fun _ h j n' G G' ε hj bw scaled pos eps => ?_
  have two_le : 2 ≤ 4 ^ j := (by norm_num : 2 ≤ 4 ^ 1).trans (Nat.pow_le_pow_right four_pos hj)
  exact (h ⟨⟨_, G, ε⟩, n', G'⟩ two_le (isBW bw).1 pos eps (barnesWallSpans j hj _ bw scaled)).mono
    (fun _ _ => (Sharp.T_self _ _ (one_le_two.trans two_le)).le) fun _ _ => (Sharp.T_one ..).le

end Tables

open Pair BW in
/-- PAPER. P01 Overview, «Informal outline of the methods»: for a Barnes-Wall lattice `X` of rank `4^j ≥ 4`, scaled as
in Theorem 31.7, the group `O♯(X)` is isomorphic to the extraspecial `2`-group `E` of [NRS01]
(`isExtraspecial_pauli`). -/
theorem osh_equiv_pauli {j : ℕ} (hj : 1 ≤ j) {G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ} (h : Iso.IsBarnesWall (2 * j) G)
    (scaled : Nonempty (((Fin (4 ^ j) → ℤ) ⧸ Iso.rows G) ≃+ (Fin (4 ^ j / 2) → ZMod 2))) :
    Nonempty (Osh (ratM G) (integerVectors _) ≃* pauli (2 * j)) := by
  obtain ⟨form, bw⟩ := Iso.isBW h
  obtain ⟨d⟩ := scaled
  obtain ⟨d'⟩ := Iso.disc_equiv form
  obtain ⟨φ, hφ⟩ := bw.exists_isometry hj std_le_sharp ⟨d'.symm.trans d⟩
  obtain ⟨ψ, left_inv, right_inv⟩ := hφ.exists_inv posDef_form
  rw [← map_conj_Osh posDef_form hφ left_inv right_inv, ((cor_bw (l := 2 * j) (by omega)).even (even_two_mul j)).2.1]
  exact ⟨((conj φ ψ left_inv right_inv).subgroupMap _).symm⟩

end QL.Text
