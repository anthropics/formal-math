/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Find
public import QL.P01.Data.Check.Plain
public import QL.P01.Data.Apps
public import QL.P01.WeylLattice.Duality
public import QL.P01.Data.Weyl
public import QL.Data.Read.Spells
public import QL.Data.Matrix.Linear
import QL.P01.Data.Poly.Relative
import QL.P01.Maps.Text
public import QL.Lattice.Hermitian.Filtration.Canonical

/-! # The verifier of certificates (Proposition 24.1 (a): the algorithm and what it accepts)

Saturated submodules are given by bases of their spans over `E`, forms on `L_{m,g}` by their matrices in the basis
`(y_Q)`. -/

public section

open Real

namespace QL

/-! ## The rational number `c_g` of the verifier (proof of Proposition 24.1) -/

/-- A relative error of at most `ε ≤ 1/2` is an error of at most `2 ε` in the logarithm. -/
private theorem log_expWithin [∀ y : ℚ, HasApp (exp y)] (y : ℚ) {ε : ℚ} (h : 0 < ε) (h1 : ε ≤ 1 / 2) :
    0 < expWithin y ε ∧ |log (expWithin y ε) - y| ≤ 2 * ε := by
  have hε : (0 : ℝ) < ε := mod_cast h
  have hε1 : (ε : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 h1
  obtain ⟨lower, upper⟩ := abs_le.1 (abs_expWithin_sub_le y h)
  have le_near : exp (y - 2 * ε) ≤ expWithin y ε := by
    rw [sub_eq_add_neg, exp_add]
    nlinarith [exp_neg_two_mul_le hε.le hε1]
  have pos : (0 : ℝ) < expWithin y ε := (exp_pos _).trans_le le_near
  refine ⟨mod_cast pos, abs_le.2 ⟨by linarith [(le_log_iff_exp_le pos).2 le_near], ?_⟩⟩
  rw [sub_le_iff_le_add', log_le_iff_le_exp pos, exp_add]
  nlinarith [add_one_le_exp (2 * ε : ℝ)]

/-- Proof of 24.1 (a): approximations of the two logarithms with absolute error at most `η/16` give a number `y` with
`|y - 2m (p + 7η/8)| ≤ m η/16`. -/
private theorem abs_exponent_sub_le {N m η q₁ l₁ a₁ q₂ l₂ a₂ p : ℝ} (hN : 1 ≤ N) (hm : 0 ≤ m) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) (h₁ : |a₁ - l₁| ≤ η / 16) (h₂ : |a₂ - l₂| ≤ η / 16)
    (hp : 2 * m * p = -(m / N) * (q₁ * l₁ + q₂ * l₂)) :
    |-(m / N) * (q₁ * a₁ + q₂ * a₂) + 7 / 4 * m * η - 2 * m * (p + 7 / 8 * η)| ≤ 1 / 16 * m * η :=
  calc _ = |-(m / N) * (q₁ * (a₁ - l₁) + q₂ * (a₂ - l₂))| := congrArg _ (by linear_combination -hp)
    _ = m / N * |q₁ * (a₁ - l₁) + q₂ * (a₂ - l₂)| := by rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    _ ≤ m * (q₁ * |a₁ - l₁| + q₂ * |a₂ - l₂|) := mul_le_mul (div_le_self hm hN)
        ((abs_add_le ..).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hq₁, abs_of_nonneg hq₂])) (abs_nonneg _) hm
    _ ≤ m * (q₁ * (η / 16) + q₂ * (η / 16)) := by gcongr
    _ = _ := by rw [← add_mul, hq]; ring

/-- Proof of 24.1 (a): an approximation `c_g` of `e^y` with relative error at most `η/16` has
`2m (p + 3η/4) ≤ log c_g ≤ 2m (p + η)`. -/
private theorem log_expWithin_mem [∀ y : ℚ, HasApp (exp y)] {m : ℕ} {η y : ℚ} {p : ℝ} (hm : 1 ≤ m) (h₀ : 0 < η)
    (h₁ : η ≤ 1) (near : |y - 2 * m * (p + 7 / 8 * η)| ≤ 1 / 16 * m * η) :
    0 < expWithin y (η / 16) ∧ 2 * m * (p + 3 / 4 * η) ≤ log (expWithin y (η / 16)) ∧
      log (expWithin y (η / 16)) ≤ 2 * m * (p + η) := by
  obtain ⟨pos, relative⟩ := log_expWithin y (ε := η / 16) (by positivity) (by linarith)
  have scale : (η : ℝ) ≤ m * η := le_mul_of_one_le_left (mod_cast h₀.le) (mod_cast hm)
  push_cast at relative
  rw [abs_le] at near relative
  exact ⟨pos, by linarith, by linarith⟩

/-! ## The verifier -/

open Module Shape Alg
open scoped MatrixOrder

namespace Claim

variable {k δ : ℕ} (c : Claim (EN k) δ) (U : LatData (EN k) (Fin δ)) (η : ℚ)

open scoped Part3.Apps in
/-- The number `c_g`, if `P` lists the points of the members of `𝒲` that are vertices. -/
@[expose] noncomputable def bound [Part3.Apps] (P : List (ℕ × ℚ)) (g : ℕ) : ℚ :=
  let p := lastLe P g
  let q := firstGt P g
  expWithin (c.exponent η g p.1 q.1 (logWithin p.2 (η / 16)) (logWithin q.2 (η / 16))) (η / 16)

theorem plain_boundText [Part3.Apps] {S : Interface} (P) : (c.boundText η P : Alg S _).Plain fun g => c.bound η P g.1 :=
  .step_bind (.step_bind (.step_bind .step))

/-- The last tests, for the lattices `L_{m,g}` and the numbers `c_g`. -/
@[expose] def Passes (L : ∀ g : Inner δ, LatData (EN k) (SST (c.m • ω δ g.1))) (b : Inner δ → ℚ) : Prop :=
  (∀ g, (L g).lat.HasIntegralValues (c.φ g)) ∧ (∀ g, TotPos (c.φ g)) ∧ ∀ g, TotLe (c.φ g) ((b g : EN k) • (L g).T)

/-- The claim passes all tests. -/
@[expose] def Accepted [Part3.Apps] : Prop :=
  c.WellFormed ∧ c.Passes (fun g => U.weyl (c.m • ω δ g.1)) fun g => c.bound η (U.corners c.𝒲) g.1

noncomputable instance : Dec (Claim (EN k) δ) := ⟨fun v => ⟨dec v.hd, dec v.tl.hd, dec v.tl.tl⟩, fun c =>
  congrArg (fun p : _ × Σ m : ℕ, ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) (EN k) =>
    Claim.mk p.1 p.2.1 p.2.2) (dec_enc (c.bases, ⟨c.m, c.φ⟩))⟩

/-- The claim that the string `w` spells, if it has the property `P`. -/
theorem read_eq_some {w : BinaryTree} {c : Claim (EN k) δ} {P : Claim (EN k) δ → Prop} [DecidablePred P] :
    ((Function.partialInv enc w).filter fun c => P c) = some c ↔ enc c = w ∧ P c := by
  rw [Option.filter_eq_some_iff, Function.Injective.isPartialInv Enc.Injective.inj c w, decide_eq_true_eq]

open Classical in
theorem _root_.QL.LatData.plain_verifier [Part3.Apps] {S : Interface} (w : BinaryTree) :
    (U.verifier η w : Alg S _).Plain ((Function.partialInv enc w).filter fun c => c.Accepted U η) := by
  refine .step_bind ?_
  split
  · next none =>
    exact Plain.pure.congr (Option.ext fun c => ⟨nofun, fun accepted =>
      none.symm.trans (read_eq_some.2 ((read_eq_some.1 accepted).imp_right And.left))⟩)
  · next c read =>
    obtain ⟨string, formed⟩ := Option.filter_eq_some_iff.1 read
    replace formed := of_decide_eq_true formed
    refine (Weyl.plain_latText U).bind <| (Test.plain_vertices U formed.2.2.1 formed.2.2.2.1).bind <|
      (c.plain_boundText ..).bind <| (Test.plain_valued ..).bind <| (Test.plain_definite formed.2.2.2.2).bind <|
        (Test.plain_le formed.2.2.2.2 fun _ => (U.weyl _).pos.isSymm.smul _).bind <| Plain.step.congr ?_
    simp [string, Option.filter_some, Accepted, formed, Passes, LatData.corners, 𝒲, ← HermitianLattice.map_vertexBases,
      Function.comp_def, and_assoc]

/-- The algorithm accepts the string `w` if and only if `w` is a claim that passes all tests. -/
theorem _root_.QL.LatData.verifier_sure [Part3.Apps] {S : Interface} {ans : AllowedAnswers S} (w : BinaryTree) :
    (U.verifier η w).Sure ans fun o => ∀ c, o = some c ↔ enc c = w ∧ c.Accepted U η := fun o out c => by
  classical
  rw [((U.plain_verifier η w).out ..).1 out, read_eq_some]

/-- The claim consists of terms of the canonical filtration and of a certificate with an exponent at most `m`. -/
structure OfTerms (η : ℝ) (m : ℕ) : Prop where
  written : c.bases = c.𝒲.map U.basisOf
  nodup : c.𝒲.Nodup
  term : ∀ S ∈ c.𝒲, U.lat.IsTerm (U.lat.saturatedCut S)
  le : c.m ≤ m
  cert : Certificate U.lat (U.lat.satSet c.𝒲) η c.m c.φ

variable {c U η} (h₀ : 0 < η) (h₁ : η ≤ 1)
include h₀ h₁

open scoped Part3.Apps in
/-- Proof of 24.1 (a), the bound: `2m p_𝒲(g) = -(m/N)(q₁ log r_(W₁) + q₂ log r_(W₂))` for consecutive vertices, with
`q₁, q₂ ≥ 0` and `q₁ + q₂ = 1`; hence the inequalities for `c_g`. -/
theorem bound_spec [Part3.Apps] (hm : 1 ≤ c.m) (hb : ⊥ ∈ c.𝒲) (ht : ⊤ ∈ c.𝒲) {g : ℕ} (hg : g < δ) :
    0 < c.bound η (U.corners c.𝒲) g ∧
    2 * c.m * (U.lat.polygonOf (U.lat.satSet c.𝒲) g + 3 / 4 * η) ≤ Real.log (c.bound η (U.corners c.𝒲) g) ∧
      Real.log (c.bound η (U.corners c.𝒲) g) ≤ 2 * c.m * (U.lat.polygonOf (U.lat.satSet c.𝒲) g + η) := by
  obtain ⟨W₁, W₂, left, right, below, above, -⟩ := U.exists_polygonOf_eq hb ht hg
  replace below : (finrank (EN k) W₁ : ℚ) ≤ g := Nat.cast_le.2 below
  replace above : (g : ℚ) < finrank (EN k) W₂ := Nat.cast_lt.2 above
  let q₁ : ℚ := (finrank (EN k) W₂ - g) / (finrank (EN k) W₂ - finrank (EN k) W₁)
  let q₂ : ℚ := (g - finrank (EN k) W₁) / (finrank (EN k) W₂ - finrank (EN k) W₁)
  have sum : q₁ + q₂ = 1 := by rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
  have polygon : 2 * c.m * U.lat.polygonOf (U.lat.satSet c.𝒲) g =
      -(c.m / (2 ^ k : ℕ)) * (q₁ * Real.log (U.point W₁).2 + q₂ * Real.log (U.point W₂).2) := by
    simp only [← U.heightAt_corners hb ht hg, Approx.heightAt, left, right, LatData.point, q₁, q₂]
    push_cast
    field_simp
  have weights : 0 ≤ q₁ ∧ 0 ≤ q₂ := ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
  have error (r : ℚ) : |logWithin r (η / 16) - Real.log r| ≤ η / 16 := by
    simpa using abs_logWithin_sub_le r (ε := η / 16) (by positivity)
  have near := abs_exponent_sub_le (mod_cast Nat.one_le_two_pow) c.m.cast_nonneg (mod_cast weights.1)
    (mod_cast weights.2) (mod_cast sum) (error _) (error _) polygon
  simp only [bound, left, right]
  exact log_expWithin_mem hm h₀ h₁ (by simpa [exponent, q₁, q₂, LatData.point] using near)

/-- Proof of Proposition 24.1 (a): if the algorithm accepts, the `φ_g` are a certificate that `p_U ≤ p_𝒲 + η`. -/
theorem Accepted.certificate [Part3.Apps] (hδ : 2 ≤ δ) (h : c.Accepted U η) :
    Certificate U.lat (U.lat.satSet c.𝒲) η c.m c.φ := by
  obtain ⟨⟨hm, -, hb, ht, -⟩, valued, definite, le⟩ := h
  have hm : 1 ≤ c.m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  refine ⟨hδ, HermitianLattice.mem_satSet.2 ⟨_, hb, HermitianLattice.saturatedCut_bot⟩,
    HermitianLattice.mem_satSet.2 ⟨_, ht, HermitianLattice.saturatedCut_top⟩, mod_cast h₀,
    mod_cast h₁, hm, fun g => ?_, fun g v => ?_⟩ <;> rw [← U.lat_weyl]
  · exact HermitianLattice.isIntegralForm_iff.2 ⟨definite g, valued g⟩
  · obtain ⟨pos, -, upper⟩ := bound_spec (U := U) h₀ h₁ hm hb ht g.1.2
    refine (totLe_smul_iff.1 (le g) v).trans
      (smul_le_smul_of_nonneg_right ?_ ((U.weyl _).pos v).posSemidef.nonneg)
    exact (Real.log_le_iff_le_exp (mod_cast pos)).1 upper

/-- Proof of Proposition 24.1 (a): the algorithm accepts every certificate that `p_U ≤ p_𝒲 + 3η/4` with an exponent
`m ≥ δ²`. -/
theorem accepted_of_certificate [Part3.Apps] (h : Certificate U.lat (U.lat.satSet c.𝒲) (3 / 4 * η) c.m c.φ)
    (hm : δ ^ 2 ≤ c.m)
    (indep : ∀ l ∈ c.bases, LinearIndependent (EN k) l.get) : c.Accepted U η := by
  have hb : ⊥ ∈ c.𝒲 := HermitianLattice.saturatedCut_mem_satSet.1
    (HermitianLattice.saturatedCut_bot (M := U.lat) ▸ h.bot)
  have ht : ⊤ ∈ c.𝒲 := HermitianLattice.saturatedCut_mem_satSet.1
    (HermitianLattice.saturatedCut_top (M := U.lat) ▸ h.top)
  have integral (g : Inner δ) : (U.weyl (c.m • ω δ g.1)).lat.IsIntegralForm (c.φ g) := U.lat_weyl _ ▸ h.integral g
  refine ⟨⟨hm, indep, hb, ht, fun g => (integral g).symm⟩, fun g => (integral g).val,
    fun g => (integral g).totPos, fun g => ?_⟩
  have le := h.le g
  rw [← U.lat_weyl] at le
  obtain ⟨pos, lower, -⟩ := bound_spec (U := U) h₀ h₁ h.one_le hb ht g.1.2
  refine totLe_smul_iff.2 fun v => (le v).trans ?_
  exact smul_le_smul_of_nonneg_right ((Real.le_log_iff_exp_le (mod_cast pos)).1 lower)
    ((U.weyl _).pos v).posSemidef.nonneg

end Claim

end QL
