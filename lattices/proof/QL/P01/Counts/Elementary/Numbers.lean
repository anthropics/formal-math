/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Numbers
public import QL.P01.Data.Check.Text
public import QL.P01.Data.WeylTime
import QL.P01.Boot.Params
import QL.P01.Weyl.Dim
import QL.P01.Square.Root
import QL.P01.Counts.Elementary.Rules
import QL.Num.Logs.Basic
import QL.P01.Data.Invariants
import QL.P01.Data.Poly.Form
public import QL.P01.DescentSetup.Sketch

/-! # The numerical parameters of Approx and the numbers of Convention 17.6, in polynomial time -/

public section

namespace QL

open Approx Shape Real

/-! ## The numerical parameters of Approx (Definition D.2; Proposition D.4, Step 1, first item) The estimates
`|x| ≤ X^C` are the judgments `PBd` and `PBdR`, in every context that bounds `(2D + 1)^(δ²)`. -/

section
variable [Part3.Apps] {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η))
include h

theorem Approx.mcOf_le : mcOf N δ η ≤ MOf N δ η := ((setting h).large Const.boot_good).mc_le

theorem Approx.MOf_le : MOf N δ η ≤ DOf N δ η := (Nat.le_mul_of_pos_left _ (by decide)).trans (setting h).M_le_D

theorem Approx.le_DOf : N ≤ DOf N δ η := ((setting h).N_le_M Const.boot_good).trans (MOf_le h)

theorem Approx.DOf_le_pow : DOf N δ η ≤ (2 * DOf N δ η + 1) ^ δ ^ 2 :=
  le_trans (by omega) (Nat.le_self_pow (by have : 2 ≤ δ := h.2.1; positivity) _)

/-- `Θ ≤ e^{c_Q} ≤ M`. -/
theorem Approx.thetaOf_le : thetaOf N δ (DOf N δ η) ≤ MOf N δ η := by
  have h1 := (setting h).bigL_le_log_M Const.boot_good
  have h2 := (setting h).cQ_nonneg
  have h3 := (setting h).sq_le_bigL
  have h4 := (near_thetaOf h.1 h.2.1 (four_le_DOf h)).pos
  change 400 * (_ + 22 * Real.log ((thetaOf N δ (DOf N δ η) : ℚ) : ℝ)) ≤ Real.log (MOf N δ η) at h1
  change 0 ≤ 22 * Real.log ((thetaOf N δ (DOf N δ η) : ℚ) : ℝ) at h2
  rw [Rat.cast_natCast] at h1 h2
  exact_mod_cast (Real.log_le_log_iff h4 (near_MOf h).pos).1 (by linarith [sq_nonneg (δ : ℝ)])

/-- Proof of D.4, Step 1, first item: `Δ = 2^(δ²) N lg D ≤ X²`. -/
theorem Approx.Delta_le {X : ℕ} (hX : N * (2 * DOf N δ η + 1) ^ δ ^ 2 ≤ X) : Delta N δ (DOf N δ η) ≤ X ^ 2 := by
  have h4 := four_le_DOf h
  have h₁ : 2 ^ δ ^ 2 * N ≤ X := le_trans (by rw [mul_comm]; gcongr; omega) hX
  have h₂ : logb 2 (DOf N δ η) ≤ X := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast]
    exact_mod_cast (DOf_le_pow h).trans ((Nat.le_mul_of_pos_left _ h.1).trans (hX.trans Nat.lt_two_pow_self.le))
  rw [Delta, sq (X : ℝ)]
  exact mul_le_mul (mod_cast h₁) h₂ (logb_nonneg one_lt_two (mod_cast by omega)) X.cast_nonneg

/-- Proof of D.4, Step 1, first item: `Θ ≤ X^C`. -/
theorem Approx.thetaOf_le_pow {X : ℕ} (hX : N * (2 * DOf N δ η + 1) ^ δ ^ 2 ≤ X) :
    (thetaOf N δ (DOf N δ η) : ℝ) ≤ 4 * (X ^ 2) ^ Const.CTheta := by
  have := le_Delta h.1 h.2.1 (four_le_DOf h)
  exact (near_thetaOf h.1 h.2.1 (four_le_DOf h)).le_four.trans (by gcongr; exact Delta_le h hX)

/-- Proof of D.4, Step 1, fourth item: as `N ≤ M ≤ D`, `(1 + l)^(δ²) ≤ (2D + 1)^(2δ²)` for `l ≤ D N`. -/
theorem Approx.one_add_pow_le {l : ℕ} (hl : l ≤ DOf N δ η * N) :
    (1 + l) ^ δ ^ 2 ≤ (2 * DOf N δ η + 1) ^ (2 * δ ^ 2) := by
  rw [pow_mul]
  gcongr
  nlinarith [Nat.mul_le_mul_left (DOf N δ η) (le_DOf h)]

omit h in
/-- Proof of D.4, Step 2, last item: there are at most `(1 + D)^δ ≤ X` forms in a list. -/
theorem Approx.length_list_le : (Shape.list δ (DOf N δ η)).length ≤ (DOf N δ η + 1) ^ δ ∧
    (DOf N δ η + 1) ^ δ ≤ (2 * DOf N δ η + 1) ^ δ ^ 2 :=
  ⟨Shape.length_list_le .., by gcongr; exacts [by omega, by omega, Nat.le_self_pow two_ne_zero _]⟩

end

section
variable {Γ : Ctx} {N δ l g m : Γ.ι → ℕ} {η : Γ.ι → ℚ} {x y : Γ.ι → ℝ}

namespace PBdR

/-- The logarithm of `min{1, x^y}` for `x ≥ 0`. -/
theorem log_min_one_rpow (hx : PLog Γ fun i => x i) (hy : PBdR Γ y) (h0 : ∀ i, 0 ≤ x i) :
    PLog Γ fun i => Min.min 1 (x i ^ y i) := by
  refine of_le (by poly : PBdR Γ fun i => y i * log (x i)) fun i => ?_
  rcases min_choice 1 (x i ^ y i) with e | e <;> simp only [e]
  · simp [abs_nonneg, -abs_mul]
  rcases (h0 i).eq_or_lt with z | pos
  · by_cases e : y i = 0 <;> simp [e, ← z]
  · rw [Real.log_rpow pos]

variable (hN : PBd Γ N) (pos : ∀ i, 1 ≤ N i) (hδ : PBd Γ δ) (hl : PBd Γ l)

include hN pos in
/-- Proof of D.4, Step 1, first item: `ϑ₀ ≤ X^C`. -/
theorem theta0 : PBdR Γ fun i => theta0 (N i) :=
  of_mem_Icc (by poly : PBdR Γ fun i => 3 + 2 * log (2 * N i)) fun i =>
    ⟨zero_le_two.trans (two_le_theta0 (pos i)), theta0_le (pos i)⟩

include hδ hl in
/-- Proof of D.4, Step 1, first item: `z(l) ≤ X^C`. -/
theorem zErr : PBdR Γ fun i => Boot.zErr Const.Cz (δ i) (l i) := by poly [Boot.zErr]

include hN pos hδ hl in
/-- Proof of D.4, Step 1, first item: `c(l) ≤ X^C`. -/
theorem cErr : PBdR Γ fun i => Boot.cErr Const.Cc (N i) (δ i) (l i) := by poly [theta0, Boot.cErr]

include hδ

theorem log_dimV {ν : ∀ i, Shape (δ i)} (hν : PBd Γ fun i => (ν i).cols) : PLog Γ fun i => dimV (ν i) :=
  PLog.mono (by poly : PLog Γ fun i => (1 + (ν i).cols) ^ (δ i * (δ i - 1) / 2)) fun _ =>
    ⟨mod_cast dimV_pos _, mod_cast dimV_le _⟩

/-- Proof of D.4, Step 1, first item: `|log ε_α| ≤ X^C` for the numbers `ε_α` in the proof of 21.14. -/
theorem log_epsRoot {ν : ∀ i, Shape (δ i)} (h0 : ∀ i, ν i ≠ 0) (hν : PBd Γ fun i => (ν i).cols)
    (α : ∀ i, Path (ν i) (ν i)) : PLog Γ fun i => Square.epsRoot (α i) := by
  have shape := log_dimV hδ (((PBd.const 2).mul hν).of_le fun i => Square.cols_shape_le (α i))
  have dim := log_dimV hδ hν
  have norm : PLog Γ fun i => (ν i).pathNorm (α i).tab :=
    of_mem_Icc (by poly : PBdR Γ fun i => δ i ^ 2 * log (1 + (ν i).cols)) fun i =>
      ⟨log_nonneg (Rat.cast_one.ge.trans (Rat.cast_le.2 (one_le_pathNorm (α i).dominant))),
        Square.log_pathNorm_le_sq (h0 i) _⟩
  unfold Square.epsRoot
  poly

variable {α : ∀ i, Shape (δ i)} (hm : PBd Γ m) (hα : ∀ i, α i ∈ Aset (δ i) (g i) (m i))
include hm hα

/-- Proof of D.4, Step 1, first item: `|log B| ≤ X^C` for the number `B` with `ε_α ≃ B` in (21.2). -/
theorem log_epsBound : PLog Γ fun i => epsBound (δ i) (g i) (m i) (α i) := by
  have hδ₀ : PBd Γ fun i => delta0 (δ i) := hδ.div
  have ht : PBd Γ fun i => tg (δ i) (g i) := (hδ.pow 2).div.of_le fun _ => tg_le_tau
  have he : PBd Γ fun i => (α i).size :=
    (hδ₀.mul hm).of_le fun i => (size_le_of_mem (hα i)).trans (Nat.mul_le_mul_left _ (mem_Aset.1 (hα i)).1)
  have hb : PLog Γ fun i => bE (tg (δ i) (g i)) (α i).size := by
    refine PLog.mono (by poly : PLog Γ fun i => (1 + (α i).size) ^ tg (δ i) (g i)) fun i =>
      ⟨mod_cast Nat.choose_pos (Nat.le_add_right ..), ?_⟩
    rw [bE, add_comm, add_comm 1]
    exact_mod_cast Nat.choose_add_le_add_one_pow _ _
  have hmin : PLog Γ fun i => (Min.min 1 (((delta0 (δ i) : ℝ) * (α i).size / m i) ^ (((α i).size : ℝ) / 2))) :=
    log_min_one_rpow (by poly) (by poly) fun _ => by positivity
  unfold epsBound
  poly

/-- The same for the numbers `ε_α`. -/
theorem log_eps {ε : ∀ i, Shape (δ i) → ℝ} (hε : ∀ i, IsEps (δ i) (g i) (m i) (ε i)) :
    PLog Γ fun i => ε i (α i) := (log_epsBound hδ hm hα).near fun i => hε i _ (hα i)

end PBdR

/-- PAPER. Proof of Proposition D.4, Step 1, first item: `|log ε_α| ≤ X^C` for the numbers `ε_α` of Definition 21.10. -/
theorem exists_abs_log_eps_le : ∃ C : ℕ, ∀ (δ g m : ℕ) (ε : Shape δ → ℝ), IsEps δ g m ε → ∀ α ∈ Aset δ g m,
    |log (ε α)| ≤ (δ + m + 2 : ℕ) ^ C := by
  let ι := Σ' (δ g m : ℕ) (ε : Shape δ → ℝ) (_ : IsEps δ g m ε), {α // α ∈ Aset δ g m}
  let Γ : Ctx := ⟨ι, fun _ => .nil, fun i => i.1 + i.2.2.1⟩
  obtain ⟨b, bounded, le⟩ := PBdR.log_eps (Γ := Γ) (δ := (·.1)) (m := (·.2.2.1)) (PBd.sz.of_le fun _ => le_self_add)
    (PBd.sz.of_le fun _ => le_add_self) (·.2.2.2.2.2.2) (·.2.2.2.2.1)
  obtain ⟨C, large⟩ := bounded.exists_le
  exact ⟨C, fun δ g m ε hε α hα => (le ⟨δ, g, m, ε, hε, α, hα⟩).trans (mod_cast large ⟨δ, g, m, ε, hε, α, hα⟩)⟩

section
variable (ok : ∀ i, ParOk (N i, δ i, η i)) (hX : PBd Γ fun i => (2 * DOf (N i) (δ i) (η i) + 1) ^ δ i ^ 2)
include ok hX

/-- Proof of D.4, Step 1, first item: `D ≤ X`. -/
theorem PBd.num_DOf : PBd Γ fun i => DOf (N i) (δ i) (η i) := hX.of_le fun i => DOf_le_pow (ok i)

theorem PBd.num_degree : PBd Γ N := (num_DOf ok hX).of_le fun i => le_DOf (ok i)

theorem PBd.num_rank : PBd Γ δ := hX.of_le fun i => by
  have := four_le_DOf (ok i)
  calc δ i ≤ δ i ^ 2 := Nat.le_self_pow two_ne_zero _
    _ ≤ 2 ^ δ i ^ 2 := Nat.lt_two_pow_self.le
    _ ≤ _ := by gcongr; omega

/-- Proof of D.4, Step 1, first item: `c_Q = 22 log Θ ≤ X^C`, by (22.1). -/
theorem PBdR.cQ (hΘ : ∀ i, Near (x i) (Delta (N i) (δ i) (DOf (N i) (δ i) (η i)) ^ Const.CTheta)) :
    PBdR Γ fun i => 22 * log (x i) := by
  have hN := PBd.num_degree ok hX
  have hδ := PBd.num_rank ok hX
  have hD := (PLog.of_bd (.num_DOf ok hX)).log fun i => mod_cast (four_le_DOf (ok i)).trans' (by norm_num)
  refine of_mem_Icc ?_ fun i =>
    Const.cQ_le (ok i).1 (ok i).2.1 (four_le_DOf (ok i)) (le_trans (by norm_num) Const.le_CTheta) (hΘ i)
  poly

end

@[poly] theorem Poly.num_a0 (hN : Poly Γ N) (pos : ∀ i, 1 ≤ N i) : Poly Γ fun i => RankTwo.a0 (N i) :=
  have h i := And.intro (pos i) (pos i)
  simeq_of_app ((PLog.natCast (const _)).mul ((PLog.theta0 hN hN h).pow (.const 4)))
    ((PolyA.natCast (const _)).mul ((PolyA.theta0 hN hN h).pow (const (UnaryNumber.mk 4))))
    fun i => (RankTwo.near_a0 (pos i)).base_pos.ne'

private theorem Poly.simNat_of_one_le {B : Γ.ι → ℝ} [∀ i, HasApp (B i)] (hB : PolyA Γ fun i => QL.app (B i))
    (h : ∀ i, 1 ≤ B i) : Poly Γ fun i => QL.simNat (B i) :=
  have log_le := PLog.of_one_le hB fun i => (h i).trans (le_abs_self _)
  simNat (hB.log (fun i => (one_pos.trans_le (h i)).ne') log_le) log_le

/-- Proposition D.4, Step 1: the number `n_s ≃ Θ^(1/4)` is polynomially bounded. -/
theorem PBd.num_numSk {k : Γ.ι → ℕ} (hk : PBd Γ fun i => 2 ^ k i) (ok : ∀ i, ParOk (2 ^ k i, δ i, η i))
    (hX : PBd Γ fun i => (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2) :
    PBd Γ fun i => Descent.numSk (par (k i) (δ i) (η i)).Θ := by
  refine ((const 8).mul ((hk.mul hX).pow 91)).of_le fun i => ?_
  set X := 2 ^ k i * (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2
  have theta : ((par (k i) (δ i) (η i)).Θ : ℝ) ≤ 4 * ((X : ℝ) ^ 2) ^ 182 := by
    simpa [par, Const.values] using thetaOf_le_pow (X := X) (ok i) le_rfl
  logs [(Descent.near_numSk (par (k i) (δ i) (η i)).one_le).le_four, (par (k i) (δ i) (η i)).one_le]

variable (hN : Poly Γ N) (hδ : PolyU Γ δ) (hη : Poly Γ η) (ok : ∀ i, ParOk (N i, δ i, η i))
include hN hδ hη ok

theorem Poly.num_mcOf : Poly Γ fun i => mcOf (N i) (δ i) (η i) :=
  have hd := PolyA.natCast hδ.toPoly
  simNat_of_one_le ((((PolyA.natCast (const _)).mul (hd.pow (const (UnaryNumber.mk 2)))).mul
    (((((PolyA.ofNat 2).mul hd).mul (.natCast hN)).div (.invRat hη)).log
      (fun i => by obtain ⟨a, b, c, -⟩ := ok i; dsimp only at a b c; positivity)
      (by poly))).div (.invRat hη)) fun i => by
    have : ((δ i : ℝ)) ^ 2 ≤ mcOf (N i) (δ i) (η i) := mod_cast ((setting (ok i)).mc_bound Const.boot_good).2
    linarith [(near_mcOf (ok i)).le_four, (setting (ok i)).four_le_sq]

theorem Poly.num_MOf : Poly Γ fun i => MOf (N i) (δ i) (η i) :=
  have h1 := (PLog.ofNat 2).mul (PLog.natCast hN)
  have h2 := PLog.one.div (PLog.ratCast hη)
  have h : PBdR Γ fun i => Const.CM * Boot.bigL (N i) (δ i) (η i) := by poly [Boot.bigL]
  have hL : PolyA Γ fun i => QL.app (Boot.bigL (N i) (δ i) (η i)) :=
    ((((PolyA.ofNat 2).mul (.natCast hN)).log (fun i => by have : 1 ≤ N i := (ok i).1; positivity) h1).add
      (by poly)).add
        ((PolyA.one.div (.invRat hη)).log (fun i => by have : 0 < η i := (ok i).2.2.1; positivity) h2)
  simNat (by poly) h.log_exp

omit hN hη ok in
private theorem Poly.num_DOf_of (hM : Poly Γ fun i => MOf (N i) (δ i) (η i)) :
    Poly Γ fun i => DOf (N i) (δ i) (η i) := ((const 16).nat_mul (tau.poly hδ.toPoly)).nat_mul hM

theorem Poly.num_DOf : Poly Γ fun i => DOf (N i) (δ i) (η i) := num_DOf_of hδ (num_MOf hN hδ hη ok)

omit hη ok in
theorem Poly.num_thetaOf {D : Γ.ι → ℕ} (hD : Poly Γ D) (large : ∀ i, 1 ≤ N i ∧ 2 ≤ δ i ∧ 4 ≤ D i) :
    Poly Γ fun i => thetaOf (N i) (δ i) (D i) :=
  have hΔ : PolyA Γ fun i => QL.app (Delta (N i) (δ i) (D i)) :=
    (((PolyA.ofNat 2).pow (Poly.un_pow hδ 2)).mul (.natCast hN)).mul (by poly)
  have one_le i : 1 ≤ Delta (N i) (δ i) (D i) := by
    linarith [le_Delta (large i).1 (large i).2.1 (large i).2.2]
  have log_le := PLog.of_one_le hΔ fun i => (one_le i).trans (le_abs_self _)
  simNat (PolyA.log_pow (hΔ.log (fun i => (one_pos.trans_le (one_le i)).ne') log_le) (const _))
    (log_le.pow (.const _))

/-- The numbers `M`, `D` and `Θ`, each from the preceding one. -/
theorem Poly.num_sizes : Poly Γ fun i =>
    (MOf (N i) (δ i) (η i), DOf (N i) (δ i) (η i), thetaOf (N i) (δ i) (DOf (N i) (δ i) (η i))) := by
  have hM := num_MOf hN hδ hη ok
  have hD := num_DOf_of hδ hM
  exact hM.mk (hD.mk (num_thetaOf hN hδ hD fun i => ⟨(ok i).1, (ok i).2.1, four_le_DOf (ok i)⟩))

end

/-! ## The numbers of Convention 17.6 that depend on a lattice or on a form, in polynomial time -/

variable {Γ : Ctx} {k δ g n : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {Θ : Γ.ι → ℚ}

@[poly] theorem Poly.un_tg (hδ : PolyU Γ δ) (hg : Poly Γ g) : PolyU Γ fun i => QL.tg (δ i) (g i) :=
  .of_le (tg.poly hδ.toPoly hg) (un_pow hδ 2) fun _ => tg_le_tau.trans (Nat.div_le_self ..)

theorem Poly.nearX {x : Γ.ι → ℚ} (hx : Poly Γ x) (h : ∀ i, 0 < x i) : Poly Γ fun i => Square.nearX (x i) :=
  simeq_of_app (by poly) (by poly) fun i => mul_ne_zero (by norm_num) (Rat.cast_pos.2 (h i)).ne'

@[poly] theorem nearSqrt.poly {q : Γ.ι → ℚ} (hq : Poly Γ q) : Poly Γ fun i => nearSqrt (q i) := by poly [nearSqrt]

@[poly] theorem PolyU.numSk (hΘ : Poly Γ Θ) (bd : PBd Γ fun i => Descent.numSk (Θ i)) :
    PolyU Γ fun i => Descent.numSk (Θ i) := by poly [of_bd, Descent.numSk]

@[poly] theorem PolyU.numRounds (hΘ : Poly Γ Θ) (hn : Poly Γ n) : PolyU Γ fun i => Descent.numRounds (Θ i) (n i) :=
  have product : Poly Γ fun i => Θ i * n i := by poly
  (Poly.simExp (.logRat product) (PLog.ratCast product)).un_toNat
    ((PBd.natAbs_simExp (PLog.ratCast product)).of_le fun _ => by omega)

derive_poly Descent.sketchBound

@[poly] theorem Poly.seedOf {r : Γ.ι → ℚ} (hn : PolyU Γ n) (hr : Poly Γ r) :
    Poly Γ fun i => LatData.seedOf (n i) (r i) := by poly [LatData.seedOf]

theorem PolyA.slopeOf {r : Γ.ι → ℚ} (hn : Poly Γ n) (hδ : Poly Γ δ) (hr : Poly Γ r) :
    PolyA Γ fun i => app (slopeOf (n i) (δ i) (r i)) := (logRat hr).neg.div_natCast (by poly)

theorem PolyA.heightAt {P : Γ.ι → List (ℕ × ℚ)} (hn : Poly Γ n) (hP : Poly Γ P) (hg : Poly Γ g) :
    PolyA Γ fun i => app (heightAt (n i) (P i) (g i)) :=
  have left := hP.lastLe hg
  have right := hP.firstGt hg
  have a := left.fst.rat_natCast
  have b := right.fst.rat_natCast
  (((ratCast (by poly)).mul (logRat left.snd)).add (by poly)).neg.div_natCast ((Poly.const 2).nat_mul hn)

theorem PBdR.shape_eval {ν : ∀ i, Shape (δ i)} {u : Γ.ι → ℕ → ℝ} {n : Γ.ι → ℕ} (hδ : PBd Γ δ)
    (hν : PBd Γ fun i => (ν i).cols) (hn : PBd Γ n)
    (h : ∀ i, ∀ g ≤ δ i, |u i g| ≤ n i) : PBdR Γ fun i => (ν i).eval (u i) :=
  ⟨_, hδ.mul (hν.mul hn), fun i => by
    simp only [eval_eq]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ ((ν i).cols * n i : ℝ)
      fun g hg => ?_).trans_eq (by simp))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (mod_cast (ν i).mult_le_cols g) (h i g (Finset.mem_Icc.1 hg).2) (abs_nonneg _) (by positivity)⟩

theorem PolyA.shape_eval {ν : ∀ i, Shape (δ i)} {u : Γ.ι → ℕ → ℝ} [∀ i g, HasApp (u i g)] (hν : Poly Γ ν)
    (hu : PolyA (Γ.ext (fun _ => ℕ) fun i g => g ∈ Finset.Icc 1 (δ i)) fun p => app (u p.1 p.2.1)) :
    PolyA Γ fun i => app ((ν i).eval (u i)) := by poly

variable (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hU : Poly Γ U)
include hk hδ hU

theorem Poly.data_denScale : Poly Γ fun i => (U i).lat.denScale (U i).T :=
  .denScale hk (.fin hδ) (Poly.data_mod hk (.fin hδ) hU) (LatData.poly_T hU)

theorem PBdR.startRange :
    PBdR Γ fun i => 4 * Max.max 1 (Real.log ((U i).lat.denScale (U i).T) - 2 * (U i).lat.slopeOfLattice) :=
  (ofNat 4).mul (one.max ((PLog.natCast (.data_denScale hk hδ hU)).sub ((ofNat 2).mul
    (lat_mu hk (.fin hδ) hU))))

/-- Proposition D.4, Step 1, second item: `A₀ ≤ β^C`. -/
theorem PBdR.startOf : PBdR Γ fun i => startOf (U i) ((U i).lat.denScale (U i).T) :=
  (startRange hk hδ hU).of_le fun _ =>
    (abs_of_pos (near_startOf ..).pos).trans_le ((near_startOf ..).le_four.trans (le_abs_self _))

theorem Poly.startOf (hb : Poly Γ fun i => (U i).lat.denScale (U i).T)
    (hr : Poly Γ fun i => QL.expDeg (U i).T (U i).lat.carrierModule) :
    Poly Γ fun i => startOf (U i) ((U i).lat.denScale (U i).T) :=
  have h := PolyA.one.max ((PolyA.logNat hb).sub ((PolyA.ofNat 2).mul (.slopeOf hk.toPoly hδ.toPoly hr)))
  have ⟨_, hn, e⟩ := PBdR.startOf hk hδ hU
  (simeq_of_app (PLog.of_one_le h fun _ => le_abs.2 (.inl (le_max_left ..))) h
    fun _ => (one_pos.trans_le (le_max_left ..)).ne').resize_small (.rat (.const 0) hn.lg) fun i =>
      ⟨by rw [← cast_simNat (le_max_left ..), Rat.den_natCast]; rfl,
        (Rat.cast_le (K := ℝ)).1 (by push_cast; exact (e i).trans (mod_cast (Nat.lt_size_self _).le))⟩

theorem PBdR.polygonOf_chain {W : ∀ i, List (Span (k i) (δ i))} {g : Γ.ι → ℕ}
    (h : ∀ i, ⊥ ∈ chainOf (U i).lat.saturatedCut (W i) ∧ ⊤ ∈ chainOf (U i).lat.saturatedCut (W i) ∧ g i ≤ δ i) :
    PBdR Γ fun i => (U i).lat.polygonOf (chainOf (U i).lat.saturatedCut (W i)) (g i) := by
  obtain ⟨n, hn, le⟩ := exists_deg_le hk (.fin hδ) hU
  obtain ⟨m, hm, le'⟩ := PBdR.lat_mu hk (.fin hδ) hU
  refine ⟨_, hn.add (hδ.bd.mul hm), fun i => ?_⟩
  obtain ⟨hb, ht, hg⟩ := h i
  have h₁ := (U i).lat.degree.polygonOf_le hb ht (u := fun _ => n i) (fun _ _ => (two_mul _).ge)
    (fun W _ => le i W) (hg.trans rk_top.ge)
  have h₂ := (polygonOf_start (U i) hg).symm.trans_le ((U i).lat.degree.polygonOf_mono (𝒲' := chainOf _ (W i))
    (mem_chainOf.2 ⟨⊥, by simp, HermitianLattice.saturatedCut_bot⟩)
    (mem_chainOf.2 ⟨⊤, by simp, HermitianLattice.saturatedCut_top⟩)
      (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_chainOf.1 hx
      rcases List.mem_pair.1 hy with rfl | rfl
      exacts [by simpa using hb, by simpa using ht]) (hg.trans rk_top.ge))
  have h₃ : |g i * (U i).lat.slopeOfLattice| ≤ δ i * m i := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (mod_cast hg) (le' i) (abs_nonneg _) (by positivity)
  have := abs_le.1 h₃
  push_cast
  exact abs_le.2 ⟨le_trans (by linarith [(n i).cast_nonneg (α := ℝ)]) h₂,
    h₁.trans (by linarith [abs_nonneg (g i * (U i).lat.slopeOfLattice)])⟩

omit hU in
theorem Poly.sumOf {M g m : Γ.ι → ℕ} {Θ A : Γ.ι → ℚ} {P : Γ.ι → List (ℕ × ℚ)} (hM : PolyU Γ M) (hΘ : Poly Γ Θ)
    (hP : Poly Γ P) (hA : Poly Γ A) (hA' : PBdR Γ fun i => A i) (hg : Poly Γ g) (hm : PolyU Γ m) (two : ∀ i, 2 ≤ δ i)
    (polygon : PBdR Γ fun i => heightAt (2 ^ k i) (P i) (g i)) :
    Poly Γ fun i => sumOf (2 ^ k i) (δ i) (M i) (Θ i) (P i) (A i) (g i) (m i) := by
  have τ (i) : (1 : ℝ) ≤ 2 * QL.tau (δ i) := by exact_mod_cast (by have := tau_pos (two i); omega)
  have hτ := (PolyA.ofNat 2).mul (.natCast (tau.poly hδ.toPoly))
  have hN (i) : 1 ≤ 2 ^ k i ∧ 1 ≤ 2 ^ k i := ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have hθ := PLog.theta0 hk.toPoly hk.toPoly hN
  have cErr := PBdR.cErr hk.bd (fun i => (hN i).1) hδ.bd hM.bd
  have ratio : PBdR Γ fun i => 1 / (2 * QL.tau (δ i)) := PBdR.one.div fun i => .inr (le_abs.2 (.inl (τ i)))
  have hy : PBdR Γ fun i => yOf (2 ^ k i) (δ i) (M i) (Θ i) (P i) (A i) (g i) (m i) := by
    poly [yOf, (un_tg hδ hg).bd]
  have polygon' := PolyA.heightAt hk.toPoly hP hg
  have inverse := hτ.inv (fun i => (one_pos.trans_le (τ i)).ne') (PLog.of_one_le hτ fun i => le_abs.2 (.inl (τ i)))
  have theta := (PolyA.theta0 hk.toPoly hk.toPoly hN).log
    (fun i => (Theta0_pos (mod_cast (hN i).1) (mod_cast (hN i).1)).ne') hθ
  have cErr' := ((PolyA.ofNat 4).mul theta).add (((PolyA.natCast (const Const.Cc)).mul
    ((PolyA.natCast hδ.toPoly).pow (const (UnaryNumber.mk 2)))).mul (PolyA.one.add (.logNat hM.toPoly)))
  have slope := ((PolyA.one.sub (PolyA.one.div inverse)).mul (.ratCast hA)).mul (.natCast (tg.poly hδ.toPoly hg))
  have hy' : PolyA Γ fun i => QL.app (yOf (2 ^ k i) (δ i) (M i) (Θ i) (P i) (A i) (g i) (m i)) :=
    (((((((PolyA.ofNat 2).mul (.natCast hm.toPoly)).mul polygon').add (by poly)).add (by poly)).add cErr').sub
      (by poly)).sub (.ofNat 2)
  exact simeq hy'.log_exp hy.log_exp

theorem Poly.boundOf {A : Γ.ι → ℚ} {ν : ∀ i, Shape (δ i)}
    (hr : Poly Γ fun i => QL.expDeg (U i).T (U i).lat.carrierModule) (hA : Poly Γ A) (hA' : PBdR Γ fun i => A i)
    (h : Flags Γ ν) : Poly Γ fun i => boundOf (U i) (A i) (ν i) := by
  have hν := h.shape
  obtain ⟨n, hn, le⟩ := PBdR.lat_mu hk (.fin hδ) hU
  have hy := ((PBdR.ofNat 2).mul (.shape_eval hδ.bd h.bd_cols (hδ.bd.mul hn)
    (u := fun i g => g * slopeOf (2 ^ k i) (δ i) (QL.expDeg (U i).T (U i).lat.carrierModule)) fun i g hg => by
      rw [slopeOf_expDeg, abs_mul, Nat.abs_cast, Nat.cast_mul]
      exact mul_le_mul (mod_cast hg) (le i) (abs_nonneg _) (by positivity))).add
    (hA'.mul (.shape_eval hδ.bd h.bd_cols (hδ.bd.pow 2) (u := fun i g => QL.tg (δ i) g) fun i g _ => by
      rw [Nat.abs_cast]; exact_mod_cast tg_le_tau.trans (Nat.div_le_self ..)))
  have hy' := ((PolyA.ofNat 2).mul (.shape_eval hν
    (u := fun i g => g * slopeOf (2 ^ k i) (δ i) (QL.expDeg (U i).T (U i).lat.carrierModule))
      (by poly [PolyA.slopeOf]))).add ((PolyA.ratCast hA).mul
    (.shape_eval hν (u := fun i g => QL.tg (δ i) g) (by poly)))
  exact simeq_of_app ((PLog.natCast h.dim).mul hy.log_exp)
    ((PolyA.natCast h.dim).mul (hy'.exp hy.ceil))
    fun i => mul_ne_zero (Nat.cast_pos.2 (dimV_pos _)).ne' (exp_ne_zero _)

end QL
