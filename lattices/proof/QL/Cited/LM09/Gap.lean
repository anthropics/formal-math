/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Draw.Ball
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
public import QLStatement.Cited.LM09
import QL.Run.Texts.Repeat
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Basis.Solve
import QL.Lattice.Geometry.Points
import QL.LinAlg.Matrix.Denominator
import QL.Analysis.Measure.BallVolume
import QL.Data.ZModule.Vectors
import QL.Poly.Given.Held
import QL.Algo.Lattice.Data.Size
import QL.Prob.Distance.Rules
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Matrix.Inverse
import QL.Prob.Tail.Trials
import QL.Num.Round.Log

/-! # [LM09], Theorem 4: `GapSVP_γ` reduces to `BDD_(√(n / log n) / γ)`

The uniform point of the ball of radius `d √(n / log n)` is drawn from a grid that contains the lattice, in the union of
the cubes of side `Δ = d / poly(n)` at the points of `Δ ℤ^n` in a slightly smaller ball. -/

public section

namespace QL.LM09

open Common Alg Draw Matrix Real
open Euclid (successiveMinimum)
open Euclid (integerPoint)
open scoped BigOperators

variable {n : ℕ}

/-! ## Two balls at a small distance overlap ([LM09], Lemma 4) -/

private theorem mem_cubes {g : Fin n → ℤ} : g ∈ ballPoints n (radiusSq n) ↔ ‖integerPoint g‖ ≤ √(radiusSq n) := by
  rw [mem_ballPoints, le_sqrt (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, ← Int.cast_le (R := ℝ)]
  simp

private theorem three_mul_clog_le (hn : 2 ≤ n) : 3 * Nat.clog 2 n ≤ 2 * n := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 n = k + 1 := Nat.exists_eq_add_one.2 (Nat.clog_pos one_lt_two hn)
  have below : 2 ^ k < n := (Nat.lt_clog_iff_pow_lt one_lt_two).1 (hk ▸ k.lt_succ_self)
  have linear : 3 * k + 1 ≤ 2 * 2 ^ k := by
    rcases k with _ | j
    · norm_num
    · have lt : j < 2 ^ j := j.lt_two_pow_self
      omega
  omega

/-- The numerical inequality for Lemma 4; it is used with `c = ⌈log n⌉`, where the radius is `√(radiusSq n)`. -/
private theorem shrunk_le {n c : ℝ} (hn : 2 ≤ n) (hc : 1 ≤ c) :
    (1 - 3 * c / (4 * n)) * (√(c * n * (32 * n) ^ 2) + √n / 2) ^ 2 + (c * (32 * n + 1)) ^ 2 / 2 ≤
      (√(c * n * (32 * n) ^ 2) - 3 / 2 * √n) ^ 2 := by
  have root_le : √c ≤ c ^ 2 := sqrt_le_iff.2 ⟨by positivity, (le_self_pow₀ hc (by norm_num)).trans_eq (pow_mul c 2 2)⟩
  have radius : √(c * n * (32 * n) ^ 2) = 32 * n * √c * √n := by
    rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity)]
    ring
  have loss : 3 / 4 * (c * (32 * n)) ^ 2 ≤ 3 * c / (4 * n) * (32 * n * √c * √n + √n / 2) ^ 2 :=
    calc _ = 3 * c / (4 * n) * (32 * n * √c * √n) ^ 2 := by
          simp only [mul_pow, sq_sqrt (show 0 ≤ c by positivity), sq_sqrt (show 0 ≤ n by positivity)]
          field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have ring_width : (32 * n * √c * √n + √n / 2) ^ 2 - (32 * n * √c * √n - 3 / 2 * √n) ^ 2 = (128 * n * √c - 2) * n := by
    linear_combination (128 * n * √c - 2) * sq_sqrt (show 0 ≤ n by positivity)
  have shift : (c * (32 * n + 1)) ^ 2 ≤ (c * (33 * n)) ^ 2 := by gcongr; linarith
  have cross : 128 * n * √c * n ≤ 128 * n * c ^ 2 * n := by gcongr
  rw [radius]
  nlinarith [sq_nonneg (c * n)]

/-- [LM09] Lemma 4, for the cubes: at least a fraction `1 / (8 n²)` of them stays well inside the ball after a
translation by `-y`. -/
private theorem card_cubes_le (hn : 2 ≤ n) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ Nat.clog 2 n * (32 * n + 1)) :
    ((ballPoints n (radiusSq n)).card : ℝ) ≤
      8 * n ^ 2 * ((ballPoints n (radiusSq n)).filter fun g => ‖integerPoint g - y‖ ≤ √(radiusSq n) - √n).card := by
  have two : (2 : ℝ) ≤ n := mod_cast hn
  have c_ge : (1 : ℝ) ≤ Nat.clog 2 n := mod_cast Nat.clog_pos one_lt_two hn
  have c_le : 3 * (Nat.clog 2 n : ℝ) ≤ 2 * n := mod_cast three_mul_clog_le hn
  have numbers := shrunk_le two c_ge
  rw [show (Nat.clog 2 n : ℝ) * n * (32 * n) ^ 2 = radiusSq n by simp [radiusSq]] at numbers
  have radius_ge : 2 * √n ≤ √(radiusSq n) := by
    rw [le_sqrt (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity), radiusSq]
    push_cast
    calc (2 : ℝ) ^ 2 * n = 1 * n * 2 ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  set u : ℝ := 3 * Nat.clog 2 n / (4 * n) with hu
  have u_le : u ≤ 1 / 2 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  have inner := le_card_inter (y := y) (r := √(radiusSq n) - 3 / 2 * √n) (b := exp (-u) * (√(radiusSq n) + √n / 2))
    (S := (ballPoints n (radiusSq n)).filter fun g => ‖integerPoint g - y‖ ≤ √(radiusSq n) - √n)
    (by linarith [sqrt_nonneg n]) (by positivity) (le_trans ?_ numbers) fun g near near' =>
      Finset.mem_filter.2 ⟨mem_cubes.2 (by linarith [sqrt_nonneg n]), by linarith⟩
  swap
  · rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_neg]
    gcongr
    exact exp_neg_two_mul_le (by positivity) u_le
  have loss : 1 ≤ 4 * n ^ 2 * exp (-u) ^ n :=
    calc (1 : ℝ) = exp (3 / 4) ^ Nat.clog 2 n * exp (-u) ^ n := by
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, hu, eq_comm, exp_eq_one_iff]
          field_simp
          ring
      _ ≤ (2 ^ Nat.clog 2 n) ^ 2 * exp (-u) ^ n := by
          rw [← pow_mul, mul_comm _ 2, pow_mul]
          gcongr
          linarith [exp_le_exp.2 (show (3 / 4 : ℝ) ≤ 1 by norm_num), exp_one_lt_d9]
      _ ≤ (2 * n) ^ 2 * exp (-u) ^ n := by
          gcongr
          simpa using (two_pow_ceilLog_lt (x := (n : ℝ)) (by linarith)).le
      _ = _ := by ring
  calc _ ≤ 1 * ((√(radiusSq n) + √n / 2) ^ n * ballVol n) :=
        (card_le_ballVol (sqrt_nonneg _) fun _ => mem_cubes.1).trans_eq (one_mul _).symm
    _ ≤ 4 * n ^ 2 * exp (-u) ^ n * ((√(radiusSq n) + √n / 2) ^ n * ballVol n) := by gcongr
    _ = 8 * n ^ 2 * ((exp (-u) * (√(radiusSq n) + √n / 2)) ^ n * ballVol n / 2) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-! ## The grid -/

variable {x : RatMatrix n n × ℚ}

@[sign] private theorem side_pos (hn : 2 ≤ n) (hd : 0 < x.2) : 0 < side x :=
  div_pos hd (mod_cast Nat.mul_pos (Nat.clog_pos one_lt_two hn) (Nat.succ_pos _))

private theorem fine_pos (hn : 2 ≤ n) (hd : 0 < x.2) : 0 < fine x :=
  Nat.mul_pos (Int.lt_toNat.2 (Rat.num_pos.2 (side_pos hn hd))) x.1.den_pos

/-- The lattice lies in the grid. -/
private theorem exists_grid (hn : 2 ≤ n) (hd : 0 < x.2) (z : Fin n → ℤ) :
    ∃ Y : Fin n → ℤ, x.1 *ᵥ ratV z = side x • fun i => (Y i / fine x : ℚ) := by
  have pos := side_pos hn hd
  have fine_eq : (fine x : ℚ) = side x * (side x).den * x.1.den := by
    rw [fine, Nat.cast_mul, ← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (Rat.num_pos.2 pos).le,
      Rat.mul_den_eq_num]
  refine ⟨(side x).den • x.1.num *ᵥ z, funext fun i => ?_⟩
  simp only [fine_eq, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  simp only [cast_num, mul_assoc, ← Finset.mul_sum, castVec_apply, eq_intCast]
  field_simp

private theorem norm_gridPoint_le (hn : 2 ≤ n) (hd : 0 < x.2) {g o} (hg : g ∈ ballPoints n (radiusSq n))
    (ho : ∀ i, o i < fine x) : ‖toSpace (gridPoint x g o)‖ ≤ x.2 * √(n / logb 2 n) := by
  have c_ge : (1 : ℝ) ≤ Nat.clog 2 n := mod_cast Nat.clog_pos one_lt_two hn
  have fine_pos : (0 : ℝ) < fine x := mod_cast fine_pos hn hd
  have offset : ‖toSpace fun i => (o i / fine x : ℚ)‖ ≤ √n := by
    rw [EuclideanSpace.norm_eq]
    refine sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp))
    have : (o i / fine x : ℝ) ≤ 1 := (div_le_one fine_pos).2 (mod_cast (ho i).le)
    simpa [toSpace, abs_of_nonneg (show (0 : ℝ) ≤ o i / fine x by positivity)] using this
  have split : toSpace (fun i => (g i + o i / fine x : ℚ)) =
      integerPoint g + toSpace fun i => (o i / fine x : ℚ) := by
    ext
    simp [toSpace]
  have radius : √(radiusSq n) = 32 * n * √(Nat.clog 2 n * n) := by
    rw [radiusSq, Nat.cast_mul, sqrt_mul (by positivity), Nat.cast_pow, sqrt_sq (by positivity), mul_comm]
    push_cast
    rfl
  have root : √(Nat.clog 2 n * n) = Nat.clog 2 n * √(n / Nat.clog 2 n) := by
    rw [← sqrt_sq (zero_le_one.trans c_ge), ← sqrt_mul (sq_nonneg _), sqrt_sq (zero_le_one.trans c_ge)]
    congr 1
    field_simp
  calc _ = side x * ‖integerPoint g + toSpace fun i => (o i / fine x : ℚ)‖ := by
        rw [gridPoint, toSpace_smul, norm_smul, split, norm_of_nonneg (mod_cast (side_pos hn hd).le)]
    _ ≤ side x * (32 * n * √(Nat.clog 2 n * n) + √(Nat.clog 2 n * n)) := by
        gcongr
        refine (norm_add_le ..).trans (add_le_add ((mem_cubes.1 hg).trans_eq radius) (offset.trans ?_))
        exact sqrt_le_sqrt (le_mul_of_one_le_left n.cast_nonneg c_ge)
    _ = x.2 * √(n / Nat.clog 2 n) := by
        rw [root, side]
        push_cast
        field_simp
    _ ≤ _ := by
        gcongr
        exact (Real.clog_bounds 2 n).1

private theorem sure_ballPoint {T} (hn : 2 ≤ n) (hd : 0 < x.2) :
    (ballPoint T x).Sure ⊤ fun s => ‖toSpace s‖ ≤ x.2 * √(n / logb 2 n) :=
  sure_ballFrom.bind fun _ hg => (Sure.tab fun _ => sure_unif (fine_pos hn hd)).bind fun _ ho =>
    .step (norm_gridPoint_le hn hd hg ho)

/-- The point is close to a uniform grid point in a uniform cube. -/
private theorem dist_ballPoint [NeZero (fine x)] : ∃ μ, (ballPoint (ballCounts n (radiusSq n)) x).Dist .fair μ ∧
    μ.totalVariation ((PMF.uniformOfFinset (ballPoints n (radiusSq n) ×ˢ (Finset.univ : Finset (Fin n → Fin (fine x))))
      (.product ⟨0, zero_mem_ballPoints ..⟩ Finset.univ_nonempty)).map fun a => gridPoint x a.1 fun i => a.2 i) ≤
        2 * n * 2⁻¹ ^ (3 * n + 6) := by
  refine ⟨_, (dist_ballFrom fun a => dist_unif a _).bind fun g _ => (Law.tab fun _ => dist_unif _ _).map_step _, ?_⟩
  have offsets : (PMF.pi fun _ : Fin n => uniformBelow (fine x)) =
      (PMF.uniformOfFintype (Fin n → Fin (fine x))).map fun o i => (o i : ℕ) := by
    rw [uniformBelow_eq, ← PMF.pi_uniform, PMF.map_pi]
  rw [PMF.uniformOfFinset_product ⟨0, zero_mem_ballPoints ..⟩, ← ballLaw_uniformBelow, PMF.map_bind, two_mul, add_mul]
  refine PMF.tv_bind_bind_le (tv_ballLaw (fun a ha => tv_unifApx ha _) ..) fun g _ => ?_
  have close := PMF.tv_pi_le_card_mul fun _ : Fin n => tv_unifApx (a := fine x) NeZero.one_le (3 * n + 6)
  rw [offsets, Fintype.card_fin] at close
  refine le_trans (le_of_eq ?_) ((PMF.tv_map_le _ _ (gridPoint x g)).trans close)
  simp only [PMF.map_map]
  rfl

/-! ## YES instances -/

/-- If the members of `O` are paired injectively with members of `S` so that `f ≤ 1` adds up to at most `1` on each
pair, the sum of `f` over `S` is at most `|S| - |O| / 2`. -/
private theorem sum_le_of_pairs {α : Type} {S O : Finset α} {σ : α → α} {f : α → ℝ} (sub : O ⊆ S)
    (maps : ∀ a ∈ O, σ a ∈ S) (inj : Set.InjOn σ O) (le_one : ∀ a, f a ≤ 1) (pair : ∀ a ∈ O, f a + f (σ a) ≤ 1) :
    ∑ a ∈ S, f a ≤ S.card - O.card / 2 := by
  classical
  have part {T : Finset α} (h : T ⊆ S) : ∑ a ∈ T, (1 - f a) ≤ S.card - ∑ a ∈ S, f a :=
    (Finset.sum_le_sum_of_subset_of_nonneg h fun a _ _ => sub_nonneg.2 (le_one a)).trans_eq (by simp)
  have moved := part (Finset.image_subset_iff.2 maps)
  rw [Finset.sum_image inj] at moved
  have pairs : (O.card : ℝ) ≤ ∑ a ∈ O, (1 - f a) + ∑ a ∈ O, (1 - f (σ a)) := by
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun a ha => by linarith [pair a ha, Nat.cast_one (R := ℝ)]
  linarith [part sub]

private theorem modCell_sub {B : RatMatrix n n} (hB : HasIndependentColumns B) (s : RatVector n) (z : Fin n → ℤ) :
    modCell B (s - B *ᵥ ratV z) = modCell B s := by
  rw [modCell, mulVec_sub, inv_mulVec_cancel _ hB.det_ne_zero.isUnit]
  simp [modCell]

section
variable [NeZero (fine x)] {Y : Fin n → ℤ}

/-- A cube and an offset. -/
private abbrev Cell (x : RatMatrix n n × ℚ) : Type := (Fin n → ℤ) × (Fin n → Fin (fine x))

/-- The cube and the offset of the grid point with the coordinates `W g + o - Y`. -/
private def shift (Y : Fin n → ℤ) (a : Cell x) : Cell x :=
  (fun i => (fine x * a.1 i + (a.2 i : ℕ) - Y i) / fine x,
    fun i => .ofNat _ ((fine x * a.1 i + (a.2 i : ℕ) - Y i) % fine x).toNat)

private theorem shift_spec (a : Cell x) (i : Fin n) :
    fine x * (shift Y a).1 i + ((shift Y a).2 i : ℕ) = fine x * a.1 i + (a.2 i : ℕ) - Y i := by
  have W_pos : (0 : ℤ) < fine x := mod_cast NeZero.pos _
  have lt := Int.emod_lt_of_pos (fine x * a.1 i + (a.2 i : ℕ) - Y i) W_pos
  rw [shift, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (Int.emod_nonneg _ W_pos.ne'),
    Int.mul_ediv_add_emod]

private theorem shift_injective : Function.Injective (shift (x := x) Y) := fun a b e => by
  have W_ne : (fine x : ℤ) ≠ 0 := mod_cast NeZero.ne _
  have same (i) : fine x * a.1 i + (a.2 i : ℕ) = fine x * b.1 i + (b.2 i : ℕ) :=
    sub_left_injective ((shift_spec a i).symm.trans (e ▸ shift_spec b i))
  have cube (i) : a.1 i = b.1 i := by
    simpa [Int.mul_add_ediv_left _ _ W_ne, Int.ediv_eq_zero_of_lt] using congrArg (· / (fine x : ℤ)) (same i)
  exact Prod.ext (funext cube) (funext fun i => Fin.ext (Int.ofNat_inj.1 (add_left_cancel (cube i ▸ same i :))))

private theorem gridPoint_shift (a : Cell x) : (gridPoint x (shift Y a).1 fun i => (shift Y a).2 i) =
    (gridPoint x a.1 fun i => a.2 i) - side x • fun i => (Y i / fine x : ℚ) := by
  rw [gridPoint, gridPoint, ← smul_sub]
  refine congrArg _ (funext fun i => ?_)
  have spec : (fine x * (shift Y a).1 i + ((shift Y a).2 i : ℕ) : ℚ) = fine x * a.1 i + (a.2 i : ℕ) - Y i :=
    mod_cast shift_spec a i
  simp only [Pi.sub_apply]
  field_simp
  linarith

/-- The new cube is within distance `1` of the translated cube in every coordinate, so within `√n` in norm. -/
private theorem norm_shift_sub_le (a : Cell x) :
    ‖integerPoint (shift Y a).1 - (integerPoint a.1 - toSpace fun i => (Y i / fine x : ℚ))‖ ≤ √n := by
  rw [EuclideanSpace.norm_eq]
  refine sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp))
  have W_pos : (0 : ℝ) < fine x := mod_cast NeZero.pos _
  have spec : (fine x * (shift Y a).1 i + ((shift Y a).2 i : ℕ) : ℝ) = fine x * a.1 i + (a.2 i : ℕ) - Y i :=
    mod_cast shift_spec a i
  have diff : (integerPoint (shift Y a).1 - (integerPoint a.1 - toSpace fun i => (Y i / fine x : ℚ))) i =
      ((a.2 i : ℕ) - ((shift Y a).2 i : ℕ)) / fine x := by
    simp [toSpace]
    field_simp
    linarith
  rw [diff, sq_le_one_iff₀ (norm_nonneg _), norm_eq_abs, abs_div, abs_of_pos W_pos, div_le_one W_pos, abs_le]
  constructor <;> num [(a.2 i).2, ((shift Y a).2 i).2]

/-- No function of `s mod B` is likely to return `s`: the points `s` and `s - v`, for a shortest vector `v`, both lie in
the ball with noticeable probability. -/
private theorem expect_le_of_short (hn : 2 ≤ n) (hd : 0 < x.2) {z : Fin n → ℤ}
    (short : ‖toSpace (x.1 *ᵥ ratV z)‖ ≤ x.2) {f : RatVector n → ℝ} (le_one : ∀ s, f s ≤ 1)
    (pair : ∀ s, f s + f (s - x.1 *ᵥ ratV z) ≤ 1) :
    𝔼 a ∈ ballPoints n (radiusSq n) ×ˢ (Finset.univ : Finset (Fin n → Fin (fine x))),
      f (gridPoint x a.1 fun i => a.2 i) ≤ 1 - 1 / (16 * n ^ 2) := by
  obtain ⟨Y, grid⟩ := exists_grid hn hd z
  rw [grid] at short pair
  let y := toSpace fun i => (Y i / fine x : ℚ)
  have y_le : ‖y‖ ≤ Nat.clog 2 n * (32 * n + 1) := by
    have side_pos : (0 : ℝ) < side x := mod_cast side_pos hn hd
    have c_pos : (0 : ℝ) < Nat.clog 2 n := mod_cast Nat.clog_pos one_lt_two hn
    rw [toSpace_smul, norm_smul, norm_of_nonneg side_pos.le] at short
    refine le_of_mul_le_mul_left (short.trans_eq ?_) side_pos
    rw [side]
    push_cast
    field_simp
  let inner := (ballPoints n (radiusSq n)).filter fun g => ‖integerPoint g - y‖ ≤ √(radiusSq n) - √n
  have stays (a : Cell x) (ha : a ∈ inner ×ˢ Finset.univ) : shift Y a ∈ ballPoints n (radiusSq n) ×ˢ Finset.univ := by
    refine Finset.mem_product.2 ⟨mem_cubes.2 ?_, Finset.mem_univ _⟩
    linarith [norm_le_insert' (integerPoint (shift Y a).1) (integerPoint a.1 - y), norm_shift_sub_le (Y := Y) a,
      (Finset.mem_filter.1 (Finset.mem_product.1 ha).1).2]
  have sum_le := sum_le_of_pairs (f := fun a : Cell x => f (gridPoint x a.1 fun i => a.2 i))
    (Finset.product_subset_product_left (Finset.filter_subset ..)) stays shift_injective.injOn (fun _ => le_one _)
    fun a _ => gridPoint_shift a ▸ pair _
  have count := (div_le_iff₀' (by positivity)).2 (card_cubes_le hn y_le)
  have cubes_pos : (0 : ℝ) < (ballPoints n (radiusSq n)).card := mod_cast Finset.card_pos.2 ⟨0, zero_mem_ballPoints ..⟩
  have offsets_pos : (0 : ℝ) < (Finset.univ : Finset (Fin n → Fin (fine x))).card :=
    mod_cast Finset.card_pos.2 Finset.univ_nonempty
  have halved := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count offsets_pos.le) zero_le_two
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by rw [Finset.card_product]; push_cast; positivity)]
  simp only [Finset.card_product, Nat.cast_mul] at sum_le ⊢
  exact sum_le.trans ((sub_le_sub_left halved _).trans_eq (by ring))

end

/-- On a YES instance a round exposes the oracle with probability at least `1 / (32 n²)`. -/
private theorem prob_round_yes {bd : RatMatrix n n × RatVector n → ℕ} (hn : 2 ≤ n) (hB : HasIndependentColumns x.1)
    (hd : 0 < x.2) (yes : successiveMinimum (latticeOf x.1) 1 ≤ x.2)
    (𝒪 : RandomFunction (RatMatrix n n × RatVector n) fun _ => RatVector n) :
    (gapRound (ballCounts n (radiusSq n)) x.1⁻¹ x).prob (askLaws bd 𝒪.spec) (· = false) ≤
      .ofReal (1 - 1 / (32 * n ^ 2)) := by
  have : NeZero (fine x) := ⟨(fine_pos hn hd).ne'⟩
  obtain ⟨z, z_ne, short⟩ := (hB.lam_one_le_iff (by omega)).1 yes
  obtain ⟨μ, dist, close⟩ := dist_ballPoint (x := x)
  let f (s) := (𝒪.clip bd (x.1, modCell x.1 s)).prob {some (modCell x.1 s - s)}
  have pair (s) : f s + f (s - x.1 *ᵥ ratV z) ≤ 1 := by
    refine (add_le_add_right (PMF.pr_mono _ (B := {some (modCell x.1 s - s)}ᶜ) ?_) _).trans_eq ?_
    · rintro _ rfl e
      rw [modCell_sub hB] at e
      exact z_ne (hB.mulVec_ratV_eq_zero.1 (by simpa using Option.some.inj e))
    · rw [modCell_sub hB, PMF.pr_add_pr_compl]
  have error : (2 * n * 2⁻¹ ^ (3 * n + 6) : ℝ) ≤ 1 / (32 * n ^ 2) := by
    have : (n : ℝ) ^ 3 ≤ (2 ^ n) ^ 3 := by gcongr; exact n.cast_le_two_pow
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), pow_add, pow_mul']
    linarith
  have round : (gapRound (ballCounts n (radiusSq n)) x.1⁻¹ x).Dist (askLaws bd 𝒪.spec) (μ.bind fun s =>
      (𝒪.clip bd (x.1, modCell x.1 s)).map fun v => decide (v ≠ some (modCell x.1 s - s))) :=
    (dist.coined fair_ask).bind fun s _ f => by
      have asked := (dist_query (bd := bd) (𝒪 := 𝒪) (x.1, modCell x.1 s)).map_step (l := [909, 14, 3])
        fun v => decide (v ≠ some (modCell x.1 s - s))
      exact asked f
  rw [round.prob, PMF.pr_bind]
  refine ENNReal.ofReal_le_ofReal ((PMF.ex_congr (g := f) fun s _ => ?_).trans_le ?_)
  · rw [PMF.pr_map]
    exact congrArg _ (Set.ext fun v => by simp)
  · have uniform := expect_le_of_short (f := f) hn hd short (fun _ => PMF.pr_le_one ..) pair
    rw [← PMF.ex_uniformOfFinset (.product ⟨0, zero_mem_ballPoints ..⟩ Finset.univ_nonempty),
      ← PMF.ex_map_eq _ (fun a : _ × (Fin n → Fin (fine x)) => gridPoint x a.1 fun i => a.2 i) f] at uniform
    refine (PMF.ex_le_add_tv _ _ (fun _ => PMF.pr_nonneg ..) fun _ => PMF.pr_le_one ..).trans
      ((add_le_add uniform (close.trans error)).trans_eq (by ring))

/-! ## NO instances -/

variable {γ ε : ℝ}

private theorem prob_round_no {T} (hn : 2 ≤ n) (hγ : 2 * √(n / logb 2 n) ≤ γ) (hB : HasIndependentColumns x.1)
    (hd : 0 < x.2) (no : γ * x.2 < successiveMinimum (latticeOf x.1) 1) :
    (gapRound T x.1⁻¹ x).prob (askLaws (solBd 0) ((LM09.BDD n (√(n / logb 2 n) / γ)).spec (1 - ε))) (· = true) ≤
      .ofReal ε := by
  refine prob_bind_le_of_forall fun s o => ?_
  have norm_le := (sure_ballPoint hn hd).coined s o
  have root_pos : 0 < √(n / logb 2 n) := by have := one_le_logb_natCast hn; positivity
  have γ_pos : 0 < γ := by linarith
  have mem : toSpace (modCell x.1 s - s) ∈ latticeOf x.1 := by
    refine mem_latP.2 ⟨fun i => -⌊(x.1⁻¹ *ᵥ s) i⌋, ?_⟩
    have coords : x.1 *ᵥ x.1⁻¹ *ᵥ s = s := by rw [mulVec_inv_cancel _ hB.det_ne_zero.isUnit]
    refine (congrArg _ coords.symm).trans ((mulVec_sub ..).symm.trans (congrArg _ (funext fun i => ?_)))
    simp
  have dist_le : Metric.infDist (toSpace (modCell x.1 s)) (latticeOf x.1) ≤ ‖toSpace s‖ :=
    (_root_.Metric.infDist_le_dist_of_mem mem).trans_eq (by rw [dist_eq_norm, map_sub toSpace, sub_sub_cancel])
  have inst : (LM09.BDD n (√(n / logb 2 n) / γ)).IsInstance (x.1, modCell x.1 s) :=
    ⟨hB, (dist_le.trans norm_le).trans_lt <|
    calc x.2 * √(n / logb 2 n) = √(n / logb 2 n) / γ * (γ * x.2) := by field_simp
      _ < _ := by gcongr⟩
  refine le_trans (prob_mono (t := query _) ?_) ((prob_query_le inst fun v => fits_BDD _ v inst).trans_eq
    (by rw [sub_sub_cancel]))
  rintro _ - ne ⟨v, rfl, v_mem, v_near⟩
  refine of_decide_eq_true ne
    (congrArg some (toSpace_injective (sub_eq_zero.1 (by_contra fun apart => ?_))))
  refine no.not_ge ((Euclid.lam_one_le (sub_mem v_mem mem) apart).trans ?_)
  calc _ = ‖toSpace v - toSpace (modCell x.1 s) + toSpace s‖ := by
        rw [map_sub toSpace, sub_sub_eq_add_sub, add_sub_right_comm]
    _ ≤ ‖toSpace s‖ + ‖toSpace s‖ :=
      norm_add_le_of_le (v_near.trans ((one_mul _).trans_le dist_le)) le_rfl
    _ ≤ 2 * √(n / logb 2 n) * x.2 := by linarith
    _ ≤ γ * x.2 := by gcongr

/-! ## The theorem -/

private theorem not_no_of_yes (hn : 2 ≤ n) (hγ : 2 * √(n / logb 2 n) ≤ γ) (hd : 0 < x.2)
    (yes : successiveMinimum (latticeOf x.1) 1 ≤ x.2) :
    ¬γ * x.2 < successiveMinimum (latticeOf x.1) 1 := by
  have log_pos : 0 < logb 2 n := by num [one_le_logb_natCast hn]
  have one_le : 1 ≤ √(n / logb 2 n) := one_le_sqrt.2 ((one_le_div log_pos).2 (logb_le_self n.cast_nonneg))
  exact not_lt.2 (yes.trans (le_mul_of_one_le_left (mod_cast hd.le) (by linarith)))

section
variable (hn : 2 ≤ n) (hγ : 2 * √(n / logb 2 n) ≤ γ)
  {𝒪 : RandomFunction (RatMatrix n n × RatVector n) fun _ => RatVector n}
include hn hγ

/-- On YES instances the error is at most `2⁻ⁿ`, whatever the oracle does. -/
private theorem prob_gapVia_yes (hB : HasIndependentColumns x.1) (hd : 0 < x.2)
    (yes : successiveMinimum (latticeOf x.1) 1 ≤ x.2) :
    ((gapVia x).prob (askLaws (solBd 0) 𝒪.spec) fun o => ¬∃ b ∈ o, (GapSVP n γ).IsSolution x b) ≤
      .ofReal (2⁻¹ ^ n) := by
  refine prob_bind_le_of_forall fun T table => prob_bind_le_of_forall fun D inverse => ?_
  obtain rfl := always_ballTable.sure _ T table
  obtain rfl := out_step.1 inverse
  refine le_trans (prob_mono (t := collect ..) fun l _ wrong b hb => ?_) ((prob_collect_forall fun _ _ =>
    prob_round_yes hn hB hd yes 𝒪).trans ((ofReal_one_sub_pow_le (m := n) ?_ ?_).trans ?_))
  · exact Bool.eq_false_iff.2 fun e => wrong ⟨_, rfl, fun _ => List.any_eq_true.2 ⟨b, hb, e⟩,
      fun no => (not_no_of_yes hn hγ hd yes no.2.2).elim⟩
  · rw [div_le_one (by positivity)]
    num
  · rw [gapRounds]
    push_cast
    exact le_of_eq (by field_simp)
  · exact ENNReal.ofReal_le_ofReal (by simp)

variable (h𝒪 : 𝒪.Solves (LM09.BDD n (√(n / logb 2 n) / γ)) (1 - ε))
include h𝒪

/-- On NO instances the answer is wrong only if the oracle errs in some round. -/
theorem prob_gapVia_no (hB : HasIndependentColumns x.1) (hd : 0 < x.2)
    (no : γ * x.2 < successiveMinimum (latticeOf x.1) 1) :
    ((gapVia x).prob (askLaws (solBd 0) 𝒪.spec) fun o => ¬∃ b ∈ o, (GapSVP n γ).IsSolution x b) ≤
      gapRounds n * .ofReal ε := by
  refine prob_bind_le_of_forall fun T _ => prob_bind_le_of_forall fun D inverse => ?_
  obtain rfl := out_step.1 inverse
  refine le_trans (prob_mono (t := collect ..) fun l _ wrong => ?_)
    (prob_collect_le (P := fun _ b => ¬b = true) (r := .ofReal ε) fun _ _ => ?_)
  · refine fun none => wrong ⟨_, rfl, fun yes => (not_no_of_yes hn hγ hd yes.2.2 no).elim, fun _ => ?_⟩
    exact List.any_eq_false.2 (List.forall_mem_iff_forall_getElem.2 none)
  · simpa using (prob_mono_laws (askLaws_mono h𝒪.spec_subset)).trans (prob_round_no hn hγ hB hd no)

end

/-- [LM09] Theorem 4, for an oracle that errs with probability `ε`. -/
theorem prob_gapVia {p : ℝ} (hn : 2 ≤ n) (hγ : 2 * √(n / logb 2 n) ≤ γ) (hp : 2⁻¹ ^ n ≤ p) (hε : gapRounds n * ε ≤ p)
    {𝒪 : RandomFunction (RatMatrix n n × RatVector n) fun _ => RatVector n}
    (h𝒪 : 𝒪.Solves (LM09.BDD n (√(n / logb 2 n) / γ)) (1 - ε)) (hx : (GapSVP n γ).IsInstance x) :
    ((gapVia x).prob (askLaws (solBd 0) 𝒪.spec) fun o => ¬∃ b ∈ o, (GapSVP n γ).IsSolution x b) ≤ .ofReal p := by
  obtain ⟨hB, hd, yes⟩ | ⟨hB, hd, no⟩ := hx
  · exact (prob_gapVia_yes hn hγ hB hd yes).trans (ENNReal.ofReal_le_ofReal hp)
  · refine (prob_gapVia_no hn hγ h𝒪 hB hd no).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hε

/-- One call a round, on the given basis. -/
theorem spends_gapVia {ans} :
    (gapVia x).Spends ans (Sum.elim ⊤ (·.1 = x.1)) (.on ans) queryPrice 0 (gapRounds n : ℕ∞) ⊤ :=
  have round (T) : (gapRound T x.1⁻¹ x).Spends ans (Sum.elim ⊤ (·.1 = x.1)) (.on ans) queryPrice 0 1 ⊤ :=
    .first (P := ⊤) (.subst (.free (.of_sure fun _ _ => trivial)) fun n _ => (Spends.call trivial).imp
      fun _ _ => trivial) fun _ _ => .step_bind (.finish (.call (by rfl)) fun _ _ => .step trivial)
  always_ballTable.spends.first fun _ e => e ▸ .step_bind
    (((Spends.collect fun _ _ => round _).le (by simp)).finish fun _ _ => .step trivial)

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {x : ∀ i, RatMatrix (n i) (n i) × ℚ} (hx : Poly Γ x)
include hx

private theorem polyU_radiusSq : PolyU Γ fun i => radiusSq (n i) := by
  have dim := hx.fst.enum_of_matrix
  poly [radiusSq]

private theorem brisk_gapRound {T : Γ.ι → List (List ℕ)} (hT : Poly Γ T) (inverse : Poly Γ fun i => (x i).1⁻¹)
    (hside : Poly Γ fun i => side (x i)) (hfine : Poly Γ fun i => fine (x i)) :
    Brisk Γ (fun _ => askAns (solBd 0)) fun i => gapRound (T i) (x i).1⁻¹ (x i) := by
  have dim := hx.fst.enum_of_matrix
  have radius := polyU_radiusSq hx
  have point : Brisk Γ (fun _ => ⊤) fun i => ballPoint (T i) (x i) := by poly [feas_ballFrom, ballPoint, gridPoint]
  refine (point.coined quick_ask).bind ?_
  have asked {P P'} : Poly ((Γ.ext (fun i => RatVector (n i)) P).ext (fun p => RatVector (n p.1)) P')
      fun p => ((x p.1.1).1, p.2.1) := by poly
  exact .bind (.step _ (poly_modCell hx.fst.weaken inverse.weaken .var))
    ((feas_query asked (pbd_solBd (.const 0) asked.leafCount)).bind (.step _ (by poly)))

theorem fast_gapVia : Fast Γ (fun _ => solBd 0) fun i => gapVia (x i) := by
  have dim := hx.fst.enum_of_matrix
  refine .of_brisk (P := ⊤) ?_ ⟨polyU_solBd (.un_const 0) .var, polyDec_vec dim.weaken⟩
  have hside : Poly Γ fun i => side (x i) := by poly [side]
  have hfine : Poly Γ fun i => fine (x i) := by poly [fine]
  have rounds : PolyU Γ fun i => gapRounds (n i) := by poly [gapRounds]
  refine (feas_ballTable dim.un (polyU_radiusSq hx)).bind (.step_share (by poly) fun inverse => ?_)
  refine .bind (.collect_unary rounds.weaken⁺ ?_) (.step _ (by poly))
  exact brisk_gapRound hx.weaken⁺ Poly.var.weaken.weaken inverse.weaken hside.weaken⁺ hfine.weaken⁺

end

end QL.LM09
