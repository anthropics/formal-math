/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Party.Texts.AsText
import QL.Run.Party.Eff.Uniform
public import QL.Algo.Draw.Lattice.Bits
public import QL.Gauss.Int.Floor
public import QL.Run.Texts.Ask
import QL.Algo.Draw.Lattice.Nested
import QL.Data.Real.Closure
public import QL.Run.Party.Eff.Laws
import QL.Num.Logs.Basic
import QL.Gauss.Int.Mass
import QL.Gauss.Int.Tail
import QL.Prob.Pmf.Bits
import Crypto.Util.Omega

/-! # Laws that are sampled efficiently: Bernoulli variables, rejection sampling, Gaussians -/

public section

namespace QL.Eff

open Common Real

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {ex : Γ.ι → Bool} {N k : Γ.ι → ℕ} {s c : Γ.ι → ℝ}

/-! ## Bernoulli variables -/

/-- The threshold lies below `θ` if `θ` may be `0`, and above `θ` if `θ` may be `1`. -/
private def threshold (x : ℚ) (k : ℕ) : ℚ := if x ≤ 2⁻¹ then x - 2⁻¹ ^ k else x + 2⁻¹ ^ k

section
variable {θ : ℝ} {x : ℚ} {k : ℕ}

private theorem threshold_cases (x : ℚ) (k : ℕ) : ((x : ℝ) ≤ 2⁻¹ ∧ (threshold x k : ℝ) = x - 2⁻¹ ^ k) ∨
    ((2⁻¹ : ℝ) < x ∧ (threshold x k : ℝ) = x + 2⁻¹ ^ k) := by
  have half : (2⁻¹ : ℝ) = (2⁻¹ : ℚ) := by norm_num
  unfold threshold
  split_ifs with hx
  · exact .inl ⟨half ▸ Rat.cast_le.2 hx, by push_cast; rfl⟩
  · exact .inr ⟨half ▸ Rat.cast_lt.2 (not_le.1 hx), by push_cast; rfl⟩

private theorem abs_threshold_sub_le (e : |x - θ| ≤ 2⁻¹ ^ k) : |threshold x k - θ| ≤ 2 * 2⁻¹ ^ k := by
  obtain ⟨-, eq⟩ | ⟨-, eq⟩ := threshold_cases x k <;> logs

/-- A point of `[0, 1)` falls below the threshold only if `θ ≠ 0`, and above it only if `θ ≠ 1`. -/
private theorem mem_support_bernoulliReal_of_threshold (hk : 2 ≤ k) (e : |x - θ| ≤ 2⁻¹ ^ k) {y : ℚ} (h0 : 0 ≤ y)
    (h1 : y < 1) :
    decide (y < threshold x k) ∈ (PMF.bernoulliReal θ).support := by
  have small : (2⁻¹ : ℝ) ^ k ≤ 4⁻¹ := by logs
  rw [Draw.mem_support_bernoulliReal]
  by_cases lt : y < threshold x k
  · rw [decide_eq_true lt, Bool.cond_true]
    obtain ⟨side, eq⟩ | ⟨side, eq⟩ := threshold_cases x k <;> num
  · rw [decide_eq_false lt, Bool.cond_false]
    obtain ⟨side, eq⟩ | ⟨side, eq⟩ := threshold_cases x k <;> num [not_lt.1 lt]

private theorem near_bernApx {L : ℕ} (h : θ ∈ Set.Icc 0 1) (e : |x - θ| ≤ 2⁻¹ ^ (L + 2)) :
    (Draw.bernApx (threshold x (L + 2)) (L + 1)).support ⊆ (PMF.bernoulliReal θ).support ∧
      (Draw.bernApx (threshold x (L + 2)) (L + 1)).totalVariation (PMF.bernoulliReal θ) ≤ 1 / 2 ^ L := by
  refine ⟨fun b hb => ?_, (Draw.tv_bernApx h (abs_threshold_sub_le e) _).trans_eq ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    have lt : y < 2 ^ (L + 1) := (mem_support_uniformBelow Nat.one_le_two_pow).1 hy
    exact mem_support_bernoulliReal_of_threshold (by omega) e (by positivity)
      ((div_lt_one (by positivity)).2 (mod_cast lt))
  · rw [← half_pow_eq]
    ring

theorem bernoulliReal_clamp (θ : ℝ) : PMF.bernoulliReal (max 0 (min θ 1)) = PMF.bernoulliReal θ := by
  have weight : min (ENNReal.ofReal (max 0 (min θ 1))) 1 = min (.ofReal θ) 1 := by
    rcases le_total θ 0 with h | h
    · rw [max_eq_left ((min_le_left ..).trans h), ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_right (le_min h zero_le_one), ENNReal.ofReal_min, ENNReal.ofReal_one, min_assoc, min_self]
  simp only [PMF.bernoulliReal, weight]

end

/-- A coin that is near the one with the parameter `θ`, from one approximation `x` of `θ`. -/
theorem exists_near_bernoulliReal {θ : Γ.ι → ℝ} {x : Γ.ι → ℚ} (hx : Poly Γ x) (hk : PolyU Γ k)
    (near : ∀ i, |x i - θ i| ≤ 2⁻¹ ^ (k i + 2)) : ∃ μ, Eff Γ ex μ ∧
      ∀ i, (μ i).support ⊆ (PMF.bernoulliReal (θ i)).support ∧ (μ i).totalVariation (PMF.bernoulliReal (θ i)) ≤
        1 / 2 ^ k i := by
  have level : Poly Γ fun i => threshold (max 0 (min (x i) 1)) (k i + 2) :=
    Poly.share (a := fun i => max 0 (min (x i) 1)) (by poly) fun clamped => by poly [threshold]
  refine ⟨_, bernApx level hk.un_succ, fun i => bernoulliReal_clamp (θ i) ▸
    near_bernApx ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩ (le_trans ?_ (near i))⟩
  push_cast
  rw [max_comm, max_comm 0]
  exact (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans (by simp))

/-- Every real parameter that is approximated. -/
@[poly] theorem bernLaw_real {θ : Γ.ι → ℝ} (hθ : PolyR Γ θ) : Eff Γ (fun _ => false) fun i => PMF.bernoulliReal (θ i) :=
  have ⟨_, hx, near⟩ := (hθ.le (Δ := Γ.prec) Ctx.Le.refl.ext).exists_rat (polyU_prec.un_add (.un_const 2))
  have ⟨_, coin, close⟩ := exists_near_bernoulliReal hx polyU_prec near
  limit coin close

/-! ## Repetition until success -/

section
variable {γ : Type} {μ : PMF (Option γ)} {ν : PMF γ} {p : ℝ} {d : γ}

private theorem near_firstOf (mem : d ∈ ν.support) (e : ∀ b, μ.real (some b) = p * ν.real b) (n : ℕ) :
    (PMF.firstOf μ n d).support ⊆ ν.support ∧ (PMF.firstOf μ n d).totalVariation ν ≤ (1 - p) ^ n := by
  refine ⟨fun b hb => ?_, PMF.real_none_eq e ▸ PMF.tv_tries_getD_le n e d⟩
  obtain success | rfl := mem_support_firstOf hb
  exacts [PMF.mem_support_iff_real.2 (right_ne_zero_of_mul (e b ▸ PMF.mem_support_iff_real.1 success)), mem]

private theorem real_accept (μ : PMF γ) {θ : γ → ℝ} (h : ∀ b ∈ μ.support, θ b ∈ Set.Icc 0 1) (b : γ) :
    (μ.bind fun x => (PMF.bernoulliReal (θ x)).map fun c => bif c then some x else none).real (some b) =
      μ.real b * θ b := by
  simp only [Bool.cond_eq_ite]
  rw [← attempt, real_attempt]
  by_cases hb : b ∈ μ.support
  · rw [(PMF.real_bernoulliReal (h b hb)).1]
  · simp [PMF.real_eq_zero hb]

private theorem pow_le_half_pow {N : ℕ} (h : p ≤ 1) (le : 1 ≤ N * p) (L : ℕ) : (1 - p) ^ (N * L) ≤ 1 / 2 ^ L := by
  rw [← half_pow_eq]
  refine one_sub_pow_le_half_pow h ?_
  push_cast
  nlinarith [L.cast_nonneg (α := ℝ)]

end

/-- An attempt returns `some a` with probability `p · ν a`, where `p ≥ 1 / N`; `d` is a possible value. -/
theorem retry {μ : ∀ i, PMF (Option (β i))} {ν : ∀ i, PMF (β i)} {p : Γ.ι → ℝ} {d : ∀ i, β i}
    (hμ : Eff Γ (fun _ => false) μ) (hN : PolyU Γ N) (hd : Poly Γ d) (mem : ∀ i, d i ∈ (ν i).support)
    (e : ∀ i b, (μ i).real (some b) = p i * (ν i).real b) (le : ∀ i, 1 ≤ N i * p i) : Eff Γ (fun _ => false) ν := by
  have attempts : Eff Γ.prec (fun _ => false) fun x => (μ x.1).samples (N x.1 * x.2.1.n) :=
    (iid (hN.weaken.un_mul polyU_prec) hμ.weaken).map Poly.var.ofFn_fun
  have first : Eff Γ.prec (fun _ => false) fun x => PMF.firstOf (μ x.1) (N x.1 * x.2.1.n) (d x.1) :=
    (attempts.map (by poly)).map (by poly)
  have le_one (i) : p i ≤ 1 := by linarith [PMF.real_none_eq (e i), (μ i).real_nonneg none]
  refine limit first fun x => ?_
  obtain ⟨support, dist⟩ := near_firstOf (mem x.1) (e x.1) (N x.1 * x.2.1.n)
  exact ⟨support, dist.trans (pow_le_half_pow (le_one _) (le _) _)⟩

/-- Rejection sampling: a sample `b` from `μ` is accepted with probability `θ b`. -/
theorem tilt {μ ν : ∀ i, PMF (β i)} {θ : ∀ i, β i → ℝ} {p : Γ.ι → ℝ} {d : ∀ i, β i} (hμ : Eff Γ (fun _ => false) μ)
    (hθ : PolyR (Γ.ext β fun i b => b ∈ (μ i).support) fun x => θ x.1 x.2.1)
    (h01 : ∀ i, ∀ b ∈ (μ i).support, θ i b ∈ Set.Icc 0 1) (hN : PolyU Γ N) (hd : Poly Γ d)
    (mem : ∀ i, d i ∈ (ν i).support) (e : ∀ i b, (μ i).real b * θ i b = p i * (ν i).real b) (le : ∀ i, 1 ≤ N i * p i) :
    Eff Γ (fun _ => false) ν := retry (by poly) hN hd mem (fun i b => (real_accept _ (h01 i) b).trans (e i b)) le

/-! ## Gaussians -/

private theorem floor_app (c : ℝ) [HasApp c] : (⌊app c 1⌋ : ℝ) - 2⁻¹ ≤ c ∧ c ≤ ⌊app c 1⌋ + 1 + 2⁻¹ := by
  logs [app_spec c 1]

/-- A law on `ℤ` around `c` at the scale `s`, given by weights `w ≤ 1` of a total mass `B` of the order of `s`. -/
private structure Peaked (K : PMF ℤ) (s c B : ℝ) (w : ℤ → ℝ) : Prop where
  pos : 0 < s
  full : ∀ z, z ∈ K.support
  le_one : ∀ z, w z ≤ 1
  weight : ∀ z, w z = B * K.real z
  mass : max s 1 ≤ 2 * B
  tail : ∀ (L : ℕ) (T : ℝ), (L + 3) * max s 1 ≤ T → K.prob {z | T ≤ |z - c|} ≤ 1 / 2 ^ (L + 1)

section
variable {K : PMF ℤ} {s c B : ℝ} {w : ℤ → ℝ} {S L : ℕ} {y : ℤ}

@[sign] private theorem Peaked.mass_pos (h : Peaked K s c B w) : 0 < B := by linarith [h.mass, le_max_right s 1]

private theorem natAbove_mem [HasApp s] (pos : 0 < s) : max s 1 ≤ natAbove s ∧ natAbove s ≤ 4 * max s 1 := by
  exact ⟨max_le (le_natAbove _) (Nat.one_le_cast.2 (Nat.cast_pos.1 (pos.trans_le (le_natAbove _)))),
    by logs [natAbove_le s]⟩

/-- The `2 T + 4` integers from `y - T - 2` on. -/
private def window (y : ℤ) (T : ℕ) : Set ℤ := Set.Ico (y - T - 2) (y - T - 2 + (2 * T + 4 : ℕ))

private theorem left_mem_window (y : ℤ) (T : ℕ) : y - T - 2 ∈ window y T := by
  simp only [window, Set.mem_Ico]
  omega

private theorem Peaked.pr_compl_window (h : Peaked K s c B w) (hy : y - 2⁻¹ ≤ c ∧ c ≤ y + 1 + 2⁻¹) (hS : max s 1 ≤ S) :
    K.prob (window y ((L + 3) * S))ᶜ ≤ 1 / 2 ^ (L + 1) := by
  refine (PMF.pr_mono _ fun z hz => ?_).trans (h.tail L ((L + 3) * S : ℕ) (by push_cast; gcongr))
  generalize (L + 3) * S = T at hz ⊢
  have outside : z ≤ y - T - 2 ∨ y + T + 2 ≤ z := by
    simp only [window, Set.mem_compl_iff, Set.mem_Ico] at hz
    omega
  rw [Set.mem_ofPred_eq]
  obtain left | right := outside <;> logs

/-- A point of the window is accepted with probability at least `1 / (64 (L + 3))`. -/
private theorem Peaked.rate (h : Peaked K s c B w) (hS : max s 1 ≤ S ∧ S ≤ 4 * max s 1) {A : Set ℤ}
    (hA : K.prob Aᶜ ≤ 1 / 2 ^ (L + 1)) :
    1 ≤ ((L + 3) * 64 : ℕ) * (B * K.prob A / (2 * ((L + 3) * S) + 4 : ℕ)) := by
  have half : 2⁻¹ ≤ K.prob A := by logs [K.pr_compl A, (1 : ℝ) / 2 ^ (L + 1) ≤ 1 / 2]
  have one_le : (1 : ℝ) ≤ S := (le_max_right ..).trans hS.1
  have le_mass : (S : ℝ) ≤ 8 * B := by linarith [hS.2, h.mass]
  logs [2 * ((L + 3) * S : ℝ) + 4 ≤ 4 * ((L + 3) * S)]

end

/-- Rejection sampling from a window, which is formed before the attempts. -/
private theorem filter_window {K : Γ.ι → PMF ℤ} {B : Γ.ι → ℝ} {w : Γ.ι → ℤ → ℝ} {y : Γ.ι → ℤ} {T : Γ.ι → ℕ}
    (hy : Poly Γ y) (hT : Poly Γ T) (hN : PolyU Γ N) (hw : PolyR (Γ.all fun _ => ℤ) fun x => w x.1 x.2.1)
    (h : ∀ i, Peaked (K i) (s i) (c i) (B i) (w i)) (nonempty : ∀ i, ∃ z ∈ window (y i) (T i), z ∈ (K i).support)
    (rate : ∀ i, 1 ≤ N i * (B i * (K i).prob (window (y i) (T i)) / (2 * T i + 4 : ℕ))) :
    Eff Γ (fun _ => false) fun i => (K i).filter (window (y i) (T i)) (nonempty i) := by
  have left : Poly Γ fun i => y i - T i - 2 := (hy.int_sub hT.int_natCast).int_sub (.const 2)
  have point : Eff Γ (fun _ => false) fun i => (uniformBelow (2 * T i + 4)).map fun j : ℕ => y i - T i - 2 + j :=
    (Eff.uniformBelow (((Poly.const 2).nat_mul hT).nat_add (.const 4))).map (left.weaken.int_add Poly.var.int_natCast)
  refine tilt (θ := w) (p := fun i => B i * (K i).prob (window (y i) (T i)) / (2 * T i + 4 : ℕ)) point
    (PolyR.le hw Ctx.Le.refl.all) (fun i z _ => ⟨?_, (h i).le_one z⟩) hN left
    (fun i => (PMF.mem_support_filter_iff _).2 ⟨left_mem_window .., (h i).full _⟩) (fun i z => ?_) rate
  · rw [(h i).weight]
    exact mul_nonneg (h i).mass_pos.le (PMF.real_nonneg ..)
  · have := (K i).pr_pos (nonempty i)
    rw [Draw.real_window (by omega), PMF.real_filter, (h i).weight]
    change (window (y i) (T i)).indicator _ z * _ = _
    by_cases hz : z ∈ window (y i) (T i)
    · rw [Set.indicator_of_mem hz, ite_eq_left hz]
      field
    · rw [Set.indicator_of_notMem hz, ite_eq_right hz]
      ring

/-- Rejection sampling from a window around the center. -/
private theorem of_peaked {K : Γ.ι → PMF ℤ} {B : Γ.ι → ℝ} {w : Γ.ι → ℤ → ℝ} (hs : PolyR Γ s) (hc : PolyR Γ c)
    (hw : PolyR (Γ.all fun _ => ℤ) fun x => w x.1 x.2.1) (h : ∀ i, Peaked (K i) (s i) (c i) (B i) (w i)) :
    Eff Γ (fun _ => false) K := by
  obtain ⟨_, hs⟩ := hs
  obtain ⟨_, hc⟩ := hc
  let T (x : Γ.prec.ι) : ℕ := (x.2.1.n + 3) * natAbove (s x.1)
  let A (x : Γ.prec.ι) : Set ℤ := window ⌊app (c x.1) 1⌋ (T x)
  have radius : Poly Γ.prec T := (polyU_prec.toPoly.nat_add (.const 3)).nat_mul
    (poly_appUp hs (.un_const 0)).rat_natCeil.weaken
  have nonempty (x) : ∃ z ∈ A x, z ∈ (K x.1).support := ⟨_, left_mem_window .., (h _).full _⟩
  have outside (x) : (K x.1).prob (A x)ᶜ ≤ 1 / 2 ^ (x.2.1.n + 1) :=
    (h _).pr_compl_window (floor_app _) (natAbove_mem (h _).pos).1
  have conditioned : Eff Γ.prec (fun _ => false) fun x => (K x.1).filter (A x) (nonempty x) :=
    filter_window (hc.at (.const (UnaryNumber.mk 1))).rat_floor.weaken radius
      ((polyU_prec.un_add (.const (UnaryNumber.mk 3))).un_mul (.const (UnaryNumber.mk 64)))
        (PolyR.le hw Ctx.Le.refl.ext.all)
      (fun x => h x.1) nonempty fun x => (h _).rate (natAbove_mem (h _).pos) (outside x)
  refine limit conditioned fun x => ⟨fun _ _ => (h _).full _, (PMF.tv_filter _ _).trans ((outside x).trans ?_)⟩
  gcongr <;> simp

private theorem peaked_floorLaw {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Peaked (Common.floorLaw s c) s c (max s 1) fun z => max s 1 * (Common.floorLaw s c).real z where
  pos := hs
  full := mem_support_floorLaw hs c
  le_one z := by
    rcases le_total s 1 with h | h
    · rw [max_eq_right h, one_mul]
      exact PMF.real_le_one ..
    · rw [max_eq_left h, mul_comm, ← le_div_iff₀ hs]
      exact real_floorLaw_le hs ..
  weight _ := rfl
  mass := by linarith [le_max_right s 1]
  tail L T hT := by
    have radius : (L + 2) * s + 1 ≤ T := by nlinarith [le_max_left s 1, le_max_right s 1]
    calc (Common.floorLaw s c).prob {z | T ≤ |z - c|} ≤ (Common.floorLaw s c).prob {z | (L + 2) * s + 1 ≤ |z - c|} :=
          PMF.pr_mono _ fun z hz => radius.trans hz
      _ ≤ 2 * exp (-π * (L + 2) ^ 2) := floorLaw_tail hs (by positivity) c
      _ ≤ 1 / 2 ^ (L + 1) := by logs

/-- The rounded continuous Gaussian. -/
@[poly] theorem floorLaw (hs : PolyR Γ s) (hc : PolyR Γ c) (hl : PLog Γ fun i => s i) (h0 : ∀ i, 0 < s i) :
    Eff Γ (fun _ => false) fun i => floorLaw (s i) (c i) := by
  obtain ⟨_, hs'⟩ := id hs
  obtain ⟨_, hc'⟩ := id hc
  have inv := hs'.inv (fun i => (h0 i).ne') hl
  have point : PolyA (Γ.all fun _ => ℤ) _ := PolyA.intCast .var
  obtain ⟨_, upper⟩ : PolyR .. := ⟨_, Draw.polyA_cdfApp (((point.add .one).sub hc'.weaken).mul inv.weaken)⟩
  obtain ⟨_, lower⟩ : PolyR .. := ⟨_, Draw.polyA_cdfApp ((point.sub hc'.weaken).mul inv.weaken)⟩
  refine of_peaked hs hc ?_ fun i => peaked_floorLaw (h0 i) (c i)
  exact (PolyR.of_app ((hs'.max .one).weaken.mul (upper.sub lower))).congr fun x => by rw [real_floorLaw_eq (h0 _)]

end QL.Eff
