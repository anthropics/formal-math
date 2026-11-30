/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.DescentSolves
public import QL.Papers.P01.TwoOracles
import QL.Papers.P01.FollowFamilies
import QL.Papers.P01.Tensor
import QL.P01.Boot.Main
import QL.P01.Boot.Params

/-! # Paper 1, Propositions 16.6 and 21.14 in the words of `PaperDetails` -/

public section

namespace QL.P01

open Matrix Real Shape Part3

/-! ## Proposition 16.6 -/

section Bootstrap

open Boot

variable {δ : ℕ}

open Classical in
/-- The numbers `w_α` as a function on all shapes. -/
private noncomputable def onShapes {g j : ℕ} (w : EvenPartition δ g j → ℝ) (α : Shape δ) : ℝ :=
  if h : α ∈ Pset δ g j then w ((partitions δ g j).symm ⟨α, h⟩) else 0

private theorem onShapes_toShape {g j : ℕ} (w : EvenPartition δ g j → ℝ) (α : EvenPartition δ g j) :
    onShapes w α.toShape = w α :=
  (dite_eq_left (partitions δ g j α).2).trans (congrArg w ((partitions δ g j).symm_apply_apply α))

private theorem sum_eq {g j : ℕ} (f : Shape δ → ℝ) :
    ∑ α ∈ Pset δ g j, f α = ∑ α : EvenPartition δ g j, f α.toShape := by
  rw [← Finset.sum_coe_sort (Pset δ g j), ← (partitions δ g j).sum_comp]
  rfl

private theorem weightBound {g j : ℕ} {w : EvenPartition δ g j → ℝ} (h : HasSmallSums w) :
    WeightBound δ g j (onShapes w) := by
  have sums (e : ℕ) : ∑ α ∈ Pset δ g j with α.size = e, onShapes w α = ∑ α with α.size = e, w α := by
    simp only [Finset.sum_filter, sum_eq, onShapes_toShape]
    rfl
  exact ⟨fun e two small => sums e ▸ (h e two).2 small, fun e two => sums e ▸ (h e two).1⟩

private theorem exists_exponent {Cm η : ℝ} {N : ℕ} (hm : 1 ≤ Cm) (hN : 1 ≤ N) (hδ : 2 ≤ δ) (pos : 0 < η) (le : η ≤ 1) :
    ∃ mc : ℕ, Near mc (mcBound Cm N δ η) := by
  have rank : (2 : ℝ) ≤ δ := mod_cast hδ
  have degree : (1 : ℝ) ≤ N := mod_cast hN
  have argument : 4 ≤ 2 * δ * N / η := (le_div_iff₀ pos).2 (by nlinarith)
  have logarithm : 1 / 2 ≤ log (2 * δ * N / η) :=
    (log_two_gt_d9.le.trans' (by norm_num)).trans (log_le_log two_pos (by linarith))
  exact exists_nat_near <| (le_div_iff₀ pos).2
    (by nlinarith [mul_le_mul hm (show 4 ≤ (δ : ℝ) ^ 2 by nlinarith) zero_le_four (by linarith)])

theorem proposition_16_6 : Proposition_16_6 := fun Cz pos => by
  obtain ⟨Cc, good⟩ := exists_good pos
  refine ⟨Cc, fun CQ hQ => ?_⟩
  obtain ⟨Cm, C₀, hm, -, good⟩ := good CQ hQ
  refine ⟨C₀, fun CM large k δ M η cQ w p H => ?_⟩
  intro ϑ₀ τ D two η₀ η₁ ⟨⟨i, power⟩, lower, upper⟩ c₀ c₁ weights concave zero rules ν shape reduced ne l few
  obtain ⟨mc, exponent⟩ := exists_exponent (η := η) hm (Nat.one_le_two_pow (n := k)) two (mod_cast η₀) (mod_cast η₁)
  let P : Setting ⟨Cz, Cc, CQ, Cm, CM⟩ (2 ^ k) δ η :=
    ⟨mc, M, cQ, Nat.one_le_two_pow, two, mod_cast η₀, mod_cast η₁, exponent,
      ⟨⟨i, by simpa using congrArg (Rat.cast : ℚ → ℝ) power⟩, by simpa [bigL] using lower,
        by simpa [bigL] using upper⟩, c₀, by rwa [Nat.cast_pow, Nat.cast_ofNat]⟩
  have theta : ϑ₀ = theta0 (2 ^ k) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using log_roundingFactor_eq (k := k)
  have properties : P.Properties p (fun g j => onShapes (w g j)) fun μ => H μ := by
    refine ⟨rules.zero, fun μ μ' => rules.subadditivity _ _ μ.antitone μ'.antitone,
      fun n hn => (rules.rankOne n hn).trans_eq (by rw [theta, cphi]), fun μ one le => ?_, fun g j g₀ g₁ long le => ?_⟩
    · obtain ⟨μ', antitone, below, bound⟩ := rules.squareRoot μ μ.antitone one le
      have := (2 • μ).finite_Iic.to_subtype
      have largest := le_ciSup (f := fun μ' : Set.Iic (2 • μ) => H μ'.1) (Set.finite_range _).bddAbove
        ⟨⟨μ', antitone⟩, isDominatedBy_iff.1 below⟩
      exact bound.trans (add_le_add (add_le_add (div_le_div_of_nonneg_right largest two_pos.le) theta.le) le_rfl)
    · have bound := rules.weighted g j g₀ g₁ long le
      rw [shape_eq g₁] at bound
      simp only [sum_eq, onShapes_toShape, Nat.cast_mul, Nat.cast_ofNat]
      exact bound
  have slack := (P.boot (good CM large) concave zero (fun g j g₀ g₁ long le =>
    ⟨fun α mem => lt_of_lt_of_eq ((weights g j g₀ g₁ long le).1 _)
      (onShapes_toShape _ ((partitions δ g j).symm ⟨α, mem⟩)).symm,
      weightBound (weights g j g₀ g₁ long le).2⟩) properties).le ⟨ν, shape⟩ reduced
    (fun e => ne (congrArg DFunLike.coe e)) few
  have excess : weightedSum ν (fun g => g * (δ - g)) = (⟨ν, shape⟩ : Shape δ).f :=
    weightedSum_excess (ν := ⟨ν, shape⟩)
  rw [excess, theta]
  rw [eval_eq] at slack
  exact slack

end Bootstrap

/-! ## Proposition 21.14 -/

section Root

variable {k δ : ℕ} {ν : Shape δ}

/-- The tableau as a path. -/
private def toPath (α : DominantTableau ν ν) : Path ν ν := ⟨α.1, α.2⟩

private theorem map_toPath : (Enumeration.list : List (DominantTableau ν ν)).map toPath = Enumeration.list := by
  refine (List.map_filterMap ..).trans ((List.filterMap_congr fun P _ => ?_).trans (List.filterMap_filterMap ..).symm)
  by_cases dominant : Word.Dominant ν P
  · refine (congrArg _ (dite_eq_left dominant)).trans (.symm ?_)
    exact (congrArg (Option.bind · _) (dite_eq_left dominant.1)).trans (dite_eq_left dominant)
  · refine (congrArg _ (dite_eq_right dominant)).trans (.symm ?_)
    split_ifs
    exacts [(Option.bind_some ..).trans (dite_eq_right dominant), rfl]

/-- A family of forms on the `L_λ(α)` has the same string in both forms. -/
private theorem enc_forms (forms : ∀ α : DominantTableau ν ν, WrittenTriple (2 ^ k) α.shape) :
    enc (fun α : Path ν ν => readTriple (ν := α.shape) (forms ⟨α.tab, α.dominant⟩)) = enc forms := by
  let entry (α : Path ν ν) : Σ α : Path ν ν, MForm (EN k) (SST α.shape) :=
    ⟨α, readTriple (forms ⟨α.tab, α.dominant⟩)⟩
  change enc (Enumeration.list.map entry) = enc (List.map (fun α => Sigma.mk α (forms α)) _)
  rw [← map_toPath, List.map_map]
  induction (Enumeration.list : List (DominantTableau ν ν)) with
  | nil => rfl
  | cons α l tail => exact congrArg₂ BinaryTree.cons (congrArg _ (enc_readTriple (ν := (toPath α).shape) _)) tail

variable {U : LatData (EN k) (Fin δ)}

/-- The outputs for one input are finitely long. -/
private theorem exists_bound (y : ℕ) : ∃ w, ∀ c, (U.weylN ν).Neat y c → bitSize c < w := by
  obtain ⟨b, -, short⟩ := Small.neat (Γ := .of Unit) (S := fun _ => U.weylN ν) (.un_const _) (.const _)
    (fun _ => U.orbits_weylN ν) (NLat.poly_T (.const (U.weylN ν))).enum_of_matrix (.const y)
  exact ⟨2 * b (), fun c neat => (length_bitsOf c).trans_le (Nat.mul_le_mul_left 2 (short () c neat))⟩

theorem proposition_21_14_of {F} {C : ℕ → ℕ} (program : ∀ c, RootBy F c (C c)) : Proposition_21_14 := by
  refine ⟨F, fun c => ⟨C c, forCosineFields_of fun k δ ν two shape => ?_⟩⟩
  obtain ⟨ν, rfl⟩ : ∃ μ : Shape δ, ⇑μ = ν := ⟨⟨ν, shape⟩, rfl⟩
  intro l one
  refine ⟨fun α => ⟨isDominatedBy_iff.2 (Square.shape_le_two_smul (toPath α)), Square.cols_shape_le (toPath α)⟩,
    fun x U forms Ω β encoded given hβ => ?_⟩
  obtain ⟨U, rfl, string, -⟩ := encoded.exists_data
  let family (α : Path ν ν) := readTriple (ν := α.shape) (forms ⟨α.tab, α.dominant⟩)
  have majorized (α : Path ν ν) : (U.weylN α.shape).IsMajorized (family α) := (isMajorized_iff ..).1 (given _).1
  have same : enc (U, ν, family) = enc (x, ⇑ν, forms) :=
    congrArg₂ BinaryTree.cons string (congrArg _ (enc_forms forms))
  have run := program c k δ U ν family two (cols_pos.1 one) majorized β
    ((ModuleLattices.two_le_bitSize (x := (x, ⇑ν, forms))).trans hβ)
    ((congrArg (fun v : BinaryTree => v.prefixCode.length) same).trans_le hβ)
  have roots : (Square.root U ν family).Sure ⊤ (Square.IsRoot U (2 ^ k) Ω) :=
    (Square.root_sure majorized two (cols_pos.1 one)).mono fun _ root => root Ω fun α => (given _).2
  obtain ⟨y, large⟩ := pow_unbounded_of_one_lt (exp (Ω / 2 + theta0 (2 ^ k) + Boot.zErr Const.Cz δ ν.cols)) one_lt_two
  obtain ⟨w, short⟩ := exists_bound (U := U) (ν := ν) y
  have brief : (Square.root U ν family).Sure ⊤ (bitSize · < w) := (roots.and Square.root_tidy).mono fun o good =>
    short o ⟨good.2, good.1.majorized, by
      have := (log_le_iff_le_exp (mod_cast good.1.majorized.s_pos)).1 good.1.log_le
      exact_mod_cast this.trans large.le⟩
  rw [← Nat.cast_mul] at run
  exact .recode (Samples.withSamplingOracle { run with outputs := roots } brief.of_top) same fun o root =>
    ⟨writeTriple o, enc_writeTriple o, isSquareRoot_iff.2 root⟩

end Root

end QL.P01
