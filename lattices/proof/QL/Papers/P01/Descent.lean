/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.DescentSolves
public import QL.Papers.P01.TwoOracles
import QL.Papers.P01.FollowDescent
import QL.Papers.P01.FollowFamilies
import QL.Papers.P01.FollowMachine
import QL.P01.Boot.Slack
import QL.P01.RankTwoQueryBits

/-! # Paper 1, Theorem 22.4 in the words of `PaperDetails` -/

public section

namespace QL.P01

open Matrix Real Shape Descent Part3 _root_.QL.RankTwo
open scoped ENNReal

private theorem sum_eq {δ g j : ℕ} (f : Shape δ → ℝ) (e : ℕ) :
    ∑ α : EvenPartition δ g j with α.size = e, f α.toShape = ∑ α ∈ Pset δ g j with α.size = e, f α := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort (Pset δ g j), ← (partitions δ g j).sum_comp]
  rfl

private theorem digits_le {k : ℕ} (q : Query (EN k)) :
    ∑ a, ∑ b, ∑ t, digits ((writeQuery q).1.2 a b t) + digits (writeQuery q).2 ≤ q.bits := by
  have parts : ∑ a, ∑ b, ∑ t, bits (coord (q.gram a b) t) + bits q.x ≤ q.bits :=
    Nat.add_le_add_right (Nat.le_add_left ..) _
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 parts)
  push_cast
  rfl

private theorem isDescentQuery {k : ℕ} {Θ : ℚ} {q : Query (EN k)} (radius : q.r = Θ ^ 11) (threshold : q.x = Θ ^ 4)
    (few : (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + 22 * log Θ)) : IsDescentQuery (thetaBasis k) Θ (writeQuery q) :=
  ⟨⟨_, isPlaneQuery q⟩, ((thetaBasis k).equivFun.symm_apply_apply _).trans (by simp [Query.gram, RankTwo.gram, radius]),
    threshold, (digits_le q).trans (mod_cast few)⟩

section
variable {δ g j : ℕ} (g₀ : 0 < g) (g₁ : g < δ) (four : 4 ≤ 2 * j)
include g₀ g₁ four

/-- Lemma 21.11, for all allowed numbers `w_α`. -/
private theorem hasSmallSums {w : EvenPartition δ g j → ℝ} (h : ∀ α, EvenPartition.IsWeight α (w α))
    (large : 2 ^ δ ^ 2 ≤ 2 * j) : HasSmallSums w := by
  classical
  choose ε near same using fun α => EvenPartition.isWeight_iff.1 (h α)
  have injective : Function.Injective (EvenPartition.toShape (δ := δ) (g := g) (j := j)) :=
    fun _ _ e => (partitions δ g j).injective (Subtype.ext e)
  let ε' := Function.extend EvenPartition.toShape (fun α => (ε α : ℝ)) fun α => Square.epsNear δ g (2 * j) α
  have eps : IsEps δ g (2 * j) ε' := fun β mem => by
    by_cases listed : ∃ α : EvenPartition δ g j, α.toShape = β
    · obtain ⟨α, rfl⟩ := listed
      simpa only [ε', injective.extend_apply] using near α
    · simpa only [ε', Function.extend_apply' _ _ _ listed] using Square.isEps_epsNear (by omega) (by omega) β mem
  obtain rfl : w = fun α => wOf δ g j ε' α.toShape := funext fun α => by
    simp only [same α, wOf, ε', injective.extend_apply]
  intro e two
  rw [sum_eq (wOf δ g j ε') e]
  exact ⟨(eps.weightBound g₀ g₁ large).all e two, (eps.weightBound g₀ g₁ large).small e two⟩

/-- Theorem 22.4 for the construction. -/
private theorem descentHolds {k D : ℕ} {P : Par} (le : 2 * j ≤ D) (numbers : P.For k δ D)
    (w : EvenPartition δ g j → ℝ) : DescentHolds (thetaBasis k) P.Θ P.a₀ w := by
  intro x U c forms y encoded majorized ⟨i, power⟩ small l o run
  obtain ⟨U, rfl, codes⟩ := encoded.exists_codes
  have pos : 0 < y := power ▸ zpow_pos two_pos i
  replace majorized := (majorized_iff (ν := (2 * j) • ω δ g)).1 majorized
  have steps (e : Event) (bit : e.isBit) : e ≠ .descentStep := by rintro rfl; cases bit
  let asked (e : Event) := ∀ q, e = .plane q → IsDescentQuery (thetaBasis k) P.Θ q
  have bits (e : Event) (bit : e.isBit) : asked e := by rintro _ rfl; cases bit
  have ⟨calls, good⟩ := descent_keeps codes numbers ⟨g₀, g₁⟩ four le majorized pos small (Oracles.called_sample bits)
    (fun q h => Oracles.called_plane bits fun _ same => eq_of_heq (Event.plane.inj same).2 ▸
      isDescentQuery h.r_eq h.x_eq (h.bits_le P.pow)) nofun l o run
  refine ⟨fun output mem => ?_, descent_count codes numbers ⟨g₀, g₁⟩ four le majorized pos small
    (Oracles.called_sample steps) (fun _ _ => Oracles.called_plane steps nofun) run, fun q mem => calls _ mem q rfl⟩
  replace good := good output mem
  obtain c' | W := output
  exacts [⟨majorized_iff.2 good.1, codes.isNormalized_iff.2 good.2.1, good.2.2⟩, good]

end

/-- The outputs, written by coordinates. -/
private theorem written_output {x : Scene} {w : WrittenLattice (2 ^ x.k) x.δ} {y : ℚ} (pos : 0 < y)
    (rows : ∀ H, x.U.rows H = H.map (rowVector (thetaBasis x.k) w)) (o) (good : Descended x y o) :
    ∃ o' : WrittenTriple (2 ^ x.k) ((2 * x.j) • fundamentalWeight x.δ x.g) ⊕ List (List ℤ), enc o' = enc o ∧
      o'.elim (fun f => IsMajorized (thetaBasis x.k) x.U.lat f ∧ (∃ i : ℤ, f.2.2 = 2 ^ i) ∧ f.2.2 ≤ x.P.Θ ^ 22 * y)
        fun H => IsHNFBasis (thetaBasis x.k) w x.U.lat H ∧
          moduleRank (submoduleOfRows (thetaBasis x.k) w x.U.lat H).1 = x.g ∧
          log y ≤ 2 * (2 * x.j) * x.U.lat.metric.degree (submoduleOfRows (thetaBasis x.k) w x.U.lat H).1 := by
  obtain c | S := o
  · obtain ⟨majorized, ⟨_, -, ⟨i, power⟩, -⟩, bound⟩ := good
    have large : (1 : ℝ) ≤ x.P.Θ := mod_cast x.P.one_le
    refine ⟨.inl (writeTriple c), congrArg _ (enc_writeTriple c),
      (isMajorized_iff (ν := (2 * x.j) • ω x.δ x.g) ..).2 ((read_writeTriple c).symm ▸ majorized),
      ⟨i, Rat.cast_injective (α := ℝ) (power.trans (by simp))⟩, ?_⟩
    have logs : log c.s ≤ log (x.P.Θ ^ 22 * y) := by
      rw [log_mul (by positivity) (by positivity), log_pow, add_comm]
      exact_mod_cast bound
    exact_mod_cast (log_le_log_iff (mod_cast majorized.s_pos) (by positivity)).1 logs
  · refine ⟨.inr (x.U.written S), rfl, isHNFBasis_written rows S, ?_⟩
    have read (S : Submodule (EN x.k) (Fin x.δ → EN x.k)) := spelled_written rows S
    rw [read S]
    exact ⟨good.1, good.2.trans_eq (by push_cast; rfl)⟩

/-- (Improvement), from a program that is given the string of `told` and executes the improvement procedure. -/
private theorem descends_of {τ τ' : Type} [Enc τ] [Enc τ'] {F} {told : τ} (given : τ') (coded : enc given = enc told)
    {k δ g j D c C e : ℕ} {P : Par} (mem : g ∈ Set.Ioo 0 δ) (four : 4 ≤ 2 * j) (le : 2 * j ≤ D) (numbers : P.For k δ D)
    (program : ∀ U form forms y β, Input U D g j form forms y → bitSize ((U, given, g, j), form, forms, y) ≤ β →
      let x : Scene := ⟨k, δ, g, j, D, U, P, mem, four, le, numbers⟩
      let b := (x.factor * β) ^ C
      Consults F c P.a₀ ((U, given, g, j), form, forms, y) (descentOn U P g j form forms y)
        (x.C.DescentOut (under := .of U) P y) (2 ^ k * (1 + 2 * D) ^ (δ * (δ - 1) / 2)) b b b ∧
        ∀ o, Descended x y o → bitSize o < (x.factor * β) ^ e) :
    Descends (thetaBasis k) F told c C e D P.Θ P.a₀ (weight δ g j) := by
  obtain ⟨procedure, named⟩ : ∃ p : ∀ _ _ _ _ _, Procedure _, ∀ x U form forms y,
    writtenDescent (thetaBasis k) x U P.Θ P.a₀ (weight δ g j) form forms y = p x U form forms y :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  have follows {U : LatData (EN k) (Fin δ)} {x} (codes : Codes U x) (form forms y cs)
      (input : Input U D g j (readTriple (ν := (2 * j) • ω δ g) form) cs y) (V) (sees : Sees V (.called (2 ^ k))) :
      Refines ((descentOn U P g j (readTriple (ν := (2 * j) • ω δ g) form) cs y).Shown V)
        (procedure x U.lat form forms y) fun o o' => enc o' = enc o := by
    rw [← named x U.lat form forms y]
    refine (descent_refines codes numbers sees input).bind_right ?_
    rintro _ _ (⟨rfl⟩ | ⟨rfl⟩)
    · exact ⟨[], _, ⟨rfl, fun _ => Eq.symm ∘ Option.some.inj⟩, rfl, congrArg _ (enc_writeTriple _)⟩
    · exact ⟨[], .inr (U.written _), .inr ⟨[], _, [], ⟨rfl, fun _ e => codes.written_iff.2 (Option.some.inj e).symm⟩,
        ⟨rfl, fun _ => Eq.symm ∘ Option.some.inj⟩, rfl⟩, rfl, rfl⟩
  unfold Descends
  simp -zeta only [named]
  clear named
  revert procedure
  rw [shape_eq mem.2]
  intro procedure follows w U form forms y β encoded majorized pieces ⟨i, power⟩ sum hβ
  obtain ⟨U, rfl, codes⟩ := encoded.exists_codes
  obtain ⟨-, string, rows⟩ := id codes
  let x : Scene := ⟨k, δ, g, j, D, U, P, mem, four, le, numbers⟩
  let family (α : Pset δ g j) := readTriple (ν := nuOf g (2 * j) α.1) (forms ((partitions δ g j).symm α))
  have input : Input U D g j (readTriple (ν := (2 * j) • ω δ g) form) family y := by
    refine ⟨mem, four, le, (isMajorized_iff ..).1 majorized, fun α => (isMajorized_iff ..).1 (pieces _),
      ⟨i, by simp [power]⟩, le_trans (le_of_eq ?_) sum⟩
    refine ((partitions δ g j).sum_comp _).symm.trans (Finset.sum_congr rfl fun α _ => congrArg _ ?_)
    have pos : (0 : ℝ) < (forms α).2.2 := mod_cast (pieces α).2.1
    exact (exp_half _).trans (congrArg _ (exp_log pos))
  have same : enc ((U, given, g, j), readTriple (ν := (2 * j) • ω δ g) form, family, y) =
      enc ((w, told, g, j), form, forms, y) :=
    congrArg₂ BinaryTree.cons (congrArg₂ BinaryTree.cons string (congrArg₂ BinaryTree.cons coded rfl))
      (congrArg₂ BinaryTree.cons (enc_readTriple _) (congrArg₂ BinaryTree.cons (enc_family forms) rfl))
  obtain ⟨run, short⟩ :=
    program U _ _ y β input ((congrArg (fun v : BinaryTree => v.prefixCode.length) same).trans_le hβ)
  obtain ⟨u, room, solves, brief⟩ := run.descends (x := x) input short
  have output o (good : Descended x y o) := (written_output input.pos rows o good).imp fun o' h =>
    And.intro h.1
      (And.intro ((congrArg (fun v : BinaryTree => v.prefixCode.length) h.1).trans_le (short o good).le) h.2)
  have steps : (((x.factor * β) ^ C : ℕ) : ℝ≥0∞) ≤ .ofReal ((x.factor * β : ℕ) ^ C) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact ⟨run.carriesOut same ((input.descentOn_sure numbers).mono short) (follows codes form forms y family input),
    withTwoOracles_of_solves room (exists_correct_of_le numbers.a₀.le)
      ((solves.recode same output).mono (fun _ => id) (fun _ => id) steps)
      ((brief.recode same output).mono (fun _ => id) (fun _ => id) steps)
      fun q ⟨radius, threshold, few⟩ => isDescentQuery radius threshold few⟩

/-- Theorem 22.4, from two programs that execute the improvement procedure. -/
theorem theorem_22_4_of {F F'} {C C' : ℕ → ℕ} (program : ∀ c, DescentToldBy F c (C c))
    (second : ∀ c, DescentBy F' c (C' c)) : Theorem_22_4 := by
  obtain ⟨e, short⟩ := exists_short ToDescend.poly_told
  obtain ⟨e', short'⟩ := exists_short (ToDescend.poly_given id ToDescend.data)
  refine ⟨F, F', Const.CQ, e + e', fun k δ D => Approx.thetaOf (2 ^ k) δ D, fun k => a0 (2 ^ k), weight,
    fun c => ⟨C c + C' c, forCosineFields_of fun k δ g j D g₀ g₁ four le => ?_⟩⟩
  intro allowed
  have numbers {Θ a₀ : ℚ} : allowed Θ a₀ ↔
      Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta) ∧ Near a₀ (Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4) := by
    simp [allowed, near_iff, Delta, roundingFactor, Theta0, Const.cast_Ca, sq, mul_assoc, Const.values]
  have number {Θ : ℚ} (theta : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) :=
    Const.cQ_le Nat.one_le_two_pow (by omega) (four.trans le) (le_trans (by norm_num) Const.le_CTheta) theta
  have large {Θ : ℚ} (theta : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) : 1 ≤ Θ :=
    mod_cast (log_nonneg_iff theta.pow.pos).1 (by linarith [(number theta).1])
  have up {α : Type} [Enc α] {given : α} (x : Scene) {β a b b' : ℕ} (hβ : bitSize given ≤ β) (ha : a ≤ β)
      (hb : b ≤ b') : (x.factor * a) ^ b ≤ (x.factor * β) ^ b' :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) b).trans (Nat.pow_le_pow_right
      (Nat.mul_pos x.factor_pos (((BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf given)).trans_le hβ)) hb)
  have theta : Near (Approx.thetaOf (2 ^ k) δ D : ℚ) (Delta (2 ^ k) δ D ^ Const.CTheta) :=
    Rat.cast_natCast (α := ℝ) _ ▸ Approx.near_thetaOf Nat.one_le_two_pow (by omega) (four.trans le)
  refine ⟨fun w weights => ⟨hasSmallSums g₀ g₁ four weights, fun Θ a₀ near => have ⟨theta, plane⟩ := numbers.1 near
      descentHolds g₀ g₁ four (P := ⟨Θ, a₀, theta.pow, large theta⟩) le ⟨theta, plane⟩ w⟩,
    isWeight_weight (by omega), numbers.2 ⟨theta, isA0_a0 k⟩,
    descends_of D rfl (P := ⟨_, _, theta.pow, large theta⟩) ⟨g₀, g₁⟩ four le ⟨theta, isA0_a0 k⟩
      fun U form forms y β input hβ => ?_, fun Θ a₀ near => ?_⟩
  · intro x b
    exact ⟨(program c x form forms y β ⟨rfl, rfl⟩ input hβ).of_le (up x hβ le_rfl (Nat.le_add_right ..)), fun o good =>
      (short ⟨⟨x, _, _, y, input⟩, rfl, rfl⟩ o good).trans_le (up x hβ hβ (Nat.le_add_right ..))⟩
  obtain ⟨theta, plane⟩ := numbers.1 near
  let P : Par := ⟨Θ, a₀, theta.pow, large theta⟩
  refine ⟨by simpa only [Const.CQ_eq, Nat.cast_pow, Nat.cast_ofNat] using (number theta).2,
    descends_of (told := (Θ, a₀)) P rfl (P := P) ⟨g₀, g₁⟩ four le ⟨theta, plane⟩ fun U form forms y β input hβ => ?_⟩
  intro x b
  exact ⟨(second c x form forms y β input hβ).of_le (up x hβ le_rfl (Nat.le_add_left ..)), fun o good =>
    (short' ⟨x, _, _, y, input⟩ o good).trans_le (up x hβ hβ (Nat.le_add_left ..))⟩

open scoped MatrixOrder in
/-- The hypotheses on the forms can be met: every Weyl module has a majorized form. -/
example {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (ν : Shape δ) : ∃ (x : WrittenLattice (2 ^ k) δ)
    (f : WrittenTriple (2 ^ k) ν), IsEncodingOf (thetaBasis k) x U.lat ∧ IsMajorized (thetaBasis k) U.lat f := by
  obtain ⟨x, encoded⟩ := exists_isEncodingOf U
  obtain ⟨pos, valued⟩ := (U.weyl ν).lat.denScale_spec (U.weyl ν).T
  generalize (U.weyl ν).lat.denScale (U.weyl ν).T = b at pos valued
  have scaled (v : Place (EN k)) : ((b : EN k) • (U.weyl ν).T).map v = (b : ℝ) • (U.weyl ν).T.map v :=
    Matrix.ext fun _ _ => by simp
  have majorized := NLat.isMajorized_ofForm (S := U.weylN ν) (x := b) (s := b * (U.weylN ν).rank + 1)
    ⟨(U.weyl ν).pos.isSymm.smul _, valued, fun v y _ ne => scaled v ▸
      (((U.weyl ν).pos v).smul (mod_cast pos)).dotProduct_mulVec_pos ne⟩ (fun v => (scaled v).le) (by positivity)
    (by simp)
  rw [← read_writeTriple (.ofForm ..)] at majorized
  exact ⟨x, _, encoded, (isMajorized_iff ..).2 majorized⟩

end QL.P01
