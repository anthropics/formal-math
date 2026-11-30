/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Numbers
public import QL.P01.Descent.Step
import QL.P01.Descent.Rule
import QL.P01.Maps.Root
import QL.P01.Boot.Params
import QL.P01.Weyl.Dim
import QL.P01.RankTwoOracle.Basic
import QL.Text.Alg.Ask.Sampling
import QL.Comb.List.Split

/-! # The algorithm Approx with a rank-two oracle (Construction 17.15, Theorem 17.16) -/

public section

open scoped ENNReal

namespace QL.Approx

open Shape Boot Real Alg

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {k δ : ℕ} (U : LatData (EN k) (Fin δ))
variable (η : ℚ)

/-- The bound N (2D + 1)^{δ(δ-1)/2} for the dimensions of the sampling instances (Proposition D.4). -/
@[expose] noncomputable def dimOf (k δ : ℕ) (η : ℚ) : ℕ := 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ (δ * (δ - 1) / 2)

variable {η} (h : ParOk (2 ^ k, δ, η))

/-- The meaning of the data for the input (U, η). -/
noncomputable abbrev modelOf : Model (kitOf U η) (setting h) U.lat.degree :=
  model U (setting h) (fun g j α => Square.epsNear δ g (2 * j) α)
    (fun _ _ hj => Square.isEps_epsNear h.two_le (by omega)) (near_sumOf U _ _)

include h in
theorem par_for : (par k δ η).For k δ (DOf (2 ^ k) δ η) :=
  ⟨Rat.cast_natCast (α := ℝ) _ ▸ near_thetaOf h.one_le h.two_le (four_le_DOf h), RankTwo.near_a0 h.one_le⟩

variable {U h} in
theorem input {q} (hq : (modelOf U h).DescOk q) :
    Descent.Input U (DOf (2 ^ k) δ η) q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 :=
  ⟨⟨hq.pos, hq.lt⟩, hq.four_le, hq.le, hq.maj, hq.pieces, hq.pow, hq.hyp⟩

theorem descentCall_sure (q) : Sure ⊤ (descentCall U η q) ((modelOf U h).descAns q) := by
  rintro (c | Y) out hq
  · obtain ⟨maj, -, log_le⟩ := (input hq).descentOn_sure (par_for h) _ out
    exact ⟨maj, log_le⟩
  · exact (input hq).descentOn_sure (par_for h) _ out

theorem descentCall_asks {q} (hq : (modelOf U h).DescOk q) :
    Asks ⊤ (descentCall U η q) ((par k δ η).Calls k (dimOf k δ η)) := by
  rw [dimOf, add_comm]
  exact (input hq).descentOn_asks (par_for h)

variable {U h} in
/-- The form for `α` in a square-root step is a majorized form on `L_λ(α)`. -/
theorem rootInput {q} (hq : (modelOf U h).RootOk q) (α : Path q.1 q.1) :
    (U.weylN α.shape).IsMajorized (q.2 ⟨α.shape, shape_mem_rootShapes α⟩) :=
  have ⟨_, _, maj⟩ := hq
  maj ⟨α.shape, shape_mem_rootShapes α⟩

theorem rootCall_sure (q) : Sure ⊤ (rootCall U η q) ((modelOf U h).rootAns q) := by
  intro c out hq
  have isRoot := Square.root_sure (rootInput hq) h.two_le hq.1 c out
  obtain ⟨Ω, hΩ⟩ := Finite.exists_le fun α : Path q.1 q.1 => (q.2 ⟨α.shape, shape_mem_rootShapes α⟩).logBound
  obtain ⟨majorized, G_eq, lower, upper, -⟩ := isRoot Ω hΩ
  exact ⟨majorized, ⟨G_eq, lower, upper⟩, fun Ω' hΩ' =>
    (isRoot Ω' fun α => hΩ' ⟨α.shape, shape_mem_rootShapes α⟩).log_le⟩

theorem rootCall_asks {q} (hq : (modelOf U h).RootOk q) : Asks ⊤ (rootCall U η q) (OnInstance (dimOf k δ η)) := by
  refine (Square.root_asks (rootInput hq)).mono (OnInstance.mono ?_)
  obtain ⟨-, cols_le : 2 * q.1.cols ≤ DOf (2 ^ k) δ η, -⟩ := hq
  have base_le : 1 + 2 * q.1.cols ≤ 2 * DOf (2 ^ k) δ η + 1 := by omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base_le _)

theorem calls_sure : ∀ q, Sure ⊤ (calls U η q) ((modelOf U h).ans q)
  | .inl q => Sure.tick_bind (descentCall_sure U h q)
  | .inr q => Sure.tick_bind (.inl (rootCall_sure U h q))

theorem ones_sure : Sure ⊤ (ones U η (DOf (2 ^ k) δ η)) (modelOf U h).Ones := by
  have hδ : 0 < δ := two_pos.trans_le h.two_le
  let filled (n : ℕ) (O : (kitOf U η).Tab (DOf (2 ^ k) δ η)) := ∀ l, 1 ≤ l → l < n →
    (modelOf U h).Maj (O.get (l • ω δ δ)) ∧
      (modelOf U h).lb (O.get (l • ω δ δ)) ≤ 2 * l * U.lat.degree.deg ⊤ + cphi (2 ^ k)
  refine (Sure.forRange' filled (fun l _ _ => by omega) fun n n_pos n_lt O hO => ?_).mono
    fun O hO l l_pos (l_le : l ≤ DOf (2 ^ k) δ η) => hO l l_pos (by omega)
  refine (Weyl.plain_latText U).sure_bind <| (U.rule_one n).bind fun c hc => .pure fun l l_pos l_lt => ?_
  rcases (Nat.le_of_lt_succ l_lt).eq_or_lt with rfl | lt
  · have cols_le : (l • ω δ δ).cols ≤ DOf (2 ^ k) δ η := by
      rw [cols_smul_ω hδ le_rfl]
      omega
    rwa [O.get_set_self c (smul_ω_ne_zero l_pos hδ le_rfl) cols_le]
  · rw [O.get_set_ne c fun e => lt.ne' (smul_ω_inj hδ le_rfl hδ le_rfl n_pos e).2]
    exact hO l l_pos lt

theorem ones_asks (D : ℕ) : Asks ⊤ (ones U η D) (OnInstance (2 ^ k)) :=
  .forEach_of_forall fun _ _ =>
    (Weyl.plain_latText U).asks_bind ((LatData.rankOne_onInstance _).bind fun _ _ => .pure)

omit [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] in
theorem dimV_le_of_cols_le {ν : Shape δ} {D : ℕ} (hν : ν.cols ≤ D) : dimV ν ≤ (1 + D) ^ (δ * (δ - 1) / 2) :=
  (dimV_le ν).trans (by gcongr)

/-- The state at the beginning of the first outer iteration (Theorem 17.16, Step 1). -/
theorem inv_approx {O} (hO : (modelOf U h).Ones O) :
    (modelOf U h).Inv O (initTab U _ (U.lat.denScale U.T) (boundOf U (startOf U (U.lat.denScale U.T)))) (ends U)
      (startOf U (U.lat.denScale U.T)) ∧ (setting h).Astar < startOf U (U.lat.denScale U.T) :=
  inv_start hO (U.lat.denScale_spec U.T).1 (U.lat.denScale_spec U.T).2 (near_startOf U _) (near_boundOf U _)

include h

/-- The calls and the outputs of the algorithm of Theorem 17.16, in one walk through its text. -/
private theorem approx_abides :
    Abides ⊤ ((par k δ η).Calls k (dimOf k δ η)) (approx U η) fun o => Part3.Approximates Const.CR U η o ∧
      log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2 := by
  have degree_le : 2 ^ k ≤ dimOf k δ η := Nat.le_mul_of_pos_right _ (by positivity)
  refine .step_bind ((Test.plain_scale ..).abides_bind ((plain_slackText ..).abides_bind ?_))
  have ones := Abides.mk (ones_sure U h) ((ones_asks U _).mono (OnInstance.mono degree_le))
  refine .bind (.inl ones) fun O hO => (plain_initText ..).abides_bind ?_
  obtain ⟨start, Astar_lt⟩ := inv_approx U h hO
  have cycles := Abides.mk (start.cycles_sure Const.boot_good Astar_lt) (start.cycles_asks Const.boot_good)
  refine .bind (cycles.subst ?_) ?_
  · rintro (q | q) hq
    · exact .tick_bind ⟨descentCall_sure U h q, descentCall_asks U h hq.1⟩
    · exact .tick_bind (.inl ⟨rootCall_sure U h q, rootCall_asks U h hq⟩)
  · rintro ⟨W, C⟩ ⟨final, roots⟩
    have outputs := And.intro (approximates final roots) (log_scale_le final)
    exact .step outputs

/-- Theorem 17.16, first sentence: for every sampling oracle and every rank-two oracle, the outputs are as described in
(a) to (c) of Theorem 14.1 and satisfy (17.5). -/
theorem approx_sure : Sure ⊤ (approx U η) fun o => Part3.Approximates Const.CR U η o ∧
    log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2 :=
  (approx_abides U h).sure

/-- Proposition D.4 (b), the dimensions of the sampling instances, for every oracle; and the inputs of the rank-two
oracle are as in Theorem 22.4. -/
theorem approx_asks : Asks ⊤ (approx U η) ((par k δ η).Calls k (dimOf k δ η)) := (approx_abides U h).asks

/-- The improvement procedure on an input as in Proposition 17.9: Ω_in - Ω_sum is bounded by Proposition 17.14, and r
bounds the rank of L_{m,g}. -/
theorem descIn_bounds {D r g j : ℕ} {A : ℚ} (hD : D = DOf (2 ^ k) δ η) (hr : r = (1 + D) ^ (δ * (δ - 1) / 2))
    (hA : (0 : ℝ) ≤ A) {c cs x} (hq : (modelOf U h).DescIn A ⟨⟨g, j⟩, c, cs, x⟩) :
    ∃ valid : Descent.Input U D g j c cs x, dimV ((2 * j) • ω δ g) ≤ r ∧
      Fintype.card (Square.AlphaEven valid.mem (2 * j)) ≤ (D + 1) ^ δ ∧
      Descent.numRounds (par k δ η).Θ (dimV ((2 * j) • ω δ g)) ≤ Descent.numRounds (par k δ η).Θ r + 2 ∧
      2 + max 0 (c.logBound - log x) ≤ 4 + A + (setting h).c 2 + (setting h).cQ := by
  subst hD
  obtain ⟨ok, gap : c.logBound - log x ≤ _⟩ := hq
  have valid : Descent.Input U (DOf (2 ^ k) δ η) g j c cs x := input ok
  have dim_le : dimV ((2 * j) • ω δ g) ≤ r :=
    hr ▸ dimV_le_of_cols_le ((cols_smul_ω valid.mem.1 valid.mem.2.le _).trans_le valid.le)
  have card_le : Fintype.card (Square.AlphaEven valid.mem (2 * j)) ≤ (DOf (2 ^ k) δ η + 1) ^ δ :=
    calc _ ≤ Fintype.card (Square.Alpha valid.mem (2 * j)) := Fintype.card_subtype_le _
      _ ≤ (Shape.list δ (2 * j)).length := (Enumeration.card_eq _).ge.trans (List.length_filterMap_le _ _)
      _ ≤ (2 * j + 1) ^ δ := length_list_le δ _
      _ ≤ _ := Nat.pow_le_pow_left (Nat.succ_le_succ valid.le) _
  have rounds_le := Descent.numRounds_le (one_le_mul_of_one_le_of_one_le (par k δ η).one_le
    (Nat.one_le_cast.2 (dimV_pos ((2 * j) • ω δ g)))) (zero_le_one.trans (par k δ η).one_le) dim_le
  have steps_le : 2 + max 0 (c.logBound - log x) ≤ 4 + A + (setting h).c 2 + (setting h).cQ := by
    have c_nonneg := (setting h).c_nonneg Const.boot_good 2
    have cQ_nonneg := (setting h).cQ_nonneg
    linarith [max_le (by positivity) gap]
  exact ⟨valid, dim_le, card_le, rounds_le, steps_le⟩

/-- One bound for the expected numbers of events of the improvement procedure and of the square-root steps. -/
theorem calls_events {D r : ℕ} {A : ℚ} (hD : D = DOf (2 ^ k) δ η) (hr : r = (1 + D) ^ (δ * (δ - 1) / 2))
    (hA : (0 : ℝ) ≤ A) {T} (hT : T = ENNReal.ofReal (4 + A + (setting h).c 2 + (setting h).cQ) *
      ((6 + 3 * (Descent.numRounds (par k δ η).Θ r + 2 : ℕ) + 3 * (D + 1) ^ δ + 32 * r) * 2)) :
    (∀ q, (modelOf U h).DescIn A q → (descentCall U η q).events (gaussTwo (par k δ η).a₀) ≤ T) ∧
      (∀ q, (modelOf U h).RootOk q → (rootCall U η q).events gauss ≤ T) ∧
      ∀ q, Sum.elim ((modelOf U h).DescIn A) (modelOf U h).RootOk q →
        (calls U η q).events (gaussTwo (par k δ η).a₀) ≤ 1 + T := by
  have descent (q) (hq : (modelOf U h).DescIn A q) : (descentCall U η q).events (gaussTwo (par k δ η).a₀) ≤ T := by
    obtain ⟨valid, dim_le, card_le, rounds_le, steps_le⟩ := descIn_bounds U h hD hr hA hq
    subst hD
    refine (valid.descentOn_wp (par_for h) (y := 1) fun _ => le_rfl).trans ?_
    rw [one_add_one_eq_two, hT]
    gcongr
    exact_mod_cast card_le
  have root (q) (hq : (modelOf U h).RootOk q) : (rootCall U η q).events gauss ≤ T := by
    have given := rootInput hq
    obtain ⟨-, cols_le : 2 * q.1.cols ≤ DOf (2 ^ k) δ η, -⟩ := hq
    have dim_le : dimV q.1 ≤ r := hr ▸ dimV_le_of_cols_le (by omega)
    have one_le : 1 ≤ ENNReal.ofReal (4 + A + (setting h).c 2 + (setting h).cQ) :=
      ENNReal.one_le_ofReal.2 (by linarith [(setting h).c_nonneg Const.boot_good 2, (setting h).cQ_nonneg])
    calc (rootCall U η q).events gauss ≤ 1 + dimV q.1 * 5 := Square.root_events given
      _ ≤ 1 * ((6 + 0 + 0 + 32 * r) * 1) := by
          rw [add_zero, add_zero, mul_one, one_mul, mul_comm]
          gcongr <;> norm_num
      _ ≤ T := by
          rw [hT]
          gcongr <;> norm_num
  refine ⟨descent, root, ?_⟩
  rintro (q | q) hq
  · exact wp_tick_le.trans (add_le_add_right (descent q hq) _)
  · exact wp_tick_le.trans (add_le_add_right ((wp_inl_gaussTwo ..).trans_le (root q hq)) _)

omit h in
/-- The expected number of events of the forms (Rank one) in part 1 of Construction 17.15. -/
theorem ones_events {D R : ℕ} (hR : ∀ l, 1 ≤ l → l ≤ D → (U.weyl (l • ω δ δ)).seedRounds ≤ R) :
    (ones U η D).events gauss ≤ 1 + D * (2 + R + 7 * k) := by
  have step (u l v O) (e : List.range' 1 D = u ++ l :: v) (_ : True) :
      Spends ⊤ ⊤ gauss 1 (1 : ℝ≥0∞) (oneStep U η (D := D) l O) (R + (1 + 7 * k)) ⊤ := by
    have := List.range'_eq_append_cons e
    exact (Weyl.plain_latText U).spends_bind <| (Spends.of_cost ((LatData.rankOne_events _).trans
      (add_le_add_left (Nat.cast_le.2 (hR l (by omega) (by omega))) _))).map fun _ _ => trivial
  exact (Spends.forEach (N := (D : ℝ≥0∞)) ⊤ trivial step (by simp)).cost.trans_eq (by simp; ring)

omit h [Pow2Rule.Sound] in
/-- A count for Approx is a count for its part 2. -/
private theorem counts_cycles {O m n} (out : Out (S := Two (EN k)) ⊤ (ones U η (DOf (2 ^ k) δ η)).inl O)
    (counts : (approx U η).Counts ⊤ (stagesAt, m) n 0) :
    let D := DOf (2 ^ k) δ η; let b := U.lat.denScale U.T; let A := startOf U b; let C := initTab U D b (boundOf U A)
    ((cycles (MOf (2 ^ k) δ η) η O C (ends U) A).subst (calls U η)).Counts ⊤ (stagesInCycles, m) n 0 :=
  counts.part (p := [.rest, .rest, .rest, .rest, .rest, .first]) <|
    part_step.2 ⟨_, ((Test.plain_scale ..).out ..).2 rfl, _, ((plain_slackText ..).out ..).2 rfl, O, out, _,
      ((plain_initText ..).out ..).2 rfl, rfl⟩

/-- The expected number of events of Approx, for Gaussian sampling oracles and correct rank-two oracles, from the
numbers of iterations; r bounds the ranks of the L_ν with at most D columns, and R the rounds of the LLL algorithm in
(Rank one). -/
theorem approx_events {D r R n n' : ℕ} {A : ℚ} (hD : D = DOf (2 ^ k) δ η) (hr : r = (1 + D) ^ (δ * (δ - 1) / 2))
    (hA : A = startOf U (U.lat.denScale U.T)) (hR : ∀ l, 1 ≤ l → l ≤ D → (U.weyl (l • ω δ δ)).seedRounds ≤ R)
    (enter : (approx U η).Counts ⊤ (stagesAt, .enter) n 0)
    (again : (approx U η).Counts ⊤ (stagesAt, .again) n' 0) :
    (approx U η).events (gaussTwo (par k δ η).a₀) ≤ 1 + D * (2 + R + 7 * k) +
      (n + 1) * ((n' + 1) * (2 + δ * (2 + D)) + 2 + D * (2 + (D + 1) ^ δ)) *
        (2 + ENNReal.ofReal (4 + A + (setting h).c 2 + (setting h).cQ) *
          ((6 + 3 * (Descent.numRounds (par k δ η).Θ r + 2 : ℕ) + 3 * (D + 1) ^ δ + 32 * r) * 2)) := by
  have A_nonneg : (0 : ℝ) ≤ A := hA ▸ (near_startOf U _).pos.le
  subst hD hA
  have good := (gaussTwo (E := EN k) (par k δ η).a₀).good_top 1
  rw [add_comm]
  refine (((Test.plain_scale U U.T).wp ..).trans ((plain_slackText U _).wp ..)).trans_le ?_
  refine (wp_le_add (t := (ones U η _).inl) (g := 0) good fun O out => ?_).trans
    (add_le_add_right ((wp_inl_gaussTwo ..).trans_le (ones_events U hR)) _)
  obtain ⟨start, -⟩ := inv_approx U h (Sure.inl (ones_sure U h) O out)
  rw [Pi.zero_apply, add_zero]
  refine ((plain_initText ..).wp ..).trans_le
    ((wp_bind_le (t := .subst (calls U η) _) (r' := 0) good ?_ fun _ _ => le_rfl).trans_eq (add_zero _))
  refine (start.cycles_wp Const.boot_good (calls_sure U h) good (calls_events U h rfl hr A_nonneg rfl).2.2
    (counts_cycles U out enter) (counts_cycles U out again)).trans ?_
  rw [← add_assoc, one_add_one_eq_two]
  gcongr
  exacts [le_rfl, le_rfl, mod_cast length_list_le δ _]

/-- Theorem 17.16: D satisfies (16.4). -/
theorem log_DOf_le : log (DOf (2 ^ k) δ η) ≤ (Const.CM + 3) * (log (2 * (2 ^ k : ℕ)) + δ ^ 2 + log (1 / η)) :=
  (setting h).log_D_le

end QL.Approx
