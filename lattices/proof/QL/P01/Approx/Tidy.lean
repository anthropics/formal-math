/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Cycles
import QL.P01.Boot.Params
import QL.P01.Numbers.Near
import QL.Lattice.Slope.PolygonOf
import QL.Text.Alg.Loops.Intervals
import QL.P01.Boot.Slack
import QL.P01.Shape.Dominance

/-! # The forms that the loops of the two stages pass on (Proposition D.4, Step 1 and the last item of Step 2)

`T` is a property of the forms that Lemma 17.4, the improvement procedure and the square-root steps return; together
with a bound for the logarithm of the bound it will bound the bit length. -/

public section

open Real Finset

namespace QL.Approx.Model

open Shape Boot Alg

variable {δ : ℕ} {R : Kit δ} [R.Coded] [R.Plain] {K : Consts} {N : ℕ} {η : ℚ} {α : Type} [Lattice α] [BoundedOrder α]
  {P : Setting K N δ η} {Dg : Degree α} (X : Model R P Dg) (T : ∀ ν, R.Form ν → Prop) (A₀ : ℚ) (y : ℝ)

/-- The answers of the improvement procedure that Proposition 17.9 allows, with `T`. -/
@[expose] def descTidy : AllowedAnswers R.descSig := fun q r => X.descAns q r ∧ ∀ c, r = .inl c → T _ c

/-- The answers of the square-root step that Proposition 17.9 allows, with `T`. -/
@[expose] def rootTidy : AllowedAnswers R.rootSig := fun q c => X.rootAns q c ∧ T _ c

/-- The answers of both steps that Proposition 17.9 allows, with `T`. -/
@[expose] def tidy : AllowedAnswers (R.descSig ⊞ R.rootSig) := (X.descTidy T).add (X.rootTidy T)

omit [R.Coded] [R.Plain] in
theorem tidy_le : ∀ q a, X.tidy T q a → X.ans q a
  | .inl _, _, h | .inr _, _, h => h.1

/-- A majorized form with `T` and logarithm of the bound at most `y`. -/
structure Fine {ν : Shape δ} (c : R.Form ν) : Prop where
  maj : X.Maj c
  tidy : T ν c
  le : X.lb c ≤ y

/-- An entry of a family after the second stage. -/
@[expose] def Entry {ν : Shape δ} (c : R.Form ν) : Prop := c = R.blank ν ∨ X.Fine T y c

/-- A bound for the logarithms of the bounds, if `ϖ` bounds the polygon of `U` and `A₀` the numbers `A` in (Shape
bound). -/
@[expose] noncomputable def ceiling (_ : Model R P Dg) (ϖ : ℝ) : ℝ :=
  (δ + 1) * (4 * P.D * ϖ + A₀ * (δ ^ 2 + 1) * P.D + 2 * P.c P.D + 2 * cphi N + 2 * theta0 N + 2 * P.z P.D + 3)

/-- What is asked of `T` and `y`. -/
structure Tame : Prop where
  normal : ∀ {ν} {c : R.Form ν}, X.Maj c → T ν (R.normal c)
  blank : ∀ ν, X.lb (R.blank ν) ≤ 0
  le : ∃ ϖ, 0 ≤ ϖ ∧ (∀ g ≤ δ, Dg.polygon g ≤ ϖ) ∧ X.ceiling A₀ ϖ ≤ y

/-- An entry of the table of the `𝒢_g(i)` other than a product. -/
@[expose] def Plain (C : R.Tab P.D) {ν : Shape δ} (c : R.Form ν) : Prop := c = C.get ν ∨ X.Fine T y c

/-- The product of a plain entry `𝒢_g(2i)` and `𝒞(ω_g)`. -/
@[expose] def OddProduct (O C : R.Tab P.D) {ν : Shape δ} (c : R.Form ν) : Prop :=
  ∃ g i, 0 < g ∧ g < δ ∧ 0 < i ∧ (2 * i + 1) • ω δ g = ν ∧ ∃ c' : R.Form ((2 * i) • ω δ g),
    X.Plain T y C c' ∧ c = R.product ν (⟨_, c'⟩ :: O.factors C (ω δ g))

/-- The entries of the table of the `𝒢_g(i)`. -/
@[expose] def Entries (O C G : R.Tab P.D) : Prop :=
  ∀ ν : upTo δ P.D, G ν = C ν ∨ X.Fine T y (G ν) ∨ X.OddProduct T y O C (G ν)

/-- The table `C'` of the second stage after the shapes with a_δ = 0 and more than `l` columns. -/
structure Built (O C G : R.Tab P.D) (l : ℕ) (C' : R.Tab P.D) : Prop where
  rebuilt : X.RebuiltAbove O C G C' l
  entry : ∀ μ, X.Entry T y (C' μ)

/-- The numbers `A` of the outer iterations. -/
@[expose] def Power (_ : Model R P Dg) (A : ℚ) : Prop :=
  A = η / (4 * tau δ) ∨ ∃ n, n + P.left A ≤ P.left A₀ ∧ A = (1 - 1 / (4 * tau δ)) ^ n * A₀

variable {X T A₀ y} {O C C' G : R.Tab P.D} {W : List R.Sub} {A : ℚ} {g i l : ℕ} {ν : Shape δ}

section
omit [R.Coded] [R.Plain]

theorem entries_self : X.Entries T y O C C := fun _ => .inl rfl

private theorem Entries.set (hG : X.Entries T y O C G) {c : R.Form ν}
    (hc : X.Fine T y c ∨ X.OddProduct T y O C c) : X.Entries T y O C (G.set ν c) :=
  Kit.Tab.forall_set (fun ν c => c = C ν ∨ X.Fine T y c ∨ X.OddProduct T y O C c) hG fun _ => .inr hc

/-- An entry with an even number of columns is not a product. -/
private theorem Entries.plain (hG : X.Entries T y O C G) (h0 : 0 < g) (hg : g < δ) (hi : 0 < i) (hD : 2 * i ≤ P.D) :
    X.Plain T y C (G.get ((2 * i) • ω δ g)) := by
  have ne_zero : (2 * i) • ω δ g ≠ 0 := smul_ω_ne_zero (by omega) h0 hg.le
  have cols_le : ((2 * i) • ω δ g).cols ≤ P.D := by rwa [cols_smul_ω h0 hg.le]
  rw [Plain, G.get_eq ne_zero cols_le, C.get_eq ne_zero cols_le]
  obtain old | fine | ⟨g', i', h0', hg', -, shape_eq, -⟩ := hG ⟨_, mem_upTo.2 cols_le⟩
  · exact .inl old
  · exact .inr fine
  · have parity : 2 * i = 2 * i' + 1 :=
      (smul_ω_inj h0 hg.le h0' hg'.le (by omega) shape_eq.symm).2
    omega

end

variable (P) in
/-- A bound for the logarithms of the bounds in (Shape bound) and in (16.10), if `ϖ` bounds the polygon. -/
private noncomputable def slackBound (a ϖ : ℝ) : ℝ := 2 * P.D * ϖ + a * (δ ^ 2 + 1) * P.D + 2 * P.c P.D

private theorem B_le (hK : K.Good) {p : ℕ → ℝ} {a ϖ : ℝ} (ha : 0 ≤ a) (hϖ : 0 ≤ ϖ) (hp : p g ≤ ϖ) (hi : i ≤ P.D) :
    P.B p a g i + a / 2 + P.c 1 ≤ slackBound P a ϖ := by
  have M_lt_D : P.M < P.D := by
    have := P.M_le_D
    have := P.M_pos
    omega
  have τ_pos : (0 : ℝ) < tau δ := P.tau_pos
  have A'_le : P.A' a ≤ a := mul_le_of_le_one_left ha (sub_le_self _ (by positivity))
  have tg_le : (tg δ g : ℝ) ≤ δ ^ 2 := mod_cast (tg_le_tau (g := g)).trans (le_trans (by omega) four_mul_tau_le)
  have polygon_term : 2 * i * p g ≤ 2 * P.D * ϖ := (by gcongr : _ ≤ 2 * i * ϖ).trans (by gcongr)
  have slack_term : P.A' a * tg δ g * i ≤ a * δ ^ 2 * P.D := (by gcongr : _ ≤ a * tg δ g * i).trans (by gcongr)
  have M_term : a * (P.M + 1) ≤ a * P.D := mul_le_mul_of_nonneg_left (mod_cast M_lt_D) ha
  have c_terms : P.c P.M + P.c 1 ≤ 2 * P.c P.D := by
    linarith [P.c_mono hK M_lt_D.le, P.c_mono hK (show 1 ≤ P.D by omega)]
  unfold Setting.B slackBound
  linarith [show 0 ≤ a * P.D by positivity]

/-- The number `ϖ` bounds the polygon, `e` the bound of one form, and `y` that of a normalized product. -/
@[sign] private structure Room (X : Model R P Dg) (y : ℝ) (W : List R.Sub) (A : ℚ) (ϖ e : ℝ) : Prop where
  nonneg : 0 ≤ ϖ
  p_le : ∀ g ≤ δ, X.p W g ≤ ϖ
  slack_nonneg : 0 ≤ slackBound P A ϖ
  slack_le : slackBound P A ϖ ≤ e
  root_le : 2 * P.D * ϖ + cphi N + 2 * theta0 N + 2 * P.z P.D ≤ e
  product_le : δ * e + 3 ≤ y
  le : e ≤ y

variable (hK : K.Good) (hT : X.Tame T A₀ y) (I : X.Inv O C W A) (hA : A ≤ A₀)
include hK hT I hA

omit [R.Coded] [R.Plain] in
private theorem exists_room : ∃ ϖ e, Room X y W A ϖ e := by
  obtain ⟨ϖ, nonneg, polygon_le, ceiling_le⟩ := hT.le
  have A_nonneg : (0 : ℝ) ≤ A := I.slack.nonneg
  have c_nonneg : 0 ≤ P.c P.D := P.c_nonneg hK P.D
  have cphi_nonneg : 0 ≤ cphi N := cphi_nonneg P.one_le_N
  have two_le_theta : 2 ≤ theta0 N := two_le_theta0 P.one_le_N
  have z_nonneg : 0 ≤ P.z P.D := mul_nonneg (by have := hK.Cz_pos; positivity) (log_nonneg (by simp))
  have polygon_term : 0 ≤ P.D * ϖ := by positivity
  have slack_term : (0 : ℝ) ≤ A * (δ ^ 2 + 1) * P.D := by positivity
  have slack_term_le : (A : ℝ) * (δ ^ 2 + 1) * P.D ≤ A₀ * (δ ^ 2 + 1) * P.D := by gcongr
  set e := 4 * P.D * ϖ + A₀ * (δ ^ 2 + 1) * P.D + 2 * P.c P.D + 2 * cphi N + 2 * theta0 N + 2 * P.z P.D + 3 with he
  have three_le : 3 ≤ e := by linarith
  have sum_le : δ * e + e ≤ y := (add_one_mul _ _).ge.trans ceiling_le
  have product_nonneg : 0 ≤ δ * e := by positivity
  refine ⟨ϖ, e, nonneg, fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Dg.polygonOf_le_polygon I.bot I.top (hg.trans X.rk_top.ge)).trans (polygon_le g hg)
  all_goals linarith [show slackBound P A ϖ = 2 * P.D * ϖ + A * (δ ^ 2 + 1) * P.D + 2 * P.c P.D from rfl]

section Round

variable (h0 : 0 < g) (hg : g < δ) (hM : P.M ≤ 2 * i) (hD : 2 * (i + 1) ≤ P.D) (h : X.Reached W A G g (2 * i))
include h0 hg hM hD h

omit [R.Coded] [R.Plain] in
theorem Reached.answer_tidy {r} (hr : X.descTidy T (O.descIn C (O.fillOdd C G g i) W A g i) r) :
    r.elim (X.Fine T y) (X.NewTerm W) := by
  have answer := hr.1 ((h.fillOdd I.toStageIn h0 hg hM hD).descIn hK I.toStageIn h0 hg hM hD).ok
  rcases r with c | Y
  · obtain ⟨ϖ, e, room⟩ := exists_room hK hT I hA
    refine ⟨answer.1, hr.2 c rfl, ?_⟩
    calc X.lb c ≤ P.B (X.p W) A g (2 * (i + 1)) := Setting.le_B_of_near (I.near hg _) answer.2
      _ ≤ slackBound P A ϖ := by
          linarith [B_le hK I.slack.nonneg room.nonneg (room.p_le g hg.le) hD, P.c_nonneg hK 1, I.slack.nonneg]
      _ ≤ y := room.slack_le.trans room.le
  · exact newTerm hK I.toStageIn h0 hg hM hD answer.1 answer.2

theorem Reached.step_tidy (hG : X.Entries T y O C G) :
    Sure (X.descTidy T) (ascentStep O C (R.polygon W) A g i G)
      (Sum.elim (fun G' => X.Reached W A G' g (2 * (i + 1)) ∧ X.Entries T y O C G') (X.NewTerm W)) := by
  have pos : 0 < i := by have := P.M_pos; omega
  have odd : X.Entries T y O C (O.fillOdd C G g i) :=
    hG.set (.inr ⟨g, i, h0, hg, pos, rfl, _, hG.plain h0 hg pos (by omega), by
      rw [Kit.Tab.factor, ite_eq_right (smul_ω_ne_zero (by omega) h0 hg.le), List.singleton_append]⟩)
  intro r out
  have reached := (h.step hK I.toStageIn h0 hg hM hD).sure r (out.mono fun _ _ => And.left)
  simp only [ascentStep, bind_eq, out_bind, (plain_ascentData ..).out, exists_eq_left] at out
  obtain ⟨c | Y, answer, rfl⟩ := out
  · exact ⟨reached, odd.set (.inl (h.answer_tidy hK hT I hA h0 hg hM hD answer))⟩
  · exact reached

end Round

theorem Reached.row_tidy (h0 : 0 < g) (hg : g < δ) (h : X.Reached W A G g P.M) (hG : X.Entries T y O C G) :
    Sure (X.descTidy T)
      (forEachUntil (List.range' (P.M / 2) (P.D / 2 - P.M / 2)) G (ascentStep O C (R.polygon W) A g))
      (Sum.elim (fun G' => X.Reached W A G' (g + 1) P.M ∧ X.Entries T y O C G') (X.NewTerm W)) :=
  (h.row_of_step hK hG fun _ _ hM hD h hG => .of_sure (h.step_tidy hK hT I hA h0 hg hM hD hG)).sure

theorem entry_top (hG : X.Forms W A G) (ν) : X.Entry T y (G.top ν) := by
  unfold Kit.Tab.top
  split_ifs with h
  swap
  · exact .inl rfl
  have cols_le : ν.1.cols ≤ P.D := mem_upTo.1 ν.2
  obtain ⟨maj, lb_eq⟩ := rows_spec hG h.1 cols_le
  obtain ⟨ϖ, e, room⟩ := exists_room hK hT I hA
  have e_nonneg : 0 ≤ e := room.slack_nonneg.trans room.slack_le
  have factor_le (g) (mem : g ∈ {g ∈ Icc 1 δ | 0 < ν.1.mult g}) : X.γ G g (ν.1.mult g) ≤ e := by
    obtain ⟨⟨one_le, le⟩, pos⟩ := (mem_filter.1 mem).imp_left mem_Icc.1
    have mult_le : ν.1.mult g ≤ P.D := (ν.1.mult_le_cols g).trans cols_le
    calc X.γ G g (ν.1.mult g) ≤ P.B (X.p W) A g (ν.1.mult g) + A / 2 + P.c 1 :=
          (hG g one_le (le.lt_of_ne fun e => pos.ne' (e ▸ h.1)) _ pos mult_le).bound.all
      _ ≤ slackBound P A ϖ := B_le hK I.slack.nonneg room.nonneg (room.p_le g le) mult_le
      _ ≤ e := room.slack_le
  refine .inr ⟨(X.normal maj).1, hT.normal maj, (X.normal maj).2.trans ?_⟩
  rw [lb_eq]
  calc ∑ g ∈ Icc 1 δ with 0 < ν.1.mult g, X.γ G g (ν.1.mult g) + 3
      ≤ #{g ∈ Icc 1 δ | 0 < ν.1.mult g} * e + 3 := by simpa using sum_le_card_nsmul _ _ _ factor_le
    _ ≤ δ * e + 3 := by
        gcongr
        exact (card_filter_le _ _).trans (by simp)
    _ ≤ y := room.product_le

theorem built_top (hG : X.Forms W A G) : X.Built T y O C G (P.D / 2) G.top :=
  ⟨rebuiltAbove_top hG, entry_top hK hT I hA hG⟩

omit [R.Coded] [R.Plain] in
/-- The given forms `𝒞'(λ)` are bounded by (16.6), the given forms `𝒞(λ)` by (16.7). -/
theorem Built.answer (built : X.Built T y O C G ν.cols C') (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) {c}
    (hc : X.rootTidy T (O.rootIn C C' ν) c) : X.Fine T y c := by
  obtain ⟨h, hC⟩ := built
  obtain ⟨maj, -, bound⟩ := hc.1 (rootOk I.toStageIn h0 hD h)
  obtain ⟨ϖ, e, room⟩ := exists_room hK hT I hA
  have A_nonneg := I.slack.nonneg
  have polygon_term : 0 ≤ P.D * ϖ := by positivity
  have new_le (μ : Shape δ) (hμ : μ.cols ≤ P.D) (lt : ν.cols < μ.reduced.cols) :
      X.H O C' μ ≤ y + 2 * P.D * ϖ + cphi N := by
    have cols_le := μ.cols_reduced_le.trans hμ
    have reduced_le : X.H O C' μ.reduced ≤ y := by
      rw [H_of_isReduced μ.isReduced_reduced, C'.get_eq (cols_pos.1 (by omega)) cols_le]
      obtain blank | fine := hC ⟨μ.reduced, _⟩
      exacts [blank ▸ (hT.blank _).trans (room.slack_nonneg.trans (room.slack_le.trans room.le)), fine.le]
    rcases (μ.mult δ).eq_zero_or_pos with zero | pos
    · rw [IsReduced.reduced_eq zero] at reduced_le
      linarith [cphi_nonneg P.one_le_N]
    · have deg_le : μ.mult δ * Dg.deg ⊤ ≤ P.D * ϖ :=
        calc μ.mult δ * Dg.deg ⊤ ≤ μ.mult δ * ϖ := by
              gcongr
              exact p_top I.bot I.top ▸ room.p_le δ le_rfl
          _ ≤ P.D * ϖ := by
              gcongr
              exact (μ.mult_le_cols δ).trans hμ
      linarith [(factors_spec I.ones hμ fun _ => (h _ μ.isReduced_reduced lt cols_le).maj).2 pos]
  have old_le (μ : Shape δ) (hμ : μ.cols ≤ P.D) : X.H O C μ ≤ slackBound P A ϖ + cphi N := by
    have eval_le : μ.eval (X.p W) ≤ P.D * ϖ := by
      refine (eval_le_eval room.p_le μ).trans ?_
      rw [eval_eq, ← sum_mul, ← Nat.cast_sum, ← cols_eq_sum_mult]
      gcongr
    have tau_le : (4 * tau δ : ℝ) ≤ δ ^ 2 := mod_cast four_mul_tau_le
    have f_le : μ.f ≤ (δ ^ 2 + 1) * P.D := μ.f_le.trans (by gcongr; linarith [P.tau_pos])
    calc X.H O C μ ≤ 2 * μ.eval (X.p W) + A * μ.f + P.c μ.cols + cphi N :=
          I.slack.plus_excess hK I.rankOne hμ
      _ ≤ 2 * (P.D * ϖ) + A * ((δ ^ 2 + 1) * P.D) + P.c P.D + cphi N := by
          gcongr
          exact P.c_mono hK hμ
      _ ≤ slackBound P A ϖ + cphi N := by
          unfold slackBound
          linarith [P.c_nonneg hK P.D]
  have given_le (a) : X.lb ((O.rootIn C C' ν).2 a) ≤ y + 2 * P.D * ϖ + cphi N := by
    rw [(rootIn_spec I.toStageIn h0 hD h a).2]
    split_ifs with lt
    · exact new_le _ (X.lam_cols_le h0 hD a) lt
    · exact (old_le _ (X.lam_cols_le h0 hD a)).trans (by linarith [room.slack_le.trans room.le])
  have z_le : P.z ν.cols ≤ P.z P.D := by
    unfold Setting.z zErr
    gcongr
    omega
  refine ⟨maj, hc.2, ?_⟩
  calc X.lb c ≤ (y + 2 * P.D * ϖ + cphi N) / 2 + theta0 N + P.z ν.cols := bound _ given_le
    _ ≤ y := by linarith [room.root_le, room.le]

theorem Built.step (h : X.Built T y O C G ν.cols C') (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) :
    Sure (X.rootTidy T) (rootStep O C ν C') (X.Built T y O C G ν.cols) :=
  .step_bind <| (plain_rootIn ..).sure_bind <| .bind (fun _ answer => answer) fun c hc => .pure ⟨h.rebuilt.set le_rfl c,
    Kit.Tab.forall_set (fun _ => X.Entry T y) h.entry fun _ => .inr (h.answer hK hT I hA h0 hD hc)⟩

theorem Built.row (h : X.Built T y O C G (l + 1) C') (hl : 2 * (l + 1) ≤ P.D) :
    Sure (X.rootTidy T) (rootRow O C (l + 1) C') (X.Built T y O C G l) := fun C'' out => by
  have entries : X.Built T y O C G (l + 1) C'' :=
    Sure.forEach (fun _ => X.Built T y O C G (l + 1)) h (fun _ ν _ _ e built => by
      obtain ⟨-, cols⟩ := of_filter_eq e
      rw [← cols] at built hl ⊢
      exact built.step hK hT I hA (cols_pos.1 (by omega)) hl) _ out
  exact ⟨(rebuilt_row I.toStageIn l.succ_pos hl h.rebuilt).sure C'' (out.mono fun _ _ => And.left), entries.entry⟩

theorem secondStage_tidy (hG : X.Forms W A G) :
    Sure (X.rootTidy T) (secondStage O C G) fun C' => ∀ μ, X.Entry T y (C' μ) :=
  (topRows_sure G (X.mem_shapes _)).bind fun _ e => e ▸ (Sure.forDown (X.Built T y O C G) (built_top hK hT I hA hG)
    fun _ lt _ h => h.row hK hT I hA (by omega)).mono fun _ h => h.entry

omit I hA in
/-- The states at the beginning of the outer iterations. -/
theorem Inv.reach_tidy (I : X.Inv O C W A₀) {s} (h : Reach (X.tidy T) (outerRound P.M η O) (W, A₀, C) s) :
    X.Inv O s.2.2 s.1 s.2.1 ∧ s.2.1 ≤ A₀ ∧ X.Power A₀ s.2.1 ∧ (s.2.2 = C ∨ ∀ μ, X.Entry T y (s.2.2 μ)) := by
  refine h.inv (I := fun s => X.Inv O s.2.2 s.1 s.2.1 ∧ s.2.1 ≤ A₀ ∧ X.Power A₀ s.2.1 ∧
    (s.2.2 = C ∨ ∀ μ, X.Entry T y (s.2.2 μ))) ⟨I, le_rfl, .inr ⟨0, by simp⟩, .inl rfl⟩ ?_
  rintro ⟨W, A, C⟩ s ⟨I, hA, power, -⟩ out
  obtain ⟨I', -, lt, fewer⟩ := (I.outerRound_abides hK).sure (.inl s) (out.mono (X.tidy_le T))
  refine ⟨I', lt.le.trans hA, ?_⟩
  simp only [outerRound, bind_eq, out_bind, out_step, exists_eq_left, out_ite, decide_eq_true_eq] at out
  split_ifs at out with test
  · obtain ⟨r, first, C', second, ⟨⟩⟩ := out
    obtain ⟨I₁, forms⟩ := (I.stages_abides hK).sure r ((out_inl.1 first).mono fun _ _ => And.left)
    obtain ⟨n, count, A_eq⟩ := power.resolve_left test.ne'
    refine ⟨(max_choice _ _).imp_right fun e =>
      ⟨n + 1, by dsimp only at *; omega, e.trans (by rw [show A = _ from A_eq]; ring)⟩, ?_⟩
    exact .inr (secondStage_tidy hK hT I₁ hA forms C' (out_inr.1 second))
  · cases out

omit I hA in
/-- The state at the end, if there is an outer iteration at all. -/
theorem Inv.cycles_tidy (I : X.Inv O C W A₀) (start : P.Astar < A₀) : Sure (X.tidy T) (cycles P.M η O C W A₀) fun r =>
    (∃ A, X.Inv O r.2 r.1 A) ∧ ∀ μ, X.Entry T y (r.2 μ) := by
  rintro r ⟨s, reach, last⟩
  simp only [outerRound, bind_eq, out_bind, out_step, exists_eq_left, out_ite, decide_eq_true_eq] at last
  split_ifs at last with test
  · obtain ⟨_, -, _, -, ⟨⟩⟩ := last
  obtain ⟨⟩ := last
  refine ⟨⟨_, (I.reach_tidy hK hT reach).1⟩, ?_⟩
  obtain rfl | ⟨⟨W, A, C⟩, before, out⟩ := reach.cases_tail
  · exact (test (by rw [← cast_astar] at start; exact_mod_cast start)).elim
  obtain ⟨I', hA, -⟩ := I.reach_tidy hK hT before
  simp only [outerRound, bind_eq, out_bind, out_step, exists_eq_left, out_ite, decide_eq_true_eq] at out
  split_ifs at out
  · obtain ⟨r, first, C', second, ⟨⟩⟩ := out
    obtain ⟨I₁, forms⟩ := (I'.stages_abides hK).sure r ((out_inl.1 first).mono fun _ _ => And.left)
    exact secondStage_tidy hK hT I₁ hA forms C' (out_inr.1 second)
  · cases out

end QL.Approx.Model
