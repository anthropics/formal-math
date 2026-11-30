/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Rules
import QL.P01.Boot.Slack
import QL.P01.Shape.Dominance
import QL.P01.Boot.Params
import QL.Num.Logs.Basic
import QL.Text.Alg.Loops.Intervals
import QL.P01.Shape.Alpha
import QL.Lattice.Slope.PolygonOf
import QL.P01.Boot.Main
public import QL.Lattice.Slope.Canonical

/-! # The two stages (Constructions 17.12 and 17.13) and their parts of Proposition 17.14 -/

public section

open Real Finset

/-! ## The estimates in the proofs of Proposition 17.14 and Theorem 17.16 that concern numbers only -/

namespace QL.Boot.Setting

open Shape

variable {K : Consts} {N δ : ℕ} {η : ℝ} {P : Setting K N δ η} {p : ℕ → ℝ} {H : Shape δ → ℝ} {A : ℝ} {g m : ℕ}

/-- Proposition 17.14, Step 1: a form that the improvement procedure returns has a bound with logarithm at most
B_g(m). -/
theorem le_B_of_near {x Ω : ℝ} (hx : Near x (exp (P.B p A g m - P.cQ - 2))) (h : Ω ≤ log x + P.cQ) :
    Ω ≤ P.B p A g m :=
  calc Ω ≤ log x + P.cQ := h
    _ ≤ P.B p A g m - P.cQ - 2 + log 4 + P.cQ := by
        gcongr
        simpa only [log_exp] using hx.log_le
    _ ≤ P.B p A g m := by linarith [log_four_eq, log_two_lt_d9]

/-- Proposition 17.14, Step 2: the concave function u; d is the function d_U, and x the degree of W. -/
theorem exists_concave (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) (hA : P.Astar ≤ A) (hH : P.Slack p H A)
    (h0 : 0 < g) (hg : g < δ) (hM : P.M < m) (hD : m ≤ P.D) {d : ℕ → ℝ} (d0 : d 0 ≤ 0) (d1 : d δ ≤ p δ)
    (weak : ∀ g', 0 < g' → g' < δ → 2 * m * d g' ≤ H (m • ω δ g')) {x : ℝ}
    (hx : P.B p A g m - P.cQ - 2 ≤ 2 * m * x) :
    p g < x ∧ ∃ u, ConcaveUpTo δ u ∧ (∀ g' ≤ δ, d g' ≤ u g') ∧ u (g - 1) + u (g + 1) < 2 * x := by
  have m_pos : 0 < m := by omega
  have A_nonneg := hH.nonneg
  have c_nonneg := P.c_nonneg hK m
  have lt_deg : 2 * m * p g + A * (tg δ g - 1) * m + P.c m < 2 * m * x := (ascent_W hK hA hM hD).trans_le hx
  let last (g' : ℕ) : ℝ := if 0 < g' ∧ g' < δ then P.c m / (2 * m) else 0
  have last_le (g') : last g' ≤ P.c m / (2 * m) := by
    unfold last
    split_ifs
    exacts [le_rfl, by positivity]
  let u (g' : ℕ) : ℝ := p g' + A / 2 * tg δ g' + last g'
  have concave : ConcaveUpTo δ u := by
    refine (hp.add (concave_tg.const_mul (by positivity))).add fun a ha => ?_
    have middle : last (a + 1) = P.c m / (2 * m) := ite_eq_left (by omega)
    linarith [last_le a, last_le (a + 2)]
  have d_le (g') (hg' : g' ≤ δ) : d g' ≤ u g' := by
    rcases g'.eq_zero_or_pos with rfl | pos
    · simpa [u, last, hp0] using d0
    rcases hg'.eq_or_lt with rfl | lt
    · simpa [u, last] using d1
    simp only [u, last, pos, lt, and_self, ite_true]
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith [(weak g' pos lt).trans (hH.le_smul_ω pos lt m_pos hD)]
  have p_le : p (g - 1) + p (g + 1) ≤ 2 * p g := hp.pair_le (c := 1) h0 hg
  have tg_eq : (tg δ (g - 1) + tg δ (g + 1) : ℝ) = 2 * tg δ g - 2 :=
    eq_sub_of_add_eq (by exact_mod_cast tg_pair (c := 1) h0 hg)
  have display : m * (u (g - 1) + u (g + 1)) ≤ 2 * m * p g + A * (tg δ g - 1) * m + P.c m :=
    calc _ = m * (p (g - 1) + p (g + 1) + A / 2 * (tg δ (g - 1) + tg δ (g + 1)) + (last (g - 1) + last (g + 1))) := by
          ring
      _ ≤ m * (2 * p g + A / 2 * (2 * tg δ g - 2) + (P.c m / (2 * m) + P.c m / (2 * m))) := by
          rw [tg_eq]
          gcongr <;> exact last_le _
      _ = _ := by field_simp; ring
  refine ⟨?_, u, concave, d_le, lt_of_mul_lt_mul_left (a := (m : ℝ)) (by linarith) m.cast_nonneg⟩
  have tg_sub_nonneg : (0 : ℝ) ≤ tg δ g - 1 := sub_nonneg.2 (mod_cast tg_pos h0 hg)
  have slack_nonneg : 0 ≤ A * (tg δ g - 1) * m := by positivity
  exact lt_of_mul_lt_mul_left (by linarith : 2 * m * p g < 2 * m * x) (by positivity)

/-- Proposition 17.14, Step 3. -/
theorem in_sub_sum_le (hH : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) {γ : ℕ → ℝ} (hm : Even m)
    (hγ : P.GBound p A g γ m) {x : ℝ} (hx : Near x (exp (P.B p A g (m + 2) - P.cQ - 2))) :
    γ m + H (2 • ω δ g) - log x ≤ A + P.c 2 + P.cQ + 2 := by
  have two_cols : H (2 • ω δ g) ≤ 4 * p g + 2 * A * tg δ g + P.c 2 :=
    (hH.le_smul_ω h0 hg two_pos (by linarith [P.M_le_D, P.M_pos])).trans_eq (by push_cast; ring)
  have le_log : P.B p A g (m + 2) - P.cQ - 2 ≤ log x := by simpa only [log_exp] using hx.le_log
  have in_le : γ m + H (2 • ω δ g) ≤ P.B p A g (m + 2) + A + P.c 2 :=
    calc _ ≤ P.B p A g m + 4 * p g + 2 * A * tg δ g + P.c 2 := by linarith [hγ.even (.inr hm)]
      _ = P.B p A g (m + 2) + 2 * tg δ g * (A - P.A' A) + P.c 2 := by
          rw [B_add]
          push_cast; ring
      _ ≤ _ := by linarith [P.tg_mul_sub_le hH.nonneg g]
  linarith

/-- Theorem 17.16, Step 1: b^g ≤ exp(2 p(g) + A₀ t_g), as p(g) = g μ(U), t_g ≥ g and A₀ ≥ log b - 2 μ(U). -/
theorem pow_le_exp {b μ : ℝ} (pos : 0 < b) (hb : log b - 2 * μ ≤ A) (hA : 0 ≤ A) (hp : p g = g * μ) (hg : g < δ) :
    b ^ g ≤ exp (2 * p g + A * tg δ g) := by
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  calc g * log b ≤ g * (2 * μ + A) := by num
    _ = 2 * p g + A * g := by
        rw [hp]
        ring
    _ ≤ 2 * p g + A * tg δ g := by
        gcongr
        exact le_tg hg

/-- Theorem 17.16, Step 1: log(4 rk L_ν) ≤ c(ν_1). -/
theorem log_rk_le (hK : K.Good) {l r : ℕ} (hl : 1 ≤ l) (hr0 : 0 < r) (hr : r ≤ (1 + l) ^ (δ * (δ - 1) / 2)) :
    log r + log 4 ≤ P.c l := by
  have exponent : 2 * (δ * (δ - 1) / 2) ≤ δ ^ 2 :=
    (Nat.mul_div_le ..).trans ((Nat.mul_le_mul_left δ (δ.sub_le 1)).trans_eq (sq δ).symm)
  have log_le : log r ≤ δ ^ 2 / 2 * log (1 + l) := by logs
  linarith [P.log_four_le_c hK hl]

theorem Astar_mul_tau (P : Setting K N δ η) : P.Astar * tau δ = η / 4 := by
  have := P.tau_pos
  unfold Astar
  field_simp

/-- Theorem 17.16, Step 2: 1 > A_*, so that there is at least one outer iteration. -/
theorem Astar_lt_one (P : Setting K N δ η) : P.Astar < 1 := by
  rw [Astar, div_lt_one (by linarith [P.one_le_tau])]
  linarith [P.one_le_tau, P.η_le_one]

variable (P) in
/-- A bound for the number of outer iterations that remain if (Shape bound) holds for A. -/
@[expose] noncomputable def left (A : ℝ) : ℕ := if P.Astar < A then ⌊4 * tau δ * log (A / P.Astar)⌋₊ + 1 else 0

private theorem mul_log_nonneg (hA : P.Astar ≤ A) : 0 ≤ 4 * tau δ * log (A / P.Astar) :=
  mul_nonneg (by positivity) (log_nonneg ((one_le_div P.Astar_pos).2 hA))

/-- Theorem 17.16, Step 2: every outer iteration decreases the bound. -/
theorem left_lt (hA : P.Astar < A) : P.left (max P.Astar (P.Abar A)) < P.left A := by
  have one_le_tau := P.one_le_tau
  have factor_pos : 0 < 1 - 1 / (4 * tau δ : ℝ) := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have log_le : 4 * tau δ * log (1 - 1 / (4 * tau δ : ℝ)) ≤ -1 := by logs [log_le_sub_one_of_pos factor_pos]
  rw [left, left, ite_eq_left hA]
  split_ifs with h
  · have lt : P.Astar < P.Abar A := by simpa using h
    rw [max_eq_right lt.le, Nat.add_lt_add_iff_right, ← Nat.add_one_le_iff, ← Nat.floor_add_one (mul_log_nonneg lt.le)]
    refine Nat.floor_mono ?_
    rw [Abar, mul_div_assoc, log_mul factor_pos.ne' (div_pos (P.Astar_pos.trans hA) P.Astar_pos).ne']
    linarith
  · omega

/-- Theorem 17.16, Step 2: at most 1 + 4τ log(A₀/A_*) outer iterations. -/
theorem left_le (hA : P.Astar ≤ A) : P.left A ≤ 1 + 4 * tau δ * log (A / P.Astar) := by
  unfold left
  split_ifs <;> push_cast <;> linarith [Nat.floor_le (mul_log_nonneg hA)]

/-- Theorem 17.16: at most C δ² log(2β/η) outer iterations if A₀ ≤ β^C₀, with C = C₀ + 3. -/
theorem left_le_of_pow {β : ℝ} {C₀ : ℕ} (hβ : δ ≤ β) (h1 : 1 ≤ A) (hA : A ≤ β ^ C₀) :
    P.left A ≤ (C₀ + 3) * δ ^ 2 * log (2 * β / η) := by
  have Astar_le : P.Astar ≤ A := P.Astar_lt_one.le.trans h1
  have tau_le : (4 * tau δ : ℝ) ≤ δ ^ 2 := mod_cast four_mul_tau_le
  have one_le : 1 ≤ log (2 * β / η) := by logs [P.η_pos, P.η_le_one, P.two_le_δ]
  have log_le : log (A / P.Astar) ≤ (C₀ + 2) * log (2 * β / η) := by
    logs [P.η_pos, P.η_le_one, P.two_le_δ, P.tau_pos, Astar]
  calc (P.left A : ℝ) ≤ 1 + 4 * tau δ * log (A / P.Astar) := left_le Astar_le
    _ ≤ δ ^ 2 * log (2 * β / η) + δ ^ 2 * ((C₀ + 2) * log (2 * β / η)) := by
        gcongr
        · exact one_le_mul_of_one_le_of_one_le (by linarith [P.four_le_sq]) one_le
        · exact log_nonneg ((one_le_div P.Astar_pos).2 Astar_le)
    _ = _ := by ring

/-- Theorem 17.16, Step 3: the bound for s_g. -/
theorem Slack.le_mc (hK : K.Good) (hH : P.Slack p H P.Astar) (h0 : 0 < g) (hg : g < δ) :
    H (P.mc • ω δ g) ≤ 2 * P.mc * (p g + 3 / 16 * η) := by
  obtain ⟨c_le, sq_le⟩ := P.mc_bound hK
  have mc_pos : 0 < P.mc := (Nat.pow_pos (h0.trans hg)).trans_le sq_le
  calc _ ≤ 2 * P.mc * p g + P.Astar * tg δ g * P.mc + P.c P.mc :=
        hH.le_smul_ω h0 hg mc_pos (by linarith [(P.large hK).mc_le, P.M_le_D])
    _ ≤ 2 * P.mc * p g + P.Astar * tau δ * P.mc + P.c P.mc := by
        gcongr
        exact tg_le_tau
    _ ≤ 2 * P.mc * (p g + η / 8 + η / 16) := by
        rw [P.Astar_mul_tau]
        linarith
    _ = _ := by ring

/-- (17.5). -/
theorem Slack.le_one (hH : P.Slack p H P.Astar) :
    H (ω δ 1) ≤ 2 * p 1 + 1 + 4 * theta0 N + K.Cc * δ ^ 2 := by
  have tg_one : (tg δ 1 : ℝ) = δ - 1 := by rw [tg, one_mul, Nat.cast_pred (two_pos.trans_le P.two_le_δ)]
  have slack_le : P.Astar * (δ - 1) ≤ 1 :=
    calc P.Astar * (δ - 1) ≤ P.Astar * tau δ :=
          mul_le_mul_of_nonneg_left (tg_one.ge.trans (mod_cast tg_le_tau)) P.Astar_pos.le
      _ = η / 4 := P.Astar_mul_tau
      _ ≤ 1 := by linarith [P.η_le_one]
  calc H (ω δ 1) ≤ 2 * p 1 + P.Astar * (δ - 1) + P.c 1 := by
        simpa [tg_one] using hH.le_smul_ω one_pos P.two_le_δ one_pos (by linarith [P.M_le_D, P.M_pos])
    _ ≤ _ := by linarith [P.c_one]

end QL.Boot.Setting

/-! ## The first stage (Construction 17.12) and its part of Proposition 17.14 -/

namespace QL.Approx

open Shape Boot Alg

section
variable {δ : ℕ} {R : Kit δ}

theorem cols_smul_ω {g : ℕ} (h0 : 0 < g) (hg : g ≤ δ) (i : ℕ) : (i • ω δ g).cols = i := by
  rw [cols_smul, cols_ω h0 hg, mul_one]

theorem smul_ω_inj {g g' i i' : ℕ} (h0 : 0 < g) (hg : g ≤ δ) (h0' : 0 < g') (hg' : g' ≤ δ) (hi : 0 < i)
    (h : i • ω δ g = i' • ω δ g') : g = g' ∧ i = i' := by
  obtain rfl : i = i' := by rw [← cols_smul_ω h0 hg i, h, cols_smul_ω h0' hg']
  have size_eq : i * g = i * g' := by simpa [size_ω hg, size_ω hg'] using congrArg size h
  exact ⟨Nat.eq_of_mul_eq_mul_left hi size_eq, rfl⟩

namespace Model

variable {K : Consts} {N : ℕ} {η : ℝ} {α : Type} [Lattice α] [BoundedOrder α] {P : Setting K N δ η} {Dg : Degree α}
  (X : Model R P Dg) {O C G : R.Tab P.D} {W : List R.Sub} {A : ℚ} {g i m : ℕ}

/-- The hypotheses of Proposition 17.14. -/
structure StageIn (O C : R.Tab P.D) (W : List R.Sub) (A : ℚ) : Prop where
  ones : X.Ones O
  family : X.Family C
  bot : ⊥ ∈ chainOf X.sat W
  top : ⊤ ∈ chainOf X.sat W
  le : P.Astar ≤ A
  slack : P.Slack (X.p W) (X.H O C) A

/-- The logarithms γ_g(i) of the bounds of the 𝒢_g(i). -/
@[expose] noncomputable def γ (G : R.Tab P.D) (g i : ℕ) : ℝ := X.lb (G.get (i • ω δ g))

/-- 𝒢_g(i) is a majorized form whose bound has a logarithm that satisfies (16.10). -/
structure Filled (W : List R.Sub) (A : ℚ) (G : R.Tab P.D) (g i : ℕ) : Prop where
  maj : X.Maj (G.get (i • ω δ g))
  bound : P.GBound (X.p W) A g (X.γ G g) i

/-- Proposition 17.14 (ii), first assertion. -/
@[expose] def Forms (W : List R.Sub) (A : ℚ) (G : R.Tab P.D) : Prop :=
  ∀ g, 0 < g → g < δ → ∀ i, 1 ≤ i → i ≤ P.D → X.Filled W A G g i

/-- Proposition 17.14 (i). -/
structure NewTerm (W : List R.Sub) (Y : R.Sub) : Prop where
  term : Dg.IsTerm (X.sat Y)
  ne_bot : X.sat Y ≠ ⊥
  ne_top : X.sat Y ≠ ⊤
  lt : X.p W (Dg.rk (X.sat Y)) < Dg.deg (X.sat Y)

/-- The input of an execution of the improvement procedure within the first stage: the last assertion of Proposition
17.14. -/
structure DescIn (A : ℚ) (q : R.descSig.Query) : Prop where
  ok : X.DescOk q
  sub_le : X.lb q.2.1 - log q.2.2.2 ≤ A + P.c 2 + P.cQ + 2

/-- The entries that have been filled when the round for g has reached m. -/
@[expose] def Reached (W : List R.Sub) (A : ℚ) (G : R.Tab P.D) (g m : ℕ) : Prop :=
  ∀ g', 0 < g' → g' < δ → ∀ i, 1 ≤ i → i ≤ P.D → g' < g ∨ i ≤ P.M ∨ g' = g ∧ i ≤ m → X.Filled W A G g' i

variable {X}

theorem StageIn.majs (I : X.StageIn O C W A) {ν : Shape δ} (hν : ν.cols ≤ P.D) : X.Majs (O.factors C ν) :=
  I.family.majs I.ones hν

theorem StageIn.rankOne (I : X.StageIn O C W A) : P.RankOne (X.p W) (X.H O C) :=
  I.family.rankOne I.ones (p_top I.bot I.top)

theorem StageIn.near (I : X.StageIn O C W A) (hg : g < δ) (m : ℕ) :
    Near (R.sumBound W A g m) (exp (P.B (X.p W) A g m - P.cQ - 2)) := X.near W A g m I.bot I.top hg

private theorem gBound_congr {p γ γ' : ℕ → ℝ} {a : ℝ} (h : P.GBound p a g γ i) (e : γ' i = γ i) :
    P.GBound p a g γ' i :=
  ⟨fun hi => e ▸ h.even hi, e ▸ h.all⟩

theorem Reached.set (h : X.Reached W A G g m) (h0 : 0 < g) (hg : g < δ) {c : R.Form ((m + 1) • ω δ g)}
    (hc : X.Maj c) (hb : P.GBound (X.p W) A g (fun _ => X.lb c) (m + 1)) : X.Reached W A (G.set _ c) g (m + 1) := by
  intro g' h0' hg' i one_le le_D filled
  by_cases same : (m + 1) • ω δ g = i • ω δ g'
  · obtain ⟨rfl, rfl⟩ := smul_ω_inj h0 hg.le h0' hg'.le m.succ_pos same
    have entry := G.get_set_self c (smul_ω_ne_zero one_le h0 hg.le) (by rwa [cols_smul_ω h0 hg.le])
    exact ⟨entry.symm ▸ hc, gBound_congr hb (congrArg X.lb entry)⟩
  · have ne : ¬(g' = g ∧ i = m + 1) := fun ⟨e, e'⟩ => same (by rw [e, e'])
    have old : X.Filled W A G g' i := h g' h0' hg' i one_le le_D (by omega)
    have entry : (G.set _ c).get (i • ω δ g') = G.get (i • ω δ g') := G.get_set_ne c same
    exact ⟨entry.symm ▸ old.maj, gBound_congr old.bound (congrArg X.lb entry)⟩

variable (hK : K.Good)
include hK

/-- The loop over m = 2i + 2 for one g keeps the invariant, together with any property `J` of the table. -/
theorem Reached.row_of_step [R.Coded] {ans : AllowedAnswers R.descSig} {ok : R.descSig.Query → Prop}
    {J : R.Tab P.D → Prop}
    (h : X.Reached W A G g P.M) (hJ : J G)
    (step : ∀ i G, P.M ≤ 2 * i → 2 * (i + 1) ≤ P.D → X.Reached W A G g (2 * i) → J G →
      Abides ans ok (ascentStep O C (R.polygon W) A g i G)
        (Sum.elim (fun G' => X.Reached W A G' g (2 * (i + 1)) ∧ J G') (X.NewTerm W))) :
    Abides ans ok (forEachUntil (List.range' (P.M / 2) (P.D / 2 - P.M / 2)) G (ascentStep O C (R.polygon W) A g))
      (Sum.elim (fun G' => X.Reached W A G' (g + 1) P.M ∧ J G') (X.NewTerm W)) := by
  have even_M : P.M % 2 = 0 := Nat.even_iff.1 (P.even_M hK)
  have even_D : P.D % 2 = 0 := Nat.even_iff.1 P.even_D
  let inv (i : ℕ) (G : R.Tab P.D) := X.Reached W A G g (2 * i) ∧ J G
  have start : inv (P.M / 2) G := ⟨by rwa [show 2 * (P.M / 2) = P.M by omega], hJ⟩
  refine (Abides.untilRange' inv start fun i _ _ G hG => step i G (by omega) (by omega) hG.1 hG.2).imp ?_
  rintro (G' | Y) out
  · exact ⟨fun g' h0' hg' i one_le le_D filled => out.1 g' h0' hg' i one_le le_D (by omega), out.2⟩
  · exact out

variable (I : X.StageIn O C W A)
include I

/-- Step 1: the inequalities (16.10) hold for i ≤ M. -/
theorem reached_start : X.Reached W A C 1 P.M := by
  intro g h0 hg i one_le le_D filled
  have reduced : (i • ω δ g).IsReduced := (isReduced_ω hg).smul i
  exact ⟨I.family _ reduced (smul_ω_ne_zero one_le h0 hg.le) (by rwa [cols_smul_ω h0 hg.le]),
    .low hK I.slack h0 hg one_le (by omega) (H_of_isReduced reduced).ge⟩

variable [R.Coded] [R.Plain]

section Round

variable (h0 : 0 < g) (hg : g < δ) (hM : P.M ≤ 2 * i) (hD : 2 * (i + 1) ≤ P.D)
include h0 hg hM hD

section
omit [R.Coded] [R.Plain]

omit hK in
/-- Step 1: the inequalities (16.10) hold for an odd index above M if they hold for the index before it. -/
theorem Reached.fillOdd (h : X.Reached W A G g (2 * i)) : X.Reached W A (O.fillOdd C G g i) g (2 * i + 1) := by
  have last : X.Filled W A G g (2 * i) := h g h0 hg _ (by have := P.M_pos; omega) (by omega) (by omega)
  have column : X.Majs (O.factors C (ω δ g)) := I.majs (by rw [cols_ω h0 hg.le]; omega)
  obtain ⟨maj, lb_eq⟩ := X.prod (ν := (2 * i + 1) • ω δ g) (by simp [succ_nsmul])
    ((majs_factor fun _ => last.maj).append column)
  let γ' (k : ℕ) := if k = 2 * i then X.γ G g k else X.γ G g (2 * i) + X.H O C (ω δ g)
  have odd : P.GBound (X.p W) A g γ' (2 * i + 1) :=
    .odd I.slack h0 hg hM (even_two_mul i) (gBound_congr last.bound (by simp [γ'])) (by simp [γ'])
  exact h.set h0 hg maj (gBound_congr odd (by simp [γ', lb_eq, γ, ← column.lbs_factors, ← lbs_factor]))

/-- Step 1: the improvement procedure is executed on an input as in Proposition 17.9, since by Lemma 16.8 the forms
(17.4) satisfy (17.3); and Step 3. -/
theorem Reached.descIn (h : X.Reached W A G g (2 * i + 1)) : X.DescIn A (O.descIn C G W A g i) := by
  have two_le := P.two_le_M hK
  have last : X.Filled W A G g (2 * i) := h g h0 hg _ (by omega) (by omega) (by omega)
  have columns : X.Majs (O.factors C (2 • ω δ g)) := I.majs (by rw [cols_smul_ω h0 hg.le]; omega)
  obtain ⟨maj, lb_eq⟩ := X.prod (O.shape_next C G g i 2) ((majs_factor fun _ => last.maj).append columns)
  let form (a : Pset δ g (i + 1)) := R.product (nuOf g (2 * (i + 1)) a) (O.piece C G g (2 * (i + 1)) a)
  have piece (a : Pset δ g (i + 1)) : X.Maj (form a) ∧ X.lb (form a) / 2 =
      X.γ G g (2 * (i + 1) - a.1.cols) + X.H O C (lamMinus g a) / 2 + X.H O C (lamPlus g a) / 2 := by
    obtain ⟨mem, ne_zero, -⟩ := mem_Pset.1 a.2
    have cols_le := (mem_Aset.1 mem).1
    have cols_pos := cols_pos.2 ne_zero
    have row : X.Majs (G.factor ((2 * (i + 1) - a.1.cols) • ω δ g)) := majs_factor fun ne =>
      (h g h0 hg _ (Nat.pos_of_ne_zero fun zero => ne (by rw [zero, zero_smul])) (by omega) (by omega)).maj
    have minus : X.Majs (O.factors C (lamMinus g a)) := I.majs ((cols_lamMinus_le a.1).trans (cols_le.trans hD))
    have plus : X.Majs (O.factors C (lamPlus g a)) := I.majs (by rw [cols_lamPlus h0 hg mem]; omega)
    refine (X.prod (O.shape_piece ..) (((row.append row).append minus).append plus)).imp_right fun lb_eq => ?_
    simp only [form, lb_eq, List.map_append, List.sum_append, γ, ← minus.lbs_factors, ← plus.lbs_factors,
      ← lbs_factor]
    ring
  have max_hyp : ∑ a : Pset δ g (i + 1), X.w g (i + 1) a * exp (X.lb (form a) / 2) ≤
      R.sumBound W A g (2 * (i + 1)) := by
    obtain ⟨w_pos, weights⟩ := X.weights g (i + 1) h0 hg ((P.two_pow_le_M hK).trans (by omega))
    calc _ = ∑ a ∈ Pset δ g (i + 1), X.w g (i + 1) a *
          exp (X.γ G g (2 * (i + 1) - a.cols) + X.H O C (lamMinus g a) / 2 + X.H O C (lamPlus g a) / 2) := by
          rw [← sum_coe_sort (Pset δ g (i + 1))]
          exact sum_congr rfl fun a _ => by rw [(piece a).2]
      _ ≤ exp (P.B (X.p W) A g (2 * (i + 1)) - P.cQ - 2) :=
          (Setting.ascent hK (concave_p I.bot I.top) (p_zero I.bot I.top) I.rankOne I.le I.slack h0 hg (by omega) hD
            w_pos weights (by rw [γ, zero_smul, lb_get_zero]) fun k one_le lt =>
              (h g h0 hg k one_le (by omega) (by omega)).bound.all).1
      _ ≤ _ := (I.near hg _).le
  have in_eq : X.lb (O.descIn C G W A g i).2.1 = X.γ G g (2 * i) + X.H O C (2 • ω δ g) := by
    refine lb_eq.trans ?_
    simp only [List.map_append, List.sum_append, γ, ← columns.lbs_factors, ← lbs_factor]
  exact {
    ok := ⟨h0, hg, show 4 ≤ 2 * (i + 1) by omega, hD, maj, fun a => (piece a).1, (I.near hg _).pow, max_hyp⟩
    sub_le := in_eq ▸ Setting.in_sub_sum_le I.slack h0 hg (even_two_mul i) last.bound (I.near hg _) }

/-- Step 2: saturated submodules. -/
theorem newTerm {Y : R.Sub} (hr : Dg.rk (X.sat Y) = g)
    (hd : log (R.sumBound W A g (2 * (i + 1))) ≤ 2 * (2 * (i + 1) : ℕ) * Dg.deg (X.sat Y)) : X.NewTerm W Y := by
  have y_le : P.B (X.p W) A g (2 * (i + 1)) - P.cQ - 2 ≤ 2 * (2 * (i + 1) : ℕ) * Dg.deg (X.sat Y) := by
    simpa only [log_exp] using (I.near hg _).le_log.trans hd
  have dmax_zero : Dg.dmax 0 ≤ 0 := (Dg.dmax_le_polygon (Nat.zero_le _)).trans_eq Dg.polygon_zero
  have dmax_top : Dg.dmax δ ≤ X.p W δ := by
    rw [p_top I.bot I.top, ← Dg.polygon_top, X.rk_top]
    exact Dg.dmax_le_polygon X.rk_top.ge
  have weak (g') (h0' : 0 < g') (hg' : g' < δ) :
      2 * (2 * (i + 1) : ℕ) * Dg.dmax g' ≤ X.H O C ((2 * (i + 1)) • ω δ g') := by
    obtain ⟨Y', rk_eq, deg_eq⟩ := Dg.exists_deg_eq_dmax (g := g') (hg'.le.trans X.rk_top.ge)
    have reduced := (isReduced_ω hg').smul (2 * (i + 1))
    rw [H_of_isReduced reduced, ← deg_eq]
    exact X.weak h0' hg' (by omega)
      (I.family _ reduced (smul_ω_ne_zero (by omega) h0' hg'.le) (by rwa [cols_smul_ω h0' hg'.le])) rk_eq
  obtain ⟨p_lt, u, concave, dmax_le, sum_lt⟩ := Setting.exists_concave hK (concave_p I.bot I.top)
    (p_zero I.bot I.top) I.le I.slack h0 hg (by omega) hD dmax_zero dmax_top weak y_le
  obtain ⟨term, ne_bot, ne_top⟩ := Dg.isTerm_of_concave (w := X.sat Y) (by omega) (by rw [X.rk_top]; omega)
    (concave.mono X.rk_top.le) (fun g' le => dmax_le g' (le.trans X.rk_top.le)) (hr ▸ sum_lt)
  exact ⟨term, ne_bot, ne_top, hr ▸ p_lt⟩

end

theorem Reached.step (h : X.Reached W A G g (2 * i)) :
    Abides X.descAns (X.DescIn A) (ascentStep O C (R.polygon W) A g i G)
      (Sum.elim (fun G' => X.Reached W A G' g (2 * (i + 1))) (X.NewTerm W)) := by
  have odd : X.Reached W A (O.fillOdd C G g i) g (2 * i + 1) := h.fillOdd I h0 hg hM hD
  have input := odd.descIn hK I h0 hg hM hD
  refine (plain_ascentData ..).abides_bind (.bind ((Abides.call input).imp fun r answer => answer input.ok) ?_)
  rintro (c | Y) ⟨first, second⟩
  · exact .pure (odd.set h0 hg first (.of_le hK I.slack.nonneg (Setting.le_B_of_near (I.near hg _) second)))
  · exact .pure (newTerm hK I h0 hg hM hD first second)

end Round

/-- Proposition 17.14: the outputs of the first stage, and the inputs of the improvement procedure. -/
theorem firstStage_spec :
    Abides X.descAns (X.DescIn A) (firstStage P.M O C W A) (Sum.elim (X.Forms W A) (X.NewTerm W)) := by
  have two_le : 2 ≤ δ := P.two_le_δ
  let inv (g : ℕ) (G : R.Tab P.D) := X.Reached W A G g P.M
  have row (g) (lower : 1 ≤ g) (upper : g < 1 + (δ - 1)) (G) (hG : inv g G) :=
    hG.row_of_step hK (J := fun _ => True) (ok := X.DescIn A) trivial fun i G hM hD hG _ =>
      by simpa using hG.step hK I lower (by omega) hM hD
  simp only [and_true] at row
  refine (Kit.Plain.polygon ..).abides_bind ((Abides.untilRange' inv (reached_start hK I) row).imp ?_)
  rintro (G | Y) out
  · exact fun g h0 hg i one_le le_D => out g h0 hg i one_le le_D (by omega)
  · exact out

end Model

end

/-! ## The second stage (Construction 17.13) and its part of Proposition 17.14 -/

variable {δ : ℕ} {R : Kit δ} {D : ℕ}

/-- The shapes that `topRows` and `rootRow` visit have the property by which they are chosen. -/
theorem of_filter_eq {p : Shape δ → Prop} [DecidablePred p] {l u v : List (Shape δ)} {ν : Shape δ}
    (e : l.filter p = u ++ ν :: v) : p ν :=
  of_decide_eq_true (List.mem_filter.1 (e ▸ List.mem_append_right _ List.mem_cons_self : ν ∈ l.filter p)).2

/-- Construction 17.13, part 1: the table of the normalizations of the products of the 𝒢_g(a_g). -/
@[expose] noncomputable def Kit.Tab.top (G : R.Tab D) : R.Tab D := fun ν =>
  if ν.1.IsReduced ∧ D < 2 * ν.1.cols then R.normal (R.product _ (G.rows ν)) else R.blank ν

variable [R.Coded] [R.Plain]

section Top

variable (G : R.Tab D) {ans : AllowedAnswers R.rootSig}

omit [R.Coded] in
theorem plain_topStep (ν C') :
    (topStep G ν C').Plain (C'.set ν (R.normal (R.product ν (G.rows ν)))) :=
  .step_bind (.bind (Kit.Plain.normal (G.shape_rows ν)) .pure)

/-- The entries at the shapes of `u` are those of `G.top`, the others are blank. -/
@[expose] def Kit.Tab.TopAt (u : List (Shape δ)) (C' : R.Tab D) : Prop :=
  ∀ μ, (μ.1 ∈ u → C' μ = G.top μ) ∧ (μ.1 ∉ u → C' μ = R.blank μ)

section
omit [R.Coded]

theorem topStep_sure {u ν C'} (top : ν.IsReduced ∧ D < 2 * ν.cols) (h : G.TopAt u C') :
    Sure ans (topStep G ν C') (G.TopAt (u ++ [ν])) := by
  rintro _ out ⟨μ, hμ⟩
  rw [((plain_topStep ..).out ..).1 out]
  by_cases same : ν = μ
  · subst same
    exact ⟨fun _ => (dite_eq_left rfl).trans (ite_eq_left top).symm, by simp⟩
  · simpa [Kit.Tab.set, same, Ne.symm same] using h ⟨μ, hμ⟩

theorem topRows_sure (hs : ∀ ν : Shape δ, ν.cols ≤ D → ν ∈ R.shapes D) : Sure ans (topRows G) (· = G.top) := by
  refine (Sure.forEach G.TopAt (fun _ => ⟨nofun, fun _ => rfl⟩) fun _ _ _ _ e => topStep_sure G (of_filter_eq e).1).mono
    fun C' h => funext fun μ => ?_
  by_cases top : μ.1.IsReduced ∧ D < 2 * μ.1.cols
  · exact (h μ).1 (List.mem_filter.2 ⟨hs _ (mem_upTo.1 μ.2), decide_eq_true ⟨top, mem_upTo.1 μ.2⟩⟩)
  · exact ((h μ).2 fun mem => top (of_decide_eq_true (List.mem_filter.1 mem).2).1).trans (ite_eq_right top).symm

theorem topRows_asks {ok} : Asks ans (topRows G) ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => (plain_topStep ..).asks _ _

end

end Top

namespace Model

variable {K : Consts} {N : ℕ} {η : ℝ} {α : Type} [Lattice α] [BoundedOrder α] {P : Setting K N δ η} {Dg : Degree α}
  (X : Model R P Dg) {O C C' G : R.Tab P.D} {W : List R.Sub} {A : ℚ} {ν : Shape δ} {l : ℕ}

/-- 𝒞'(ν) is as the hypotheses (i), (ii) of Lemma 16.9 require. -/
structure Rebuilt (O C G C' : R.Tab P.D) (ν : Shape δ) : Prop where
  maj : X.Maj (C'.get ν)
  top : P.D < 2 * ν.cols → X.lb (C'.get ν) ≤ 3 + ∑ g ∈ Icc 1 δ with 0 < ν.mult g, X.γ G g (ν.mult g)
  root : 2 * ν.cols ≤ P.D → X.Root (C'.get ν) ∧ ∃ μ ≤ 2 • ν, X.lb (C'.get ν) ≤
    (if ν.cols < μ.reduced.cols then X.H O C' μ else X.H O C μ) / 2 + theta0 N + P.z ν.cols

/-- The entries at the shapes with a_δ = 0 and more than l columns have been rebuilt. -/
@[expose] def RebuiltAbove (O C G C' : R.Tab P.D) (l : ℕ) : Prop :=
  ∀ μ : Shape δ, μ.IsReduced → l < μ.cols → μ.cols ≤ P.D → X.Rebuilt O C G C' μ

/-- The forms with at most D/2 columns are those of (Square root). -/
@[expose] def Roots (C : R.Tab P.D) : Prop :=
  ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → 2 * ν.cols ≤ P.D → X.Root (C.get ν)

variable {X}

/-- The product of the 𝒢_g(a_g). -/
theorem rows_spec (hG : X.Forms W A G) (hν : ν.IsReduced) (hD : ν.cols ≤ P.D) : X.Maj (R.product ν (G.rows ν)) ∧
    X.lb (R.product ν (G.rows ν)) = ∑ g ∈ Icc 1 δ with 0 < ν.mult g, X.γ G g (ν.mult g) := by
  refine (X.prod (G.shape_rows ν) (List.forall_mem_flatMap.2 fun g mem => majs_factor fun ne => ?_)).imp_right
    fun lb_eq => ?_
  · have pos : 0 < ν.mult g := Nat.pos_of_ne_zero fun zero => ne (by rw [zero, zero_smul])
    obtain ⟨one_le, lt⟩ := List.mem_range'_1.1 mem
    exact (hG g one_le ((show g ≤ δ by omega).lt_of_ne fun e => pos.ne' (e ▸ hν)) _ pos
      ((ν.mult_le_cols _).trans hD)).maj
  · rw [lb_eq, G.sum_rows, sum_filter_of_ne fun g _ ne => Nat.pos_of_ne_zero fun zero => ne ?_]
    exacts [sum_congr rfl fun _ _ => lbs_factor G, by rw [γ, zero, zero_smul, lb_get_zero]]

/-- Hypothesis (i) of Lemma 16.9: the normalization increases the logarithm of the bound by at most 3. -/
theorem rebuilt_top (hG : X.Forms W A G) (hν : ν.IsReduced) (hD : ν.cols ≤ P.D) (hl : P.D < 2 * ν.cols) :
    X.Rebuilt O C G G.top ν := by
  obtain ⟨maj, lb_eq⟩ := rows_spec hG hν hD
  have entry : G.top.get ν = R.normal (R.product ν (G.rows ν)) := by
    rw [G.top.get_eq (cols_pos.1 (by omega)) hD]
    exact ite_eq_left ⟨hν, hl⟩
  have normal := X.normal maj
  rw [lb_eq, ← entry] at normal
  exact ⟨normal.1, fun _ => normal.2.trans_eq (add_comm ..), fun h => by omega⟩

theorem rebuiltAbove_top (hG : X.Forms W A G) : X.RebuiltAbove O C G G.top (P.D / 2) :=
  fun _ reduced lt le => rebuilt_top hG reduced le (by omega)

section
omit [R.Coded] [R.Plain]

/-- The given forms for l columns do not depend on the entries of 𝒞' with at most l columns. -/
private theorem given_set (hl : ν.cols ≤ l) (c : R.Form ν) (μ : Shape δ) :
    (if l < μ.reduced.cols then X.H O (C'.set ν c) μ else X.H O C μ) =
      if l < μ.reduced.cols then X.H O C' μ else X.H O C μ := by
  refine ite_congr rfl (fun lt => ?_) fun _ => rfl
  have ne : ν ≠ μ.reduced := fun e => by rw [← e] at lt; omega
  rw [H, H, O.factors_set_ne C' c ne]
  exact ite_congr rfl (fun reduced => congrArg X.lb (C'.get_set_ne c (reduced.reduced_eq ▸ ne))) fun _ => rfl

/-- An entry at a shape with at most as many columns as ν' changes nothing that 𝒞'(ν') has used. -/
theorem Rebuilt.set {ν' : Shape δ} (h : X.Rebuilt O C G C' ν') (hne : ν ≠ ν') (hl : ν.cols ≤ ν'.cols) (c : R.Form ν) :
    X.Rebuilt O C G (C'.set ν c) ν' := by
  have entry := C'.get_set_ne c hne
  refine ⟨entry.symm ▸ h.maj, entry.symm ▸ h.top, fun hD => ?_⟩
  simpa only [entry, given_set hl] using h.root hD

theorem RebuiltAbove.set (h : X.RebuiltAbove O C G C' l) (hl : ν.cols ≤ l) (c : R.Form ν) :
    X.RebuiltAbove O C G (C'.set ν c) l :=
  fun μ reduced lt le => (h μ reduced lt le).set (fun e => by rw [← e] at lt; omega) (by omega) c

theorem lam_cols_le (X : Model R P Dg) (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) (a : R.Ix ν) : (R.lam ν a).cols ≤ P.D :=
  (cols_le_of_le (X.lam_le ν a h0)).trans (by simpa using hD)

end

variable (I : X.StageIn O C W A)
include I

section
omit [R.Coded] [R.Plain]

/-- The forms that are given to the square-root step. -/
theorem rootIn_spec (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) (h : X.RebuiltAbove O C G C' ν.cols) (a) :
    X.Maj ((O.rootIn C C' ν).2 a) ∧ X.lb ((O.rootIn C C' ν).2 a) =
      if ν.cols < (R.lam ν a).reduced.cols then X.H O C' (R.lam ν a) else X.H O C (R.lam ν a) := by
  have cols_le := X.lam_cols_le h0 hD a
  simp only [Kit.Tab.rootIn]
  split_ifs with lt <;> refine Majs.product ?_
  exacts [(factors_spec I.ones cols_le fun _ =>
    (h _ (isReduced_reduced _) lt ((cols_reduced_le _).trans cols_le)).maj).1, I.majs cols_le]

theorem rootOk (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) (h : X.RebuiltAbove O C G C' ν.cols) :
    X.RootOk (O.rootIn C C' ν) :=
  ⟨h0, hD, fun a => (rootIn_spec I h0 hD h a).1⟩

/-- Hypothesis (ii) of Lemma 16.9: (Square root), with Ω the largest of the logarithms of the bounds of the given
forms. -/
theorem rebuilt_root (h0 : ν ≠ 0) (hD : 2 * ν.cols ≤ P.D) (h : X.RebuiltAbove O C G C' ν.cols) {c : R.Form ν}
    (hc : X.rootAns (O.rootIn C C' ν) c) : X.Rebuilt O C G (C'.set ν c) ν := by
  obtain ⟨maj, root, bound⟩ := hc (rootOk I h0 hD h)
  have entry := C'.get_set_self c h0 (by omega)
  refine ⟨entry.symm ▸ maj, fun h => by omega, fun _ => ⟨entry.symm ▸ root, ?_⟩⟩
  have := X.finite_ix ν
  have := X.nonempty_ix ν
  obtain ⟨a, largest⟩ := Finite.exists_max fun a : R.Ix ν => X.lb ((O.rootIn C C' ν).2 a)
  refine ⟨R.lam ν a, X.lam_le ν a h0, ?_⟩
  rw [entry, given_set le_rfl, ← (rootIn_spec I h0 hD h a).2]
  exact bound _ largest

end

theorem rebuilt_row (h1 : 1 ≤ l) (hl : 2 * l ≤ P.D) (h : X.RebuiltAbove O C G C' l) :
    Abides X.rootAns X.RootOk (rootRow O C l C') fun C' => X.RebuiltAbove O C G C' (l - 1) := by
  let inv (u : List (Shape δ)) (C' : R.Tab P.D) :=
    X.RebuiltAbove O C G C' l ∧ ∀ μ ∈ u, μ.cols = l → X.Rebuilt O C G C' μ
  have step (u ν v C') (e : (R.shapes P.D).filter (fun ν => ν.IsReduced ∧ ν.cols = l) = u ++ ν :: v) (hu : inv u C') :
      Abides X.rootAns X.RootOk (rootStep O C ν C') (inv (u ++ [ν])) := by
    obtain ⟨-, rfl⟩ := of_filter_eq e
    refine .step_bind <| (plain_rootIn ..).abides_bind <| .ask (rootOk I (cols_pos.1 h1) hl hu.1) fun c hc =>
      .pure ⟨hu.1.set le_rfl c, fun μ mem cols_eq => ?_⟩
    by_cases same : ν = μ
    · exact same ▸ rebuilt_root I (cols_pos.1 h1) hl hu.1 hc
    · exact (hu.2 μ (by simpa [Ne.symm same] using mem) cols_eq).set same cols_eq.ge c
  refine (Abides.forEach inv ⟨h, nofun⟩ step).imp fun C' out μ reduced lt le => ?_
  rcases (show μ.cols = l ∨ l < μ.cols by omega) with cols_eq | lt
  · exact out.2 μ (List.mem_filter.2 ⟨X.mem_shapes _ _ le, by simp [reduced, cols_eq]⟩) cols_eq
  · exact out.1 μ reduced lt le

/-- Proposition 17.14 (ii), second assertion; and the inputs of the square-root steps. -/
theorem secondStage_spec (hK : K.Good) (hG : X.Forms W A G) :
    Abides X.rootAns X.RootOk (secondStage O C G)
      fun C' => X.Family C' ∧ X.Roots C' ∧ P.Slack (X.p W) (X.H O C') (P.Abar A) := by
  let inv (l : ℕ) (C' : R.Tab P.D) := X.RebuiltAbove O C G C' l
  have row (l) (lt : l < P.D / 2) (C') (h : inv (l + 1) C') := rebuilt_row I l.succ_pos (by omega) h
  refine .bind ⟨topRows_sure G (X.mem_shapes _), topRows_asks G⟩ fun _ e =>
    e ▸ (Abides.forDown inv (rebuiltAbove_top hG) row).imp fun C' h => ?_
  have rebuilt (μ : Shape δ) (reduced : μ.IsReduced) (ne : μ ≠ 0) := h μ reduced (cols_pos.2 ne)
  have family : X.Family C' := fun μ reduced ne le => (rebuilt μ reduced ne le).maj
  refine ⟨family, fun μ reduced ne le => ((rebuilt μ reduced ne (by omega)).root le).1, ?_⟩
  refine Setting.rebuild hK (concave_p I.bot I.top) (p_zero I.bot I.top) I.rankOne
    (family.rankOne I.ones (p_top I.bot I.top)) I.le I.slack
    (γ := X.γ G) (fun g h0 hg i one_le le => (hG g h0 hg i one_le le).bound) (fun μ reduced ne le lt => ?_)
    fun μ reduced ne le => ?_ <;> rw [H_of_isReduced reduced]
  exacts [(rebuilt μ reduced ne le).top lt, ((rebuilt μ reduced ne (by omega)).root le).2]

end Model

end QL.Approx
