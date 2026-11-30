/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Rational
import QL.P03.Sivp.Hsvp
public import QL.P03.Sivp.Haar
public import QL.P03.Sivp.Tau
public import QL.Cited.Mic08.Exact
public import QLStatement.P03.PartTwo
public import QLStatement.P03.Lemmas.Peel.Induction
import QL.Num.Logs.Basic

/-! # Paper 3, Theorem 18.6: the algorithm and its numbers -/

public section

namespace QL.P03

open P02 Real
/-! ## The algorithm -/

instance encSivpPar : Enc SivpPar := ⟨fun p => enc (UnaryNumber.mk p.nb, p.g, p.g', p.A)⟩

/-- `H₀ = h + G + 1.01` -/
@[expose] noncomputable def SivpPar.H₀ (p : SivpPar) : ℝ := logb 2 p.g + logb 2 p.G₂ / 2 + 1.01

/-- The parameters of Peel in the step `k + 1`. -/
@[expose] noncomputable def SivpPar.peelPar (p : SivpPar) (k n : ℕ) : PeelPar n := ⟨p.nb, p.rbar k, p.γ, p.w⟩

section
variable (p : SivpPar) {n : ℕ}

/-- The oracle for `HSVP^±`, if Descent calls the procedure `P`. -/
noncomputable abbrev SivpPar.oracle (P : List (QVec n) → List (QVec n) → ℕ → Alg TransAsk (Option (List (QVec n)))) :=
  hsvpOracle (transVia (5 * n)) p.g p.g' (gZero p.g p.g') P

/-- Corollary 4.4 applied to this oracle. -/
noncomputable abbrev solveBy (B : RatMatrix n n) := solveWith p (gZero p.g p.g') B

/-- The procedure of the step `k + 1`. -/
noncomputable abbrev peelP (k : ℕ) := peelWith (n := n) p (p.rbar k) p.W

/-- The step `k` of the induction, with the numbers that are computed first. -/
noncomputable abbrev levelText (k : ℕ) := sivpLevel p p.W (gZero p.g p.g') (p.levels k)

theorem levelText_succ (k : ℕ) (B : RatMatrix n n) : levelText p (k + 1) n B = (Alg.step [18, 6, 5] B).bind fun B =>
    if n ≤ p.top k then levelText p k n B else orDirect p B (solveBy p B (peelP p k (levelText p k))) := rfl

end

/-- The parameters are as in Theorem 18.6. -/
structure SivpPar.Ok (p : SivpPar) : Prop where
  nb : 2 ≤ p.nb
  g : 1 ≤ p.g
  g' : 1 ≤ p.g'

variable {n k : ℕ} {S : Interface}

/-- The inputs for which the step `k` of the induction makes a claim. -/
structure Treated (p : SivpPar) (k : ℕ) (B : RatMatrix n n) : Prop where
  ok : p.Ok
  basis : Common.HasIndependentColumns B
  pos : 1 ≤ n
  le : n ≤ p.nb
  top : n ≤ p.top k

/-- The inputs on which it does more than the direct methods: `C₁ ≤ n` and `a_* < n`. -/
structure Large (p : SivpPar) (k : ℕ) (B : RatMatrix n n) : Prop extends Treated p k B where
  large : cOne ≤ n
  astar_lt : astar p.g p.g' < n

theorem Treated.orDirect_cases {p : SivpPar} {B : RatMatrix n n} {t} {Φ : Alg S (Option (Fin n → QVec n)) → Prop}
    (hB : Treated p k B) (direct : ∀ s, Φ (.compute s)) (h : Large p k B → Φ t) : Φ (orDirect p B t) := by
  unfold orDirect
  split_ifs with small lll
  · exact direct (.step [18, 6, 1] (some ((Common.SIVP n 1).run B)))
  · exact direct ((lllList (cols B)).bind fun C => .step [18, 6, 2] (some (toFn C)))
  · exact h ⟨hB, not_lt.1 small, not_le.1 lll⟩

theorem Large.haarOk {p : SivpPar} {B : RatMatrix n n} (h : Large p k B) : HaarOk (gZero p.g p.g') 0.99 B := by
  have pos : (0 : ℝ) < gZero p.g p.g' := lt_of_lt_of_le (by positivity) (gZero_mem ..).1
  exact .of_half_le (le_add_self.trans h.large) (mod_cast pos) (by norm_num) h.basis

theorem Large.sixteen_le {p : SivpPar} {B : RatMatrix n n} (h : Large p k B) : 16 ≤ n := le_trans (by decide) h.large

/-- The constant `C` of Theorem 18.6 in `H₀` and in the approximation factor. -/
@[expose] def cSivp : ℕ := 2 ^ 10 * cOne

/-- The exponent in the number of runs of the algorithm `ℛ`. -/
@[expose] def cRuns (k : ℕ) : ℕ := (k + 1) * (cQuery.size + 10)

/-! ## The ranks -/

theorem cOne_eq : cOne = 2200 := rfl

private theorem cSivp_eq : (cSivp : ℝ) = 2252800 := by rw [cSivp, cOne_eq]; norm_num

private theorem le_omega_sq (nb : ℕ) : 8⁻¹ ≤ omega nb ^ 2 := by logs [omega_sq nb, 1 ≤ log (2 * nb + 4 : ℕ)]

/-- For «`4 r_* + 4 ≤ C √nb`». -/
private theorem rstar_le {nb : ℕ} (h : 1 ≤ nb) : (rstar nb : ℝ) ≤ 39 * √nb := by
  have logb_le : logb 2 nb ≤ 4 * √nb := by logs [log √nb ≤ √nb]
  unfold rstar
  num [one_le_sqrt.2 (Nat.one_le_cast.2 h)]

/-- «As `r_* ≥ 40` and `r_*² ≥ nb`, we have `r₁ (e^(1/(r_* - 1)) - 1)/2 ≤ 0.6 r_*`.» -/
private theorem mul_exp_sub_one_le {m r : ℝ} (hm : 40 ≤ m) (hr : r ≤ m ^ 2) :
    r * (exp (1 / (m - 1)) - 1) ≤ 1.2 * m := by
  have exp_le : exp (1 / (m - 1)) ≤ 1 / (1 - 1 / (m - 1)) :=
    exp_bound_div_one_sub_of_interval (by num) ((div_lt_one (by linarith)).2 (by linarith))
  have inv_eq : 1 / (1 - 1 / (m - 1)) - 1 = 1 / (m - 2) := by
    rw [one_sub_div (by linarith), one_div_div, div_sub_one (by linarith)]
    ring
  calc r * (exp (1 / (m - 1)) - 1) ≤ m ^ 2 * (1 / (m - 2)) := by
        gcongr
        · exact sub_nonneg.2 (one_le_exp (by num))
        · linarith
    _ ≤ 1.2 * m := by logs [m ≤ 1.2 * (m - 2)]

namespace SivpPar

variable {p : SivpPar} {A H : EReal}

private theorem cast_y₀ {a : ℕ} (h : p.A = some a) :
    (p.y₀ : ℝ) = a / appUp (logb 2 p.g + logb 2 p.G₂ / 2 + 1.01) (a.size + 2) := by simp [y₀, h]

private theorem cast_y₁ (p : SivpPar) : (p.y₁ : ℝ) = p.y₀ - 4 * rstar p.nb := by simp [y₁]

/-- The approximation of `ξ_i`. -/
private noncomputable abbrev xiNear (p : SivpPar) (i : ℕ) : ℚ := app _ (h := SivpReals.xi i) (⌈p.y₁⌉₊.size + 1)

private theorem abs_xiApp_mul_sub_le (i : ℕ) (h : 0 ≤ (p.y₁ : ℝ)) :
    |p.xiNear i * p.y₁ - xi i * p.y₁| ≤ 2⁻¹ := by
  have near : |p.xiNear i - xi i| ≤ 2⁻¹ ^ (⌈p.y₁⌉₊.size + 1) := app_spec _ (h := SivpReals.xi i) _
  rw [← sub_mul, abs_mul, abs_of_nonneg h]
  logs [Nat.le_two_pow_size_ceil p.y₁]

private theorem le_xiApp_mul (hn : 1 ≤ n) (h : n ≤ p.rbar k) :
    (n : ℝ) ≤ p.xiNear k * p.y₁ - 2⁻¹ := by
  simpa using (Rat.cast_le (K := ℝ)).2 ((Nat.le_floor_iff' (by omega)).1 (h.trans (min_le_right ..)))

private theorem pos_of_le_rbar (hn : 1 ≤ n) (h : n ≤ p.rbar k) : 0 < (p.y₁ : ℝ) := by
  have app_nonneg : (0 : ℝ) ≤ p.xiNear k := by
    linarith [(abs_le.1 (app_spec _ (h := SivpReals.xi k) (⌈p.y₁⌉₊.size + 1))).1, (xi_spec.1 k).1,
      half_pow_le_one (K := ℝ) (⌈p.y₁⌉₊.size + 1)]
  have mul_pos : (0 : ℝ) < p.xiNear k * p.y₁ := by
    linarith [le_xiApp_mul hn h, n.cast_nonneg (α := ℝ)]
  exact pos_of_mul_pos_right mul_pos app_nonneg

private theorem le_of_le_rbar (hn : 1 ≤ n) (h : n ≤ p.rbar k) : n ≤ xi k * p.y₁ := by
  linarith [le_xiApp_mul hn h, (abs_le.1 (abs_xiApp_mul_sub_le k (pos_of_le_rbar hn h).le)).2]

private theorem le_rbar (nonneg : 0 ≤ (p.y₁ : ℝ)) (hn : n ≤ p.nb) (h : n + 1 ≤ xi k * p.y₁) : n ≤ p.rbar k := by
  refine le_min hn (Nat.le_floor ?_)
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  linarith [(abs_le.1 (abs_xiApp_mul_sub_le k nonneg)).1]

theorem rbar_le_top (p : SivpPar) (k : ℕ) : p.rbar k ≤ p.top k := le_max_left ..

private theorem le_of_le_top_zero (hn : 1 ≤ n) (h : n ≤ p.top 0) : (n : ℝ) ≤ p.y₀ := by
  rcases le_max_iff.1 h with le_rbar | le_floor
  · have le_y₁ : (n : ℝ) ≤ p.y₁ := by simpa [xi] using le_of_le_rbar hn le_rbar
    linarith [p.cast_y₁, (rstar p.nb).cast_nonneg (α := ℝ)]
  · exact_mod_cast (Nat.le_floor_iff' (by omega)).1 (le_floor.trans (min_le_right ..))

/-- The ranks `n` of the induction step `k + 1`. -/
private structure StepRange (p : SivpPar) (k n : ℕ) : Prop where
  lt_y₁ : 4 * rstar p.nb < (p.y₁ : ℝ)
  rank_le : n ≤ xi (k + 1) * p.y₁
  le_rbar : xi k * p.y₁ - 2 ≤ p.rbar k
  rbar_le : p.rbar k ≤ xi k * p.y₁
  rstar_le : rstar p.nb ≤ p.rbar k
  rbar_lt : p.rbar k < n

/-- From `y₀ < n ≤ 2 y₁ = 2 y₀ - 8 r_*` we get `y₁ > 4 r_*`, hence `r̄_i ≥ r_*`. -/
private theorem stepRange (hn : n ≤ p.nb) (lt : p.top k < n) (le : n ≤ p.top (k + 1)) : StepRange p k n := by
  obtain ⟨rbar_lt, floor_lt⟩ := max_lt_iff.1 lt
  have le_next : n ≤ p.rbar (k + 1) := (le_max_iff.1 le).resolve_right floor_lt.not_ge
  have pos : 0 < (p.y₁ : ℝ) := pos_of_le_rbar (by omega) le_next
  have rank_le : n ≤ xi (k + 1) * p.y₁ := le_of_le_rbar (by omega) le_next
  have y₀_lt : (p.y₀ : ℝ) < n := mod_cast (Nat.floor_lt' (by omega)).1 ((min_lt_iff.1 floor_lt).resolve_left hn.not_gt)
  have lt_two : xi (k + 1) * p.y₁ < 2 * p.y₁ := mul_lt_mul_of_pos_right (xi_spec.1 (k + 1)).2 pos
  have lt_y₁ : 4 * rstar p.nb < (p.y₁ : ℝ) := by linarith [p.cast_y₁]
  have y₁_le : (p.y₁ : ℝ) ≤ xi k * p.y₁ := le_mul_of_one_le_left pos.le (xi_spec.1 k).1
  have le_rbar' : xi k * p.y₁ - 2 ≤ p.rbar k := by
    by_contra! far
    exact (le_rbar (n := p.rbar k + 1) pos.le (by omega) (by push_cast; linarith)).not_gt (by omega)
  have rstar_ge : (16 : ℝ) ≤ rstar p.nb := mod_cast sixteen_le_rstar p.nb
  have rstar_le : rstar p.nb ≤ p.rbar k := by exact_mod_cast (by linarith : (rstar p.nb : ℝ) ≤ p.rbar k)
  have rbar_pos : 1 ≤ p.rbar k := by have := sixteen_le_rstar p.nb; omega
  exact ⟨lt_y₁, rank_le, le_rbar', le_of_le_rbar rbar_pos le_rfl, rstar_le, rbar_lt⟩

/-! ## The numbers `G`, `w`, `H₀` and `γ` -/

private theorem cast_G₂ [PeelReals] (p : SivpPar) :
    (p.G₂ : ℝ) = 18260 ^ 2 * p.nb ^ 3 * omegaAbove p.nb (5 * p.nb) := by
  rw [G₂, cOne_eq]
  push_cast
  norm_num

/-- The approximation factor of Corollary 4.4: «within `C₁ √n 2^(a_*) ≤ γ`». -/
theorem haar_le_γ (hn : n ≤ p.nb) : cHaar * √n * gZero p.g p.g' ≤ p.γ :=
  calc cHaar * √n * (gZero p.g p.g' : ℝ) ≤ cHaar * √n * (1.02 * 2 ^ astar p.g p.g') := by
        gcongr
        exact (gZero_mem ..).2
    _ ≤ cOne * √n * 2 ^ astar p.g p.g' := by
        have pos : 0 ≤ √n * 2 ^ astar p.g p.g' := by positivity
        rw [cHaar, cOne_eq]
        push_cast
        linarith
    _ ≤ p.γ := by unfold γ; gcongr

variable (hp : p.Ok)
include hp

@[sign] private theorem one_le_g : (1 : ℝ) ≤ p.g := mod_cast hp.g

@[sign] private theorem one_le_g' : (1 : ℝ) ≤ p.g' := mod_cast hp.g'

omit hp in
private theorem above_omega_sq_mem [PeelReals] (pos : 1 ≤ p.nb) : (omegaAbove p.nb (5 * p.nb) : ℝ) ∈
    Set.Icc (omega p.nb ^ 2) ((1 + 2 * 2⁻¹ ^ (5 * p.nb)) * omega p.nb ^ 2) := by
  rw [omega_sq]
  exact @appUp_mem _ (PeelReals.omegaSq p.nb) (half_le_omega_sq p.nb pos) _

omit hp in
private theorem factor_sq : (8.3 * cOne * omega p.nb * √p.nb ^ 3) ^ 2 = 18260 ^ 2 * p.nb ^ 3 * omega p.nb ^ 2 := by
  logs [cOne]

omit hp in
/-- PAPER. P03 Appendix B.3, third rule: the rational number differs from `4^G`, `G = lg(8.3 C₁ ω nb^(3/2))`, by a
factor in `[1, e^(2ε)]`. -/
theorem G₂_near [PeelReals] (pos : 1 ≤ p.nb) (hn : n ≤ p.nb) :
    (p.G₂ : ℝ) ∈ Set.Icc ((8.3 * cOne * omega p.nb * √p.nb ^ 3) ^ 2)
      ((exp (epsB n) * (8.3 * cOne * omega p.nb * √p.nb ^ 3)) ^ 2) := by
  obtain ⟨lower, upper⟩ := above_omega_sq_mem pos
  have factor_le : 1 + 2 * 2⁻¹ ^ (5 * p.nb) ≤ exp (epsB n) ^ 2 :=
    calc (1 + 2 * 2⁻¹ ^ (5 * p.nb) : ℝ) ≤ 1 + 2 * 2⁻¹ ^ (5 * n) := by
          gcongr 1 + 2 * ?_
          exact half_pow_le (by omega)
      _ ≤ (2 : ℕ) * epsB n + 1 := by logs [epsB]
      _ ≤ exp (epsB n) ^ 2 := (add_one_le_exp _).trans_eq (exp_nat_mul ..)
  rw [mul_pow (exp _), factor_sq, mul_left_comm, cast_G₂]
  constructor <;> gcongr
  exact upper.trans (by gcongr)

private theorem le_G₂ : 18260 ^ 2 * p.nb ^ 3 * omega p.nb ^ 2 ≤ p.G₂ :=
  factor_sq.ge.trans (G₂_near (one_le_two.trans hp.nb) le_rfl).1

private theorem G₂_le : p.G₂ ≤ 18260 ^ 2 * p.nb ^ 3 * (3 * omega p.nb ^ 2) := by
  have small : epsB p.nb ≤ 0.01 := by logs [epsB, hp.nb]
  have factor : exp (epsB p.nb) ^ 2 ≤ 3 := by logs
  calc (p.G₂ : ℝ) ≤ exp (epsB p.nb) ^ 2 * (18260 ^ 2 * p.nb ^ 3 * omega p.nb ^ 2) :=
        (G₂_near (one_le_two.trans hp.nb) le_rfl).2.trans_eq (by rw [mul_pow, factor_sq])
    _ ≤ 3 * (18260 ^ 2 * p.nb ^ 3 * omega p.nb ^ 2) := by gcongr
    _ = _ := by ring

private theorem two_pow_le_G₂ : (2 : ℝ) ^ 14 ≤ p.G₂ := by logs [le_G₂ hp, hp.nb, le_omega_sq p.nb]

private theorem G₂_pos : (0 : ℝ) < p.G₂ := lt_of_lt_of_le (by positivity) (two_pow_le_G₂ hp)

private theorem seven_le : 7 ≤ logb 2 p.G₂ / 2 := by logs [two_pow_le_G₂ hp]

theorem W_pos : 0 < p.W := by unfold W; positivity [hp.g, hp.g', (mod_cast G₂_pos hp : 0 < p.G₂)]

/-- `w = a_* + G` -/
private theorem w_sub : p.w - astar p.g p.g' = logb 2 p.G₂ / 2 := by logs [w, W, astar, G₂_pos hp]

/-- «`H ≥ h + 2`» -/
theorem le_H₀ : logb 2 p.g + 2 ≤ p.H₀ := by
  unfold H₀
  linarith [seven_le hp]

theorem one_le_H₀ : 1 ≤ p.H₀ := by linarith [le_H₀ hp, logb_nonneg one_lt_two (one_le_g hp)]

private theorem γ_sq : p.γ ^ 2 = 2200 ^ 2 * p.nb * (2 * p.g * p.g') := by logs [γ, astar, cOne]

theorem one_le_γ : 1 ≤ p.γ := by logs [γ, astar, cOne, hp.nb, hp.g, hp.g']

/-- `2^w ≥ 8.3 ω nb γ` -/
private theorem sq_mul_le_W : (8.3 * omega p.nb * p.nb * p.γ) ^ 2 ≤ p.W := by
  calc (8.3 * omega p.nb * p.nb * p.γ) ^ 2 = 2 * p.g * p.g' * (18260 ^ 2 * p.nb ^ 3 * omega p.nb ^ 2) := by
        rw [mul_pow, γ_sq hp]
        ring
    _ ≤ 2 * p.g * p.g' * (p.G₂ : ℝ) := by gcongr; exact le_G₂ hp
    _ = p.W := by simp [W]

theorem γ_sq_le : p.γ ^ 2 ≤ p.W := by logs [sq_mul_le_W hp, le_omega_sq p.nb, hp.nb, one_le_γ hp]

theorem γ_le : p.γ ≤ cSivp * √(p.nb * p.g * p.g') := by logs [γ_sq hp, one_le_γ hp, cSivp_eq]

private theorem omega_sq_le_log : omega p.nb ^ 2 ≤ log p.nb := by
  logs [omega_sq p.nb, hp.nb, log (2 * p.nb + 4 : ℕ) ≤ 3 * log p.nb]

/-- We may replace `H₀` by the smaller number `h + G + 1.01`. -/
theorem H₀_le : p.H₀ ≤ hSivp cSivp p.nb p.g := by
  have log_pos : 0 < log p.nb := by logs [hp.nb]
  have G₂_le : p.G₂ ≤ 18260 ^ 2 * p.nb ^ 3 * (3 * log p.nb) := by grw [G₂_le hp, omega_sq_le_log hp]
  have G_le : logb 2 p.G₂ / 2 + 1.01 ≤ logb 2 (cSivp * √p.nb ^ 3 * √(log p.nb)) := by logs [cSivp_eq, G₂_pos hp]
  calc p.H₀ = logb 2 p.g + (logb 2 p.G₂ / 2 + 1.01) := add_assoc ..
    _ ≤ logb 2 p.g + logb 2 (cSivp * √p.nb ^ 3 * √(log p.nb)) := by gcongr
    _ = hSivp cSivp p.nb p.g := by logs [hSivp, cSivp_eq, hp.nb]

/-! ## The hypotheses of Proposition 18.4 -/

/-- The denominator of `y₀` approximates `H₀` from above. -/
private theorem above_H₀_mem (a : ℕ) : (appUp (logb 2 p.g + logb 2 p.G₂ / 2 + 1.01) (a.size + 2) : ℝ) ∈
    Set.Icc p.H₀ ((1 + 2 * 2⁻¹ ^ (a.size + 1)) * p.H₀) :=
  appUp_mem (x := logb 2 p.g + logb 2 p.G₂ / 2 + 1.01) (one_half_lt_one.le.trans (one_le_H₀ hp)) _

private theorem mul_H₀_le (hA : IsFloor A p.A) {x : ℝ} (hx : x ≤ p.y₀) : (x * p.H₀ : ℝ) ≤ A := by
  have H₀_pos : 0 < p.H₀ := one_pos.trans_le (one_le_H₀ hp)
  obtain eq | ⟨a, eq⟩ := p.A.eq_none_or_eq_some <;> rw [eq] at hA
  · exact le_top.trans_eq hA.symm
  refine le_trans (EReal.coe_le_coe ((le_div_iff₀ H₀_pos).1 ?_)) hA.1
  calc x ≤ a / appUp (logb 2 p.g + logb 2 p.G₂ / 2 + 1.01) (a.size + 2) := hx.trans_eq (cast_y₀ eq)
    _ ≤ a / p.H₀ := div_le_div_of_nonneg_left a.cast_nonneg H₀_pos (above_H₀_mem hp a).1

/-- The base case: «`n (h + 1.01) ≤ n H₀ ≤ A`». -/
theorem base_le (hA : IsFloor A p.A) (hn : 1 ≤ n) (h : n ≤ p.top 0) : (n * (logb 2 p.g + 1.01) : ℝ) ≤ A := by
  refine le_trans (EReal.coe_le_coe ?_) (mul_H₀_le hp hA (le_of_le_top_zero hn h))
  exact mul_le_mul_of_nonneg_left (by linarith [le_H₀ hp]) n.cast_nonneg

/-- `2 w = h + h' + 1 + 2 G` -/
private theorem two_mul_w : 2 * p.w = logb 2 p.g + logb 2 p.g' + 1 + logb 2 p.G₂ := by
  have w_eq := w_sub hp
  unfold astar at w_eq
  linarith

/-- Convention 17.7 holds; «`2^w ≥ 8.3 ω r₁ γ`». -/
theorem valid (hn : n ≤ p.nb) (lt : p.top k < n) (le : n ≤ p.top (k + 1)) : (p.peelPar k n).Valid := by
  have range := stepRange hn lt le
  have γ_nonneg : 0 ≤ p.γ := zero_le_one.trans (one_le_γ hp)
  refine ⟨hn, one_le_γ hp, range.rstar_le, range.rbar_lt, ?_, ?_⟩ <;> simp only [peelPar]
  · calc 8.3 * omega p.nb * p.rbar k * p.γ ≤ 8.3 * omega p.nb * p.nb * p.γ := by
          gcongr
          exact range.rbar_lt.le.trans hn
      _ ≤ 2 ^ p.w := le_of_sq_le_sq ((sq_mul_le_W hp).trans (two_rpow_sq (mod_cast W_pos hp)).ge) (by positivity)
  · linarith [two_mul_w hp, seven_le hp, logb_nonneg one_lt_two (one_le_g hp), logb_nonneg one_lt_two (one_le_g' hp)]

/-- «`G ≥ lg(2 ω √nb)`» -/
theorem le_G : logb 2 (2 * omega p.nb * √p.nb) ≤ p.w - astar p.g p.g' := by logs [w_sub hp, le_G₂ hp, hp.nb]

/-- The left side of (18.1) is at most `y₁ + 2 + 2.1 r_* ≤ y₀`, for the rounded numbers. -/
private theorem fit_le_y₀ (hn : n ≤ p.nb) (lt : p.top k < n) (le : n ≤ p.top (k + 1)) :
    (p.peelPar k n).fit ≤ p.y₀ := by
  have range := stepRange hn lt le
  have forty_le : (40 : ℝ) ≤ rstar p.nb := mod_cast (valid hp hn lt le).forty_le
  have rstar_le : (rstar p.nb : ℝ) ≤ p.rbar k := mod_cast range.rstar_le
  have rbar_lt : (p.rbar k : ℝ) < n := mod_cast range.rbar_lt
  have y₁_pos : 0 < (p.y₁ : ℝ) := by linarith [range.lt_y₁]
  have phi_le_y₁ : phi n (p.rbar k) ≤ p.y₁ + 2 :=
    calc phi n (p.rbar k) ≤ phi (xi (k + 1) * p.y₁) (xi k * p.y₁) + (xi k * p.y₁ - p.rbar k) :=
          phi_le (by linarith) range.rbar_le rbar_lt range.rank_le
            (mul_le_mul_of_nonneg_right (xi_spec.2.1 k.lt_succ_self).le y₁_pos.le)
      _ ≤ p.y₁ + 2 := by rw [phi_xi k y₁_pos]; linarith [range.le_rbar]
  have exp_le_one : exp (-((n - p.rbar k) / p.rbar k)) ≤ (1 : ℝ) :=
    exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (by linarith) (by linarith)))
  have rbar_le_sq : (p.rbar k : ℝ) ≤ rstar p.nb ^ 2 := mod_cast (range.rbar_lt.le.trans hn).trans (le_rstar_sq _)
  have excess : exp (-((n - p.rbar k) / p.rbar k)) * (p.rbar k * (exp (1 / (rstar p.nb - 1)) - 1)) ≤
      1 * (1.2 * (rstar p.nb : ℝ)) := by grw [mul_exp_sub_one_le forty_le rbar_le_sq, exp_le_one]
  rw [phi, neg_div] at phi_le_y₁
  calc (p.peelPar k n).fit ≤ p.y₁ + 2 + 2.1 * rstar p.nb := by
        simp only [peelPar, PeelPar.fit, PeelPar.j₁, Nat.cast_sub range.rbar_lt.le, exp_add]
        linarith
    _ ≤ p.y₀ := by linarith [p.cast_y₁]

/-- The hypotheses of Proposition 18.4 (b) hold; «`2 w = h + h' + 1 + 2 G ≥ H₀ + c₀`». -/
theorem fit (hA : IsFloor A p.A) (hH : p.H₀ ≤ H) (hn : n ≤ p.nb) (lt : p.top k < n) (le : n ≤ p.top (k + 1)) :
    Fit (p.peelPar k n) p.g p.g' A H := by
  refine ⟨le_G hp, ?_, ?_, ?_⟩ <;> simp only [peelPar, w_sub hp]
  · exact hH
  · linarith [two_mul_w hp, seven_le hp, cZero_lt, logb_nonneg one_lt_two (one_le_g' hp)]
  · exact mul_H₀_le hp hA (fit_le_y₀ hp hn lt le)

/-- The rational number that replaces `y₀` is at least `y₀ - 2`. -/
private theorem sub_two_le_y₀ {a : ℕ} {x : ℝ} (eq : p.A = some a) (two_le : 2 ≤ x) (hx : x * p.H₀ ≤ a + 1) :
    x - 2 ≤ p.y₀ := by
  have one_le := one_le_H₀ hp
  obtain ⟨lower, upper⟩ := above_H₀_mem hp a
  have error_le : a * 2⁻¹ ^ (a.size + 1) ≤ (2⁻¹ : ℝ) ^ 1 := mul_half_pow_le (Nat.cast_le_two_pow_size a) le_rfl
  have pos : (0 : ℝ) < 2⁻¹ ^ (a.size + 1) := by positivity
  rw [cast_y₀ eq, le_div_iff₀ (by linarith)]
  calc _ ≤ (1 + 2 * 2⁻¹ ^ (a.size + 1)) * ((x - 2) * p.H₀) := by
        grw [upper, mul_left_comm]
        linarith
    _ ≤ (1 + 2 * 2⁻¹ ^ (a.size + 1)) * (a - 1) := by gcongr; linarith
    _ ≤ a := by linarith

/-- The range of ranks. -/
theorem le_top {ξ : ℝ} (hξ : 1 ≤ ξ ∧ ξ ≤ xi k) (hA : IsFloor A p.A) (hn : n ≤ p.nb)
    (hr : ((n / ξ + cSlack * √p.nb) * hSivp cSivp p.nb p.g : ℝ) ≤ A) : n ≤ p.top k := by
  obtain eq | ⟨a, eq⟩ := p.A.eq_none_or_eq_some
  · exact le_max_of_le_right (by simpa [y₀, eq])
  rw [eq] at hA
  have ξ_pos : 0 < ξ := one_pos.trans_le hξ.1
  have ratio_nonneg : 0 ≤ n / ξ := by positivity
  have one_le_root : 1 ≤ √(p.nb : ℝ) := by logs [hp.nb]
  have mul_le : (n / ξ + cSlack * √p.nb) * p.H₀ ≤ a + 1 :=
    (mul_le_mul_of_nonneg_left (H₀_le hp) (by positivity)).trans (EReal.coe_le_coe_iff.1 (hr.trans hA.2.le))
  rw [cSlack, Nat.cast_ofNat] at mul_le
  have le_y₁ : n / ξ + 1 ≤ p.y₁ := by
    have slack : 4 * rstar p.nb + 4 ≤ 160 * √(p.nb : ℝ) := by linarith [rstar_le (one_le_two.trans hp.nb)]
    linarith [sub_two_le_y₀ hp eq (by linarith) mul_le, p.cast_y₁]
  refine (le_rbar (by linarith) hn ?_).trans (p.rbar_le_top k)
  logs [(n + 1 : ℝ) ≤ ξ * (n / ξ + 1)]

end SivpPar

end QL.P03
