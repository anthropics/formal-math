/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Linear.Better
import QL.P03.Linear.BlackBox
import QL.Close.Short.FP
public import QL.P03.Linear.Notions
import QL.Close.Memory.Plug
import QL.Num.Logs.Basic

/-! # Paper 3, Corollary 21.3 -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G]

/-! ## The numbers -/

theorem exists_rounded {K θ t : ℝ} (c : ℝ) (hK : 1 ≤ K) (hθ : 0 ≤ θ) (h : θ * K < t) :
    ∃ K₁ θ₁ c₁, RoundedUp K c θ K₁ θ₁ c₁ ∧ θ₁ * K₁ < t := by
  have K_pos : 0 < K := one_pos.trans_le hK
  obtain ⟨θ₁, lt_θ₁, θ₁_lt⟩ := exists_rat_btwn ((lt_div_iff₀ K_pos).2 h)
  have θ₁_pos : (0 : ℝ) < θ₁ := hθ.trans_lt lt_θ₁
  have room : K < t / θ₁ := (lt_div_iff₀' θ₁_pos).2 ((lt_div_iff₀ K_pos).1 θ₁_lt)
  obtain ⟨K₁, lt_K₁, K₁_lt⟩ := exists_rat_btwn (lt_min (show K < 1.1 * K by linarith) room)
  rw [lt_min_iff, lt_div_iff₀' θ₁_pos] at K₁_lt
  exact ⟨K₁, θ₁, ⌈c⌉₊, ⟨hK, lt_K₁.le, K₁_lt.1.le, Nat.le_ceil c, hθ, lt_θ₁.le, mod_cast θ₁_pos⟩, K₁_lt.2⟩

section
variable (K₁ θ₁ : ℚ) (c₁ n₀ e : ℕ)

/-- The constant `c'`. -/
@[expose] def cFrom : ℕ := Nat.clog 2 cSivpSvp + 3 * c₁ + 2 * ⌈K₁⌉₊ + 31

/-- «For large `n'`» -/
@[expose] def nFrom : ℕ := 10 * (c₁ + 2 * ⌈K₁⌉₊) + 2 * ⌈K₁⌉₊ * (n₀ + cSivpSvp + 1) + 100

/-- The exponent `f` in part (a). -/
@[expose] def expSvp (i : ℕ × ℕ) : ℕ :=
  Nat.clog 2 cSivpSvp + Nat.clog 2 i.1 + (expAt θ₁ c₁ i.1 (i.2 + e * Nat.clog 2 i.1) + 1) / 2

/-- The exponent `f` in part (b). -/
@[expose] def expSivp (i : ℕ × ℕ) : ℕ := expAt θ₁ c₁ i.1 (svpExp i.1 i.2)

end

theorem five_mul_clog_le {n : ℕ} (h : 100 ≤ n) : 5 * Nat.clog 2 n ≤ n := by logs

variable {K c θ : ℝ} {K₁ θ₁ : ℚ} {c₁ n₀ e n' m g : ℕ} {i : ℕ × ℕ}

/-- What is used of `m = ⌊(n' - c)/K₁⌋` for large `n'`. -/
structure Scale (K : ℝ) (K₁ : ℚ) (c₁ n₀ n' m : ℕ) : Prop where
  up : K₁ * m + c₁ ≤ (n' : ℝ)
  low : (n' : ℝ) ≤ K₁ * m + (c₁ + K₁)
  half : (n' : ℝ) ≤ 2 * K₁ * (m - 1)
  large : n₀ + cSivpSvp + 1 ≤ m
  le : m ≤ n'
  /-- `⌈n'/2⌉ + ⌈lg n'⌉ ≤ K n` -/
  top : ((n' + 1) / 2 : ℕ) + Nat.clog 2 n' ≤ K * m

theorem Scale.two_le (S : Scale K K₁ c₁ n₀ n' m) : 2 ≤ n' := by
  have : 1 ≤ cSivpSvp := by decide
  have := S.large.trans S.le
  omega

private theorem rankAt_mem (hK : 0 < K₁) (hc : c₁ ≤ n') :
    K₁ * rankAt K₁ c₁ n' + c₁ ≤ n' ∧ n' ≤ K₁ * rankAt K₁ c₁ n' + (c₁ + K₁) := by logs [rankAt]

theorem one_le_cFrom : 1 ≤ cFrom K₁ c₁ := by unfold cFrom; omega

theorem le_cFrom : (c₁ : ℝ) ≤ cFrom K₁ c₁ := Nat.cast_le.2 (by unfold cFrom; omega)

/-- «as `f' ≤ n'`» -/
private theorem le_ratio {n f x d : ℝ} (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ n) (hd : 0 ≤ d) (h : n ≤ x + d) :
    f ≤ x / n * f + d :=
  calc f = n / n * f := by rw [div_self hn.ne', one_mul]
    _ ≤ (x + d) / n * f := by gcongr
    _ = x / n * f + d * (f / n) := by ring
    _ ≤ x / n * f + d := add_le_add_right (mul_le_of_le_one_right hd ((div_le_one hn).2 le)) _

namespace RoundedUp

variable (H : RoundedUp K c θ K₁ θ₁ c₁)
include H

theorem one_le_K₁ : (1 : ℝ) ≤ K₁ := H.one_le.trans H.le_K

theorem θ₁_nonneg : (0 : ℝ) ≤ θ₁ := H.nonneg.trans H.le_θ

theorem product_pos : (0 : ℝ) < θ₁ * K₁ := mul_pos (mod_cast H.pos) (one_pos.trans_le H.one_le_K₁)

theorem θ₁_le {t : ℚ} (h : θ₁ * K₁ < t) : θ₁ ≤ t :=
  (le_mul_of_one_le_right (mod_cast H.θ₁_nonneg) (mod_cast H.one_le_K₁)).trans h.le

theorem scale (hn : nFrom K₁ c₁ n₀ ≤ n') : Scale K K₁ c₁ n₀ n' (rankAt K₁ c₁ n') := by
  have one_le := H.one_le_K₁
  have le_ceil : (K₁ : ℝ) ≤ ⌈K₁⌉₊ := Rat.cast_le_natCeil K₁
  have large : (10 * (c₁ + 2 * ⌈K₁⌉₊) + 2 * ⌈K₁⌉₊ * (n₀ + cSivpSvp + 1) + 100 : ℝ) ≤ n' := mod_cast hn
  obtain ⟨up, low⟩ := rankAt_mem (K₁ := K₁) (c₁ := c₁) (n' := n') (one_pos.trans_le (mod_cast one_le))
    (le_trans (by unfold nFrom; omega) hn)
  generalize rankAt K₁ c₁ n' = m at up low ⊢
  replace up : K₁ * m + c₁ ≤ (n' : ℝ) := mod_cast up
  replace low : (n' : ℝ) ≤ K₁ * m + (c₁ + K₁) := mod_cast low
  have scaled : K₁ * (n₀ + cSivpSvp + 1 : ℝ) ≤ ⌈K₁⌉₊ * (n₀ + cSivpSvp + 1) := by gcongr
  have scaled_nonneg : 0 ≤ K₁ * (n₀ + cSivpSvp + 1 : ℝ) := by positivity
  refine ⟨up, low, by linarith, ?_, ?_, ?_⟩
  · logs [K₁ * (n₀ + cSivpSvp + 1 : ℝ) ≤ K₁ * m]
  · logs
  · have clog_le : (5 * Nat.clog 2 n' : ℝ) ≤ n' := mod_cast five_mul_clog_le (le_trans (by unfold nFrom; omega) hn)
    have half_le : (2 * ((n' + 1) / 2 : ℕ) : ℝ) ≤ n' + 1 := mod_cast Nat.mul_div_le ..
    have : K₁ * m ≤ 1.1 * K * m := mul_le_mul_of_nonneg_right H.K_le m.cast_nonneg
    linarith

theorem factor_le (pos : 1 ≤ m) (le : m ≤ n') : (m : ℝ) ^ c * (2 ^ g) ^ θ ≤ 2 ^ expAt θ₁ c₁ n' g := by
  logs [H.le_θ, H.le_c, H.θ₁_nonneg, expAt]

theorem expAt_le (h : 2 ≤ n') : expAt θ₁ c₁ n' g ≤ c₁ * (2 * logb 2 n') + (θ₁ * g + 1) := by
  logs [H.θ₁_nonneg, clog_le_two_mul_logb h, expAt]

/-- `f = (θ₁/2) f' + O(lg n')` -/
theorem expSvp_le (he : e ≤ 1) (hθ : θ₁ * K₁ < 2) (h : 2 ≤ i.1) :
    expSvp θ₁ c₁ e i ≤ θ₁ / 2 * i.2 + (Nat.clog 2 cSivpSvp + c₁ + 5 : ℕ) * logb 2 i.1 := by
  have extra : (θ₁ * (e * Nat.clog 2 i.1) : ℝ) ≤ 4 * logb 2 i.1 := by
    logs [H.θ₁_le hθ, H.θ₁_nonneg, clog_le_two_mul_logb h]
  have given : (expAt θ₁ c₁ i.1 (i.2 + e * Nat.clog 2 i.1) : ℝ) ≤ θ₁ * i.2 + (2 * c₁ + 5) * logb 2 i.1 := by
    grw [H.expAt_le h]
    push_cast
    linarith [one_le_logb_natCast h]
  logs [one_le_logb_natCast h, expSvp]

/-- `f ≤ 2 θ₂ f' + O(lg n')` -/
theorem expSivp_le (hθ : θ₁ * K₁ < 1 / 2) (h : 2 ≤ i.1) :
    expSivp θ₁ c₁ i ≤ 2 * θ₁ * i.2 + (2 * c₁ + 31 : ℕ) * logb 2 i.1 := by
  have svpExp_le : svpExp i.1 i.2 ≤ 2 * i.2 + 30 * Nat.clog 2 i.1 := min_le_left ..
  have extra : (θ₁ * Nat.clog 2 i.1 : ℝ) ≤ logb 2 i.1 := by logs [H.θ₁_le hθ, clog_le_two_mul_logb h]
  have nonneg := H.θ₁_nonneg
  calc (expSivp θ₁ c₁ i : ℝ) ≤ c₁ * (2 * logb 2 i.1) + (θ₁ * svpExp i.1 i.2 + 1) := H.expAt_le h
    _ ≤ c₁ * (2 * logb 2 i.1) + (θ₁ * (2 * i.2 + 30 * Nat.clog 2 i.1 : ℕ) + 1) := by gcongr
    _ ≤ _ := by
      push_cast
      linarith [one_le_logb_natCast h]

variable (hi : InStep (cFrom K₁ c₁) (nFrom K₁ c₁ n₀) i)
include hi

theorem le_cFrom_mul {n : ℕ} (le_succ : rankAt K₁ c₁ i.1 ≤ n + 1) : i.1 ≤ cFrom K₁ c₁ * n := by
  have ceil_le : 2 * ⌈K₁⌉₊ ≤ cFrom K₁ c₁ := by unfold cFrom; omega
  logs [(H.scale hi.1).half, H.one_le_K₁, (i.1 : ℝ) ≤ 2 * K₁ * n]

/-- The conditions of Theorem 21.2 for the rank `n` and an exponent
`f ≤ t f' + O(lg n') ≤ t K₁ (n/n') f' + O(lg n')`. -/
theorem range {n : ℕ} (le_succ : rankAt K₁ c₁ i.1 ≤ n + 1) (le : n ≤ rankAt K₁ c₁ i.1) {ε t : ℝ} {f a : ℕ}
    (hε : ε = 1 - t * K₁) (t_nonneg : 0 ≤ t) (t_le : t ≤ 1)
    (ha : a + (c₁ + 2 * ⌈K₁⌉₊) ≤ cFrom K₁ c₁) (hf : f ≤ t * i.2 + a * logb 2 i.1) :
    i.1 / cFrom K₁ c₁ ≤ (n : ℝ) ∧ n ≤ cFrom K₁ c₁ * (i.1 : ℝ) ∧
      f ≤ (1 - ε) * (n / i.1) * i.2 + cFrom K₁ c₁ * logb 2 i.1 := by
  have S := H.scale hi.1
  have two_le := S.two_le
  have c_pos : 0 < cFrom K₁ c₁ := one_le_cFrom
  refine ⟨(div_le_iff₀' (mod_cast c_pos)).2 (mod_cast H.le_cFrom_mul hi le_succ),
    mod_cast (le.trans S.le).trans (Nat.le_mul_of_pos_left _ c_pos), ?_⟩
  have near : (i.1 : ℝ) ≤ K₁ * n + (c₁ + 2 * ⌈K₁⌉₊ : ℕ) := by logs [S.low, H.one_le_K₁]
  have exp_le : (i.2 : ℝ) ≤ K₁ * n / i.1 * i.2 + (c₁ + 2 * ⌈K₁⌉₊ : ℕ) :=
    le_ratio (mod_cast by omega) i.2.cast_nonneg (mod_cast hi.2.2.trans (by omega)) (by positivity) near
  have lg := one_le_logb_natCast two_le
  calc (f : ℝ) ≤ t * (K₁ * n / i.1 * i.2 + (c₁ + 2 * ⌈K₁⌉₊ : ℕ)) + a * logb 2 i.1 := hf.trans (by gcongr)
    _ ≤ (1 - ε) * (n / i.1) * i.2 + (a + (c₁ + 2 * ⌈K₁⌉₊) : ℕ) * logb 2 i.1 := by rw [hε]; logs
    _ ≤ (1 - ε) * (n / i.1) * i.2 + cFrom K₁ c₁ * logb 2 i.1 := by gcongr

/-- «so the given reduction applies» -/
private theorem inBetter (le : i.2 ≤ g) (le' : g ≤ (i.1 + 1) / 2 + Nat.clog 2 i.1) :
    InBetter K c n₀ (rankAt K₁ c₁ i.1, g) := by
  have S := H.scale hi.1
  refine ⟨le_trans (by omega) S.large, ?_, le_trans (mod_cast le') S.top⟩
  calc c * logb 2 (rankAt K₁ c₁ i.1) ≤ cFrom K₁ c₁ * logb 2 i.1 :=
        mul_le_mul (H.le_c.trans le_cFrom) (logb_natCast_mono S.le) (logb_natCast_nonneg _) (by positivity)
    _ ≤ i.2 := hi.2.1
    _ ≤ g := mod_cast le

theorem pred_add_one : rankAt K₁ c₁ i.1 - 1 + 1 = rankAt K₁ c₁ i.1 :=
  Nat.sub_add_cancel (le_trans (Nat.le_add_left ..) (H.scale hi.1).large)

theorem inBetter_parSvp (he : e ≤ 1) : InBetter K c n₀ (parSvp K₁ c₁ e i) := by
  rw [parSvp, H.pred_add_one hi]
  exact H.inBetter hi (Nat.le_add_right ..) (Nat.add_le_add hi.2.2 (mul_le_of_le_one_left' he))

theorem inBetter_parSivp : InBetter K c n₀ (parSivp K₁ c₁ i) :=
  H.inBetter hi (le_min (by omega) hi.2.2) ((min_le_right ..).trans (Nat.le_add_right ..))

/-- `K n + c ≤ n'` -/
theorem ranks_parSivp {r : ℕ} (h : 1 ≤ r ∧ r ≤ K * (parSivp K₁ c₁ i).1 + c) : 1 ≤ r ∧ r ≤ i.1 := by
  have : K * rankAt K₁ c₁ i.1 + c ≤ K₁ * rankAt K₁ c₁ i.1 + c₁ :=
    add_le_add (mul_le_mul_of_nonneg_right H.le_K (Nat.cast_nonneg _)) H.le_c
  exact ⟨h.1, mod_cast h.2.trans (this.trans (H.scale hi.1).up)⟩

@[inherit_doc ranks_parSivp]
theorem ranks_parSvp {r : ℕ} (h : 1 ≤ r ∧ r ≤ K * (parSvp K₁ c₁ e i).1 + c) : 1 ≤ r ∧ r ≤ i.1 := by
  rw [parSvp, H.pred_add_one hi] at h
  exact H.ranks_parSivp hi h

/-- The factor of Corollary 18.9, rounded up. -/
theorem factor_sivp_le : (cSivpSvp * (rankAt K₁ c₁ i.1 - 1 : ℕ) *
    √(2 ^ expAt θ₁ c₁ i.1 (i.2 + e * Nat.clog 2 i.1) : ℚ) : ℝ) ≤ 2 ^ expSvp θ₁ c₁ e i := by
  rw [expSvp, pow_add, pow_add]
  gcongr
  · exact Nat.cast_le_two_pow_clog _
  · exact_mod_cast ((Nat.sub_le ..).trans (H.scale hi.1).le).trans (Nat.le_pow_clog one_lt_two _)
  · refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega)

end RoundedUp

derive_poly rankAt expAt given fixed K₁, fixed θ₁, fixed c₁

theorem polyU_expAt {Γ : Ctx} {n g : Γ.ι → ℕ} (hn : Poly Γ n) (hg : PolyU Γ g) :
    PolyU Γ fun i => expAt θ₁ c₁ (n i) (g i) := by
  have bound : PBd Γ fun i => c₁ * Nat.clog 2 (n i) + ⌈θ₁⌉₊ * g i := by poly
  refine .of_bd (by poly) (bound.of_le fun i => Nat.add_le_add_left (Nat.ceil_le.2 ?_) _)
  push_cast
  gcongr
  exact Nat.le_ceil _

/-! ## The reductions -/

/-- The parameters `(n', f')` of Theorem 21.2 can be written in unary in polynomial time. -/
structure Stepped (c' : ℝ) (N : ℕ) (Γ : Ctx) (i : Γ.ι → ℕ × ℕ) : Prop where
  rank : PolyU Γ fun j => (i j).1
  exp : PolyU Γ fun j => (i j).2
  mem : ∀ j, InStep c' N (i j)

private theorem Stepped.poly_parSvp {c' N Γ i} (S : Stepped c' N Γ i) : Poly Γ fun j => parSvp K₁ c₁ e (i j) := by
  poly [parSvp, S.rank, S.exp]

private theorem Stepped.poly_parSivp {c' N Γ i} (S : Stepped c' N Γ i) : Poly Γ fun j => parSivp K₁ c₁ (i j) := by
  poly [parSivp, svpExp, S.rank, S.exp]

theorem stepped_roomy {c' : ℝ} {N k : ℕ} {n : ℕ × ℕ → ℕ} (le : ∀ i, InStep c' N i → i.1 ≤ k * n i) :
    Stepped c' N (Roomy (InStep c' N) n) (·.1.i) := by
  have rank : PolyU (Roomy (InStep c' N) n) (·.1.i.1) :=
    .of_bd Roomy.poly_param.fst (((PBd.const k).mul Roomy.polyU_bound.bd).of_le fun p =>
      (le _ p.1.mem).trans (Nat.mul_le_mul_left _ p.2))
  exact ⟨rank, .of_le Roomy.poly_param.snd rank.un_succ fun p => p.1.mem.2.2.trans (Nat.div_le_self ..), (·.1.mem)⟩

section
variable {I' : ℕ × ℕ → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
  {P' : ∀ i, Search (I' i) (O' i)}

variable (K₁ c₁ n₀ P') in
/-- The given solver for `SIVP` within `2^f'` in rank `n'` yields a solver for `P'` at the parameter `par (n', f')`. -/
@[expose] def Serves (par : ℕ × ℕ → ℕ × ℕ) (R : Making G) : Prop :=
  ∀ ⦃Γ : Ctx⦄ ⦃i : Γ.ι → ℕ × ℕ⦄ ⦃s : Γ.ι → ℕ⦄, Stepped (cFrom K₁ c₁) (nFrom K₁ c₁ n₀) Γ i → PolyU Γ s →
    Yields G Γ (fun j => P' (par (i j))) s (fun j => SIVP (i j).1 (2 ^ (i j).2)) fun j _ => R (i j) (s j)

variable (H : RoundedUp K c θ K₁ θ₁ c₁)
include H

section
variable {r : ℕ × ℕ → ℕ} (hr : ∀ i, InBetter K c n₀ i → 1 ≤ r i ∧ r i ≤ K * i.1 + c)
include hr

theorem serves_sivp : Serves K₁ c₁ n₀ (fun i => SIVP (r i) (2 ^ i.2)) (parSvp K₁ c₁ 0) (sivpRanks G) := by
  refine fun _ _ _ S hs => (yields_ranks S.rank S.exp hs).sivp.post fun j _ h => ?_
  simpa [parSvp] using h.rank (H.ranks_parSvp (S.mem j) (hr _ (H.inBetter_parSvp (S.mem j) zero_le_one)))

theorem serves_gap : Serves K₁ c₁ n₀ (fun i => GapSVPAll (r i) (2 ^ i.2)) (parSvp K₁ c₁ 1) (gapRanks G) := by
  refine fun _ _ _ S hs => (yields_ranks S.rank S.exp hs).gap.post fun j _ h => ?_
  simpa [parSvp] using h.rank (H.ranks_parSvp (S.mem j) (hr _ (H.inBetter_parSvp (S.mem j) le_rfl)))

theorem serves_svp : Serves K₁ c₁ n₀ (fun i => SVP (r i) (2 ^ i.2)) (parSivp K₁ c₁) (svpRanks G) := by
  refine fun _ _ _ S hs => (yields_ranks S.rank S.exp hs).svp.post fun j _ h => ?_
  exact h.rank (H.ranks_parSivp (S.mem j) (hr _ (H.inBetter_parSivp (S.mem j))))

end

theorem serves_sivp_all :
    Serves K₁ c₁ n₀ (fun i => .all (fun r : ℕ => 1 ≤ r ∧ r ≤ K * i.1 + c) (SIVP · (2 ^ i.2))) (parSvp K₁ c₁ 0)
      (sivpWritten G fun i r => 1 ≤ r ∧ r ≤ K * (parSvp K₁ c₁ 0 i).1 + c) := by
  refine fun _ i _ S hs => .rel (.comp (yields_all (A := fun j r => SIVP r (2 ^ (parSvp K₁ c₁ 0 (i j)).2)) S.exp hs
    (polyDec_vecs (.fin polyU_rank_basis) (.fin polyU_rank_basis)) (fun j _ => H.ranks_parSvp (S.mem j))
    (fun _ _ => fits_SIVP ?_) fun _ _ _ => total_SIVP (one_le_pow₀ one_le_two))
      (Rel' := fun j s _ => sivpRanks G (i j) s) fun _ hs => ?_) fun _ _ _ _ => id
  · simp [parSvp]
  · simpa [parSvp] using (yields_ranks S.rank S.exp hs).sivp

theorem serves_gap_all :
    Serves K₁ c₁ n₀ (fun i => .all (fun r : ℕ => 1 ≤ r ∧ r ≤ K * i.1 + c) (GapSVPAll · (2 ^ i.2))) (parSvp K₁ c₁ 1)
      (gapWritten G fun i r => 1 ≤ r ∧ r ≤ K * (parSvp K₁ c₁ 1 i).1 + c) := by
  refine fun _ i _ S hs => .rel (.comp (yields_all (.un_const 0) hs .bool (fun j _ => H.ranks_parSvp (S.mem j))
    (fun _ _ => fits_bool _ (two_le_solBd _)) fun _ _ _ => total_GapSVPAll (one_le_pow₀ one_le_two))
      (Rel' := fun j s _ => gapRanks G (i j) s) fun _ hs => ?_) fun _ _ _ _ => id
  simpa [parSvp] using (yields_ranks S.rank S.exp hs).gap

theorem serves_svp_all :
    Serves K₁ c₁ n₀ (fun i => .all (fun r : ℕ => 1 ≤ r ∧ r ≤ K * i.1 + c) (SVP · (2 ^ i.2))) (parSivp K₁ c₁)
      (svpWritten G fun i r => 1 ≤ r ∧ r ≤ K * (parSivp K₁ c₁ i).1 + c) := by
  refine fun _ i _ S hs => .rel (.comp (yields_all (A := fun j r => SVP r (2 ^ (parSivp K₁ c₁ (i j)).2))
    S.rank.un_succ hs (polyDec_vec (.fin polyU_rank_basis)) (fun j _ => H.ranks_parSivp (S.mem j))
    (fun _ _ => fits_SVP ?_) fun _ _ pos => total_SVP pos (one_le_pow₀ one_le_two)) (Rel' :=
      fun j s _ => svpRanks G (i j) s)
      fun _ hs => (yields_ranks S.rank S.exp hs).svp) fun _ _ _ _ => id
  exact pow_le_pow_right₀ one_le_two ((min_le_right ..).trans (Nat.div_le_self ..))

end

/-! ## The programs -/

variable (K₁ c₁ n₀) in
/-- The programs with the data `x`. -/
@[expose] def improver (x : Machine.Source × ℕ × Tape.Source × ℕ) : Improver :=
  ⟨cFrom K₁ c₁, nFrom K₁ c₁ n₀, x.1.plain, x.2.1, x.2.2.1.detWith, x.2.2.2⟩

section
omit [Gates.Lawful G] [Gates.Kitted G]
variable {M : Crypto.Prog Empty Empty} {ε : ℝ} {n f : ℕ × ℕ → ℕ}
  {Runs : (ℕ × ℕ → Prop) → Crypto.Prog Empty Empty → ℕ → Prop}

private theorem meets_improver {s C s' d} (pos : 0 < ε) (lt : ε < 1)
    (h : ImprovesWith G ε (cFrom K₁ c₁) (nFrom K₁ c₁ n₀) n f s.plain C (s'.detWith M) (d * (M.length.size + 1)))
    (runs : Runs (InStep (cFrom K₁ c₁) (nFrom K₁ c₁ n₀)) (s'.detWith M) (d * (M.length.size + 1))) :
    (improver K₁ c₁ n₀ (s, C, s', d)).Meets G M ε n Runs := by
  dsimp only [Improver.Meets, improver]
  exact ⟨pos, lt, one_le_cFrom, ⟨f, h⟩, s'.plugged_detWith, runs⟩

private theorem improves_of_meets (h : ∃ᵈ (s : Machine.Source) (C : ℕ) (s' : Tape.Source) (d : ℕ),
    (improver K₁ c₁ n₀ (s, C, s', d)).Meets G M ε n Runs) :
    ∃ ε c : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ c ∧ Improves (QuasiLinearReduction G) ε c :=
  have ⟨_, _, _, _, pos, lt, one_le, ⟨f, h⟩, _⟩ := h
  ⟨ε, _, pos, lt, mod_cast one_le, _, n, f, ⟨_, _, h.par⟩, h.range, _, _, h.red⟩

end

section
variable {I' : ℕ × ℕ → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
  {P' : ∀ i, Search (I' i) (O' i)} {M : Crypto.Prog Empty Empty} {d : ℕ} {R : Making G}

section
variable (K c θ K₁ θ₁ c₁ n₀ e P' M d R)

/-- `FromSvp`, with the data of the programs after the hypotheses. -/
abbrev ImprovedSvp [Circuits] : Prop := θ₁ * K₁ < 2 →
  NearLinearReduction G (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) P' M d →
  ∃ᵈ (s : Machine.Source) (C : ℕ) (s' : Tape.Source) (d' : ℕ), (improver K₁ c₁ n₀ (s, C, s', d')).Meets G M
    (1 - θ₁ * K₁ / 2) (rankAt K₁ c₁ ·.1 - 1) (SvpRuns K₁ θ₁ c₁ e G · R M d cSvp)

/-- The same for `FromSivp`. -/
abbrev ImprovedSivp : Prop := 2 * θ₁ * K₁ < 1 →
  NearLinearReduction G (InBetter K c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) P' M d →
  ∃ᵈ (s : Machine.Source) (C : ℕ) (s' : Tape.Source) (d' : ℕ), (improver K₁ c₁ n₀ (s, C, s', d')).Meets G M
    (1 - 2 * θ₁ * K₁) (rankAt K₁ c₁ ·.1) (SivpRuns K₁ c₁ G · R M d)

end

variable (H : RoundedUp K c θ K₁ θ₁ c₁)
include H

/-- P03 Corollary 21.3, item (a): a reduction that calls the given one. -/
theorem improvedSvp [Circuits] [TurnsIn G] (he : e ≤ 1) (solver : Serves K₁ c₁ n₀ P' (parSvp K₁ c₁ e) R) :
    ImprovedSvp K c θ K₁ θ₁ c₁ n₀ e P' M d R := fun hθ red => by
  classical
  have ε_pos : (0 : ℝ) < 1 - θ₁ * K₁ / 2 := by linarith [show (θ₁ * K₁ : ℝ) < 2 from mod_cast hθ]
  obtain ⟨given, room, U, called⟩ := red.exists_called
  let dom := InStep (cFrom K₁ c₁) (nFrom K₁ c₁ n₀)
  have hn : Poly (.of (ℕ × ℕ)) fun i => rankAt K₁ c₁ i.1 - 1 := by poly
  obtain ⟨s₀, C, par⟩ := Poly.exists_fp (x := fun i : Subtype dom => i.1)
    (f := fun i => (rankAt K₁ c₁ i.1.1 - 1, expSvp θ₁ c₁ e i)) (by poly [expSvp])
  let Γ := Roomy dom fun i => rankAt K₁ c₁ i.1 - 1
  have S : Stepped _ _ Γ _ :=
    stepped_roomy fun i hi => H.le_cFrom_mul (n₀ := n₀) (n := rankAt K₁ c₁ i.1 - 1) hi (by omega)
  have hg := S.exp.un_add ((Poly.un_const e).un_mul ((Poly.const 2).un_clog S.rank.toPoly))
  obtain ⟨s, U₃, hs, sivp, made⟩ := yields_sivp (G := G) (Roomy.polyU_rank hn) Roomy.polyU_bound
    ((Poly.const 2).rat_pow (polyU_expAt (θ₁ := θ₁) (c₁ := c₁) S.rank.toPoly hg)) (fun _ => one_le_pow₀ one_le_two)
    fun p => Nat.le_sub_one_of_lt (lt_of_le_of_lt (Nat.le_add_left ..) (H.scale (S.mem p).1).large)
  have hp : Poly Γ fun p => parSvp K₁ c₁ e p.1.i := S.poly_parSvp
  obtain ⟨a, U₁, ha, ranks, how⟩ := solver S (((hs.un_add hp.bitsOf.un_length).un_add (.un_const 2)).un_pow d)
  have rounded (p : Γ.ι) : (SVP (rankAt K₁ c₁ p.1.i.1 - 1 + 1)
      (2 ^ expAt θ₁ c₁ p.1.i.1 (p.1.i.2 + e * Nat.clog 2 p.1.i.1) : ℚ)).Sub (SVP (parSvp K₁ c₁ e p.1.i).1
        ((parSvp K₁ c₁ e p.1.i).1 ^ c * (2 ^ (parSvp K₁ c₁ e p.1.i).2) ^ θ)) := by
    have le := (H.pred_add_one (S.mem p)).trans_le (H.scale (S.mem p).1).le
    exact sub_SVP ((H.factor_le (Nat.le_add_left ..) le).trans_eq (by push_cast; rfl))
  have whole : Draft given Γ (fun p V => ImplementsSolver V (SIVP p.1.i.1 (2 ^ p.1.i.2)) (a p))
      (fun p V => ImplementsSolver V (SIVP (rankAt K₁ c₁ p.1.i.1 - 1) (2 ^ expSvp θ₁ c₁ e p.1.i)) p.1.b)
      (fun p => fromSvp room (parSvp K₁ c₁ e p.1.i) (s p) (U₁ p) (U₃ p))
      fun p V => U₃ p (U (parSvp K₁ c₁ e p.1.i) (s p + bitSize (parSvp K₁ c₁ e p.1.i)) (U₁ p V)) := by
    refine .known [21, 3, 1] hp fun known => ?_
    have first := Draft.step (g := given) [21, 3, 2] ranks
    have second := called.rewrite known hs.weaken fun p => H.inBetter_parSvp (S.mem p.1) he
    have third := Draft.step (g := given) [21, 3, 3] sivp
    exact (first.le Ctx.Le.refl.ext (fun _ _ => id) fun _ _ => id).bind (second.bind (third.le Ctx.Le.refl.ext
      (fun p _ h => h.mono (rounded p.1) le_rfl) fun p _ h => h.mono (sub_SIVP (H.factor_sivp_le (S.mem p.1))) le_rfl))
  obtain ⟨s', d', red', enacts⟩ := whole.exists_prog_roomy (P' := fun i => SIVP i.1 (2 ^ i.2))
    (P := fun i => SIVP (rankAt K₁ c₁ i.1 - 1) (2 ^ expSvp θ₁ c₁ e i)) hn ha called.spec
  let at' {α : Type} (F : Γ.ι → α) (x : α) i b := if h : (dom i ∧ bitSize i ≤ b) ∧ rankAt K₁ c₁ i.1 - 1 ≤ b then
    F ⟨⟨i, b, h.1.1, h.1.2⟩, h.2⟩ else x
  refine ⟨s₀, C, s', d', meets_improver ε_pos (by linarith [H.product_pos]) ⟨par C le_rfl, fun i hi => ?_, red'⟩ ⟨room,
    at' s 0, at' U₁ id, at' U₃ id, fun i b V mem le (roomy : rankAt K₁ c₁ i.1 - 1 ≤ b) hV => ?_⟩⟩
  · have half_le : (θ₁ / 2 : ℝ) ≤ 1 := (div_le_one two_pos).2 (mod_cast H.θ₁_le hθ)
    exact H.range hi (by omega) (Nat.sub_le ..) (by ring) (div_nonneg H.θ₁_nonneg zero_le_two) half_le
      (by unfold cFrom; omega) (H.expSvp_le he hθ (H.scale hi.1).two_le)
  · simp only [at', dom, mem, le, roomy, and_self, dite_true]
    let p : Γ.ι := ⟨⟨i, b, mem, le⟩, roomy⟩
    obtain ⟨runs, solves⟩ := enacts p V hV
    have returned := called.returns _ _ _ ⟨H.inBetter_parSvp mem he, Nat.le_add_left ..⟩ (ranks.post p V solves)
    exact ⟨runs, how p V solves, _, returned.mono le_rfl le_rfl fun V₂ h =>
      made p V₂ (h.1.mono (rounded p) (Nat.le_add_right ..))⟩

omit [Gates.Lawful G] in
/-- P03 Corollary 21.3, item (b): the same. -/
theorem improvedSivp (solver : Serves K₁ c₁ n₀ P' (parSivp K₁ c₁) R) :
    ImprovedSivp K c θ K₁ θ₁ c₁ n₀ P' M d R := fun lt_one red => by
  classical
  have hθ : θ₁ * K₁ < 1 / 2 := by linarith
  have ε_pos : (0 : ℝ) < 1 - 2 * θ₁ * K₁ := sub_pos.2 (mod_cast lt_one)
  obtain ⟨given, room, U, called⟩ := red.exists_called
  let dom := InStep (cFrom K₁ c₁) (nFrom K₁ c₁ n₀)
  obtain ⟨s₀, C, par⟩ := Poly.exists_fp (x := fun i : Subtype dom => i.1)
    (f := fun i => (rankAt K₁ c₁ i.1.1, expSivp θ₁ c₁ i)) (by poly [expSivp, svpExp])
  let Γ := Roomy dom fun i => rankAt K₁ c₁ i.1
  have S : Stepped _ _ Γ _ :=
    stepped_roomy fun i hi => H.le_cFrom_mul (n₀ := n₀) (n := rankAt K₁ c₁ i.1) hi (Nat.le_succ _)
  have hp : Poly Γ fun p => parSivp K₁ c₁ p.1.i := S.poly_parSivp
  have hb : PolyU Γ (·.1.b) := Roomy.polyU_bound
  obtain ⟨a, U₁, ha, ranks, how⟩ := solver S (((hb.un_add hp.bitsOf.un_length).un_add (.un_const 2)).un_pow d)
  have rounded (p : Γ.ι) : (SIVP (rankAt K₁ c₁ p.1.i.1) (2 ^ expSivp θ₁ c₁ p.1.i)).Sub
      (SIVP (parSivp K₁ c₁ p.1.i).1 ((parSivp K₁ c₁ p.1.i).1 ^ c * (2 ^ (parSivp K₁ c₁ p.1.i).2) ^ θ)) :=
    have scale := H.scale (S.mem p).1
    sub_SIVP (H.factor_le (le_trans (Nat.le_add_left ..) scale.large) scale.le)
  have whole : Draft given Γ (fun p V => ImplementsSolver V (SIVP p.1.i.1 (2 ^ p.1.i.2)) (a p))
      (fun p V => ImplementsSolver V (SIVP (rankAt K₁ c₁ p.1.i.1) (2 ^ expSivp θ₁ c₁ p.1.i)) p.1.b)
      (fun p => fromSivp room (parSivp K₁ c₁ p.1.i) p.1.b (U₁ p))
      fun p V => U (parSivp K₁ c₁ p.1.i) (p.1.b + bitSize (parSivp K₁ c₁ p.1.i)) (U₁ p V) := by
    refine .known [21, 3, 8] hp fun known => ?_
    have first := Draft.step (g := given) [21, 3, 9] ranks
    have second := called.rewrite known hb.weaken fun p => H.inBetter_parSivp (S.mem p.1)
    exact (first.le Ctx.Le.refl.ext (fun _ _ => id) fun _ _ => id).bind
      (second.mono (fun _ _ => id) fun p _ h => h.mono (rounded p.1) le_rfl)
  obtain ⟨s', d', red', enacts⟩ := whole.exists_prog_roomy (P' := fun i => SIVP i.1 (2 ^ i.2))
    (P := fun i => SIVP (rankAt K₁ c₁ i.1) (2 ^ expSivp θ₁ c₁ i)) (by poly) ha called.spec
  refine ⟨s₀, C, s', d', meets_improver ε_pos (by linarith [H.product_pos]) ⟨par C le_rfl, fun i hi => ?_, red'⟩ ⟨room,
    fun i b => if h : (dom i ∧ bitSize i ≤ b) ∧ rankAt K₁ c₁ i.1 ≤ b then U₁ ⟨⟨i, b, h.1.1, h.1.2⟩, h.2⟩ else id,
    fun i b V mem le (roomy : rankAt K₁ c₁ i.1 ≤ b) hV => ?_⟩⟩
  · have twice_le : 2 * θ₁ ≤ 1 := by linarith [H.θ₁_le hθ]
    exact H.range hi (Nat.le_succ _) le_rfl rfl (mul_nonneg zero_le_two H.θ₁_nonneg) (mod_cast twice_le)
      (by unfold cFrom; omega) (H.expSivp_le hθ (H.scale hi.1).two_le)
  · simp only [dom, mem, le, roomy, and_self, dite_true]
    exact (enacts ⟨⟨i, b, mem, le⟩, roomy⟩ V hV).imp_right (how _ V)

end

/-! ## The corollary -/

omit [Gates.Kitted G]
variable [Gates.Turned G]

variable (G) in
/-- The six cases of `ImprovedBy`. -/
theorem improved : ∃ _ : Circuits, P02.Turns.Quick G ∧ ∀ K c θ K₁ θ₁ c₁ n₀ d M, RoundedUp K c θ K₁ θ₁ c₁ →
    let ranks (i : ℕ × ℕ) (r : ℕ) := 1 ≤ r ∧ r ≤ K * i.1 + c
    (∀ r : ℕ × ℕ → ℕ, (∀ i, InBetter K c n₀ i → ranks i (r i)) →
      ImprovedSvp K c θ K₁ θ₁ c₁ n₀ 0 (fun i => SIVP (r i) (2 ^ i.2)) M d (sivpRanks G) ∧
      ImprovedSvp K c θ K₁ θ₁ c₁ n₀ 1 (fun i => GapSVPAll (r i) (2 ^ i.2)) M d (gapRanks G) ∧
      ImprovedSivp K c θ K₁ θ₁ c₁ n₀ (fun i => SVP (r i) (2 ^ i.2)) M d (svpRanks G)) ∧
    ImprovedSvp K c θ K₁ θ₁ c₁ n₀ 0 (fun i => .all (ranks i) (SIVP · (2 ^ i.2))) M d
      (sivpWritten G fun i => ranks (parSvp K₁ c₁ 0 i)) ∧
    ImprovedSvp K c θ K₁ θ₁ c₁ n₀ 1 (fun i => .all (ranks i) (GapSVPAll · (2 ^ i.2))) M d
      (gapWritten G fun i => ranks (parSvp K₁ c₁ 1 i)) ∧
    ImprovedSivp K c θ K₁ θ₁ c₁ n₀ (fun i => .all (ranks i) (SVP · (2 ^ i.2))) M d
      (svpWritten G fun i => ranks (parSivp K₁ c₁ i)) :=
  have ⟨τ, _⟩ := exists_turnsIn G
  ⟨τ, TurnsIn.quick, fun _ _ _ _ _ _ _ _ _ H => ⟨fun _ hr => ⟨improvedSvp H zero_le_one (serves_sivp H hr),
    improvedSvp H le_rfl (serves_gap H hr), improvedSivp H (serves_svp H hr)⟩,
    improvedSvp H zero_le_one (serves_sivp_all H), improvedSvp H le_rfl (serves_gap_all H),
    improvedSivp H (serves_svp_all H)⟩⟩

/-- The numbers are rounded in each of the three cases. -/
private theorem improvable_of_cases (c : ℝ) (hK : 1 ≤ K) (hθ : 0 ≤ θ) {X₁ X₂ X₃ : Prop}
    (h : θ * K < 2 ∧ X₁ ∨ θ * K < 2 ∧ X₂ ∨ 2 * θ * K < 1 ∧ X₃)
    (cases : ∀ {K₁ θ₁ c₁}, RoundedUp K c θ K₁ θ₁ c₁ → θ₁ * K₁ < 2 ∧ (X₁ ∨ X₂) ∨ 2 * θ₁ * K₁ < 1 ∧ X₃ →
      ∃ ε c' : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ c' ∧ Improves (QuasiLinearReduction G) ε c') :
    Improvable (QuasiLinearReduction G) := by
  suffices improvement : ∃ ε c' : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ c' ∧ Improves (QuasiLinearReduction G) ε c' from
    have ⟨ε, c', pos, lt, one_le, improves⟩ := improvement
    ⟨improvement, better ε c' pos lt one_le improves⟩
  rw [← or_assoc, ← and_or_left] at h
  obtain ⟨lt, h⟩ | ⟨lt, h⟩ := h
  · obtain ⟨K₁, θ₁, c₁, H, lt⟩ := exists_rounded c hK hθ lt
    exact cases H (.inl ⟨mod_cast lt, h⟩)
  · obtain ⟨K₁, θ₁, c₁, H, lt⟩ := exists_rounded (t := 1 / 2) c hK hθ (by linarith)
    exact cases H (.inr ⟨mod_cast (by linarith : (2 * θ₁ * K₁ : ℝ) < 1), h⟩)

/-- P03 Corollary 21.3. Non-vacuity: `eventually_inBetter`, `total_GapSVPAll`, `QuasiLinearReduction.refl`,
`exists_rounded`. -/
theorem betterFrom : BetterFrom (QuasiLinearReduction G) (QuasiLinearReduction G) := by
  obtain ⟨_, -, cases⟩ := improved G
  refine fun K c θ n₀ r hK _ hθ hr h => improvable_of_cases c hK hθ h fun H => ?_
  rintro (⟨lt, ⟨M, d, red⟩ | ⟨M, d, red⟩⟩ | ⟨lt, M, d, red⟩) <;>
    obtain ⟨sivp, gap, svp⟩ := (cases _ _ _ _ _ _ n₀ d M H).1 r hr
  exacts [improves_of_meets (sivp lt red), improves_of_meets (gap lt red), improves_of_meets (svp lt red)]

/-- P03 Corollary 21.3 for solvers in several ranks. -/
theorem betterFromAll : BetterFromAll (QuasiLinearReduction G) (QuasiLinearReduction G) := by
  obtain ⟨_, -, cases⟩ := improved G
  refine fun K c θ n₀ hK _ hθ h => improvable_of_cases c hK hθ h fun H => ?_
  rintro (⟨lt, ⟨M, d, red⟩ | ⟨M, d, red⟩⟩ | ⟨lt, M, d, red⟩) <;>
    obtain ⟨-, sivp, gap, svp⟩ := cases _ _ _ _ _ _ n₀ d M H
  exacts [improves_of_meets (sivp lt red), improves_of_meets (gap lt red), improves_of_meets (svp lt red)]

/-- P03 Theorem 21.2 for black-box reductions. -/
theorem better_blackBox : Better (BlackBox G) := fun ε c hε hε' hc ⟨n₀, n, f, fp, range, red⟩ => by
  have exp_le i (hi : InStep c n₀ i) : i.2 ≤ 2 * c * n i := by
    have rank_le : (i.1 : ℝ) ≤ c * n i := (div_le_iff₀' (by linarith)).1 (range i hi).1
    have : (i.2 : ℝ) ≤ 2 * i.1 := mod_cast hi.2.2.trans (by omega)
    linarith
  have tame := tame_of_fits (P := fun i => SIVP (n i) (2 ^ f i)) (P' := fun i => SIVP i.1 (2 ^ i.2)) (fun _ _ h => h)
    exp_le (fun _ _ => total_SIVP (one_le_pow₀ one_le_two)) fun _ => fits_SIVP le_rfl
  exact better ε c hε hε' hc ⟨n₀, n, f, fp, range, fromBlackBox tame red⟩

/-- P03 Corollary 21.3 for black-box reductions. -/
theorem betterFrom_blackBox : BetterFrom (BlackBox G) (QuasiLinearReduction G) := fun K c θ n₀ r hK hc hθ hr h => by
  have one_le (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine betterFrom K c θ n₀ r hK hc hθ hr (h.imp (.imp_right (fromBlackBox ?_))
    (.imp (.imp_right (fromBlackBox ?_)) (.imp_right (fromBlackBox ?_)))) <;>
    refine tame_of_fits (fun _ _ h => h) (fun _ h => h.2.2) (fun i hi => ?_) fun _ => ?_
  exacts [total_SIVP (one_le _), fits_SIVP le_rfl, total_GapSVPAll (one_le _), fits_bool _ (two_le_solBd _),
    total_SVP (hr i hi).1 (one_le _), fits_SVP le_rfl]

/-- The same for reductions that call the solver in several ranks. -/
theorem betterFromAll_blackBox : BetterFromAll (BlackBox G) (QuasiLinearReduction G) := fun K c θ n₀ hK hc hθ h => by
  have one_le (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine betterFromAll K c θ n₀ hK hc hθ (h.imp (.imp_right (fromBlackBox ?_))
    (.imp (.imp_right (fromBlackBox ?_)) (.imp_right (fromBlackBox ?_)))) <;>
    refine tame_of_fits (fun _ _ h => h) (fun _ h => h.2.2) (fun _ _ => Search.total_all fun _ rank => ?_) fun i => ?_
  exacts [total_SIVP (one_le _), Search.Fits.all (A := (SIVP · (2 ^ i.2))) fun _ _ => fits_SIVP le_rfl,
    total_GapSVPAll (one_le _), fits_bool _ (two_le_solBd _), total_SVP rank.1 (one_le _),
    Search.Fits.all (A := (SVP · (2 ^ i.2))) fun _ _ => fits_SVP le_rfl]

end QL.P03
