/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Time.Iterate
import QL.P02.Decoder.Coupling
public import QL.Algo.Draw.Gaussian.Cont
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Appendix B.2: the choices of the programs

They are allowed by the changes (i)–(iv) and are computed in polynomial time. -/

public section

namespace QL.P02

open Euclid Real MeasureTheory Alg

variable {n m p r j : ℕ}

/-- The numbers of Section 21, from approximations with errors at most `2^(-j)`. -/
@[expose] noncomputable def arithAt (j n m : ℕ) (α δ : ℚ) : Arith ℚ :=
  let h := lnAt j (8 * lnAt j (4 * m / (δ * α)) / α ^ 2) / 2
  { h
    χ₀ := α / sqrtAt j 2
    τ := appUp (2 * π) (j + 1)
    s ϱ := sqrtAt j (α ^ 2 / (2 * n * ϱ ^ 2))
    start t := sqrtAt j (2 / (1 + t))
    top := expAt j h
    path := lnAt j
    batches p := ⌈32 * lnAt j (1 / p)⌉₊
    size := batchSize
    tries := tryCount }

namespace Job

variable (J : Job n)

/-- The real parameters; five further digits are for the numbers that are derived from several approximations. The
counts depend on them and are set in `counted` and `bits`. -/
@[expose] noncomputable def reals : Iter ℚ n :=
  let A := arithAt (J.j + 5) n J.m J.α J.δ
  let floor := sqrtAt (J.j + 5) (appUp (log (2 * n + 4 : ℕ) / π) (J.j + 8) * gsMaxSq J.B)
  { J with
    A, floor
    sigmaUp := sqrtAt (J.j + 5) (2 * etaQ J.j J.ε ^ 2 * gsMaxSq J.B)
    rhoUp := 10 * (A.top + etaQ J.j J.ε) * (max (J.q * J.ϱ) floor / J.q + sqrtAt (J.j + 5) (gsMaxSq J.B))
    count := 0, tests := 0, runs := 0 }

/-- The same with the number `N`. -/
@[expose] noncomputable def counted : Iter ℚ n :=
  let P := J.reals.setup J.q
  let ray (c : ℚ) := P.A.vecs J.m (P.A.size (K0 J.m n ^ 2) (P.θ₀ / c)) 2
  { J.reals with
    count := max (ray 240) (max (ray (24000 * n ^ 2)) (P.A.pathCount n J.m J.δ (P.A.path (J.reals.rhoUp / J.ϱ)))) }

/-- The choices of the programs. -/
@[expose] noncomputable def bits : Choices J.k J.m J.q J.B.length :=
  let residue := Draw.unifMod J.q (J.j + Nat.size (J.m * J.k + J.k))
  { J.counted with
    tests := ⌈2 * (lnAt J.j (5 / J.counted.ε₀ J.q) + 2.1 * n) / J.counted.f₀⌉₊
    runs := ⌈54 * (J.B.length + lnAt J.j (1 / J.counted.ε₀ J.q))⌉₊
    factor h := (Draw.unif (h.num.toNat * 2 ^ J.j) J.j).bind fun x => .pure (expAt J.j ((x / h.den : ℕ) / 2 ^ J.j))
    noise χ := (Draw.cont J.j).bind fun x => .pure (χ * x)
    bit := (Draw.flips 1).bind fun x => .pure (x 0)
    rerand := (tab fun _ => tab fun _ => residue).bind fun a => (tab fun _ => residue).bind fun z =>
      .pure (.of J.B.length a z)
    onX r := Draw.kleinZ (gramL J.B) 0 (r ^ 2) J.j
    onG l s := drawG J.B l (s ^ 2) J.j }

end Job

/-- The choices of the programs, for all inputs. -/
@[expose, reducible] noncomputable def Rounding.bits : Rounding := ⟨Job.bits⟩

attribute [local instance] Rounding.bits

/-! ## The numbers of Section 21 -/

section
variable {α δ : ℚ} (m_pos : 1 ≤ m) (α_pos : (0 : ℝ) < α) (α_lt : (α : ℝ) < 1) (δ_pos : (0 : ℝ) < δ) (δ_le : (δ : ℝ) ≤ 1)
include m_pos α_pos α_lt δ_pos δ_le

private theorem len_mem : ((arithAt j n m α δ).h : ℝ) ∈ Set.Icc (lenH m δ α) (lenH m δ α + 2⁻¹ ^ j) := by
  have one_le : 1 ≤ log (4 * m / (δ * α)) := by logs
  obtain ⟨inner_ge, inner_le⟩ := lnAt_mem_add j (4 * m / (δ * α))
  obtain ⟨outer_ge, outer_le⟩ := lnAt_mem_add j (8 * lnAt j (4 * m / (δ * α)) / α ^ 2)
  have exact_eq : lenH m δ α = log (8 * log (4 * m / (δ * α)) / α ^ 2) / 2 := by logs [lenH, alphaUp]
  simp only [arithAt, exact_eq]
  push_cast at *
  have inner : Above (2⁻¹ ^ j / 2) (lnAt j (4 * m / (δ * α))) (log (4 * m / (δ * α))) :=
    ⟨inner_ge, by logs⟩
  obtain ⟨log_ge, log_le⟩ := ((inner.const_mul (c := 8) (by norm_num)).mul_const (c := (α ^ 2)⁻¹)
    (by positivity)).log_mem (by positivity)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at log_ge log_le
  constructor <;> num

private theorem above_len : Above (2⁻¹ ^ j) (arithAt j n m α δ).h (lenH m δ α) := by
  obtain ⟨lower, upper⟩ := len_mem (j := j) (n := n) m_pos α_pos α_lt δ_pos δ_le
  exact ⟨lower, by logs [one_le_lenH m_pos α_pos α_lt δ_pos δ_le]⟩

/-- The numbers are allowed by (iii), for every precision up to that of the approximations. -/
theorem changeReal_arithAt {j' : ℕ} (le : j ≤ j') : ChangeReal (arithAt j' n m α δ) n m α δ j := by
  have β_le : (2⁻¹ : ℝ) ^ j' ≤ 2⁻¹ ^ j := half_pow_le le
  have len := above_len (j := j') (n := n) m_pos α_pos α_lt δ_pos δ_le
  have len_nonneg : 0 ≤ lenH m δ α := zero_le_one.trans (one_le_lenH m_pos α_pos α_lt δ_pos δ_le)
  have log_pos {x : ℚ} (hx : 1 < x) : 0 < log x := log_pos (mod_cast hx)
  refine
    { τ := (above_appUp (m := 0) (by linarith [pi_gt_three])).within β_le (by positivity) (by positivity)
      s ϱ hϱ := (above_sqrtAt j' (by positivity [re_pos.2 hϱ]) ?_).mono β_le (by positivity [re_pos.2 hϱ])
      path x hx := (above_lnAt j' hx).mono β_le (log_pos hx).le
      batches p pos lt := ?_
      size v e _ := ?_
      tries _ := ⟨le_rfl, Nat.le_mul_of_pos_left _ two_pos⟩
      χ₀ := ?_
      h := len.within β_le (by positivity) len_nonneg
      start t ht := ?_
      top := .inr (((above_expAt j' (Rat.cast_nonneg.1 (len_nonneg.trans len.1))).mono β_le (exp_nonneg _)).factor
        (len_nonneg.trans len.1)) }
  · rw [div_pow, mul_pow, sq_sqrt (by positivity)]
    simp
  · have one_lt : 1 < 1 / p := (one_lt_div pos).2 lt
    have scaled := ((above_lnAt j' one_lt).const_mul (c := 32) (by norm_num)).count (half_pow_le_one _)
      (by positivity [log_pos one_lt])
    simpa [arithAt, ← ceil_re (K := ℚ)] using scaled
  · simpa [arithAt, batchSize, ← ceil_re (K := ℚ)] using Count.ceil (5 * re v / re e ^ 2)
  · have root := (above_sqrtAt j' (x := 2) (sqrt_nonneg 2) (by simp)).div (by positivity) α_pos.le
    simpa [arithAt] using root.mono β_le (by positivity)
  · have t_mem : re t ∈ Set.Icc (0 : ℝ) 1 := ⟨re_nonneg.2 ht.1, by simpa using re_le_re.2 ht.2⟩
    have one_le : 1 ≤ √(2 / (1 + re t)) := by logs
    refine Above.factor ?_ (log_nonneg one_le)
    rw [exp_log (by linarith)]
    refine (above_sqrtAt j' (sqrt_nonneg _) ?_).mono β_le (sqrt_nonneg _)
    rw [sq_sqrt (by positivity [t_mem.1])]
    simp

end

/-- A slightly longer path needs at most twice as many vectors for a batch. -/
private theorem vecCount_le_two_mul {c H H' : ℚ} (large : 20 ≤ c * H ^ 2) (le : c * H' ^ 2 ≤ 1.2 * (c * H ^ 2)) :
    vecCount m ⌈c * H' ^ 2⌉₊ 1 (tryCount (⌈c * H' ^ 2⌉₊ * 1)) ≤
      2 * vecCount m ⌈c * H ^ 2⌉₊ 1 (tryCount (⌈c * H ^ 2⌉₊ * 1)) := by
  have longer : (⌈c * H' ^ 2⌉₊ : ℚ) < 1.2 * (c * H ^ 2) + 1 :=
    (Nat.cast_le.2 (Nat.ceil_mono le)).trans_lt (Nat.ceil_lt_add_one (by linarith))
  have size_le : 4 * ⌈c * H' ^ 2⌉₊ ≤ 5 * ⌈c * H ^ 2⌉₊ :=
    Nat.cast_le (α := ℚ).1 (by push_cast; linarith [Nat.le_ceil (c * H ^ 2)])
  have size_pos : 0 < ⌈c * H ^ 2⌉₊ := Nat.ceil_pos.2 (by linarith)
  generalize ⌈c * H' ^ 2⌉₊ = s', ⌈c * H ^ 2⌉₊ = s at *
  have five_le : 5 ≤ Nat.clog 2 (32 * s) := by logs
  have tries_le : Nat.clog 2 (32 * s') ≤ Nat.clog 2 (32 * s) + 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
    linarith [Nat.le_pow_clog one_lt_two (32 * s)]
  have product : 4 * s' * (5 * Nat.clog 2 (32 * s')) ≤ 5 * s * (6 * Nat.clog 2 (32 * s)) :=
    Nat.mul_le_mul size_le (by omega)
  simp only [vecCount, tryCount, mul_one, ← mul_assoc 2]
  exact Nat.mul_le_mul_right _ (by nlinarith)

/-! ## The numbers of Section 22 -/

namespace Job.Ok

variable {J : Job n} (h : J.Ok)
include h

private theorem above_eta : Above (8 * 2⁻¹ ^ (J.j + 5)) (etaQ J.j J.ε) (integerSmoothing J.ε) :=
  above_etaQ _ (mod_cast h.ε_pos) (re_le_re.1 (h.ε_small.trans (by norm_num)))

private theorem above_floor :
    Above (3 * 2⁻¹ ^ (J.j + 5)) J.reals.floor (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B)) := by
  have quarter_le : 2⁻¹ ^ 2 ≤ log (2 * n + 4 : ℕ) / π := by logs
  have quotient := above_appUp (j := J.j + 5) quarter_le
  have gs_nonneg := maxGramSchmidtNorm_nonneg (fam J.B)
  have root : Above (2⁻¹ ^ (J.j + 5)) J.reals.floor
      (√(appUp (log (2 * n + 4 : ℕ) / π) (J.j + 8)) * maxGramSchmidtNorm (fam J.B)) := by
    refine above_sqrtAt _ (by positivity) ?_
    rw [mul_pow, sq_sqrt ((le_trans (by positivity) quarter_le).trans quotient.1), ← h.indep.gsMaxSq_eq, Rat.cast_mul]
  have rounded := root.trans ((quotient.sqrt (by positivity) (by positivity)).mul_const gs_nonneg) (by positivity)
  push_cast at rounded
  exact rounded.mono (by logs) (by positivity)

private theorem above_sigmaUp :
    Above (2⁻¹ ^ J.j) J.reals.sigmaUp (√2 * integerSmoothing J.ε * maxGramSchmidtNorm (fam J.B)) := by
  have gs_nonneg := maxGramSchmidtNorm_nonneg (fam J.B)
  have eta_pos := etaZ_pos h.ε_pos
  have root : Above (2⁻¹ ^ (J.j + 5)) J.reals.sigmaUp (√2 * etaQ J.j J.ε * maxGramSchmidtNorm (fam J.B)) := by
    refine above_sqrtAt _ (by positivity [eta_pos.trans_le h.above_eta.1]) ?_
    rw [mul_pow, mul_pow, sq_sqrt zero_le_two, ← h.indep.gsMaxSq_eq]
    simp
  exact (root.trans ((h.above_eta.const_mul (sqrt_nonneg 2)).mul_const gs_nonneg) (by positivity)).mono
    (by logs [h.eight_le]) (by positivity)

private theorem above_rhoUp : Above (2⁻¹ ^ J.j) J.reals.rhoUp (J.reals.exactUp J.m J.q) := by
  set L := lenH J.m J.δ J.α
  set g := maxGramSchmidtNorm (fam J.B)
  set P := √(log (2 * n + 4) / π) * g
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, 2⁻¹ ^ (J.j + 5) = γ := ⟨_, rfl⟩
  have γ_eq : (2⁻¹ : ℝ) ^ J.j = 32 * γ := by rw [← hγ]; ring
  have γ_pos : 0 < γ := by rw [← hγ]; positivity
  have small : 32 * γ ≤ 2⁻¹ ^ 8 := γ_eq ▸ half_pow_le h.eight_le
  have gs_nonneg : 0 ≤ g := maxGramSchmidtNorm_nonneg _
  have eta_pos : 0 < integerSmoothing J.ε := etaZ_pos h.ε_pos
  have ϱ_pos : (0 : ℝ) < J.ϱ := mod_cast h.ϱ_pos
  have len : (J.reals.A.h : ℝ) ∈ Set.Icc L (L + γ) := hγ ▸ len_mem h.m_pos h.α_pos h.α_lt h.δ_pos h.δ_le
  have top : Above γ J.reals.A.top (exp J.reals.A.h) :=
    hγ ▸ above_expAt _ (Rat.cast_nonneg.1 ((zero_le_one.trans h.one_le_lenH).trans len.1))
  have exp_len : Above (2 * γ) (exp J.reals.A.h) (exp L) := by
    refine ⟨exp_le_exp.2 len.1, (exp_le_exp.2 len.2).trans ?_⟩
    rw [exp_add, mul_comm]
    gcongr
    exact exp_le_one_add_two_mul γ_pos.le (by linarith)
  have factor : Above (8 * γ) (J.reals.A.top + etaQ J.j J.ε) (exp L + integerSmoothing J.ε) :=
    ((top.trans exp_len γ_pos.le).mono (by nlinarith) (exp_nonneg _)).add (hγ ▸ h.above_eta)
  have first : Above (3 * γ) (max (J.q * J.ϱ) J.reals.floor) (max (J.q * J.ϱ) P) :=
    (Above.refl (by positivity) (by positivity)).max (hγ ▸ h.above_floor) (by positivity)
  have gs : Above γ (sqrtAt (J.j + 5) (gsMaxSq J.B)) g := hγ ▸ above_sqrtAt _ gs_nonneg h.indep.gsMaxSq_eq
  have width := (first.mul_const (inv_pos.2 h.q0).le).add (gs.mono (by linarith) gs_nonneg)
  have product := factor.mul width (by positivity) (by positivity) (by positivity)
  have rho := (product.const_mul (c := 10) (by norm_num)).mono (by nlinarith : _ ≤ 32 * γ) (by positivity)
  rw [γ_eq]
  simpa [Job.reals, arithAt, Iter.exactUp_eq, div_eq_mul_inv, mul_assoc, L, P, g] using rho

private theorem nine_le : 9 ≤ J.reals.rhoUp / J.ϱ := by
  have width : (J.ϱ : ℝ) ≤ max (J.q * J.ϱ : ℝ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B)) / J.q :=
    (le_div_iff₀' h.q0).2 (le_max_left ..)
  have le_exact : 10 * (0 + 1) * (J.ϱ + 0) ≤ J.reals.exactUp J.m J.q :=
    mul_le_mul (by gcongr; exacts [exp_nonneg _, h.one_le_etaZ]) (add_le_add width (maxGramSchmidtNorm_nonneg _))
      (by num [h.ϱ_pos]) (by positivity [etaZ_pos h.ε_pos])
  logs [h.above_rhoUp.1, h.ϱ_pos]

/-- The number of vectors for a batch on a path, as a function of its length. -/
private theorem exists_pathCount_eq : ∃ c : ℚ, 20 ≤ c ∧ ∀ H, J.reals.A.pathCount n J.m J.δ H =
    vecCount J.m ⌈c * H ^ 2⌉₊ 1 (tryCount (⌈c * H ^ 2⌉₊ * 1)) := by
  refine ⟨10 * K0 J.m n / (varpi J.δ / (300 * n ^ 2)) ^ 2, ?_, fun H => ?_⟩
  · unfold K0 varpi
    logs [h.δ_pos, h.δ_le, h.two_le, h.m_pos]
  · have size : (J.reals.setup J.q).A.size (2 * H ^ 2 * K0 J.m n) (varpi J.δ / (300 * n ^ 2)) =
        ⌈10 * K0 J.m n / (varpi J.δ / (300 * n ^ 2)) ^ 2 * H ^ 2⌉₊ := congrArg Nat.ceil (by ring)
    exact size ▸ rfl

private theorem le_count {N : ℕ} (drawn : J.reals.Drawn J.m N) : N ≤ J.counted.count := by
  obtain ⟨c, hc, rfl⟩ | ⟨x, hx, le, rfl⟩ := drawn
  · rcases List.mem_pair.1 hc with rfl | rfl
    exacts [le_max_left .., le_max_of_le_right (le_max_left ..)]
  refine le_max_of_le_right (le_max_of_le_right ?_)
  obtain ⟨c, c_ge, count_eq⟩ := h.exists_pathCount_eq
  have len_nonneg : 0 ≤ lnAt (J.j + 5) x :=
    mod_cast (log_nonneg (mod_cast hx.le)).trans (above_lnAt (J.j + 5) hx).1
  have len_le : lnAt (J.j + 5) x ≤ lnAt (J.j + 5) (J.reals.rhoUp / J.ϱ) := by
    rw [← Rat.cast_le (K := ℝ)]
    exact le.trans (Rat.cast_div (α := ℝ) J.reals.rhoUp J.ϱ ▸ (lnAt_mem_add (J.j + 5) (J.reals.rhoUp / J.ϱ)).1)
  have size_le : ⌈c * lnAt (J.j + 5) x ^ 2⌉₊ ≤ ⌈c * lnAt (J.j + 5) (J.reals.rhoUp / J.ϱ) ^ 2⌉₊ :=
    Nat.ceil_mono (by gcongr)
  refine (count_eq _).trans_le (le_trans ?_ (count_eq _).ge)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ size_le)
    (Nat.clog_mono_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size_le))))

/-- A path of nearly the largest length. -/
private theorem exists_long_path : ∃ x, 1 < x ∧ (lnAt (J.j + 5) x : ℝ) ≤ log (J.reals.rhoUp / J.ϱ) ∧
    1 ≤ lnAt (J.j + 5) x ^ 2 ∧ lnAt (J.j + 5) (J.reals.rhoUp / J.ϱ) ^ 2 ≤ 1.2 * lnAt (J.j + 5) x ^ 2 := by
  have nine_le := h.nine_le
  have small : (2⁻¹ : ℝ) ^ (J.j + 5) ≤ 2⁻¹ ^ 5 := half_pow_le (by omega)
  rw [← Rat.cast_div]
  generalize J.reals.rhoUp / J.ϱ = y at *
  have two_le : 2 ≤ log y := by logs
  have step : log 1.1 ∈ Set.Icc (1 / 11) 0.1 := by interval
  obtain ⟨le_short, short_le⟩ := lnAt_mem_add (J.j + 5) (y / 1.1)
  obtain ⟨le_long, long_le⟩ := lnAt_mem_add (J.j + 5) y
  rw [Rat.cast_div, log_div (by num) (by norm_num), show ((1.1 : ℚ) : ℝ) = 1.1 by norm_num] at le_short short_le
  refine ⟨y / 1.1, (one_lt_div (by norm_num)).2 (by linarith), by linarith [step.1], ?_, ?_⟩ <;>
    rw [← Rat.cast_le (K := ℝ)] <;> push_cast
  · exact one_le_pow₀ (by linarith [step.2])
  · calc (lnAt (J.j + 5) y : ℝ) ^ 2 ≤ (1.09 * lnAt (J.j + 5) (y / 1.1)) ^ 2 := by gcongr <;> linarith [step.2]
      _ ≤ _ := by nlinarith [sq_nonneg (lnAt (J.j + 5) (y / 1.1) : ℝ)]

private theorem count_le {x : ℕ} (greatest : ∀ N, J.reals.Drawn J.m N → N ≤ x) : J.counted.count ≤ 2 * x := by
  have ray (c) (hc) := (greatest _ (.inl ⟨c, hc, rfl⟩)).trans (Nat.le_mul_of_pos_left x two_pos)
  refine max_le (ray _ (by simp)) (max_le (ray _ (by simp)) ?_)
  obtain ⟨c, c_ge, count_eq⟩ := h.exists_pathCount_eq
  obtain ⟨y, one_lt, short, one_le, close⟩ := h.exists_long_path
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (greatest _ (.inr ⟨y, one_lt, short, rfl⟩)))
  refine (count_eq _).trans_le (le_trans ?_ (Nat.mul_le_mul_left 2 (count_eq _).ge))
  exact vecCount_le_two_mul (H := lnAt (J.j + 5) y) (H' := lnAt (J.j + 5) (J.reals.rhoUp / J.ϱ)) (by nlinarith)
    (by nlinarith)

theorem changeReal : ChangeRealIter J.iter J.m J.q J.j := by
  have real : ChangeReal J.reals.A n J.m J.α J.δ J.j :=
    changeReal_arithAt h.m_pos h.α_pos h.α_lt h.δ_pos h.δ_le (Nat.le_add_right J.j 5)
  have β_pos : (0 : ℝ) < 2⁻¹ ^ J.j := by positivity
  have floor : Above (2⁻¹ ^ J.j) J.reals.floor (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B)) :=
    h.above_floor.mono (by rw [pow_add]; linarith) (by positivity)
  have rho : Within (2⁻¹ ^ J.j) J.reals.rhoUp (J.reals.exactUp J.m J.q) :=
    h.above_rhoUp.within le_rfl (by positivity) (J.reals.exactUp_nonneg J.m J.q h.ε_pos)
  obtain ⟨η, le, -, η_le, -⟩ := exists_error (mod_cast h.ε_pos) h.prec
  have near : J.iter.Near J.k J.m J.q η := h.iter.near real floor h.above_sigmaUp rho le η_le
  obtain ⟨x, greatest⟩ := near.exists_isGreatest_drawn
  have count : ∃ x, IsGreatest {N | J.iter.Drawn J.m N} x ∧ J.iter.count ∈ Set.Icc x (2 * x) :=
    ⟨x, greatest, h.le_count greatest.1, h.count_le greatest.2⟩
  obtain ⟨ε₀_pos, ε₀_le⟩ := near.ε₀_mem
  have ln {c : ℚ} (hc : 1 ≤ c) : Above (2⁻¹ ^ J.j) (lnAt J.j (c / J.iter.ε₀ J.q)) (log (c / J.iter.ε₀ J.q)) ∧
      0 ≤ log (c / J.iter.ε₀ J.q) := by
    have one_lt : 1 < c / J.iter.ε₀ J.q := (one_lt_div ε₀_pos).2 (by linarith)
    exact ⟨by simpa using above_lnAt J.j one_lt, log_nonneg (mod_cast one_lt.le)⟩
  have f₀_nonneg : (0 : ℝ) ≤ (J.iter.f₀ : ℝ)⁻¹ :=
    inv_nonneg.2 (Rat.cast_nonneg.2 (le_min (half_pos (mod_cast h.ε_pos)).le (by positivity)))
  refine ⟨real, ⟨count, ?_, ?_⟩, floor, h.above_sigmaUp, rho⟩
  · obtain ⟨above, nonneg⟩ := ln (c := 5) (by norm_num)
    have scaled := (((above.add (.refl (by positivity) (by positivity : (0 : ℝ) ≤ 2.1 * n))).const_mul
      zero_le_two).mul_const f₀_nonneg).count (half_pow_le_one _) (by positivity)
    convert scaled using 1
    · exact (ceil_re (K := ℚ) _).symm.trans (congrArg _ (by rw [re_rat]; push_cast; rfl))
    · simp [div_eq_mul_inv]
  · obtain ⟨above, nonneg⟩ := ln le_rfl
    have scaled := (((Above.refl (by positivity) J.B.length.cast_nonneg).add above).const_mul
      (by norm_num : (0 : ℝ) ≤ 54)).count (half_pow_le_one _) (by positivity)
    convert scaled using 1
    · exact (ceil_re (K := ℚ) _).symm.trans (congrArg _ (by rw [re_rat]; push_cast; rfl))
    · simp

end Job.Ok

/-! ## The random choices -/

/-- The exact law of the truncation of a uniform number in `[0, h]`, times `2^j`. -/
private theorem toMeasure_cells {h : ℚ} (hh : 0 < h) (pos : 1 ≤ h.num.toNat * 2 ^ j) :
    ((uniformBelow (h.num.toNat * 2 ^ j)).map (· / h.den)).toMeasure = (unifSeg h).map (⌊2 ^ j * ·⌋₊) := by
  have cells_div : ((h.num.toNat * 2 ^ j : ℕ) : ℝ) / h.den = 2 ^ j * h := by
    rw [Rat.cast_eq_toNat_div hh.le]
    push_cast
    ring
  have floor := Draw.measurePreserving_floor pos
  have scale := measurePreserving_unifSeg (h := h) (mod_cast hh)
  rw [← PMF.toMeasure_map _ _ .of_discrete, ← floor.map_eq, ← scale.map_eq, Measure.map_map .of_discrete floor.1,
    Measure.map_map (measurable_const_mul _).nat_floor scale.1, Measure.restrict_congr_set Ico_ae_eq_Icc]
  congr 1
  ext x
  simp only [Function.comp_apply]
  rw [← Nat.floor_div_natCast, mul_div_assoc, cells_div, mul_comm x, mul_assoc]

/-- Lemma A.2 (a) for the integers that the algorithm draws, the coefficients of its output. -/
private theorem tv_kleinZLaw_le {B : List (QVec n)} {s : ℚ} (ok : Draw.KleinOk B (s ^ 2) 0) (pos : 0 ≤ s) (hj : 8 ≤ j) :
    (Draw.kleinZLaw (gramL B) 0 (s ^ 2) j).totalVariation (pointGaussian (fam B) s) ≤ 2⁻¹ ^ j := by
  have close := Draw.tv_kleinLaw ok hj
  have center : coords B 0 = 0 := by simpa using ok.indep.coords_eq 0
  have inj : Function.Injective fun z => 0 + xptQ B z := fun z z' e =>
    funext fun i => by simpa [xptQ, ok.indep.coords_eq] using congrArg (coords B · i) e
  replace close := (PMF.tv_map_of_injective _ _ inj).symm.trans_le close
  rw [center, Rat.cast_pow, sqrt_sq (mod_cast pos)] at close
  simpa only [pointGaussian, ← vecR_xptQ, xptQ, zero_add] using close

namespace Job.Ok

variable {J : Job n} (h : J.Ok)
include h

private theorem kleinOk {r : ℚ} (le : J.reals.floor ≤ r) : 0 < r ∧ Draw.KleinOk J.B (r ^ 2) 0 := by
  have log_pos : 0 < log (2 * n + 4) := by logs
  have wide : √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam J.B) ≤ r := h.above_floor.1.trans (mod_cast le)
  obtain ⟨indep, ne⟩ := And.intro h.indep h.ne
  have pos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) wide
  refine ⟨mod_cast pos, indep, zero_mem _, pow_pos (mod_cast pos) 2, ?_⟩
  rw [Rat.cast_pow, sqrt_sq pos.le, mul_comm]
  refine le_trans ?_ wide
  gcongr
  exact_mod_cast indep.length_le

/-- The laws of the samples. -/
@[expose] noncomputable def _root_.QL.P02.Job.laws (J : Job n) : Lots PMF J.k J.m J.q J.B.length :=
  let residue := (Draw.unifApx J.q (J.j + Nat.size (J.m * J.k + J.k))).map ((↑) : ℕ → ZMod J.q)
  { factor h := ((Draw.unifApx (h.num.toNat * 2 ^ J.j) J.j).map (· / h.den)).map fun a : ℕ => expAt J.j (a / 2 ^ J.j)
    noise χ := (Draw.contLaw J.j).map (χ * ·)
    bit := uniformLaw _
    rerand := (PMF.pi fun _ => PMF.pi fun _ => residue).bind fun a => (PMF.pi fun _ => residue).map
      (Rerand.of J.B.length a)
    onX r := Draw.kleinZLaw (gramL J.B) 0 (r ^ 2) J.j
    onG l s := drawGLaw J.B l (s ^ 2) J.j }

omit h in
theorem _root_.QL.P02.Job.dist_laws (J : Job n) : J.bits.toLots.Dist J.laws where
  factor x := ((Draw.dist_unif _ J.j).map _).congr (by simp only [Job.laws, PMF.map_comp, Function.comp_def])
  noise _ := (Draw.dist_cont J.j).map _
  bit := ((Draw.dist_flips 1).map _).congr (PMF.map_uniform_of_bijective (Equiv.funUnique (Fin 1) Bool).bijective)
  rerand := .bind (.tab fun _ => dist_many_unifMod _ _ _) fun _ _ => (dist_many_unifMod _ _ _).map _
  onX _ := Draw.dist_kleinZ _ _ _ _
  onG _ _ := dist_drawG _ _ _ _

theorem allowed_laws : J.laws.Allowed J.reals.floor J.j where
  bit := by simp [Job.laws]
  rerand := by
    simp only [PMF.uniform_prod, PMF.map_bind, PMF.map_comp]
    refine (PMF.tv_bind_bind_le (tv_pi_uniform_le (tv_many_unifMod ..) J.m) fun _ _ =>
      (PMF.tv_map_le ..).trans (tv_many_unifMod ..)).trans ?_
    calc _ ≤ (J.m * J.k + J.k : ℕ) * (2⁻¹ : ℝ) ^ (J.j + (J.m * J.k + J.k).size) := by logs
      _ ≤ _ := mul_half_pow_le (Nat.cast_le_two_pow_size _) (add_comm ..).le
  onX r le := xLaw_fam J.B r ▸ tv_kleinZLaw_le (h.kleinOk le).2 (h.kleinOk le).1.le h.eight_le
  onG l s wide := by
    have close := h.indep.tv_drawGLaw (((wideG_iff h.indep).1 wide).2.gridWide h.indep.length_le
      (one_le_two.trans h.two_le) wide.1) h.eight_le
    rw [Rat.cast_pow, sqrt_sq (mod_cast wide.1.le), gLaw_fam h.indep] at close
    exact close
  noise χ hχ := by
    obtain ⟨γ, _, fst, snd, bad⟩ := Draw.exists_coupling_contOf h.eight_le
    have read : Measurable (Prod.map (Draw.contOf J.j) id : _ × ℝ → ℚ × ℝ) := .prodMap .of_discrete measurable_id
    refine ⟨χ, _, γ.map (Prod.map (Draw.contOf J.j) id), .refl (by positivity) (mod_cast hχ.le), rfl,
      ⟨by simp [Measure.map_apply read .univ]⟩, ?_, ?_, ?_⟩
    · rw [Draw.contLaw, ← PMF.toMeasure_map _ _ .of_discrete, ← fst, Measure.map_map .of_discrete measurable_fst,
        Measure.map_map measurable_fst read]
      rfl
    · rw [Measure.map_map measurable_snd read, ← snd]
      rfl
    · rwa [map_measureReal_apply read (measurableSet_lt measurable_const (by fun_prop))]
  factor x hx :=
    have pos : 1 ≤ x.num.toNat * 2 ^ J.j := Nat.mul_pos (by have := Rat.num_pos.2 hx; omega) (Nat.two_pow_pos _)
    ⟨_, _, _, rfl, fun a => by simpa using above_expAt J.j (x := a / 2 ^ J.j) (by positivity), toMeasure_cells hx pos,
      (PMF.tv_map_le ..).trans (Draw.tv_unifApx pos J.j)⟩

theorem allowed_bits : J.Allowed := ⟨h.changeReal, _, J.dist_laws, h.allowed_laws⟩

end Job.Ok

/-! ## Running times -/

/-- The exponent of the factor that is drawn for a segment of length `h` is at most `⌈h⌉ + 1`. -/
private theorem exponent_le {h : ℚ} {j x : ℕ} (out : (Draw.unif (h.num.toNat * 2 ^ j) j).Out ⊤ x) :
    ((x / h.den : ℕ) : ℚ) / 2 ^ j ≤ ⌈h⌉₊ + 1 := by
  rcases Nat.eq_zero_or_pos h.num.toNat with zero | pos
  · obtain ⟨y, out, rfl⟩ := out
    have bits_le : y ≤ 2 ^ j := by simpa [zero] using (Draw.sure_bits y out).le
    have le : y % (h.num.toNat * 2 ^ j) / h.den ≤ y := (Nat.div_le_self ..).trans (Nat.mod_le ..)
    grw [le, bits_le]
    simp
  · have num_eq : (h.num.toNat : ℚ) = h * h.den := by
      rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have x_le : (x : ℚ) ≤ h.num.toNat * 2 ^ j := mod_cast (Draw.sure_unif (Nat.mul_pos pos (by positivity)) x out).le
    logs [Nat.le_ceil h, h.den_pos]

namespace Job.Given

variable {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J)
include hJ

local_rules Par.Given Job.Given

private theorem poly_len : Poly Γ fun i => (J i).reals.A.h := by
  dsimp only [Job.reals, arithAt]
  poly

private theorem poly_top (len : Poly Γ fun i => (J i).reals.A.h) : Poly Γ fun i => (J i).reals.A.top := by
  have arg : Poly Γ fun i => 8 * lnAt ((J i).j + 5) (4 * (J i).m / ((J i).δ * (J i).α)) / (J i).α ^ 2 := by poly
  refine poly_expAt (by poly) len (((pbdR_lnAt (j := fun i => (J i).j + 5) arg).div_ofNat 2).congr fun _ => ?_)
  simp only [Rat.cast_div, Rat.cast_ofNat]

private theorem poly_floor : Poly Γ fun i => (J i).reals.floor := by
  have quotient : PolyA Γ fun i => app (log (2 * n i + 4 : ℕ) / π) :=
    (PolyA.logNat (by poly)).div (PolyA.pi.inv (fun _ => pi_ne_zero) PLog.pi)
  poly [Job.reals, appUp]

private theorem poly_rhoUp (top : Poly Γ fun i => (J i).reals.A.top) (floor : Poly Γ fun i => (J i).reals.floor)
    (eta : Poly Γ fun i => etaQ (J i).j (J i).ε) : Poly Γ fun i => (J i).reals.rhoUp := by
  change Poly Γ fun i => 10 * ((J i).reals.A.top + _) * (max _ (J i).reals.floor / _ + _)
  poly

/-- The numbers `h`, `e^h`, `P₁ ‖B̃‖` and `η_ℤ` are computed once. -/
private theorem poly_reals : Poly Γ fun i => let c := (J i).bits
    [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp] := by
  have len := hJ.poly_len
  have top := hJ.poly_top len
  have floor := hJ.poly_floor
  have eta : Poly Γ fun i => etaQ (J i).j (J i).ε := by poly
  have sigmaUp : Poly Γ fun i => (J i).reals.sigmaUp := by poly [Job.reals]
  have χ₀ : Poly Γ fun i => (J i).α / sqrtAt ((J i).j + 5) 2 := by poly
  have τ : Poly Γ fun i => appUp (2 * π) ((J i).j + 5 + 1) := by poly [appUp, PolyA.pi]
  exact χ₀.cons (len.cons (τ.cons (top.cons (floor.cons (sigmaUp.cons ((hJ.poly_rhoUp top floor eta).cons .nil))))))

private theorem poly_count (len : Poly Γ fun i => (J i).reals.A.h) (rhoUp : Poly Γ fun i => (J i).reals.rhoUp) :
    Poly Γ fun i => (J i).counted.count := by
  have vectors {v e : Γ.ι → ℚ} (c : ℕ) (hv : Poly Γ v) (he : Poly Γ e) : Poly Γ fun i =>
      vecCount (J i).m (batchSize (v i) (e i)) c (tryCount (batchSize (v i) (e i) * c)) := by
    have size : Poly Γ fun i => batchSize (v i) (e i) := by poly [batchSize]
    have tries : PolyU Γ fun i => tryCount (batchSize (v i) (e i) * c) := (Poly.const 2).un_clog (by poly)
    poly [vecCount]
  have path : Poly Γ fun i => lnAt ((J i).j + 5) ((J i).reals.rhoUp / (J i).ϱ) := by poly
  have theta : Poly Γ fun i => theta0 (J i).δ (J i).reals.A.h := by poly
  exact (vectors 2 (by poly) (theta.rat_div (.const _))).nat_max
    ((vectors 2 (by poly) (theta.rat_div (by poly))).nat_max
    (vectors 1 (v := fun i => 2 * lnAt ((J i).j + 5) ((J i).reals.rhoUp / (J i).ϱ) ^ 2 * K0 (J i).m (n i))
      (e := fun i => varpi (J i).δ / (300 * n i ^ 2)) (by poly) (by poly)))

/-- The counts read the real numbers; `N` and `ε₀` are computed once. -/
private theorem poly_counts (reals : Poly Γ fun i => let c := (J i).bits
    [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]) :
    Poly Γ fun i => let c := (J i).bits; [c.count, c.tests, c.runs] := by
  have entry (j : ℕ) := reals.list_getD (.const j) (.const 0)
  have count : Poly Γ fun i => (J i).counted.count := hJ.poly_count (entry 1) (entry 6)
  have rounds : PolyU Γ fun i => (J i).counted.rounds (J i).q :=
    polyU_rounds hJ.hq hJ.hϱ (entry 4) fun i => mul_pos (mod_cast (hJ.nums i).q0) (hJ.ok i).ϱ_pos
  have ε₀ : Poly Γ fun i => (J i).counted.ε₀ (J i).q := hJ.hε₁.rat_div (by poly)
  have f₀ : Poly Γ fun i => (J i).counted.f₀ := (hJ.hε.rat_div (.const 2)).rat_min (by poly)
  exact count.cons (.cons (.rat_natCeil (by poly)) (.cons (.rat_natCeil (by poly)) .nil))

theorem computed_bits : Job.Computed Γ J where
  reals := hJ.poly_reals
  counts := hJ.poly_counts
  s hx := sqrtAt.poly (by poly) (by poly)
  start hx := sqrtAt.poly (by poly) (by poly)
  path hx := poly_lnAt (by poly) hx
  batches {x} hx := by
    have ln : PBdR Γ fun i => (lnAt ((J i).j + 5) (1 / x i) : ℚ) := pbdR_lnAt (by poly)
    exact polyU_ceil (x := fun i => 32 * lnAt ((J i).j + 5) (1 / x i)) (by poly) (by push_cast; poly)
  size hx hy := .rat_natCeil (by poly)
  tries hN := (Poly.const 2).un_clog (by poly)
  factor hh bd := by
    refine (Draw.swift_unif (by poly) hJ.hj).bind (.pure (poly_expAt (by poly) (by poly) ?_))
    refine ((PBdR.natCast bd).add .one).weaken.of_le fun x => ?_
    exact_mod_cast (abs_of_nonneg (by positivity)).trans_le ((exponent_le x.2.2).trans (le_abs_self _))
  noise hx := (Draw.swift_cont hJ.hj).bind (by poly)
  bit := (Draw.swift_flips (.const _)).bind (by poly)
  rerand := by
    have residue : Brisk Γ (fun _ => ⊤) fun i =>
        Draw.unifMod (J i).q ((J i).j + Nat.size ((J i).m * (J i).k + (J i).k)) := Draw.swift_unifMod hJ.hq (by poly)
    have rank := hJ.hB.un_length
    dsimp only [Job.choices, Rounding.choices, Job.bits]
    poly [Rerand.of]
  onX hx := brisk_kleinZ hJ.hB.un_length hJ.frame.fst.fst (poly_ortho_of_one hJ.frame.fst.snd (by poly))
    (fun i => (hJ.ok i).indep.posDef) (fun _ => sq_nonneg _) hJ.hj
  onG hl hs := brisk_drawG hJ.hB hJ.frame.snd hl (by poly) hJ.hj (fun i => (hJ.ok i).indep) fun _ => sq_nonneg _

end Job.Given

/-- The choices of the programs are allowed and are computed in polynomial time. -/
theorem Rounding.fast_bits : Rounding.Fast := { allowed := Job.Ok.allowed_bits, computed := Job.Given.computed_bits }

end QL.P02
