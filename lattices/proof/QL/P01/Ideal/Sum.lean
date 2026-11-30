/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Approx
public import QL.P01.Ideal.Part1
public import QL.P01.Trace.Space
public import QLStatement.Base.Tie.Text.Chance
import QL.Text.Alg.Runs.History
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Text.Alg.Loops.Lifts
import QL.Num.Logs.Basic
import QL.Poly.Tactic.Enc.Derive
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Gram.Schmidt
import QL.NumberField.Place.Above
import QL.Prob.Coupling.LiftsLaw

/-! # A positive definite sum of Hermitian scaled trace forms: (30.1) and Lemma 30.2 -/

public section

namespace QL.NumberFields

open Matrix Alg Sampler Module Filter
open scoped ENNReal

section One

variable {K : Type} [Field K] [NumberField K] (C₂ : ℕ)

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-- PAPER. (30.1), with `C = 2¹⁵ C₂²`; the reason `2^(j₁-2) ≤ n < 2^(j₁-1)` is a step of the proof. -/
theorem bigA_bounds {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {C₂ : ℕ} (hC : 1 ≤ C₂) :
    BigABounds K C₂ := by
  obtain ⟨d, degree⟩ : ∃ d, d = finrank ℚ K := ⟨_, rfl⟩
  have hn : 1 ≤ d := degree ▸ finrank_pos
  have pow_le : 2 ^ (jOne d - 2) ≤ d := Nat.pow_log_le_self 2 (by omega)
  have lt_pow : d < 2 ^ (jOne d - 1) := Nat.lt_pow_succ_log_self one_lt_two d
  have quarter : 2 ^ jOne d = 4 * 2 ^ (jOne d - 2) := (pow_add 2 (Nat.log 2 d) 2).trans (mul_comm ..)
  have half : 2 ^ jOne d = 2 * 2 ^ (jOne d - 1) := pow_succ' 2 (Nat.log 2 d + 1)
  have le_two_pow : 2 * d + 2 ≤ 2 ^ jOne d := by omega
  have first : ((conjugationCount K + jOne d : ℕ) : ℝ) ≤ 2 * conjugationTerm K := by
    have digits : (Nat.log 2 d + 1) * Real.log 2 ≤ Real.log (2 * d) := by logs [Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)]
    have level : (jOne d : ℝ) ≤ 1 + 2 * Real.log (2 * d) := by logs [jOne, digits]
    have count : (1 : ℝ) ≤ conjugationCount K := mod_cast one_le_conjCount
    push_cast [conjugationTerm, ← degree]
    linarith
  have second : d + 15 * jOne d ≤ 32 * d := by grind [jOne, (Nat.log 2 d).lt_two_pow_self]
  have bound : (bigA K C₂ : ℝ) ≤ 2 ^ 15 * C₂ ^ 2 * d * conjugationTerm K :=
    calc (bigA K C₂ : ℝ) = 2 ^ 9 * C₂ ^ 2 * (conjugationCount K + jOne d : ℕ) * (d + 15 * jOne d : ℕ) := by
          rw [bigA, degree]; norm_cast
      _ ≤ 2 ^ 9 * C₂ ^ 2 * (conjugationCount K + jOne d : ℕ) * (32 * d : ℕ) := by gcongr
      _ ≤ 2 ^ 9 * C₂ ^ 2 * (2 * conjugationTerm K) * (32 * d : ℕ) := by gcongr
      _ = 2 ^ 15 * C₂ ^ 2 * d * conjugationTerm K := by push_cast; ring
  subst degree
  exact ⟨le_two_pow, by omega, by logs [le_two_pow], Nat.one_le_iff_ne_zero.2 (by rw [bigA]; positivity), bound⟩

namespace Conjugation.IsBasis

variable {m : ℕ} {c : Conjugation K} {e : Fin m → K} (h : c.IsBasis e)
include h

theorem gramAt_eq (ω : Conjugation K → K) : gramAt (embV ω) c e = (innGram ω e).map (↑) := by
  ext i j
  simp [gramAt, innAt_apply, innGram, h.div_eq, div_eq_inv_mul]

theorem tr_eq (x : K) : c.tr (ι₀ x) = (m / n * Algebra.trace ℚ K x : ℚ) := by
  simp [Conjugation.tr_apply, realTrace_emb, h.div_eq, div_eq_inv_mul]

/-- The point `y` with the products `⟨y, e_i⟩_c = z_i` has `ι_c(y) = ∑ z_i e_i^∨`. -/
theorem iota_ofProducts [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K} (hω : IsOmega ω) (z : Fin m → ℚ) :
    iota ω c (ofProducts ω c e fun i => z i) = ι₀ (∑ i, z i • subDual e i) := by
  have mem : ι₀ (∑ i, z i • subDual e i) ∈ c.fixR := c.emb_mem_fixR.2 (h.sum_subDual_mem z)
  rw [eq_comm, iota_eq_iff hω IsOmega.lt_one h.span (ofProducts_mem h.span _) mem]
  exact fun i => by rw [← map_mul, h.tr_sum_subDual, innAt_ofProducts hω h.indep]

end Conjugation.IsBasis

/-! ## Input and output -/

namespace PosQuery

variable (q : PosQuery K)

/-- The number `T` for this input. -/
noncomputable abbrev T : ℚ := scaleOf K C₂ q.sSq

variable [Based K] [Enumeration (Conjugation K)]

/-- The hypotheses of Lemma 30.2, for the family `ω` of Definition 29.9. -/
abbrev Valid (q : PosQuery K) : Prop := q.Fits (omega K)

/-- The call for `c`, with the numbers `s²` and `T` of the input. -/
noncomputable abbrev draw (c : Conjugation K) (p : Piece K) : Draw := p.draw (omega K) c q.sSq (q.T C₂)

/-- The output of the algorithm of Lemma 30.2, for this family. -/
abbrev Correct (r : Scaled K) : Prop := q.SolvedBy C₂ (omega K) r

end PosQuery

/-- The correct answers of the algorithm of Lemma 30.2. -/
@[expose] def posAns [Based K] [Enumeration (Conjugation K)] : AllowedAnswers (posSig K) := fun q r => q.Correct C₂ r

/-! ## The numbers in Steps 1 and 2 -/

/-- PAPER. Lemma 30.2, proof, Step 1: `T ∈ 2^ℤ` satisfies `2⁶ C₂² (k + j₁) s² ≤ T² < 2⁸ C₂² (k + j₁) s²`; then `α ≤ T²`
and `2 T² < A_K α`. -/
theorem scaleOf_spec {K : Type} [Field K] [NumberField K] {C₂ : ℕ} (q : PosQuery K) (pos : 0 < q.α) (hC : 1 ≤ C₂) :
    let T := scaleOf K C₂ q.sSq
    let y := C₂ ^ 2 * (conjugationCount K + jOne (finrank ℚ K)) * q.sSq
    (∃ i : ℤ, T = 2 ^ i) ∧ (2 ^ 6 * y ≤ T ^ 2 ∧ T ^ 2 < 2 ^ 8 * y) ∧ q.α ≤ T ^ 2 ∧ 2 * T ^ 2 < bigA K C₂ * q.α := by
  intro T y
  have hj : 1 ≤ jOne (finrank ℚ K) := Nat.le_add_left 1 _
  have width : 0 < q.sSq := mul_pos (by positivity) pos
  obtain ⟨lower, upper⟩ := Int.sq_two_zpow_clog_mem
    (show 0 < 2 ^ 6 * C₂ ^ 2 * (conjugationCount K + jOne (finrank ℚ K)) * q.sSq by positivity)
  replace lower : 2 ^ 6 * y ≤ T ^ 2 := le_of_eq_of_le (by ring) lower
  replace upper : T ^ 2 < 2 ^ 8 * y := upper.trans_eq (by ring)
  refine ⟨⟨_, rfl⟩, ⟨lower, upper⟩, le_trans ?_ lower, ?_⟩
  · simp only [y, PosQuery.sSq]
    logs [pos]
  · calc 2 * T ^ 2 < 2 * (2 ^ 8 * y) := by gcongr
      _ = bigA K C₂ * q.α := by push_cast [y, bigA, PosQuery.sSq]; ring

/-- Proof of 30.2, Step 2: `log(128 k) ≤ 2.44 j₁`. -/
private theorem log_le {d l : ℕ} (hl : 1 ≤ l) (hd : l ≤ d) : Real.log (128 * l) ≤ 2.44 * jOne d := by
  rcases (hl.trans hd).eq_or_lt with rfl | one_lt
  · obtain rfl : l = 1 := hd.antisymm hl
    rw [show jOne 1 = 2 from rfl]
    interval
  · have lt_pow : d < 2 ^ (jOne d - 1) := Nat.lt_pow_succ_log_self one_lt_two d
    have three_le : 3 ≤ jOne d := Nat.add_le_add_right (Nat.log_pos one_lt_two one_lt) 2
    calc Real.log (128 * l) ≤ (jOne d + 6) * Real.log 2 := by logs [hd.trans_lt lt_pow]
      _ ≤ 2.44 * jOne d := by logs [three_le]

/-- Proof of 30.2, Step 2: `4n + 78.1 j₁ ≤ 2π (n + 15 j₁)`. -/
private theorem le_two_pi (d j : ℕ) : 4 * d + 78.1 * j ≤ 2 * Real.pi * (d + 15 * j) := by logs

/-- PAPER. Lemma 30.2, proof, Step 2: the ends of the display, for `s² = (n + 15 j₁) α`. -/
theorem sqrt_add_sqrt_le_sSq {K : Type} [Field K] [NumberField K] [GaloisOverReal K] (q : PosQuery K) (pos : 0 < q.α) :
    √(2 * finrank ℚ K * q.α) + √(16 * Real.log (128 * conjugationCount K) * q.α) ≤ √(2 * Real.pi) * √q.sSq := by
  have hk : 1 ≤ conjugationCount K := one_le_conjCount
  have log_nonneg : 0 ≤ Real.log (128 * conjugationCount K) := Real.log_nonneg (by num)
  set d := finrank ℚ K with degree
  have numbers : 4 * d + 32 * Real.log (128 * conjugationCount K) ≤ 2 * Real.pi * (d + 15 * jOne d) :=
    calc 4 * d + 32 * Real.log (128 * conjugationCount K) ≤ 4 * d + 32 * (2.44 * jOne d) := by
          gcongr; exact log_le hk conjCount_le
      _ ≤ 4 * d + 78.1 * jOne d := by num
      _ ≤ 2 * Real.pi * (d + 15 * jOne d) := le_two_pi ..
  calc _ ≤ √((4 * d + 32 * Real.log (128 * conjugationCount K)) * q.α) :=
        (NumberFields.sqrt_add_sqrt_le (by positivity) (by positivity)).trans_eq (by ring_nf)
    _ ≤ √(2 * Real.pi * (d + 15 * jOne d) * q.α) := by gcongr
    _ = √(2 * Real.pi) * √q.sSq := by
      rw [← Real.sqrt_mul (by positivity)]
      push_cast [PosQuery.sSq, ← degree]
      ring_nf

namespace PosQuery

variable {C₂} {q : PosQuery K} {P : Conjugation K → DualCall K} [Based K] [Enumeration (Conjugation K)]

variable (C₂ q) in
/-- The calls, with full-rank sets, and the dual bases. -/
private def Ready (P : Conjugation K → DualCall K) : Prop :=
  ∀ c, ∃ X, IsShortDual (q.P c).G X ((12 * (q.P c).m) ^ 2) ∧
    P c = ⟨q.draw C₂ c { q.P c with X }, subDual (q.P c).e⟩

private theorem sure_ready : (q.ready (omega K) q.sSq (q.T C₂)).Sure part1Ans (q.Ready C₂) := fun _ o c =>
  have ⟨X, hX, e⟩ := out_tab o c
  ⟨X, sure_prepare X hX, out_step.1 e⟩

variable (C₂ q) in
/-- The event of Lemma 29.11 for `t = T ω`: `|b_θ(x,x) - T b_ω(x,x)| ≤ C₂ s (k + lg 2n)^(1/2) ‖x‖²` on `K_ℝ`. -/
private def closeForms : Set (Conjugation K → RealAlgebra K) :=
  {θ | ∀ x, |NumberFields.form θ x x - q.T C₂ * NumberFields.form (embV (omega K)) x x| ≤
    C₂ * √q.sSq * √(k + Real.logb 2 (2 * n)) * ‖x‖ ^ 2}

/-- The law of `θ_c` if the answer to the call has the law `D_(Λ_c^*, s, u_c)`. -/
private noncomputable def _root_.QL.NumberFields.DualCall.law (p : DualCall K) : PMF K := p.draw.law.map p.elt

namespace Valid

variable (h : q.Valid)
include h

/-- `b_c ≤ d_c α ⟨·,·⟩_c`. -/
private theorem le_deg (c) : ((c.deg * q.α) • innGram (omega K) (q.P c).e - ratM (q.P c).G).PosSemidef := by
  have deg_ne : (c.deg : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c.deg_pos.ne'
  rw [innGram, smul_smul, (h.basis c).div_eq, mul_right_comm, mul_inv_cancel₀ deg_ne, one_mul]
  exact h.le c

/-- `θ_c = ι_c(y_c) ∈ Λ_c^∨`, by Lemma 29.10. -/
private theorem elt_mem [GaloisOverReal K] (hP : q.Ready C₂ P) (c) (y) :
    (P c).elt y ∈ c.traceDual (q.lat c) := by
  obtain ⟨X, -, hX⟩ := hP c
  generalize P c = p at y hX
  subst hX
  have basis := h.basis c
  obtain ⟨θ, mem, image⟩ := (isOmega_omega.maps.1 c _ basis.isLattice).le
    ⟨_, ofProducts_mem_dualAt isOmega_omega basis.indep basis.span y, rfl⟩
  have same : θ = ∑ i, (y i : ℚ) • subDual (q.P c).e i := emb_injective <| image.trans <| by
    simpa only [Rat.cast_intCast] using! basis.iota_ofProducts isOmega_omega fun i => y i
  rwa [same] at mem

theorem isForm (c) : (q.P c).G.PosDef := posDef_map_intCast_iff.1 (h.form c)

private theorem ok_inl (c) : Part1.Ok n (.inl ⟨_, (q.P c).G⟩) := ⟨(h.basis c).pos, (h.basis c).le, h.isForm c⟩

variable [GaloisOverReal K]

/-! ## Step 1: the number `T` -/

theorem posDef (c) : (innGram (omega K) (q.P c).e).PosDef := isOmega_omega.posDef_innGram (h.basis c).indep

@[sign] theorem α_pos : 0 < q.α := by
  let c := conjAt (Classical.arbitrary (K →+* ℂ))
  have mul_pos : 0 < c.deg * q.α := pos_of_posSemidef_sub (h.basis c).pos (h.form c) (h.posDef c) (h.le_deg c)
  exact pos_of_mul_pos_right mul_pos (Nat.cast_nonneg _)

theorem sSq_pos : 0 < q.sSq := mul_pos (by rw [jOne]; positivity) h.α_pos

private theorem sqrt_sSq_pos : 0 < √(q.sSq : ℝ) := Real.sqrt_pos.2 (mod_cast h.sSq_pos)

theorem T_sq (hC : 1 ≤ C₂) : q.α ≤ q.T C₂ ^ 2 ∧ 2 * q.T C₂ ^ 2 < bigA K C₂ * q.α := (scaleOf_spec q h.α_pos hC).2.2

/-! ## Step 2: condition (7.1) -/

/-- Step 2: the operator `A` has trace at most `2nα` and norm at most `4α`; so (7.1) is the display. -/
private theorem width (c) : Width (realM (2 • (q.P c).G)) ((innGram (omega K) (q.P c).e).map (↑)) √q.sSq
    (2 * Real.log (128 * k)) := by
  have hk : 1 ≤ k := one_le_conjCount
  have log_nonneg : 0 ≤ Real.log (128 * k) := Real.log_nonneg (by num)
  have rank : ((q.P c).m * c.deg : ℝ) = n := mod_cast (h.basis c).mul_deg
  have deg_le : (c.deg : ℝ) ≤ 2 := by rw [c.deg_eq]; split_ifs <;> norm_num
  have trace : 2 * ((c.deg * q.α : ℚ) : ℝ) * (q.P c).m ≤ 2 * n * q.α := le_of_eq (by push_cast [← rank]; ring)
  have norm : 2 * ((c.deg * q.α : ℚ) : ℝ) ≤ 4 * q.α :=
    calc 2 * ((c.deg * q.α : ℚ) : ℝ) = 2 * c.deg * q.α := by push_cast; ring
      _ ≤ 2 * 2 * q.α := by gcongr
      _ = 4 * q.α := by ring
  refine width_two_smul (Matrix.posDef_map_ratCast_iff.2 (h.posDef c))
    (by positivity) (posSemidef_cast (h.le_deg c)) trace norm ?_
  convert (sqrt_add_sqrt_le_sSq q h.α_pos) using 3
  ring

/-- Step 2: condition (7.1). -/
theorem draw (c) {X} (hX : IsShortDual (q.P c).G X ((12 * (q.P c).m) ^ 2)) :
    (q.draw C₂ c { q.P c with X }).Valid := by
  have hk : 1 ≤ k := one_le_conjCount
  have error : (8 / (1 / (16 * k) : ℚ) : ℝ) = 128 * k := by push_cast; field
  exact ⟨(h.basis c).pos, isForm_two_smul (h.isForm c), h.posDef c, isShortDual_two_smul (h.isForm c) hX, h.sSq_pos,
    show (0 : ℚ) < 1 / (16 * k) by positivity, show (1 / (16 * k) : ℚ) ≤ 1 / 2 by num, error ▸ h.width c⟩

/-- Step 2: `∑_c ρ_(1/s)(Λ_c ∖ 0) ≤ 2k/(128k)² ≤ 1/100`, by Lemma 7.2 for `2 b_c` and `x = 2 log(128k)`. -/
theorem mass : ∑ c, massAt (embV (omega K)) c (q.lat c) √q.sSq ≤ 1 / 100 := by
  have hk : (1 : ℝ) ≤ k := mod_cast one_le_conjCount
  have hs : (0 : ℝ) < q.sSq := mod_cast h.sSq_pos
  have each (c) : massAt (embV (omega K)) c (q.lat c) √q.sSq ≤ 2 / (128 * k) ^ 2 := by
    rw [lat, massAt_eq isOmega_omega (h.basis c).indep h.sqrt_sSq_pos, (h.basis c).gramAt_eq, Real.sq_sqrt hs.le]
    exact mass_le_of_width (h.isForm c) (Matrix.posDef_map_ratCast_iff.2 (h.posDef c)) hs (by linarith) (h.width c)
  calc _ ≤ ∑ _ : Conjugation K, (2 / (128 * k) ^ 2 : ℝ) := Finset.sum_le_sum fun c _ => each c
    _ = 2 * k / (128 * k) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, ← conjCount_eq, nsmul_eq_mul]
      ring
    _ ≤ 1 / 100 := by logs [hk]

private theorem ok_inr (hP : q.Ready C₂ P) (c) : Part1.Ok n (Part1.draw (P c).draw) := by
  obtain ⟨X, hX, e⟩ := hP c
  rw [e]
  exact ⟨h.draw c hX, (h.basis c).le, _, rfl⟩

/-! ## Step 3: the ideal laws -/

/-- The law of `ι_c(y_c)` for `y_c ∼ D_(Λ_c^*, s, u_c)`, where `ι_c(u_c) = T ω_c`, is that of the ideal answer to the
call. -/
private theorem law (hP : q.Ready C₂ P) (c) {u} (hu : u ∈ c.fixR)
    (hι : iota (embV (omega K)) c u = (q.T C₂ : ℝ) • embV (omega K) c) :
    (lawAt (embV (omega K)) c (q.lat c) √q.sSq u).map (iota (embV (omega K)) c) = (P c).law.map ι₀ := by
  obtain ⟨X, -, e⟩ := hP c
  have basis : c.IsBasis (q.P c).e := h.basis c
  have center (i) : innAt (embV (omega K)) c u (ι₀ ((q.P c).e i)) =
      (q.T C₂ * ((q.P c).m / n * Algebra.trace ℚ K (omega K c * (q.P c).e i)) : ℚ) := by
    rw [← tr_iota isOmega_omega.inV u (c.emb_mem_fixR.2 (basis.mem i)), hι, Rat.cast_mul, ← basis.tr_eq]
    simp [embV]
  have scale : (q.sSq : ℝ) • (innGram (omega K) (q.P c).e).map (Rat.cast : ℚ → ℝ) =
      (q.sSq • innGram (omega K) (q.P c).e).map Rat.cast := Matrix.ext fun _ _ => (Rat.cast_mul ..).symm
  refine .trans ?_ (PMF.map_comp ..).symm
  rw [e, lat, lawAt_eq isOmega_omega basis.indep basis.span h.sqrt_sSq_pos hu, basis.gramAt_eq,
    Real.sq_sqrt (mod_cast h.sSq_pos.le), funext center, scale, PMF.map_comp]
  congr 1
  exact funext fun z => by
    simpa only [Rat.cast_intCast] using! basis.iota_ofProducts isOmega_omega fun i => z i

/-- The deviation that Lemma 29.11 allows implies (Two-sided bound). -/
private theorem twoSided_of_close (hC : 1 ≤ C₂) {θ : Conjugation K → K} (hθ : embV θ ∈ q.closeForms C₂) :
    TwoSided (omega K) (q.T C₂) θ := by
  have T_pos : (0 : ℝ) < q.T C₂ := Rat.cast_pos.2 (zpow_pos two_pos _)
  have eighth : C₂ * √q.sSq * √(k + Real.logb 2 (2 * n)) ≤ q.T C₂ / 8 :=
    calc _ ≤ C₂ * √q.sSq * √(k + jOne n) := by gcongr; exact (bigA_bounds hC).logb_le
      _ ≤ q.T C₂ / 8 := by logs [(scaleOf_spec q h.α_pos hC).2.1.1, h.sSq_pos, one_le_conjCount (K := K)]
  intro x
  have low : 7 / 8 * canonicalNorm x ^ 2 ≤ traceForm (omega K) x x := (isOmega_omega.traceForm_bounds x).1
  have seventh : |(traceForm θ x x : ℝ) - q.T C₂ * traceForm (omega K) x x| ≤
      1 / 7 * (q.T C₂ * traceForm (omega K) x x) :=
    calc _ ≤ C₂ * √q.sSq * √(k + Real.logb 2 (2 * n)) * canonicalNorm x ^ 2 := by
          simpa only [form_embV, norm_emb] using hθ (ι₀ x)
      _ ≤ q.T C₂ / 8 * canonicalNorm x ^ 2 := by gcongr
      _ = 1 / 7 * (q.T C₂ * (7 / 8 * canonicalNorm x ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have nonneg : 0 ≤ (q.T C₂ : ℝ) * traceForm (omega K) x x := mul_nonneg T_pos.le (le_trans (by positivity) low)
  obtain ⟨lower, upper⟩ := abs_le.1 seventh
  rw [← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ)]
  push_cast
  constructor <;> linarith

/-- For independent `y_c ∼ D_(Λ_c^*, s, u_c)`, (Two-sided bound) holds with probability at least `15/16`. -/
private theorem le_pr_twoSided (hC : 1 ≤ C₂) (dev : Deviation K C₂) (hP : q.Ready C₂ P) :
    15 / 16 ≤ (PMF.pi fun c => (P c).law).prob {θ | TwoSided (omega K) (q.T C₂) θ} := by
  choose u hu hι using fun c => (iota_spec isOmega_omega IsOmega.lt_one c).1.surjOn
    (c.fixR.smul_mem (q.T C₂ : ℝ) ((isOmega_omega (K := K)).inV c))
  let D := PMF.pi fun c => lawAt (embV (omega K)) c (q.lat c) √q.sSq (u c)
  let ι (y : Conjugation K → RealAlgebra K) c := iota (embV (omega K)) c (y c)
  have laws : D.map ι = (PMF.pi fun c => (P c).law).map embV := by
    rw [PMF.map_pi, funext fun c => h.law hP c (hu c) (hι c)]
    exact (PMF.map_pi _ fun _ => ι₀).symm
  have center (x) : NumberFields.form (fun c => iota (embV (omega K)) c (u c)) x x =
      q.T C₂ * NumberFields.form (embV (omega K)) x x := by
    rw [funext hι, ← Pi.smul_def, map_smul]
    rfl
  calc 15 / 16 ≤ D.prob (ι ⁻¹' q.closeForms C₂) := by
        simpa only [center] using!
          dev _ isOmega_omega _ h.sqrt_sSq_pos q.lat u (fun c => (h.basis c).isLattice) hu h.mass
    _ = (PMF.pi fun c => (P c).law).prob (embV ⁻¹' q.closeForms C₂) := by rw [← PMF.pr_map, laws, PMF.pr_map]
    _ ≤ _ := PMF.pr_mono _ fun θ => h.twoSided_of_close hC

/-! ## The outputs and the calls -/

/-- Lemma 30.2: every output is correct; the algorithm of Proposition 7.5 is executed for the forms `b_c` and the
circuit of Proposition 7.3 for the forms `2 b_c`. -/
theorem abides (hC : 1 ≤ C₂) : (q.positive C₂ (omega K)).Abides part1Ans
    (fun x => ∃ c, x = .inl ⟨_, (q.P c).G⟩ ∨
      ∃ X, x = Part1.draw (q.draw C₂ c { q.P c with X }) ∧ (q.draw C₂ c { q.P c with X }).Valid) (q.Correct C₂) := by
  refine .step_bind <| .step_bind <| .step_bind <|
    .bind ⟨sure_ready, .tab fun c => .bind_step (.retry (.ask ⟨c, .inl rfl⟩))⟩ fun P hP => .retry <|
      .bind (.tab fun c => .ask ?_ fun y _ => .step (h.elt_mem hP c y)) fun θ mem => .step_bind (.step_bind (.pure ?_))
  · obtain ⟨X, hX, e⟩ := hP c
    exact ⟨c, .inr ⟨X, by rw [e], h.draw c hX⟩⟩
  · split_ifs with twoSided
    exacts [⟨⟨_, rfl⟩, (h.T_sq hC).1, (h.T_sq hC).2, mem, twoSidedOn_iff.1 (by simpa using twoSided)⟩, trivial]

/-- The calls are valid, on lattices of rank at most `n`. -/
theorem asks (hC : 1 ≤ C₂) : (q.positive C₂ (omega K)).Asks part1Ans (Part1.Ok n) := by
  refine (h.abides hC).asks.mono ?_
  rintro _ ⟨c, rfl | ⟨X, rfl, valid⟩⟩
  exacts [h.ok_inl c, ⟨valid, (h.basis c).le, _, rfl⟩]

/-! ## Step 3: the number of executions; `C₂` is a constant as in Lemma 29.11 -/

variable (hC : 1 ≤ C₂) (dev : Deviation K C₂) {p : Part1.Query → ℝ≥0∞}
include hC dev

/-- Each `θ` satisfies (Two-sided bound) with conditional probability at least `7/8`. -/
private theorem prob_trial (hP : q.Ready C₂ P) :
    (sampleForms P).prob part1Laws (fun θ => ¬TwoSided (omega K) (q.T C₂) θ) ≤
      .ofReal (1 / 8) := by
  let : MeasurableSpace K := ⊤
  have : Countable K := (finBasis ℚ K).equivFun.injective.countable
  have within (c) : Lifts (((ask (Part1.draw (P c).draw)).bind fun y => .step [30, 2, 3] ((P c).elt y)).wp
      (part1Laws.fn 0) 0) (P c).law.toMeasure Eq (1 / (16 * k) : ℚ) := by
    have error : (P c).draw.ε = 1 / (16 * k) := have ⟨_, _, e⟩ := hP c; e ▸ rfl
    exact error ▸ (Lifts.ask (L := part1Laws) (q := Part1.draw _) (fun ν hν => hν (h.ok_inr hP c).1)
      (.toMeasure _ (P c).elt)).comap _ fun _ _ => id
  have ideal : (PMF.pi fun c => (P c).law).prob {θ | TwoSided (omega K) (q.T C₂) θ}ᶜ ≤ 1 / 16 := by
    rw [PMF.pr_compl]
    linarith [h.le_pr_twoSided hC dev hP]
  have errors : (Fintype.card (Conjugation K) * (1 / (16 * k) : ℚ) : ℝ) = 1 / 16 := by
    rw [← conjCount_eq]
    push_cast
    field_simp
  have joint : (sampleForms P).prob part1Laws (fun θ => ¬TwoSided (omega K) (q.T C₂) θ) ≤
      .ofReal ((PMF.pi fun c => (P c).law).prob {θ | TwoSided (omega K) (q.T C₂) θ}ᶜ) + .ofReal (1 / 16) := by
    rw [PMF.ofReal_pr, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, PMF.toMeasure_pi, ← errors]
    exact (Lifts.tab (upper_laws _) (by positivity) within).expect_pr_le .of_discrete
      fun _ _ same bad => funext same ▸ bad
  calc _ ≤ .ofReal (1 / 16) + .ofReal (1 / 16) := joint.trans (add_le_add_left (ENNReal.ofReal_le_ofReal ideal) _)
    _ = .ofReal (1 / 8) := by rw [← ENNReal.ofReal_add] <;> norm_num

/-- Step 3: the expected numbers of executions are at most `2k` for the algorithm of 7.5, at the cost `T₁` each, and
`8k/7` for the circuit of 7.3, at the cost `T₂` each; a round of a loop costs `τ`. -/
theorem executions {T₁ T₂ : ℝ≥0∞} (h₁ : ∀ x, Part1.Ok n (.inl x) → p (.inl x) ≤ T₁)
    (h₂ : ∀ x, Part1.Ok n (.inr x) → p (.inr x) ≤ T₂) (τ : ℝ≥0∞) :
    (q.positive C₂ (omega K)).wp (part1Laws.fn p) τ 0 ≤
      2 * k * T₁ + .ofReal (8 / 7) * k * T₂ + (1 + 3 * k + .ofReal (8 / 7) * (2 + k)) * τ := by
  have series : 1 + ENNReal.ofReal (1 / 8) * .ofReal (8 / 7) = .ofReal (8 / 7) := by
    rw [← ENNReal.ofReal_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add] <;> norm_num
  refine le_of_le_of_eq (b := k * (2 * (τ + T₁) + τ) + τ + .ofReal (8 / 7) * (τ + (k * (T₂ + τ) + τ))) ?_ (by ring)
  rw [positive, bind_eq, wp_bind, wp_step, bind_eq, wp_bind, wp_step, bind_eq, wp_bind, wp_step]
  have count : (Fintype.card (Conjugation K) : ℝ≥0∞) ≤ k := Nat.cast_le.2 conjCount_eq.ge
  refine wp_bind_le (good_part1 p) (Spends.tab (ans := ⊤) (fun c => .of_cost ?_) count).cost fun P ready => ?_
  · exact wp_prepare (h.basis c).pos (h.isForm c) (h₁ _ (h.ok_inl c)) τ
  have hP : q.Ready C₂ P := sure_ready P ready
  refine (wp_retry_le_of_prob (T := k * (T₂ + τ) + τ) (r := .ofReal (1 / 8)) (y := 0) ?_ ?_ ?_
    fun _ _ => le_rfl).trans_eq (add_zero _)
  · refine (Spends.tab (ans := ⊤) (fun c => .of_cost ?_) count).cost
    exact (wp_ask_le part1Laws ..).trans (h₂ _ (h.ok_inr hP c))
  · exact (prob_mono (t := sampleForms P) fun θ _ => by simp [twoSidedOn_iff]).trans (h.prob_trial hC dev hP)
  · rw [← mul_assoc, ← one_add_mul, series]

/-- Lemma 30.2: at most `4k` executions in expectation; one costs `T`, a round of a loop `τ`. -/
theorem wp_le {T : ℝ≥0∞} (hp : ∀ x, Part1.Ok n x → p x ≤ T) (τ : ℝ≥0∞) :
    (q.positive C₂ (omega K)).wp (part1Laws.fn p) τ 0 ≤ 4 * k * T + 5 * (k + 1) * τ :=
  have le_two : ENNReal.ofReal (8 / 7) ≤ 2 := ENNReal.ofReal_le_ofNat.2 (by norm_num)
  calc _ ≤ 2 * k * T + .ofReal (8 / 7) * k * T + (1 + 3 * k + .ofReal (8 / 7) * (2 + k)) * τ :=
        h.executions hC dev (fun _ => hp _) (fun _ => hp _) τ
    _ ≤ 2 * k * T + 2 * k * T + (1 + 3 * k + 2 * (2 + k)) * τ := by gcongr
    _ = 4 * k * T + 5 * (k + 1) * τ := by ring

/-- Lemma 30.2: the algorithm terminates with probability one. -/
theorem halts {O : Part1.Oracle} (hO : ∀ past x, O past x ∈ part1Laws x) (past r) :
    Tendsto (fun N => ((q.positive C₂ (omega K)).run O N past r).toOuterMeasure {x | x.out = none}) atTop (nhds 0) :=
  have rounds := ne_top_of_le_ne_top (by finiteness) (h.wp_le hC dev (p := 0) (T := 0) (fun _ _ => le_rfl) 1)
  tendsto_stopped (by finiteness) fun _ => stopped_mul_le hO

end Valid

end PosQuery

/-! ## The families that satisfy (Two-sided bound) are small -/

/-- For `τ ≠ 1` the map `x ↦ t τ(x)` is a commutator, so that its trace is `0`. -/
private theorem trace_mul_aut {τ : K ≃ₐ[ℚ] K} (h : τ ≠ 1) (t : K) :
    LinearMap.trace ℚ K (.mulLeft ℚ t ∘ₗ τ.toLinearMap) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u - τ u ≠ 0 := by simpa [AlgEquiv.ext_iff, sub_eq_zero, @eq_comm _ (τ _)] using h
  obtain ⟨s, rfl⟩ : ∃ s, t = s * (u - τ u) := ⟨_, (div_mul_cancel₀ t hu).symm⟩
  let f : K →ₗ[ℚ] K := .mulLeft ℚ s ∘ₗ τ.toLinearMap
  have commutator : .mulLeft ℚ (s * (u - τ u)) ∘ₗ τ.toLinearMap = .mulLeft ℚ u ∘ₗ f - f ∘ₗ .mulLeft ℚ u := by
    ext x
    simp [f]
    ring
  rw [commutator, map_sub, LinearMap.trace_comp_comm', sub_self]

/-- A lower bound for a power of two bounds its denominator. -/
theorem den_le_of_one_le {T y : ℚ} (pow : ∃ i : ℤ, T = 2 ^ i) (h : 1 ≤ T ^ 2 * y) {b : ℕ} (hy : y ≤ 2 ^ b) :
    T.den ≤ 2 ^ b := by
  obtain ⟨j | j, rfl⟩ := pow
  · simpa using Nat.one_le_two_pow
  · have den : ((2 : ℚ) ^ Int.negSucc j).den = 2 ^ (j + 1) := by
      rw [zpow_negSucc, ← Nat.cast_ofNat, ← Nat.cast_pow, Rat.inv_natCast_den_of_pos (by positivity)]
    rw [zpow_negSucc, inv_pow, le_inv_mul_iff₀ (by positivity), mul_one] at h
    have le : (2 : ℚ) ^ (j + 1) ≤ 2 ^ b := (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero).trans (h.trans hy)
    rw [den]
    exact_mod_cast le

variable [Based K]

private theorem trace_eq_sum (f : K →ₗ[ℚ] K) :
    LinearMap.trace ℚ K f = ∑ j, Algebra.trace ℚ K (f (basisQ K j) * traceDualBasis (basisQ K) j) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (basisQ K), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  have coords : coordsIn (basisQ K) (f (basisQ K j)) = (basisQ K).repr (f (basisQ K j)) := by
    simpa only [Basis.sum_repr] using coordsIn_sum (basisQ K).linearIndependent ((basisQ K).repr (f (basisQ K j)))
  exact (LinearMap.toMatrix_apply ..).trans ((congrFun coords j).symm.trans (coordsIn_apply ..))

/-- `Tr(θ_c x)` is read off the form `b_θ`. -/
private theorem trace_eq_sum_traceForm (θ : Conjugation K → K) (c : Conjugation K) (x : K) :
    Algebra.trace ℚ K (θ c * x) = ∑ j, traceForm θ (x * traceDualBasis (basisQ K) j) (c.1 (basisQ K j)) := by
  have term (c' : Conjugation K) :
      ∑ j, Algebra.trace ℚ K (θ c' * (x * traceDualBasis (basisQ K) j) * c'.1 (c.1 (basisQ K j))) =
      LinearMap.trace ℚ K (.mulLeft ℚ (θ c' * x) ∘ₗ (c'.1 * c.1).toLinearMap) := by
    rw [trace_eq_sum]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simp [-basisQ_apply]
    ring
  have other (c' : Conjugation K) (ne : c' ≠ c) : c'.1 * c.1 ≠ 1 := fun e =>
    ne (Subtype.ext (mul_right_cancel (e.trans c.mul_self.symm)))
  simp only [traceForm]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c' _ => term c',
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun c' _ ne => trace_mul_aut (other c' ne) _, c.mul_self]
  exact congrArg (LinearMap.trace ℚ K) (by ext; simp [mul_assoc])

variable [Enumeration (Conjugation K)]

/-- A bound for `|Tr(θ_c x)|`. -/
private noncomputable def traceBound (T : ℚ) (c : Conjugation K) (x : K) : ℚ :=
  2 / 3 * T * ∑ j, (traceForm (omega K) (x * traceDualBasis (basisQ K) j) (x * traceDualBasis (basisQ K) j) +
    traceForm (omega K) (c.1 (basisQ K j)) (c.1 (basisQ K j)))

variable {T : ℚ} {θ : Conjugation K → K}

private theorem abs_trace_mul_le (fix : InV (embV θ)) (h : TwoSided (omega K) T θ) (c : Conjugation K) (x : K) :
    |Algebra.trace ℚ K (θ c * x)| ≤ traceBound T c x := by
  have nonneg (y) : 0 ≤ traceLin θ y y := by rw [traceLin_apply]; linarith [(h y).1, (h y).2]
  rw [trace_eq_sum_traceForm, traceBound, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  generalize x * _ = y, c.1 _ = z
  have plus := nonneg (y + z)
  have minus := nonneg (y - z)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, traceLin_apply,
    traceForm_comm fix z y] at plus minus
  rw [abs_le]
  constructor <;> linarith [(h y).2, (h z).2]

/-- The coordinates of `θ_c` in the dual basis are bounded integers. -/
private theorem exists_coords (fix : InV (embV θ)) (h : TwoSided (omega K) T θ) {m} {c : Conjugation K} {e : Fin m → K}
    (basis : c.IsBasis e) (mem : θ c ∈ c.traceDual (Submodule.span ℤ (Set.range e))) :
    ∃ z : Fin m → ℤ, (∀ i, |(z i : ℚ)| ≤ traceBound T c (e i)) ∧ θ c = ∑ i, (z i : ℚ) • subDual e i := by
  obtain ⟨z, hz⟩ := basis.mem_traceDual.1 mem
  refine ⟨z, fun i => ?_, hz⟩
  have coord : (m / finrank ℚ K * Algebra.trace ℚ K (θ c * e i) : ℚ) = z i := by
    rw [← Rat.cast_inj (α := ℝ), ← basis.tr_eq, hz, basis.tr_sum_subDual]
  have ratio : (m / finrank ℚ K : ℚ) ≤ 1 := div_le_one_of_le₀ (mod_cast basis.le) (by positivity)
  calc |(z i : ℚ)| = m / finrank ℚ K * |Algebra.trace ℚ K (θ c * e i)| := by
        rw [← coord, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ |Algebra.trace ℚ K (θ c * e i)| := mul_le_of_le_one_left (abs_nonneg _) ratio
    _ ≤ traceBound T c (e i) := abs_trace_mul_le fix h c _

/-! ## Encodings -/

attribute [fields] instEncPiece instEncDualCall instEncPosQuery

private theorem PosQuery.leafCount_basis_le (q : PosQuery K) (c) : leafCount (q.P c).e ≤ leafCount q :=
  calc leafCount (q.P c).e ≤ leafCount (q.P c) := (Nat.le_add_right ..).trans (Nat.le_add_left ..)
    _ ≤ leafCount q.P := leafCount_apply_le ..
    _ ≤ leafCount q := (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem traceBound_le [GaloisOverReal K] {a : ℕ} {x : K} (hx : HtOn a (· = x)) (c : Conjugation K) :
    traceBound T c x ≤ 2 ^ (leafCount T + (n + (n + 2 * (a + 5 * n * (leafCount (1 : K) + n)) + 1 + 1))) := by
  have basis : HtOn (leafCount (1 : K)) fun x => ∃ j, x = basisQ K j :=
    ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨j, e⟩ => e ▸ TableAlg.tame_basis 1 j⟩
  have products := hx.mul (subDual_eq_dualFam (basisQ K) ▸ htOn_subDual le_rfl basis)
  have term j := add_le_add
    (traceForm_omega_le (products.mono (S' := (· = x * traceDualBasis (basisQ K) j)) fun _ e =>
      ⟨_, _, rfl, ⟨j, rfl⟩, e⟩))
    (traceForm_omega_le ((basis.aut.mono (S' := (· = c.1 (basisQ K j))) fun _ e => ⟨_, _, ⟨j, rfl⟩, e⟩).of_le
      (m' := a + 5 * n * (leafCount (1 : K) + n)) (by nlinarith [finrank_pos (R := ℚ) (M := K)])))
  have sum := Finset.sum_le_card_nsmul .univ _ _ fun j _ => term j
  have nonneg := Finset.sum_nonneg (s := .univ) fun j _ => add_nonneg
    (isOmega_omega.traceForm_nonneg (x * traceDualBasis (basisQ K) j))
      (isOmega_omega.traceForm_nonneg (c.1 (basisQ K j)))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_two, ← pow_succ] at sum
  have scale : 2 / 3 * T ≤ 2 ^ leafCount T := by
    linarith [abs_le.1 (rat_abs_le_of_leafCount (x := T) le_rfl), pow_pos (two_pos (α := ℚ)) (leafCount T),
      le_abs_self T]
  rw [traceBound, pow_add, pow_add 2 n]
  exact mul_le_mul scale (sum.trans (by gcongr; exact Nat.cast_le_two_pow _)) nonneg (by positivity)

private theorem leafCount_twoSided_le [GaloisOverReal K] {m : Conjugation K → ℕ} {e : ∀ c, Fin (m c) → K} {a : ℕ}
    (ok : ∀ c : Conjugation K, c.IsBasis (e c)) (ht : ∀ c, HtOn (n * a) fun x => ∃ l, x = e c l)
    (mem : ∀ c, θ c ∈ c.traceDual (Submodule.span ℤ (Set.range (e c)))) (twoSided : TwoSided (omega K) T θ) :
    leafCount θ ≤ leafCount (Enumeration.list : List (Conjugation K)) +
      leafCount (1 : K) * (leafCount T + 6 * a + 24 * leafCount (1 : K)) := by
  have element c : leafCount (θ c) ≤ 2 * leafCount (1 : K) + 6 * n * (leafCount T +
      (n + (n + 2 * (n * a + 5 * n * (leafCount (1 : K) + n)) + 1 + 1)) + 5 * n * (n * a + n) + n + 1) := by
    obtain ⟨z, abs_le, eq_sum⟩ := exists_coords (inV_embV.2 fun c => (mem c).1) twoSided (ok c) (mem c)
    have coords : HtOn _ fun x : K => ∃ l, x = z l := ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨l, e⟩ =>
      e ▸ (Tame.intCast _).mono dvd_rfl (by
        zify
        exact_mod_cast (abs_le l).trans (traceBound_le ((ht c).mono fun _ e => ⟨l, e⟩) c))⟩
    exact (coords.dot (htOn_subDual (ok c).le (ht c)) ((Fintype.card_fin _).trans_le
      ((ok c).le.trans Nat.lt_two_pow_self.le))).leafCount_le_dim ⟨fun l => z l, _, (⟨·, rfl⟩), (⟨·, rfl⟩),
        by simpa [Rat.smul_def, dotProduct] using eq_sum⟩
  obtain ⟨d, s, hd, hs⟩ := exists_degree_eq_succ K
  grw [leafCount_fun_le θ element, Enumeration.card_eq, card_conj_le]
  refine Nat.add_le_add_left ?_ _
  calc _ ≤ 8 * n ^ 4 * (leafCount T + 6 * a + 24 * leafCount (1 : K)) := by rw [hd, hs]; ring_nf; omega
    _ ≤ _ := by grw [Described.dim_pow_four_le (1 : K)]

end One

/-! ## The further steps take polynomial time -/

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] {C₂ b : ℕ}

@[poly] theorem poly_piece {m : Γ.ι → ℕ} {e : ∀ i, Fin (m i) → K i} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    (he : Poly Γ e) (hG : Poly Γ G) (hX : Poly Γ X) : Poly Γ fun i => (⟨m i, e i, G i, X i⟩ : Piece (K i)) :=
  Piece.poly_of he.enum_of_fun.un he hG hX

derive_poly unary jOne

variable [∀ i, Enumeration (Conjugation (K i))] {q : ∀ i, PosQuery (K i)}

@[poly] theorem poly_bigA (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i)) :
    Poly Γ fun i => bigA (K i) C₂ := by poly [bigA, Poly.const C₂]

@[poly] theorem poly_posQuery {P : ∀ i, Conjugation (K i) → Piece (K i)} {α : Γ.ι → ℚ} (h1 : Poly Γ fun i => (1 : K i))
    (hP : Poly Γ P) (hα : Poly Γ α) : Poly Γ fun i => (⟨P i, α i⟩ : PosQuery (K i)) := PosQuery.poly_of h1 hP hα

section
variable (hq : Poly Γ q)
include hq

@[poly_fwd] theorem poly_one_of_query : Poly Γ fun i => (1 : K i) :=
  Poly.fst (p := fun i => ((1 : K i), (q i).P, (q i).α)) hq

@[poly_fwd] private theorem un_degree_of_query : PolyU Γ fun i => finrank ℚ (K i) := un_degree (poly_one_of_query hq)

private derive_poly PosQuery.sSq

private theorem poly_scale (width : Poly Γ fun i => (q i).sSq) : Poly Γ fun i => (q i).T C₂ := by
  poly [scaleOf, Poly.const C₂]

end

section
variable (h1 : Poly Γ fun i => (1 : K i)) (hω : Poly Γ fun i => omega (K i)) (hn : PBd Γ fun i => finrank ℚ (K i))
  {sSq T : Γ.ι → ℚ}
include h1 hω hn

private theorem poly_pieceDraw {c : ∀ i, Conjugation (K i)} {p : ∀ i, Piece (K i)} (hs : Poly Γ sSq) (hT : Poly Γ T)
    (hc : Poly Γ c) (hp : Poly Γ p) (le : ∀ i, (p i).m ≤ finrank ℚ (K i)) :
    Poly Γ fun i => (p i).draw (omega (K i)) (c i) (sSq i) (T i) := by
  refine hp.share ?_
  keep hp
  have basis := Piece.poly_e hp
  have rank := hn.of_le le
  have inner := (poly_innGram h1 le hω basis).resize_ratHt rank rank (by poly) fun i =>
    ht_innGram (le i) (.values _) (.values _)
  have center :
      Poly (Γ.all fun i => Fin (p i).m) fun x => ((p x.1).draw (omega (K x.1)) (c x.1) (sSq x.1) (T x.1)).c x.2.1 := by
    poly [Piece.draw]
  refine poly_draw (Piece.polyU_m hp) (poly_double (Piece.poly_G hp)) inner ?_
    (.resize_small (.lam basis.enum_of_fun center) (.finPi rank (basis.enum_of_fun.small.bind center.small))
      fun _ l => ⟨l, trivial, rfl⟩) hs ?_ <;> poly

variable {ans : Γ.ι → AllowedAnswers Part1}

variable (Γ ans) in
/-- The samples that `ans` allows are short. -/
abbrev ShortDraws : Prop :=
  ∃ᵈ c : ℕ, ∃ m, PBd Γ m ∧ ∀ i r (y : Fin r.m → ℤ), ans i (Part1.draw r) y → leafCount y ≤ (leafCount r + 2) ^ c + m i

omit hω hn in
private theorem feas_sampleForms {P : ∀ i, Conjugation (K i) → DualCall (K i)} (hP : Poly Γ P)
    (draws : ShortDraws Γ ans) :
    Feas Γ ans fun i => sampleForms (P i) := by
  have call : Poly (Γ.all fun i => Conjugation (K i)) fun p => P p.1 p.2.1 := by poly
  have draw := DualCall.poly_draw call
  obtain ⟨c, m, hm, short⟩ := draws
  refine .tab hP.enum_of_fun (.bind (.ask (by poly) (.of_le (((draw.leafCount.add (.const 2)).pow c).add hm.weaken)
    fun _ => short _ _)) (.step _ ?_))
  exact poly_sum_smul h1.weaken⁺ Poly.var.fun_intCast (DualCall.poly_dual call).weaken

private theorem feas_ready (hq : Poly Γ q) (width : Poly Γ fun i => (q i).sSq) (scale : Poly Γ fun i => (q i).T C₂)
    (ok : ∀ i, (q i).Valid) (dual : ∀ i q a, ans i (.inl q) a → dualAns q a) :
    Feas Γ ans fun i => (q i).ready (omega (K i)) (q i).sSq ((q i).T C₂) := by
  have piece : Poly (Γ.all fun i => Conjugation (K i)) fun p => (q p.1).P p.2.1 := by poly
  have hk : PolyEnum Γ fun i => Conjugation (K i) := hω.enum_of_fun
  have le (p : (Γ.all fun i => Conjugation (K i)).ι) := ((ok p.1).basis p.2.1).le
  have basis := Piece.poly_e piece
  have form := Piece.poly_G piece
  have each : Feas (Γ.all fun i => Conjugation (K i)) (fun p => ans p.1) fun p =>
      (prepare ((q p.1).P p.2.1).G).bind fun X => .step [30, 2, 2]
        (⟨(q p.1).draw C₂ p.2.1 { (q p.1).P p.2.1 with X }, subDual ((q p.1).P p.2.1).e⟩ : DualCall (K p.1)) :=
    .bind (feas_prepare (hn.weaken.of_le le) form (fun p => (ok p.1).isForm _) fun p => dual p.1) <| .step _ <|
      DualCall.poly_of (poly_pieceDraw h1.weaken⁺ hω.weaken⁺ hn.weaken⁺ width.weaken⁺ scale.weaken⁺ Poly.var.weaken
        (poly_piece basis.weaken form.weaken .var) fun p => le p.1)
      (poly_subDual h1.weaken le basis).weaken
  exact (Feas.tab hk each).resize
    ((small_family hk hn (hk.small.bind each.small)).mono fun _ _ o c => ⟨c, trivial, out_tab o c⟩)

/-- The calls are short, however long the samples are. -/
theorem exists_short_calls (hq : Poly Γ q) (ok : ∀ i, (q i).Valid) : Γ.Bdd fun i Z =>
    ((q i).positive C₂ (omega (K i))).Asks part1Ans fun x => (InterfaceCode.q x).size ≤ Z := by
  have width := PosQuery.sSq.poly hq
  have ready := feas_ready (C₂ := C₂) (ans := fun _ => part1Ans) h1 hω hn hq width (poly_scale hq width) ok
    fun _ _ _ => id
  obtain ⟨Y, hY, asks⟩ := ready.asks
  let Δ := Γ.ext _ fun i => ((q i).ready (omega (K i)) (q i).sSq ((q i).T C₂)).Out part1Ans
  have data : Poly Δ fun p => p.2.1 := .var
  have call : Poly (Δ.all fun p => Conjugation (K p.1)) fun p => p.1.2.1 p.2.1 := by poly
  obtain ⟨_, each, le⟩ := (DualCall.poly_draw call).leafCount.of_ext (PolyEnum.small data.enum_of_fun)
  obtain ⟨Z, hZ, le'⟩ := each.of_ext ready.small
  refine ⟨fun i => Y i + (Z i + 3), by poly, fun i => Abides.asks (P := ⊤) <| .step_bind <| .step_bind <| .step_bind <|
    .bind ⟨fun _ => id, fun x asked => (asks i x asked).trans (Nat.le_add_right _ (Z i + 3))⟩ fun P hP => .retry <|
      .bind (.tab (P := ⊤) fun c => .ask ?_ fun y _ => .step trivial) fun θ _ => .step_bind (.step_bind (.pure ?_))⟩
  · have : leafCount (P c).draw ≤ Z i := (le ⟨i, P, hP⟩ c trivial).trans (le' i P hP)
    change 2 + (1 + leafCount (P c).draw) ≤ Y i + (Z i + 3)
    omega
  · split_ifs <;> trivial

omit h1 hω hn in
private theorem feas_accepted {b : Γ.ι → Bool} {T : Γ.ι → ℚ} {θ : ∀ i, Conjugation (K i) → K i} (hb : Poly Γ b)
    (hT : Poly Γ T) (hθ : Poly Γ θ) : Feas Γ ans fun i => .pure (if b i then some (T i, θ i) else none) :=
  .pure (by poly)

/-- Lemma 30.2: the steps between two executions, given `ω` (Lemma 29.8(b)) and the Gram matrix of `b_ω`. -/
theorem feas_positive (hq : Poly Γ q) (hΩ : Poly Γ fun i => gram (omega (K i)) (basisQ (K i)))
    (ok : ∀ i, (q i).Valid) (dual : ∀ i q a, ans i (.inl q) a → dualAns q a := by exact fun _ _ _ h => h)
    (draws : ShortDraws Γ ans := by exact ⟨_, fun _ => 0, .const 0, fun _ _ _ h => h⟩) :
    Feas Γ ans fun i => (q i).positive C₂ (omega (K i)) := by
  obtain ⟨c, m, hm, short⟩ := draws
  keep width := PosQuery.sSq.poly hq
  keep scale : Poly Γ fun i => (q i).T C₂ := poly_scale hq width
  keep inner := hΩ
  refine (feas_ready h1 hω hn hq width scale ok dual).bind (.retry (.bind (feas_sampleForms h1.weaken .var
    ⟨c, _, hm.weaken, fun _ => short _⟩) ?_))
  keep sum := poly_gram_basis h1.weaken⁺ .var
  classical
  exact .bind (.step _ (poly_twoSidedOn inner.weaken⁺ scale.weaken⁺ sum).decide)
    (feas_accepted .var scale.weaken⁺ Poly.var.weaken.weaken)

end

variable [∀ i, GaloisOverReal (K i)]

/-- The families in the trace duals that satisfy (Two-sided bound) have polynomially many bits. -/
theorem small_twoSided {m : ∀ i, Conjugation (K i) → ℕ} {e : ∀ i c, Fin (m i c) → K i} {T : Γ.ι → ℚ} {a : Γ.ι → ℕ}
    (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i)) (hT : Poly Γ T) (ha : PBd Γ a)
    (ok : ∀ i (c : Conjugation (K i)), c.IsBasis (e i c))
    (ht : ∀ i c, HtOn (finrank ℚ (K i) * a i) fun x => ∃ l, x = e i c l) :
    Small Γ (fun i => Conjugation (K i) → K i) fun i θ =>
      (∀ c, θ c ∈ c.traceDual (Submodule.span ℤ (Set.range (e i c)))) ∧ TwoSided (omega (K i)) (T i) θ :=
  .of_le (by poly [hk.leafCount]) fun i _ h => leafCount_twoSided_le (ok i) (ht i) h.1 h.2

/-- The correct answers of the algorithm of Lemma 30.2 have polynomially many bits. -/
theorem small_correct (hq : Poly Γ q) (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
    (ok : ∀ i, (q i).Valid) :
    Small Γ (fun i => Scaled (K i)) fun i => (q i).Correct C₂ := by
  let Scale (i) (T : ℚ) : Prop := T.den ≤ 2 ^ leafCount (q i).α⁻¹ ∧ |T| ≤ 2 ^ leafCount (1 + bigA (K i) C₂ * (q i).α)
  have scale (i r) (h : (q i).Correct C₂ r) : Scale i r.1 := by
    refine ⟨den_le_of_one_le h.pow ((one_le_div (ok i).α_pos).2 h.le)
      ((le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl)), ?_⟩
    calc |r.1| ≤ 1 + 2 * |r.1| ^ 2 := by nlinarith [sq_nonneg (|r.1| - 1)]
      _ ≤ 1 + bigA (K i) C₂ * (q i).α := by rw [sq_abs]; linarith [h.lt]
      _ ≤ _ := (le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl)
  have number : Small Γ (fun _ => ℚ) Scale := .rat (Poly.leafCount (by poly)) (Poly.leafCount (by poly))
  have family : Small (Γ.ext _ Scale) (fun p => Conjugation (K p.1) → K p.1) fun p θ =>
      (∀ c, θ c ∈ c.traceDual ((q p.1).lat c)) ∧ TwoSided (omega (K p.1)) p.2.1 θ :=
    small_twoSided h1.weaken hk.weaken .var hq.leafCount.weaken (fun p => (ok p.1).basis) fun p c =>
      (HtOn.values _).of_le (((q p.1).leafCount_basis_le c).trans (Nat.le_mul_of_pos_left _ finrank_pos))
  exact (number.prod (number.bind family)).mono fun i r h => ⟨scale i r h, _, scale i r h, h.mem, h.twoSided⟩

end QL.NumberFields
