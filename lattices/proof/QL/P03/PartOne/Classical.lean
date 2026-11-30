/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.P03.Decoding.String
public import QL.P03.PartOne.Prep
public import QL.P03.PartOne.Runners
import QL.Data.Read.Reads
import QL.Data.Matrix.Linear
import QL.Num.Logs.Basic
public import QL.Close.Words.Shapes

/-! # Paper 3, Theorem 5.1: the second algorithm, and the theorem on the trusted machine -/

public section

namespace QL.P03

open QL.Common P02 Matrix Real Alg MeasureTheory
open Euclid (dual)
open scoped ENNReal InnerProductSpace

variable {n p : ℕ}

/-! ## Time per run of the distinguisher -/

section
variable {Γ : Ctx} {G β γ : Γ.ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]

variable (Γ) in
/-- The time of an execution with `Q` runs is `Q + 1` times a polynomial (`Feas`: polynomial time between two
events). -/
abbrev PerRun (t : ∀ i, Alg (RunSig (G i)) (γ i)) : Prop := Feas Γ (fun _ => askAns fun _ => 2) t ∧
  ∃ E, PBd Γ E ∧ ∀ i, (t i).unpaid (askAns fun _ => 2) ((E i : ℝ≥0∞) • queryPrice) ≤ E i

/-- A larger polynomial serves as well. -/
private theorem unpaid_le {G γ : Type} {t : Alg (RunSig G) γ} {ans} {E F : ℕ} (le : E ≤ F)
    (h : t.unpaid ans ((E : ℝ≥0∞) • queryPrice) ≤ E) : t.unpaid ans ((F : ℝ≥0∞) • queryPrice) ≤ E :=
  (unpaid_anti (smul_le_smul_of_nonneg_right (Nat.cast_le.2 le) zero_le)).trans h

/-- An object is computed first. -/
private theorem PerRun.share {a : ∀ i, β i} {t : ∀ i, Alg (RunSig (G i)) (γ i)} (ha : Poly Γ a)
    (h : Poly (Γ.ext β fun i x => x = a i) (fun z => a z.1) → PerRun (Γ.ext β fun i x => x = a i) fun z => t z.1) :
    PerRun Γ t := by
  obtain ⟨-, E, hE, net⟩ := h (Poly.var.congr fun z => z.2.2)
  exact ⟨.share ha fun held => (h held).1, fun i => E ⟨i, a i, rfl⟩,
    hE.le (Ctx.Le.refl.cut (P := fun i x => x = a i) ha fun _ => rfl), fun i => net ⟨i, a i, rfl⟩⟩

private theorem PerRun.after {t : ∀ i, Alg (RunSig (G i)) (β i)} {k : ∀ i, β i → Alg (RunSig (G i)) (γ i)}
    (ht : Brisk Γ (fun _ => askAns fun _ => 2) t)
    (hk : PerRun (Γ.ext β fun i => (t i).Out (askAns fun _ => 2)) fun z => k z.1 z.2.1) :
    PerRun Γ fun i => (t i).bind (k i) := by
  obtain ⟨feas, _, each, second⟩ := hk
  obtain ⟨F, hF, le⟩ := each.of_ext ht.small
  obtain ⟨E, hE, first⟩ := ht.events
  refine ⟨ht.feas.bind feas, _, hF.add hE, fun i =>
    (unpaid_bind (first i) fun a out => ?_).trans_eq (Nat.cast_add ..).symm⟩
  exact (unpaid_le ((le i a out).trans (Nat.le_add_right ..)) (second ⟨i, a, out⟩)).trans (Nat.cast_le.2 (le i a out))

end

/-- One program for two kinds of inputs, which it tells apart. -/
private theorem PerRun.sum {ι κ : Type} {α G γ : ι ⊕ κ → Type} [∀ z, Enc (α z)] [∀ z, Enc (G z)] [∀ z, Enc (γ z)]
    {x : ∀ z, α z} {t : ∀ z, Alg (RunSig (G z)) (γ z)} (test : Poly (untoldCtx 0 x) (·.isLeft = true))
    (first : PerRun (untoldCtx 0 fun i => x (.inl i)) fun i => t (.inl i))
    (second : PerRun (untoldCtx 0 fun j => x (.inr j)) fun j => t (.inr j)) : PerRun (untoldCtx 0 x) t := by
  obtain ⟨feas, _, each, events⟩ := first
  obtain ⟨feas', _, each', events'⟩ := second
  obtain ⟨E, hE, le⟩ := each.of_fiber (Γ := untoldCtx 0 x) Sum.inl .sz fun _ => le_rfl
  obtain ⟨F, hF, le'⟩ := each'.of_fiber (Γ := untoldCtx 0 x) Sum.inr .sz fun _ => le_rfl
  refine ⟨(Feas.dite (R := fun z : ι ⊕ κ => z.isLeft = true) (f := fun z _ => t z) (g := fun z _ => t z) test
    (.of_surjective (fun i => ⟨Sum.inl i, rfl⟩) ?_ feas)
    (.of_surjective (fun j => ⟨Sum.inr j, Bool.false_ne_true⟩) ?_ feas')).congr fun _ => by split <;> rfl,
    _, hE.max hF, ?_⟩
  · rintro ⟨i | j, left⟩
    exacts [⟨i, rfl⟩, nomatch left]
  · rintro ⟨i | j, right⟩
    exacts [absurd rfl right, ⟨j, rfl⟩]
  · rintro (i | j)
    · exact (unpaid_le (le_max_of_le_left (le i)) (events i)).trans (Nat.cast_le.2 (le_max_of_le_left (le i)))
    · exact (unpaid_le (le_max_of_le_right (le' j)) (events' j)).trans (Nat.cast_le.2 (le_max_of_le_right (le' j)))

/-- Given `x`, the program `P` carries out the text `t`, which has at most `N` runs. -/
structure CarriesFor {α γ : Type} [Enc α] [Enc γ] (P : Runner) (N : ℕ) (x : α) (t : Alg (RunSig (Grid p n)) γ) :
    Prop where
  executes : P.Executes x t
  runs : ∀ Q acc Φ, N ≤ Q → (∀ μ, Below (t.bind fun y => .pure (some y)) (testLaws acc) μ → Φ μ) → P.Runs Q x acc Φ

/-- CLOSING for a text that runs the distinguisher; the program is given `x` only. -/
theorem PerRun.exists_runner {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
    {n p N : ι → ℕ} {x : ∀ i, α i} {t : ∀ i, Alg (RunSig (Grid (p i) (n i))) (γ i)} (h : PerRun (untoldCtx 0 x) t)
    (count : ∀ i, (t i).wp ((Laws.on (askAns fun _ => 2)).fn queryPrice) 0 0 ≤ N i) :
    ∃ᵈ s, ∀ i, CarriesFor (.ofSource s) (N i) (x i) (t i) := by
  obtain ⟨feas, E, hE, net⟩ := h
  obtain ⟨s, d, carries⟩ := exists_askerFor feas ⟨.const _, PolyDec.bool⟩ hE net count
  refine ⟨(s, d), fun i => ⟨(carries i).1, fun Q acc Φ le hΦ => ⟨⟨fun _ => ⟨_, rfl⟩⟩, fun T enough => ?_⟩⟩⟩
  have run := (carries i).2.2 T ((Nat.mul_le_mul_right _ (Nat.succ_le_succ le)).trans enough)
  exact ⟨⟨run.halts, (carries i).2.1 T 0⟩, fun K hK => ⟨run.calls K Q ((count i).trans (Nat.cast_le.2 le)),
    (run.output K _ hK).imp fun μ ⟨below, law⟩ => ⟨hΦ μ below, law⟩⟩⟩

/-- Told `u` and given `x`, the program carries out the text `t`, which has at most `N` runs. -/
abbrev CarriesTold {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u N : ℕ) (x : α)
    (t : Alg (RunSig (Grid p n)) (Option γ)) : Prop :=
  ∀ (Q : ℕ) acc Φ, N ≤ Q → (∀ μ, Below t (testLaws acc) μ → Φ μ) → P.Runs u x (asOracle acc) ⊤ Q Φ

/-- CLOSING for a program that is told a number in which the number of runs is polynomial. -/
private theorem PerRun.exists_told {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {n p N u : ι → ℕ} {x : ∀ i, α i}
    {t : ∀ i, Alg (RunSig (Grid (p i) (n i))) (Option (γ i))} (h : PerRun (told u x) t)
    (count : ∀ i ans, (t i).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ N i) (hN : PBd (told u x) N) :
    ∃ P, ∀ i, CarriesTold P (u i) (N i) (x i) (t i) := by
  obtain ⟨feas, E, hE, net⟩ := h
  have brisk := feas.brisk (pace := .brisk) ⟨_, hE.add (hE.mul hN), fun i => (events_le_unpaid (y := E i)).trans (by
    push_cast
    gcongr
    exacts [net i, count i _])⟩
  obtain ⟨s, carries⟩ := Fast.exists_oalg ⟨brisk, .const _, PolyDec.bool⟩
  refine ⟨s.oalg, fun i Q acc Φ le hΦ => ?_⟩
  have few : (t i).wp ((Laws.on (askLaws (fun _ => 2) (asOracle acc)).ans).fn queryPrice) 0 0 ≤ (Q : ℕ∞) :=
    (count i _).trans (mod_cast le)
  exact (carries i).runs (asOracle acc) ⊤ Q Φ (fun q _ => by cases q <;> trivial) few hΦ

/-! ## Part (c): the second algorithm -/

namespace Str

variable {s : Str n p} {D : Grid p n → PMF Bool} {σ2 : ℚ} {x : Fin n → ℚ}

open ProbabilityTheory in
/-- The error `e` of width `τ' = √a` is `τ' / √(2π)` times a standard normal vector; so `Dᵀ e` is centered normal with
covariance matrix `τ'² DᵀD / 2π` (P03, proof of Theorem 5.1). -/
private theorem measurePreserving_scale (a : ℝ) : MeasurePreserving (fun g => (√a / √(2 * π)) • WithLp.toLp 2 g)
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) (gaussianMeasure (Vec (Fin n)) √a) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianMeasure, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open ProbabilityTheory in
/-- The covariance matrices of independent centered normal vectors add up; the law of the sum by (Covariance). -/
private theorem map_sum_gauss {k m : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) {D : Matrix (Fin n) (Fin k) ℝ}
    {W : Matrix (Fin m) (Fin k) ℝ} {a b c t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t)
    (e : a • (Dᵀ * D) + (b • (Dᵀ * D) + c • (Wᵀ * W)) = t • G) :
    ((gaussianMeasure (Vec (Fin n)) √a).prod
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1))).map
      (fun x => Sp.of G (Dᵀ *ᵥ x.1.ofLp + (√(b / (2 * π)) • Dᵀ *ᵥ x.2.1 + √(c / (2 * π)) • Wᵀ *ᵥ x.2.2))) =
      gaussianMeasure (Sp G) √t := by
  set R := (√t)⁻¹ • fromCols (√a • Dᵀ) (fromCols (√b • Dᵀ) (√c • Wᵀ)) with hR
  have root : R * Rᵀ = G := by
    simp only [hR, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, transpose_fromCols,
      fromCols_mul_fromRows, transpose_transpose, mul_self_sqrt ha.le, mul_self_sqrt hb, mul_self_sqrt hc, e]
    rw [← mul_assoc, ← mul_inv, mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne', one_smul]
  have split := ((measurePreserving_scale a).prod
    (measurePreserving_sumPiEquivProdPi fun _ : Fin n ⊕ Fin m => gaussianReal 0 1)).comp
    (measurePreserving_sumPiEquivProdPi fun _ : Fin n ⊕ Fin n ⊕ Fin m => gaussianReal 0 1)
  rw [← Sp.map_mulVec_pi hG root ht, ← split.map_eq,
    Measure.map_map (by exact (Sp.continuous_of.comp (by fun_prop)).measurable) split.measurable]
  congr 1
  ext g : 1
  simp only [hR, smul_mulVec, smul_smul, fromCols_mulVec, sqrt_div' _ two_pi_pos.le, div_mul_eq_mul_div, smul_add,
    mul_inv_cancel_left₀ (sqrt_pos.2 ht).ne', Function.comp_apply, Prod.map_fst, Prod.map_snd, WithLp.ofLp_smul,
    mulVec_smul]
  rfl

/-- The vector `Dᵀ e`. -/
private noncomputable def image (s : Str n p) (e : Vec (Fin n)) : s.V := Sp.of _ (((s.ψ.D s.B).map re)ᵀ *ᵥ e.ofLp)

private theorem measurable_image_add : Measurable fun x : Vec (Fin n) × s.V => s.image x.1 + x.2 :=
  ((Sp.continuous_of.comp (by fun_prop)).add continuous_snd).measurable

/-- P03, proof of Theorem 5.1: the sum `u` of `Dᵀ e` and the last two terms of `t` has the covariance matrix
`τ² r² (DᵀD + WᵀW) / 2π = r² Γ / 2π`, that is, `u ∼ ν_r` on `V_ψ`, by (Covariance). -/
private theorem Check.map_add_noiseLaw (h : s.Check) (h0 : 0 < σ2) (hc : 0 ≤ s.rSq - σ2 / s.τ2) :
    ((gaussianMeasure (Vec (Fin n)) √σ2).prod (s.ψ.noiseLaw s.B s.τ2 (s.rSq - σ2 / s.τ2 : ℚ) s.rSq)).map
      (fun x => s.image x.1 + x.2) = gaussianMeasure s.V (1 / (2 * s.J)) := by
  have τ_pos : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  have J_pos : (0 : ℝ) < s.J := mod_cast h.site.J
  have r_pos : (0 : ℝ) < s.rSq := mod_cast h.rSq_mem.1
  have c_nonneg : (0 : ℝ) ≤ (s.rSq - σ2 / s.τ2 : ℚ) := mod_cast hc
  have noise :=
    (Rep.measurePreserving_noise (B := s.B) (τ2 := s.τ2) (ψ := s.ψ) (s.rSq - σ2 / s.τ2 : ℚ) s.rSq).measurable
  set D := (s.ψ.D s.B).map (re (K := ℚ)) with hD
  set W := s.ψ.Wm.map (re (K := ℚ)) with hW
  have cov := calc
      (σ2 : ℝ) • (Dᵀ * D) + (((s.rSq - σ2 / s.τ2 : ℚ) * s.τ2 : ℝ) • (Dᵀ * D) + (s.rSq * s.τ2 : ℝ) • (Wᵀ * W))
      _ = (s.τ2 * s.rSq : ℝ) • (Dᵀ * D + Wᵀ * W) := by
        ext i j
        simp
        field
      _ = (1 / (2 * s.J) : ℝ) ^ 2 • s.ψ.G s.B s.τ2 := by
        ext i j
        simp [hD, hW, Rep.G, Rep.gram, rSq, Matrix.mul_apply]
        field
  rw [← sqrt_sq (x := 1 / (2 * s.J)) (by positivity),
    ← map_sum_gauss h.posDef (by positivity) (by positivity) (by positivity) (by positivity) cov]
  rw [Rep.noiseLaw, ← Measure.map_id (μ := gaussianMeasure _ √σ2), Measure.map_prod_map _ _ measurable_id noise,
    Measure.map_map measurable_image_add (measurable_id.prodMap noise), Measure.map_id]
  simp only [hD, hW, Function.comp_def, Prod.map, id, image, Rep.spreadR, ← map_smul, ← map_add, smul_smul,
    ← sqrt_mul c_nonneg, ← sqrt_mul r_pos.le, mul_div_assoc]

/-- An error of `2^(-h)` changes the inner products with the `d_j` by at most `2^(-h₂-1)`. -/
private theorem abs_sum_le {v : Fin n → ℝ} (h : ∀ i, |v i| ≤ 2⁻¹ ^ s.hIn) (j) :
    |∑ i, s.ψ.D s.B i j * v i| ≤ 2⁻¹ ^ (s.hTwo + 1) := by
  set N := Finset.univ.sup fun j => ⌈∑ i, |s.ψ.D s.B i j|⌉₊ with hN
  have column : ∑ i, |s.ψ.D s.B i j| ≤ N :=
    (Nat.le_ceil _).trans (mod_cast Finset.le_sup (f := fun j => ⌈∑ i, |s.ψ.D s.B i j|⌉₊) (Finset.mem_univ j))
  calc _ ≤ (∑ i, |(s.ψ.D s.B i j : ℝ)|) * 2⁻¹ ^ s.hIn := abs_dotProduct_le _ h
    _ ≤ N * 2⁻¹ ^ s.hIn := by gcongr; exact_mod_cast column
    _ ≤ _ := by rw [hIn, ← hN]; logs

/-- `h` is the least integer `h ≥ h₂ + 1` with this property. -/
theorem isLeast_hIn : IsLeast {h | s.hTwo + 1 ≤ h ∧ ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ 2⁻¹ ^ h) →
    ∀ j, |∑ i, s.ψ.D s.B i j * v i| ≤ 2⁻¹ ^ (s.hTwo + 1)} s.hIn := by
  refine ⟨⟨Nat.le_add_right .., fun _ => abs_sum_le⟩, fun h ⟨large, small⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le large
  refine Nat.add_le_add_left ((Nat.clog_le_iff_le_pow one_lt_two).2 (Finset.sup_le fun j _ => Nat.ceil_le.2 ?_)) _
  have worst := small (fun i => SignType.sign (s.ψ.D s.B i j : ℝ) * 2⁻¹ ^ (s.hTwo + 1 + t))
    (fun i => by rcases SignType.sign (s.ψ.D s.B i j : ℝ) with _ | _ | _ <;> simp) j
  simp only [← mul_assoc, self_mul_sign, ← Finset.sum_mul, ← Rat.cast_abs, ← Rat.cast_sum] at worst
  generalize ∑ i, |s.ψ.D s.B i j| = x at worst ⊢
  rw [pow_add, ← mul_assoc, mul_right_comm] at worst
  have scaled : x * (2⁻¹ : ℝ) ^ t ≤ 1 := (mul_le_iff_le_one_left (by positivity)).1 ((le_abs_self _).trans worst)
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at scaled
  exact_mod_cast scaled

/-- P03, proof of Theorem 5.1: `τ' ≤ τ/κ < τ r`; so `τ² r² - τ'²` has a square root. -/
private theorem Check.le_rSq (h : s.Check) (h0 : 0 < σ2) (hσ : √σ2 ≤ √s.τ2 / s.κ) : 0 ≤ s.rSq - σ2 / s.τ2 := by
  have τ_pos := h.data.sqrt_pos
  have J_pos : (0 : ℝ) < s.J := mod_cast h.site.J
  have lt := calc √σ2 ≤ √s.τ2 / s.κ := hσ
    _ < √s.τ2 * (1 / (2 * s.J)) := by
        rw [mul_one_div]
        gcongr
        simp [kappa]
  rw [sub_nonneg]
  logs [rSq, lt.le, h.data.pos, h.site.J]

/-- For a fixed error `e`, the algorithm fails only if Lemma 11.6 does not apply to `Dᵀ e + e'` or its algorithm
fails. -/
private theorem Good.decodeAt_le (h : s.Good D) (h0 : 0 < σ2) (hc : 0 ≤ s.rSq - σ2 / s.τ2) {l e : Vec (Fin n)}
    (hl : l ∈ latK s.B) (near : ∀ i, |x i - (l + e) i| ≤ 2⁻¹ ^ s.hIn) :
    (s.decodeAt σ2 x).prob (testLaws D) (fun y => ¬∀ j, (y j : ℝ) = ⟪l, s.ψ.d s.B j⟫_ℝ) ≤
      s.ψ.noiseLaw s.B s.τ2 (s.rSq - σ2 / s.τ2 : ℚ) s.rSq {v | s.image e + v ∈ s.badErr D} + .ofReal (1e-5 + 1e-6) := by
  have τ_pos := h.data.pos
  obtain ⟨r_pos, r_le⟩ := h.check.rSq_mem
  choose z hz using fun j =>
    (Euclid.mem_dual.1 ((Rep.isSat_sub h.data h.bounded.valid).le (Submodule.subset_span ⟨j, rfl⟩))).2 l hl
  have target (j) : |((s.ψ.D s.B)ᵀ *ᵥ x) j - (z j + Sp.co (s.image e) j)| ≤ 2⁻¹ ^ (s.hTwo + 1) := by
    have inner : (z j : ℝ) = ∑ i, s.ψ.D s.B i j * l i := by simp [← hz, Rep.d, PiLp.inner_apply, mul_comm]
    convert isLeast_hIn.1.2 _ near j using 2
    simp [image, mulVec, dotProduct, inner, mul_sub, mul_add, Finset.sum_add_distrib]
  have machine := h.lex_noise_le ⟨hc, (sub_le_self _ (by positivity)).trans r_le⟩ ⟨r_pos.le, r_le⟩ target
    (h' := s.hTwo + 1) (by rw [pow_succ]; linarith)
  refine (dist_toss _ _).trans_le (le_trans (PMF.tsum_mul_mono fun ω _ => ?_) machine)
  refine (wp_bind ..).trans_le ((Rep.always_noiseText ω).wp_laws.trans_le ?_)
  refine (decodeFin_spec.1.prob_meanC_le D _).trans (prob_mono fun y _ => mt fun found j => ?_)
  rw [found, ← hz, real_inner_comm]

/-- P03 Theorem 5.1, part (c); `ap z` are the approximations of the coordinates of `z`. -/
theorem Good.decodeAt_prob (h : s.Good D) (h0 : 0 < σ2) (hσ : √σ2 ≤ √s.τ2 / s.κ) {l : Vec (Fin n)} (hl : l ∈ latK s.B)
    {ap : Vec (Fin n) → Fin n → ℚ} (near : ∀ z i, |ap z i - z i| ≤ 2⁻¹ ^ s.hIn) :
    ∫⁻ e, (s.decodeAt σ2 (ap (l + e))).prob (testLaws D) (fun y => ¬∀ j, (y j : ℝ) = ⟪l, s.ψ.d s.B j⟫_ℝ)
      ∂gaussianMeasure _ √σ2 ≤ .ofReal 1e-4 := by
  have hc := h.check.le_rSq h0 hσ
  have bad := h.measurableSet_badErr
  calc _ ≤ ∫⁻ e, s.ψ.noiseLaw s.B s.τ2 (s.rSq - σ2 / s.τ2 : ℚ) s.rSq {v | s.image e + v ∈ s.badErr D} +
          .ofReal (1e-5 + 1e-6) ∂gaussianMeasure _ √σ2 := lintegral_mono fun e => h.decodeAt_le h0 hc hl (near _)
    _ = gaussianMeasure s.V (1 / (2 * s.J)) (s.badErr D) + .ofReal (1e-5 + 1e-6) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          ← h.check.map_add_noiseLaw h0 hc, Measure.map_apply measurable_image_add bad,
          Measure.prod_apply (measurable_image_add bad)]
        rfl
    _ ≤ .ofReal 8.4e-5 + .ofReal (1e-5 + 1e-6) := add_le_add_left h.gauss_badErr _
    _ = .ofReal ((8.4 + 1 + 0.1) * 1e-5) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)

theorem decodeAt_runs {ans} : (s.decodeAt σ2 x).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ decodeRuns n s.δ := by
  refine (Laws.fn_le_const (L := .on ans) (q := .inl _) fun ω _ => (wp_bind ..).trans_le
    ((Rep.always_noiseText ω).wp_laws.trans_le decodeFin_spec.1.runs_meanC_le)).trans_eq ?_
  simp [queryPrice]

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)}

/-- `h` is computed from the string. -/
@[poly] theorem hIn.polyU (h : Poly Γ s) (r : ∀ i, Range (n i) (s i).δ) : PolyU Γ fun i => (s i).hIn := by
  have columns : Poly Γ fun i => Finset.univ.sup fun j => ⌈∑ l, |(s i).ψ.D (s i).B l j|⌉₊ := by
    have basis : Poly Γ fun i => (s i).ψ.D (s i).B := by poly
    poly
  poly [hIn]

/-- `h` is polynomial in `n`, `p` and the size of `(B, τ², δ)`. -/
theorem pbd_hIn (hp : PBd Γ p) (hs : PBd Γ fun i => leafCount ((s i).B, (s i).τ2, (s i).δ)) (c : ∀ i, (s i).Check) :
    PBd Γ fun i => (s i).hIn := by
  have hh : PBd Γ fun i => (s i).hψ := .of_knowing _ hs fun _ => by poly
  have sizes i := (c i).bounded
  exact ((pbd_hTwo hp hs fun i => (c i).range).add (.const 1)).add
    (.of_knowing (fun i => ((s i).B, (s i).ψ)) (by size [Bounded.leafCount_le]) fun _ => by poly)

private theorem perRun_decodeAt_of {σ2 : Γ.ι → ℚ} {x : ∀ i, Fin (n i) → ℚ} (h : Poly Γ s) (known : Known Γ s)
    (hh : PolyU Γ fun i => (s i).hTwo) (hr : Poly Γ fun i => (s i).rSq) (hσ : Poly Γ σ2) (hx : Poly Γ x) :
    PerRun Γ fun i => (s i).decodeAt (σ2 i) (x i) := by
  have basis := known.D
  have len : PolyU Γ fun i => ((s i).noise (σ2 i)).len := Rep.polyU_noiseLen (by poly) (by poly) (by poly)
  refine .after (.of_ask (feas_toss len)) (.after ?noise (.after (.step _ (by poly)) ?decode))
  case noise =>
    refine Rep.brisk_noiseText ?_ ?_ ?_ ?_ ?_ ?_ ?_ .var <;> poly
  case decode =>
    exact time_meanC (brisk_decodeFin_of h.weaken⁺ known.weaken⁺ .var) (by poly)

/-- The objects derived from the string, `h₂` and `r²` are computed once. -/
private theorem perRun_decodeAt {σ2 : Γ.ι → ℚ} {x : ∀ i, Fin (n i) → ℚ} (h : Poly Γ s)
    (r : ∀ i, Range (n i) (s i).δ) (hσ : Poly Γ σ2) (hx : Poly Γ x) :
    PerRun Γ fun i => (s i).decodeAt (σ2 i) (x i) := by
  have derived := known h r
  have hh : Poly Γ fun i => UnaryNumber.mk (s i).hTwo := poly_hTwo_of h (Known.J derived)
  have hr := rSq.poly (Known.J derived)
  exact perRun_decodeAt_of h derived hh hr hσ hx

end Str

/-! ## The theorem on the trusted machine -/

theorem fourier_eq {B : RatMatrix n n} (hB : IsUnit B.det) (acc : Grid p n → PMF Bool) {d : RatVector n}
    (hd : toSpace d ∈ dual (latK B)) : fourier B acc d = coef (latK B) (accOf B acc) (toSpace d) := by
  have unit := isUnit_det_re hB
  obtain ⟨b, lat_b, coord⟩ := exists_basis_latM unit
  have accept := isAcceptOn_accOf hB acc
  rw [latK_eq, ← lat_b] at hd accept ⊢
  rw [coef_eq_cube b accept.measurable accept.per hd, fourier, cube]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [coord, chr, accFn, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec, PiLp.inner_apply]
  congr 1
  · exact congrArg _ (PMF.pr_singleton ..)
  · congr 5
    exact Finset.sum_congr rfl fun i _ => mul_comm (d i : ℝ) _

/-- P03 Theorem 5.1, part (b), for a good string. Item, with Equation 5.1. -/
theorem position {s : Str n p} {acc} (h : s.Good acc) : Position s.B √s.τ2 s.δ s.κ acc (s.ψ.D s.B) s.Γ := by
  obtain ⟨indep, sat, posDef, dominates, det, nd, a, sum, large⟩ := h.position
  have point (x : Fin s.ψ.k → ℤ) : toSpace (s.ψ.D s.B *ᵥ fun j => x j) = ∑ j, x j • s.ψ.d s.B j := by
    ext i
    simp [toSpace, Rep.d, mulVec, dotProduct, mul_comm]
  refine ⟨s.ψ.pos, ?_, ?_, posDef, fun x => point x ▸ dominates x, mod_cast det, nd, a, ?_, large⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg j => Rat.cast_eq_zero (α := ℝ).1
      (Fintype.linearIndependent_iff.1 indep (fun j => g j) ?_ j)
    ext i
    simpa [Rep.d] using congrArg (Rat.cast : ℚ → ℝ) (congrFun hg i)
  · exact Set.Subset.antisymm (fun x hx => ⟨sat.le hx, Submodule.subset_span hx⟩) fun x hx => sat.mem x hx.1 hx.2
  · convert sum using 2 with x
    rw [fourier_eq h.data.unit, point]
    · rfl
    · exact point x.1 ▸ sat.le (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[poly] private theorem poly_written {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (h : Poly Γ s) :
    Poly Γ fun i => (s i).written := by
  have basis : Poly Γ fun i => (s i).ψ.D (s i).B := by poly
  have gram : Poly Γ fun i => (s i).Γ := Rep.poly_gram_of (by poly) (by poly) (by poly) basis
  poly [Str.written]

/-- The string is read from its bits. -/
private theorem poly_of_prefixCode {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)}
    (h : Poly Γ fun i => (enc (s i)).prefixCode) :
    Poly Γ s :=
  h.val_parse.of_enc fun i => show BinaryTree.parse _ = _ by simp

/-- The objects of Definition 11.5 in the order in which they are written. -/
private abbrev Spelt (n : ℕ) : Type := (RatMatrix n n × ℚ × ℚ × UnaryNumber) ×
  Σ ψ : Σ k : UnaryNumber, Matrix (Fin n) (Fin n) ℤ × List (Fin k.n → ℚ),
    UnaryNumber × List ((Fin ψ.1.n → ℚ) × (Fin ψ.1.n → ℚ))

/-- They are the objects of an advice string. -/
private def Spelt.Proper (r : Spelt n) : Prop :=
  (0 < r.2.1.1.n ∧ r.2.1.1.n ≤ n) ∧ Range n r.1.2.2.1 ∧ r.2.2.1.n = hRep r.1.1 r.1.2.1 r.1.2.2.1

private theorem isString_iff {w : List Bool} :
    IsString n w ↔ (BinaryTree.parse w).prefixCode = w ∧ Spells (BinaryTree.parse w) (Spelt.Proper (n := n)) := by
  constructor
  · rintro ⟨p, s, range, rfl⟩
    have read : BinaryTree.parse (enc s).prefixCode = enc s := by simp
    exact ⟨by rw [read], ((s.B, s.τ2, s.δ, ⟨p⟩), ⟨⟨⟨s.ψ.k⟩, s.ψ.U, s.ψ.W⟩, ⟨s.hψ⟩, s.rows⟩), read.symm,
      ⟨s.ψ.pos, s.ψ.le⟩, range, rfl⟩
  · rintro ⟨whole, ⟨⟨B, τ2, δ, ⟨p⟩⟩, ⟨⟨k⟩, U, W⟩, ⟨h⟩, rows⟩, spelt, ⟨pos, le⟩, range, rfl : h = hRep B τ2 δ⟩
    exact ⟨p, ⟨B, τ2, δ, ⟨k, pos, le, U, W⟩, rows⟩, range, (congrArg BinaryTree.prefixCode spelt).trans whole⟩

/-- Advice strings are recognized in polynomial time. -/
private theorem poly_isString {Γ : Ctx} {n : Γ.ι → ℕ} {w : Γ.ι → List Bool} (hn : PolyU Γ n) (hw : Poly Γ w) :
    Poly Γ fun i => IsString (n i) (w i) := by
  have vectors {Δ : Ctx} {k : Δ.ι → ℕ} (hk : PolyU Δ k) : Reads Δ fun i => Fin (k i) → ℚ := .vec hk.toPoly .rat
  have reads : Reads Γ fun i => Spelt (n i) :=
    ((Reads.matrix hn.toPoly hn.toPoly .rat).prod (Reads.rat.prod (Reads.rat.prod .un))).prod
      ((Reads.un.sigma ((Reads.matrix hn.toPoly.weaken hn.toPoly.weaken .int).prod (vectors .var).list)).sigma
        (Reads.un.prod ((vectors (by poly)).prod (vectors (by poly))).list))
  have proper : Poly (Γ.all fun i => Spelt (n i)) fun z => z.2.1.Proper := by poly [Spelt.Proper, hRep]
  have test := reads.test (P := fun _ => Spelt.Proper) proper
  have spelt : Poly Γ fun i => Spells (BinaryTree.parse (w i)) (Spelt.Proper (n := n i)) :=
    Poly.feed (f := fun i v => Spells v (Spelt.Proper (n := n i))) test .refl hw.val_parse fun _ => trivial
  exact ((hw.val_parse.val_prefixCode.eq hw).and' spelt).congr_iff fun _ => isString_iff.symm

/-- An input of the first algorithm. -/
structure PrepIn : Type where
  (n p : ℕ)
  B : RatMatrix n n
  (τ2 δ ε : ℚ)
  ok : Input B τ2 δ ε

/-- An input of the second algorithm with an advice string. -/
private structure StringIn : Type where
  (n p : ℕ)
  s : Str n p
  σ2 : ℚ
  x : RatVector n
  range : Range n s.δ

/-- An input of the second algorithm with another bit string. -/
private structure Other : Type where
  (n p : ℕ)
  w : List Bool
  σ2 : ℚ
  x : RatVector n
  other : ¬IsString n w

/-- A string that passes the check. -/
private structure Checked : Type where
  (n p : ℕ)
  s : Str n p
  check : s.Check

/-- The program `H` computes `h`, which is polynomially bounded. -/
private abbrev FindsH (H : Made) (c : ℕ) : Prop := ∀ x : Checked,
  H.oalg.Maps 0 (enc x.s).prefixCode x.s.hIn ∧ x.s.hIn ≤ (leafCount (x.s.B, x.s.τ2, x.s.δ) + x.p + 2) ^ c

private theorem exists_first : ∃ᵈ s, ∀ x : PrepIn, CarriesFor (.ofSource s) (prepRuns x.n x.δ x.ε)
    (x.B, x.τ2, x.δ, x.ε, UnaryNumber.mk x.p) (first x.ok.range.one_le x.B x.τ2 x.δ x.ε x.p) := by
  have given := poly_untold (u := 0) (x := fun x : PrepIn => (x.B, x.τ2, x.δ, x.ε, UnaryNumber.mk x.p))
  have precision : PolyU (untoldCtx 0 _) PrepIn.p := given.snd.snd.snd.snd
  obtain ⟨feas, net⟩ := time_meanC (brisk_prep given.fst given.snd.fst given.snd.snd.fst given.snd.snd.snd.fst
    precision PrepIn.ok) precision
  exact PerRun.exists_runner ⟨feas.bind (.step _ (by poly)), net⟩ fun x =>
    (uses_prep x.ok).runs_meanC_le.trans (by simp)

/-- One program for all bit strings: it tests whether it is given an advice string. -/
private theorem exists_second : ∃ᵈ s, (∀ x : StringIn,
    CarriesFor (.ofSource s) (decodeRuns x.n x.s.δ) ((enc x.s).prefixCode, x.σ2, x.x) (x.s.decodeAt x.σ2 x.x)) ∧
    ∀ x : Other, CarriesFor (p := x.p) (n := x.n) (.ofSource s) 0 (x.w, x.σ2, x.x) (.pure (0 : Fin 0 → ℤ)) := by
  let n : StringIn ⊕ Other → ℕ := Sum.elim (·.n) (·.n)
  let k : StringIn ⊕ Other → ℕ := Sum.elim (·.s.ψ.k) 0
  let x : ∀ z, List Bool × ℚ × RatVector (n z) :=
    Sum.rec (fun x => ((enc x.s).prefixCode, x.σ2, x.x)) fun x => (x.w, x.σ2, x.x)
  let t : ∀ z, Alg (RunSig (Grid (Sum.elim (·.p) (·.p) z) (n z))) (Fin (k z) → ℤ) :=
    Sum.rec (fun x => x.s.decodeAt x.σ2 x.x) fun _ => .pure 0
  have given := poly_untold (u := 0) (x := x)
  have test : Poly (untoldCtx 0 x) (·.isLeft = true) :=
    (poly_isString (Poly.un_dim given.snd.snd) given.fst).congr_iff
      (Sum.rec (fun z => iff_of_true ⟨_, z.s, z.range, rfl⟩ rfl) fun z => iff_of_false z.other nofun)
  have string := poly_untold (u := 0) (x := fun z : StringIn => ((enc z.s).prefixCode, z.σ2, z.x))
  have decode := Str.perRun_decodeAt (poly_of_prefixCode string.fst) StringIn.range string.snd.fst string.snd.snd
  have refuse : PerRun (untoldCtx 0 fun z => x (.inr z)) fun z => t (.inr z) :=
    ⟨.pure (.const (0 : Fin 0 → ℤ)), _, .const 0, fun _ => zero_le⟩
  have all := PerRun.sum (x := x) (t := t) test decode refuse
  obtain ⟨s, carries⟩ := all.exists_runner (N := Sum.elim (fun x => decodeRuns x.n x.s.δ) 0) <| by
    rintro (z | z)
    exacts [Str.decodeAt_runs (s := z.s), zero_le]
  exact ⟨s, fun z => carries (.inl z), fun z => carries (.inr z)⟩

private theorem exists_findsH : ∃ᵈ (H : Made) (c : ℕ), FindsH H c := by
  have given :
      Poly (told (fun _ : Checked => 0) fun x => (enc x.s).prefixCode) fun x =>
        (UnaryNumber.mk 0, (enc x.s).prefixCode) := .given
  obtain ⟨H, maps⟩ := (Str.hIn.polyU (poly_of_prefixCode given.snd) (·.check.range)).toPoly.exists_returns
  obtain ⟨c, bound⟩ := (Str.pbd_hIn (Γ := ⟨Checked, fun _ => .nil, fun x => leafCount (x.s.B, x.s.τ2, x.s.δ) + x.p⟩)
    (PBd.sz.of_le fun _ => Nat.le_add_left ..) (PBd.sz.of_le fun _ => Nat.le_add_right ..) Checked.check).exists_le
  exact ⟨H, c, fun x => ⟨maps x, bound x⟩⟩

private theorem prepRuns_le {δ ε : ℚ} {C : ℕ} (hn : 1 ≤ n) (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1) (hC : 100 ≤ C) :
    prepRuns n δ ε ≤ (n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size) ^ C := by
  have hd : 1 ≤ ⌈1 / δ⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 hδ)
  have he : 1 < ⌈1 / ε⌉₊.size := Nat.lt_size.2 (Nat.lt_ceil.2 (by simpa using one_lt_one_div hε hε'))
  unfold prepRuns decodeRuns
  generalize ⌈1 / δ⌉₊ = d at *
  generalize ⌈1 / ε⌉₊.size = e at *
  logs [n ≤ n + d + e, d ≤ n + d + e, 1 + e ≤ n + d + e, 4 ≤ n + d + e]

private theorem decodeRuns_le {δ : ℚ} {C : ℕ} (h : Range n δ) (hC : 128 ≤ C) : decodeRuns n δ ≤ (n + ⌈1 / δ⌉₊) ^ C := by
  have hn := h.one_le
  have hd : 1 ≤ ⌈1 / δ⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 h.pos)
  unfold decodeRuns
  generalize ⌈1 / δ⌉₊ = d at *
  logs [n ≤ n + d, d ≤ n + d, 2 ≤ n + d]

/-- Part (c) for a program of which `R` says that its output has a law with a given property. -/
private theorem decodes {s : Str n p} {acc : Grid p n → PMF Bool} (good : s.Good acc)
    {R : ℚ → RatVector n → (PMF (Option (Fin s.ψ.k → ℤ)) → Prop) → Prop}
    (hP : ∀ σ2 x Φ, (∀ μ, Below ((s.decodeAt σ2 x).bind fun y => .pure (some y)) (testLaws acc) μ → Φ μ) → R σ2 x Φ) :
    DecodesBy R s.hIn s.B √s.τ2 s.κ (s.ψ.D s.B) := by
  intro σ2 h0 hσ l hl ap hap near
  let fail (x : RatVector n) :=
    (s.decodeAt σ2 x).prob (testLaws acc) fun y => ¬∀ j, (y j : ℝ) = ⟪l, s.ψ.d s.B j⟫_ℝ
  refine ⟨fail, fun x => hP σ2 x _ fun μ hμ => (hμ.le_prob _).trans ?_, ?_⟩
  · exact (prob_bind_pure _).trans_le (prob_mono fun y _ => mt fun found => ⟨y, rfl, found⟩)
  · have meas : Measurable fun e : Vec (Fin n) => fail (ap (l + e).ofLp) :=
      (measurable_of_countable fail).comp ((measurable_to_countable' hap).fun_comp (by fun_prop))
    have bound := good.decodeAt_prob h0 hσ hl (ap := fun z => ap z.ofLp) fun z => near _
    rw [gaussianMeasure_eq_pi] at bound
    exact (lintegral_map meas (WithLp.measurable_toLp ..)).ge.trans bound

/-- No assumption. P03 Theorem 5.1. -/
theorem exists_classical : ∃ᵈ (K : MadeAfter) (H : Made) (P₁) (P₂) (C : ℕ),
    Classical kappa K.oalg H.oalg (.ofSource P₁) (.ofSource P₂) C := by
  have given : Poly (told (fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.1) fun x => x.1) fun x =>
    (UnaryNumber.mk x.1.1, x.1) := .given
  obtain ⟨K, findsκ⟩ := (kappa.polyU given.fst given.snd.snd fun x => x.2).toPoly.exists_returns
  obtain ⟨g, rank⟩ := exists_ticker_given (u := fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.1) (x := fun x => x.1)
    (of_input (·.fst))
  obtain ⟨H, c, findsH⟩ := exists_findsH
  obtain ⟨P₁, isFirst⟩ := exists_first
  obtain ⟨P₂, isSecond, refuses⟩ := exists_second
  refine ⟨(g, K), H, P₁, P₂, max 128 c, MadeAfter.untold _, fun n δ hn hδ hδ' => ⟨?_,
      (findsκ ⟨(n, δ), hn, hδ, hδ'⟩).after (rank ⟨(n, δ), hn, hδ, hδ'⟩)⟩,
    fun n p B τ2 δ ε acc hn hB hτ hδ hδ' hε hε' => ?_, ⟨inferInstance, rfl,
    fun n p s check => (findsH ⟨n, p, s, check⟩).1,
    fun n p hn B τ2 δ ε hB hτ hδ hδ' hε hε' =>
      (isFirst ⟨n, p, B, τ2, δ, ε, ⟨isBasis_iff.1 hB, hτ⟩, ⟨hn, hδ, hδ'⟩, hε, hε'⟩).executes,
    fun n p s range => ⟨fun _ σ2 x =>
      (isSecond ⟨n, p, s, σ2, x, range⟩).runs _ _ _ (decodeRuns_le range (le_max_left ..)) fun _ _ => trivial,
      fun σ2 x => (isSecond ⟨n, p, s, σ2, x, range⟩).executes⟩⟩,
    fun n p w σ2 x acc other => (refuses ⟨n, p, w, σ2, x, other⟩).runs _ _ _ le_rfl fun μ hμ =>
      PMF.eq_pure_of_support fun _ possible => let ⟨_, zero, out⟩ := hμ.out possible; out.trans (congrArg _ zero)⟩
  · have range : Range n δ := ⟨hn, hδ, hδ'⟩
    refine range.kappa_le.trans (mul_le_mul_of_nonneg_right ?_ ((log_pos one_lt_two).le.trans range.log_two_le_ell))
    exact_mod_cast le_max_of_le_left (by norm_num)
  intro Q
  have input : Input B τ2 δ ε := ⟨⟨isBasis_iff.1 hB, hτ⟩, ⟨hn, hδ, hδ'⟩, hε, hε'⟩
  have prep_le : prepRuns n δ ε ≤ Q := prepRuns_le hn hδ hε hε' (le_max_of_le_left (by norm_num))
  have decode_le : decodeRuns n δ ≤ Q := (Nat.le_mul_of_pos_right _ (Nat.add_pos_left one_pos _)).trans prep_le
  have uses := uses_prep (p := p) (hn := hn) input
  refine (isFirst ⟨n, p, B, τ2, δ, ε, input⟩).runs _ _ _ prep_le fun μ hμ => ⟨fun k D Γ w hw => ?_, fun hadv => ?_⟩
  · obtain ⟨_, ⟨o, ho, last⟩, ⟨⟩⟩ := hμ.out hw
    obtain _ | d | s := o <;> cases out_step.1 last
    have same : s.δ = δ := (prep_from _ (out_subst.1 ho)).2.2
    exact fun acc σ2 x =>
      (isSecond ⟨n, p, s, σ2, x, same ▸ input.range⟩).runs _ _ _ ((congrArg _ same).trans_le decode_le) fun _ _ => ⟨⟩
  · refine hμ.le_pr (sub_le_self (1 : ℝ) (Rat.cast_nonneg.2 hε.le))
      (((prob_bind_pure _).trans (prob_bind_step ..)).trans_le ?_)
    rw [sub_sub_cancel]
    refine (uses.prob_meanC_le acc _).trans
      (le_trans (prob_mono fun o ho => mt fun good => ?_) (prep_prob (hn := hn) input hadv))
    obtain _ | d | s := o
    · exact good
    · exact good
    · obtain ⟨rfl, rfl, rfl⟩ := prep_from _ ho
      obtain ⟨maps, bound⟩ := findsH ⟨n, p, s, good.check⟩
      have bits := leafCount_le_length_bitsOf (s.B, s.τ2, s.δ)
      refine ⟨position good, s.hIn, maps, bound.trans ?_,
        decodes good fun σ2 x _ => (isSecond ⟨n, p, s, σ2, x, good.range⟩).runs _ _ _ decode_le⟩
      exact (Nat.pow_le_pow_left (by dsimp only; omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

private theorem pbd_prepRuns {Γ : Ctx} {n u : Γ.ι → ℕ} {δ ε : Γ.ι → ℚ} (hu : PBd Γ u)
    (ok : ∀ i, 1 ≤ n i ∧ 0 < δ i ∧ 0 < ε i ∧ ε i < 1 ∧ n i + ⌈1 / δ i⌉₊ + ⌈1 / ε i⌉₊.size ≤ u i) :
    PBd Γ fun i => prepRuns (n i) (δ i) (ε i) :=
  (hu.pow 100).of_le fun i => have ⟨hn, hδ, hε, hε', le⟩ := ok i
    (prepRuns_le hn hδ hε hε' le_rfl).trans (Nat.pow_le_pow_left le _)

/-- P03 Theorem 5.1 for programs that are told the numbers in the bounds for the time. -/
theorem exists_classical_told : ∃ (H : PolyOracleProgram) (P₁ P₂ : PolyOracleProgram) (c : ℕ), 128 ≤ c ∧
    ∀ n p (B : RatMatrix n n) (τ2 δ ε : ℚ) (acc : Grid p n → PMF Bool),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 → ∀ C ≥ c,
    let u := n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size
    let second {k : ℕ} w (acc : Grid p n → PMF Bool) σ2 (x : RatVector n) (Φ : PMF (Option (Fin k → ℤ)) → Prop) :=
      P₂.Runs (u + p) (w, σ2, x) (asOracle acc) ⊤ (u ^ C : ℕ) Φ
    P₁.Runs u (B, τ2, δ, ε, unary p) (asOracle acc) ⊤ (u ^ C : ℕ) fun μ : PMF (Option (Prepared n)) =>
      (∀ k D Γ w, some (.inr ⟨k, D, Γ, w⟩) ∈ μ.support → ∀ acc σ2 x, second (k := k) w acc σ2 x ⊤) ∧
      (δ ≤ advantage B p √τ2 acc → (1 : ℝ) - ε ≤ μ.prob {o | ∃ y ∈ o, match y with
        | .inl d => ShortDual B (√(kappa n δ) / √τ2) d
        | .inr ⟨_, D, Γ, w⟩ => Position B √τ2 δ (kappa n δ) acc D Γ ∧ ∃ h : ℕ, H.Maps 0 w h ∧
            h ≤ (bitSize (B, τ2, δ) + p + 2) ^ C ∧ DecodesBy (second w acc) h B √τ2 (kappa n δ) D}) := by
  obtain ⟨H, c, findsH⟩ := exists_findsH
  let u (x : PrepIn) := x.n + ⌈1 / x.δ⌉₊ + ⌈1 / x.ε⌉₊.size
  have given := (poly_told (u := u) (x := fun x : PrepIn => (x.B, x.τ2, x.δ, x.ε, unary x.p))).2
  have precision : PolyU (told u _) PrepIn.p := .of_unary given.snd.snd.snd.snd
  obtain ⟨feas, net⟩ := time_meanC (brisk_prep given.fst given.snd.fst given.snd.snd.fst given.snd.snd.snd.fst
    precision PrepIn.ok) precision
  obtain ⟨P₁, isFirst⟩ := PerRun.exists_told (t := fun x : PrepIn => first x.ok.range.one_le x.B x.τ2 x.δ x.ε x.p)
    ⟨feas.bind (.step _ (by poly)), net⟩ (fun x _ => (uses_prep x.ok).runs_meanC_le.trans (by simp))
    (pbd_prepRuns poly_told.1.bd fun x => ⟨x.ok.range.one_le, x.ok.range.pos, x.ok.3, x.ok.4, le_rfl⟩)
  let ι := {z : StringIn × ℕ // z.1.n + ⌈1 / z.1.s.δ⌉₊ ≤ z.2}
  have string := (poly_told (u := fun z : ι => z.1.2) (x := fun z => ((enc z.1.1.s).prefixCode, z.1.1.σ2, z.1.1.x))).2
  obtain ⟨feas, net⟩ :=
    Str.perRun_decodeAt (poly_of_prefixCode string.fst) (·.1.1.range) string.snd.fst string.snd.snd
  obtain ⟨P₂, isSecond⟩ := PerRun.exists_told
    (t := fun z : ι => (z.1.1.s.decodeAt z.1.1.σ2 z.1.1.x).bind fun y => .pure (some y))
    ⟨feas.bind (.pure Poly.var.some), net⟩ (fun z _ => Str.decodeAt_runs (s := z.1.1.s))
    ((poly_told.1.bd.pow 128).of_le fun z => (decodeRuns_le z.1.1.range le_rfl).trans (Nat.pow_le_pow_left z.2 _))
  refine ⟨H.oalg, P₁, P₂, max 128 c, le_max_left .., fun n p B τ2 δ ε acc hn hB hτ hδ hδ' hε hε' C hC => ?_⟩
  intro u second
  have input : Input B τ2 δ ε := ⟨⟨isBasis_iff.1 hB, hτ⟩, ⟨hn, hδ, hδ'⟩, hε, hε'⟩
  have prep_le : prepRuns n δ ε ≤ u ^ C := prepRuns_le hn hδ hε hε' (le_trans (by norm_num) (le_of_max_le_left hC))
  have decode_le : decodeRuns n δ ≤ u ^ C := (Nat.le_mul_of_pos_right _ (Nat.add_pos_left one_pos _)).trans prep_le
  have uses := uses_prep (p := p) (hn := hn) input
  have runs (s : Str n p) (same : s.δ = δ) (acc : Grid p n → PMF Bool) σ2 x Φ :
      (∀ μ, Below ((s.decodeAt σ2 x).bind fun y => .pure (some y)) (testLaws acc) μ → Φ μ) →
        second (enc s).prefixCode acc σ2 x Φ :=
    have told : n + ⌈1 / s.δ⌉₊ ≤ u + p := same ▸ (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    isSecond ⟨(⟨n, p, s, σ2, x, same ▸ input.range⟩, u + p), told⟩ _ acc Φ
      ((congrArg (decodeRuns n) same).trans_le decode_le)
  refine isFirst ⟨n, p, B, τ2, δ, ε, input⟩ _ _ _ prep_le fun μ hμ => ⟨fun k D Γ w hw => ?_, fun hadv => ?_⟩
  · obtain ⟨o, ho, last⟩ := hμ.out hw
    obtain _ | d | s := o <;> cases out_step.1 last
    exact fun acc σ2 x => runs s (prep_from _ (out_subst.1 ho)).2.2 acc σ2 x _ fun _ _ => ⟨⟩
  · refine hμ.le_pr (sub_le_self (1 : ℝ) (Rat.cast_nonneg.2 hε.le)) ((prob_bind_step ..).trans_le ?_)
    rw [sub_sub_cancel]
    refine (uses.prob_meanC_le acc _).trans
      (le_trans (prob_mono fun o ho => mt fun good => ?_) (prep_prob (hn := hn) input hadv))
    obtain _ | d | s := o
    · exact good.elim
    · exact ⟨_, rfl, good⟩
    · obtain ⟨rfl, rfl, rfl⟩ := prep_from _ ho
      obtain ⟨maps, bound⟩ := findsH ⟨n, p, s, good.check⟩
      have bits : _ ≤ bitSize (s.B, s.τ2, s.δ) := leafCount_le_length_bitsOf _
      refine ⟨_, rfl, position good, s.hIn, maps, bound.trans ?_, decodes good (runs s rfl acc)⟩
      exact (Nat.pow_le_pow_left (by dsimp only; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (le_of_max_le_right hC))

end QL.P03
