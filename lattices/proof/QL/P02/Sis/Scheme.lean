/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Ideal
import QL.Num.Logs.Basic
import QL.P02.Hidden
import QL.P02.Cut.Filtration
import QL.Algo.Draw.Lattice.Bits
public import QL.P02.Background.Basic
public import Mathlib.Tactic.DeriveCountable
import QL.Lattice.Smoothing.Closure
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.Basic
import QL.Text.Alg.Value.Det

/-! # Paper 2, Algorithm 7.1: the steps that Algorithms 7.1, 8.4, 10.9 and 11.4 share

The four trials differ in the moduli and relative widths of the samples, in step 3 (`run`: the answer if `χ = 1`,
`none` if `χ = 0`), in the vector `u` and in the matrix that is subtracted for `𝔟 = 0`. An idealized trial is given by
its distribution. -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

variable {n m : ℕ} {Z Tr T : Type}

/-- The lattice `N`, the largest `(s / P)`-smooth sublattice of `M = L(B)`. -/
noncomputable abbrev smoothPart (ε : ℝ) (B : List (QVec n)) (s P : ℚ) : Submodule ℤ (Vec (Fin n)) :=
  smoothTerm ε (latL B) (s / P)

/-- The span `W` of `N`. -/
noncomputable abbrev smoothSpan (ε : ℝ) (B : List (QVec n)) (s P : ℚ) : Submodule ℝ (Vec (Fin n)) :=
  linearSpan (smoothPart ε B s P)

theorem smoothSpan_le {ε : ℝ} {B : List (QVec n)} {s P : ℚ} : smoothSpan ε B s P ≤ spanL B :=
  sp_latL B ▸ span_mono (smoothTerm_le _ _ _)

instance : MeasurableSpace (Raw n m T) := ⊤

instance : DiscreteMeasurableSpace (Raw n m T) := ⟨fun _ => trivial⟩

deriving instance Countable for Raw

/-- The bit `χ`. -/
@[expose] def chi (o : Option Z) : ℝ := o.elim 0 fun _ => 1

namespace Scheme

variable (S : Scheme n m Z) (B : List (QVec n))

/-- The values of the samples: `y_l ∈ q_l⁻¹ M`. -/
@[expose] def Sample (y : Fin m → QVec n) : Prop := ∀ l, y l ∈ listSpan ℤ (S.fine B l)

/-- The lattice `σ Γ` of the matrices whose column `l` lies in `(q_l r_l)⁻¹ M`. -/
@[expose] noncomputable def big : Submodule ℤ (Pts n m) where
  carrier := {X | ∀ l, ((S.q l : ℝ) * S.r l) • X l ∈ latL B}
  add_mem' h h' l := by simpa [smul_add] using (latL B).add_mem (h l) (h' l)
  zero_mem' l := by simp
  smul_mem' c X h l := by
    have := (latL B).smul_mem c (h l)
    rwa [smul_comm] at this

/-- Steps 2 and 3 as a probability space. -/
noncomputable abbrev law (K : (Fin m → QVec n) → PMF T) (σ : ℝ) : Measure (Raw n m T) := (S.raw B K σ).toMeasure

variable (run : (Fin m → QVec n) → PMF (Option Z))

/-- `F(σ) = Pr[χ = 1]` -/
@[expose] noncomputable def succ (σ : ℝ) : ℝ := ((S.draw B σ).bind run).prob {o | o ≠ none}

/-- `Pr[χ = 1, u ∈ 𝒳]` at the width `σ`. -/
@[expose] noncomputable def hit (σ : ℝ) (X : Set (Vec (Fin n))) : ℝ :=
  (S.raw B run σ).prob {w | ∃ z, w.o = some z ∧ toSpace (S.comb z w.y) ∈ X}

/-- The expectation of the matrix of step 4 at the width `σ`. -/
@[expose] noncomputable def mean (Υ σ : ℝ) (bit : Bool) : Pts n n := ∫ w, ofMat (S.matrix B Υ σ bit w) ∂S.law B run σ

/-- The value `τ` is a possible outcome of step 3 on the samples `y`. -/
structure Occurs (K : (Fin m → QVec n) → PMF T) (y : Fin m → QVec n) (τ : T) : Prop where
  sample : S.Sample B y
  mem : τ ∈ (K y).support

/-- What holds of an answer `z` to the samples `y`; `N = 1` except for modules. -/
@[sign] structure Answer (N : ℝ) (y : Fin m → QVec n) (z : Z) : Prop where
  mem : S.comb z y ∈ listSpan ℤ B
  nsq_pos : 0 < S.nsq z
  norm : (normSq (S.comb z y) : ℝ) ≤ N * S.nsq z * ‖S.tens y‖ ^ 2
  opNorm_sig : ‖matR (S.sig z)‖ ≤ N

/-- What holds of the values of steps 2 and 3, whatever the oracle. -/
structure Valid (N : ℝ) (w : Raw n m (Option Z)) : Prop where
  sample : S.Sample B w.y
  sample' : S.Sample B w.y'
  answer : ∀ z, w.o = some z → S.Answer B N w.y z

/-- What holds of every answer with `χ = 1`. -/
@[sign] structure Sound (N h : ℝ) : Prop where
  one_le : 1 ≤ N
  le : N ≤ n
  answer : ∀ {y z}, S.Occurs B run y (some z) → S.Answer B N y z
  nsq_le : ∀ {y z}, S.Occurs B run y (some z) → S.nsq z ≤ h ^ 2
  trace_sig : ∀ {y z}, S.Occurs B run y (some z) → (projL B * S.sig z).trace = B.length

/-- The probability of a transcript `τ` with `χ = 1` is invariant under adding `M ⊗ Π(τ)` to `σ X`. -/
structure Hides (K : (Fin m → QVec n) → PMF Tr) (res : Tr → Option Z) (per : Tr → Fin m → Vec (Fin m)) : Prop where
  run_eq : ∀ y, S.Sample B y → run y = (K y).map res
  indep : ∀ {y τ}, S.Occurs B K y τ → res τ ≠ none → LinearIndependent ℝ (per τ) ∧ maxGramSchmidtNorm (per τ) ≤ 1
  le : ∀ {y τ}, S.Occurs B K y τ → res τ ≠ none → latTensor (latL B) (spannedLattice (per τ)) ≤ S.big B
  inv : ∀ {y τ}, S.Occurs B K y τ → res τ ≠ none → ∀ y', S.Sample B y' →
    S.tens y' - S.tens y ∈ latTensor (latL B) (spannedLattice (per τ)) → K y' τ = K y τ

end Scheme

/-! ## The numbers -/

attribute [sign] Params

namespace Params

variable {h ε δ : ℝ} {b P η : ℚ} (hp : Params n m h ε δ b P η)
include hp

theorem two_le_cast : (2 : ℝ) ≤ n := mod_cast hp.two_le

theorem one_le_cast : (1 : ℝ) ≤ m := mod_cast hp.one_le

@[sign] theorem one_le_b : (1 : ℝ) ≤ b := by logs [hp.le_b, hp.one_le_h, hp.two_le]

@[sign] theorem one_le_P : (1 : ℝ) ≤ P := by logs [hp.le_P]

theorem mul_eps_le : n * m * ε ≤ δ / (10 ^ 5 * n ^ 2 * m) := by logs [hp.eps_le]

theorem eps_small : ε ≤ 1 / 12 := by logs [hp.eps_le, hp.delta_le, hp.two_le, hp.one_le]

@[sign] theorem one_le_eta : (1 : ℝ) ≤ η := (one_le_etaZ hp.eps_pos hp.eps_small).trans hp.le_eta

/-- `(1 + ε)^k - 1 ≤ 2 n m ε` for `k ≤ n m`. -/
theorem one_add_pow_le {k : ℕ} (hk : k ≤ n * m) : (1 + ε) ^ k - 1 ≤ 2 * n * m * ε := by
  calc (1 + ε) ^ k - 1 ≤ (1 + ε) ^ (n * m) - 1 := by gcongr; linarith [hp.eps_pos]
    _ ≤ 2 * ((n * m : ℕ) * ε) := one_add_pow_sub_one_le hp.eps_pos.le (by logs [hp.mul_eps_le, hp.delta_le])
    _ = _ := by push_cast; ring

end Params

/-- `ε' = (1 + ε)^(n m) - 1` -/
@[expose] noncomputable def epsBar (n m : ℕ) (ε : ℝ) : ℝ := (1 + ε) ^ (n * m) - 1

namespace Params

variable {h ε δ μ : ℝ} {b P η : ℚ} (hp : Params n m h ε δ b P η)
include hp

theorem epsBar_nonneg : 0 ≤ epsBar n m ε := sub_nonneg.2 (one_le_pow₀ (by linarith [hp.eps_pos]))

theorem epsBar_le : epsBar n m ε ≤ 2 * δ / (10 ^ 5 * n ^ 2 * m) := by
  rw [mul_div_assoc]
  linarith [hp.one_add_pow_le le_rfl, hp.mul_eps_le, epsBar.eq_1 n m ε]

theorem epsBar_small : epsBar n m ε ≤ 1 / 10 ^ 5 := hp.epsBar_le.trans (by logs [hp.delta_le])

theorem epsBar_rpow_le (hμ : 1 ≤ μ) : epsBar n m ε ^ (μ ^ 2) ≤ epsBar n m ε :=
  rpow_le_self_of_le_one hp.epsBar_nonneg (hp.epsBar_small.trans (by norm_num)) (one_le_pow₀ hμ)

end Params

theorem TrialPair.s_pos {b s : ℚ} {B : List (QVec n)} (pair : TrialPair b B s) (hb : (0 : ℝ) < b) : (0 : ℝ) < s := by
  have gs_pos : 0 < ‖gramSchmidt ℝ (fam B) ⟨0, List.length_pos_iff.2 pair.ne⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ pair.indep)
  exact (div_pos (gs_pos.trans_le (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..)) (by positivity)).trans_le pair.le

/-- PAPER. P02 (7.1), for the lattice `𝒩 = σ⁻¹ N ⊗ Π` at the width `σ = μ s`; `Π = ℤ^m` in Proposition 7.2, and `Π` has
a basis `p` with `‖p̃‖ ≤ 1` in Lemma 8.5 and Proposition 11.5. -/
theorem Params.margin {h ε δ μ : ℝ} {b P η s : ℚ} {B : List (QVec n)} (hp : Params n m h ε δ b P η)
    (pair : TrialPair b B s) {p : Fin m → Vec (Fin m)} (indep : LinearIndependent ℝ p)
    (short : maxGramSchmidtNorm p ≤ 1) (hμ : 1 ≤ μ) :
    let 𝒩 := (μ * s)⁻¹ • latTensor (smoothTerm ε (latL B) (s / P)) (spannedLattice p)
    let ε' := (1 + ε) ^ (n * m) - 1
    gaussianMass √2 ((dual 𝒩 : Set (Pts n m)) \ {0}) ≤ ε' ^ (μ ^ 2) ∧
      ε' ≤ 2 * n * m * ε ∧ 2 * n * m * ε ≤ 2 * δ / (10 ^ 5 * n ^ 2 * m) := by
  have hs := pair.s_pos (one_pos.trans_le hp.one_le_b)
  have hP := one_pos.trans_le hp.one_le_P
  have hM : IsDiscreteLattice (latL B) := pair.indep.isLat
  have hN := hM.mono (smoothTerm_le ε _ (s / P))
  have smooth := isSmooth_smoothTerm hp.eps_pos hM (div_pos hs hP)
  obtain ⟨lattice, rank, -⟩ := isLat_latTensor hN (isLat_span indep)
  have rank_le : latticeRank (latTensor (smoothPart ε B s P) (spannedLattice p)) ≤ n * m := by
    rw [spannedLattice, rank, (isBasis_spannedLattice indep).latticeRank_eq]
    gcongr
    exact (hM.rk_mono (smoothTerm_le ..)).trans (pair.indep.rk_latL.trans_le pair.indep.length_le)
  have width_le : √2 * μ * (1 * (s / P)) ≤ μ * s := by logs [hp.le_P]
  refine ⟨?_, hp.one_add_pow_le le_rfl, by rw [mul_div_assoc]; linarith [hp.mul_eps_le]⟩
  exact (smooth.tensor hp.eps_pos (div_pos hs hP) one_pos hN ⟨indep, rfl⟩ short).rhoSet_scale_le hp.eps_pos
    (by positivity) lattice rank_le hμ width_le

/-! ## The samples -/

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {run : (Fin m → QVec n) → PMF (Option Z)} {h ε δ σ μ : ℝ}
  {b P η rs s : ℚ} {K : (Fin m → QVec n) → PMF Tr} {res : Tr → Option Z} {per : Tr → Fin m → Vec (Fin m)}

/-- The hypotheses on the numbers, the relative widths and the pair `(B, s)`. -/
@[sign] structure Numbers (S : Scheme n m Z) (B : List (QVec n)) (h ε δ : ℝ) (b P η rs s : ℚ) : Prop
    extends Params n m h ε δ b P η where
  rs_pos : 0 < rs
  rs_le : ∀ l, rs ≤ S.r l
  r_le : ∀ l, S.r l ≤ 1
  q_pos : ∀ l, 0 < S.q l
  pair : TrialPair b B s

theorem raw_eq_bind (S : Scheme n m Z) (B) (K : (Fin m → QVec n) → PMF T) (σ) : S.raw B K σ =
    (S.draw B σ).bind fun y => (S.draw B σ).bind fun y' => (K y).map fun o => ⟨y, y', o⟩ := rfl

theorem map_y_raw (K : (Fin m → QVec n) → PMF T) : (S.raw B K σ).map Raw.y = S.draw B σ := by
  simp [raw_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_const']

theorem map_y'_raw (K : (Fin m → QVec n) → PMF T) : (S.raw B K σ).map Raw.y' = S.draw B σ := by
  simp [raw_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_const']

theorem map_o_raw (K : (Fin m → QVec n) → PMF T) : (S.raw B K σ).map Raw.o = (S.draw B σ).bind K := by
  simp [raw_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_id']

namespace Numbers

theorem le_sPlus : s ≤ sPlus η rs B s := le_max_left ..

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

theorem isLat : IsDiscreteLattice (latL B) := hn.pair.indep.isLat

@[sign] theorem s_pos : (0 : ℝ) < s := hn.pair.s_pos (one_pos.trans_le hn.one_le_b)

theorem mul_s_pos (hμ : 1 ≤ μ) : 0 < μ * s := mul_pos (one_pos.trans_le hμ) hn.s_pos

theorem r_pos (l) : (0 : ℝ) < S.r l := mod_cast hn.rs_pos.trans_le (hn.rs_le l)

@[sign] theorem q_pos_cast (l) : (0 : ℝ) < S.q l := mod_cast hn.q_pos l

theorem ups_nonneg : 0 ≤ ups η rs B s := log_nonneg ((one_le_div hn.s_pos).2 le_sPlus)

/-- `Υ ≤ ln (2 b η̂ / r_*)`, as `s ≥ ‖B̃‖ / 2 b`. -/
theorem ups_le : ups η rs B s ≤ log (2 * b * η / rs) := by
  have rs_le : rs ≤ 1 := (hn.rs_le ⟨0, hn.one_le⟩).trans (hn.r_le _)
  have first : (s : ℝ) ≤ 2 * b * η / rs * s := by logs [hn.one_le_b, hn.one_le_eta, hn.rs_pos, hn.s_pos]
  have second : η * maxGramSchmidtNorm (fam B) / rs ≤ 2 * b * η / rs * s := by
    logs [hn.pair.le, maxGramSchmidtNorm_nonneg (fam B), hn.one_le_b, hn.one_le_eta, hn.rs_pos, hn.s_pos]
  exact log_le_log (div_pos (hn.s_pos.trans_le le_sPlus) hn.s_pos) ((div_le_iff₀ hn.s_pos).2 (max_le first second))

theorem mul_exp_ups : s * exp (ups η rs B s) = sPlus η rs B s := by
  rw [ups, exp_log (div_pos (hn.s_pos.trans_le le_sPlus) hn.s_pos), mul_div_cancel₀ _ hn.s_pos.ne']

theorem width_pos (Υ : ℝ) (c) : 0 < width s Υ c := by
  unfold width
  split_ifs <;> positivity

theorem isLat_big : IsDiscreteLattice (S.big B) := by
  have := hn.isLat
  refine DiscreteTopology.of_continuous_injective (f := fun (X : S.big B) l => (⟨_, X.2 l⟩ : latL B)) (by fun_prop)
    fun X Y e => Subtype.ext (PiLp.ext fun l => ?_)
  exact smul_right_injective _ (mul_pos (hn.q_pos_cast l) (hn.r_pos l)).ne' (congrArg (·.1) (congrFun e l))

theorem isLat_scale_big : IsDiscreteLattice (σ⁻¹ • S.big B) :=
  hn.isLat_big.smul _

theorem indep_fine (l) : Indep (S.fine B l) ∧ latL (S.fine B l) = (S.q l : ℝ)⁻¹ • latL B :=
  ⟨hn.pair.indep.scale (by simp [(hn.q_pos l).ne']), by simp [fine, latL_scale]⟩

theorem sample_iff {y} : S.Sample B y ↔ S.tens y ∈ S.big B := by
  refine forall_congr' fun l => ?_
  rw [mem_spanZ, (hn.indep_fine l).2, mem_smul_iff (inv_ne_zero (hn.q_pos_cast l).ne')]
  simp only [tens, smul_smul, mul_inv_cancel_right₀ (hn.r_pos l).ne', inv_inv]

theorem exists_sample {X} (hX : X ∈ S.big B) : ∃ y, S.Sample B y ∧ S.tens y = X := by
  have column (l : Fin m) : ∃ x : QVec n, toSpace x = (S.r l : ℝ) • X l := by
    obtain ⟨x, -, e⟩ := exists_of_mem_latL (hX l)
    exact ⟨(S.q l : ℚ)⁻¹ • x, by simp [toSpace_smul, e, smul_smul, (hn.q_pos_cast l).ne']⟩
  choose y hy using column
  have e : S.tens y = X := PiLp.ext fun l => by simp [tens, hy, (hn.r_pos l).ne']
  exact ⟨y, hn.sample_iff.2 (e ▸ hX), e⟩

theorem tens_injective : S.tens.Injective := fun _ _ e => funext fun l =>
  toSpace_injective (smul_right_injective _ (inv_ne_zero (hn.r_pos l).ne') (congrArg (· l) e))

theorem pt_injective (hσ : 0 < σ) : (S.pt σ).Injective :=
  (smul_right_injective _ (inv_ne_zero hσ.ne')).comp hn.tens_injective

theorem pt_mem_scale (hσ : 0 < σ) {y} : S.pt σ y ∈ σ⁻¹ • S.big B ↔ S.Sample B y := by
  rw [mem_smul_iff (inv_ne_zero hσ.ne'), pt, inv_smul_smul₀ (inv_ne_zero hσ.ne'), hn.sample_iff]

theorem mem_spanL {y} (hy : S.Sample B y) (l) : toSpace (y l) ∈ spanL B := by
  obtain ⟨v, hv, e⟩ := (hn.indep_fine l).2.le (mem_spanZ.1 (hy l))
  exact e ▸ smul_mem _ _ ((sp_latL B).le (subset_span hv))

theorem pt_mem {y} (hy : S.Sample B y) (σ : ℝ) : S.pt σ y ∈ subTensor (spanL B) (Fin m) :=
  mem_subTensor.2 fun l => smul_mem _ _ (smul_mem _ _ (hn.mem_spanL hy l))

theorem mem_support_draw (hσ : 0 < σ) {y} : y ∈ (S.draw B σ).support ↔ S.Sample B y := by
  rw [draw, PMF.mem_support_pi]
  exact forall_congr' fun l =>
    (Draw.mem_support_exact (hn.indep_fine l).1 (mul_pos (hn.r_pos l) hσ)).trans (by rw [sub_zero])

theorem mem_support_raw {K : (Fin m → QVec n) → PMF T} (hσ : 0 < σ) {w} :
    w ∈ (S.raw B K σ).support ↔ S.Occurs B K w.y w.o ∧ S.Sample B w.y' := by
  simp only [raw_eq_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, hn.mem_support_draw hσ]
  constructor
  · rintro ⟨y, hy, y', hy', o, ho, rfl⟩
    exact ⟨⟨hy, ho⟩, hy'⟩
  · exact fun ⟨hw, hy'⟩ => ⟨_, hw.sample, _, hy', _, hw.mem, rfl⟩

theorem ae_law {K : (Fin m → QVec n) → PMF T} (hσ : 0 < σ) :
    ∀ᵐ w ∂S.law B K σ, S.Occurs B K w.y w.o ∧ S.Sample B w.y' :=
  PMF.ae_of_support _ fun _ => (hn.mem_support_raw hσ).1

/-- `σ X` is a sample from `D_(σ Γ, σ)`. -/
theorem map_tens_draw (hσ : 0 < σ) : (S.draw B σ).map S.tens = cosetLaw (S.big B) σ 0 := by
  refine eq_cosetLaw hn.isLat_big hσ (a := ∏ l, (rhoCoset (S.r l * σ) (latL (S.fine B l)) 0)⁻¹) (fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact (sub_zero (S.tens y)).symm ▸ hn.sample_iff.1 ((hn.mem_support_draw hσ).1 hy)
  obtain ⟨y, hy, rfl⟩ := hn.exists_sample (sub_zero x ▸ hx)
  rw [PMF.real_map_of_injective _ hn.tens_injective, draw, PMF.real_pi, gaussianWeight, PiLp.norm_sq_eq_of_L2,
    Finset.sum_div, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hr : 0 < S.r l * σ := mul_pos (hn.r_pos l) hσ
  have mem : toSpace (y l) - 0 ∈ latL (S.fine B l) := (sub_zero (toSpace (y l))).symm ▸ mem_spanZ.1 (hy l)
  rw [← PMF.real_map_of_injective _ toSpace_injective, Draw.map_exact (hn.indep_fine l).1 hr,
    map_zero toSpace,
    real_cosetLaw (hn.indep_fine l).1.isLat hr mem, div_eq_inv_mul, gaussianWeight]
  simp [tens, norm_smul, mul_pow, div_eq_mul_inv, mul_comm, mul_assoc, -Rat.norm_cast_real]

/-- `X` is a sample from `D_Γ`. -/
theorem map_pt_draw (hσ : 0 < σ) : (S.draw B σ).map (S.pt σ) = cosetLaw (σ⁻¹ • S.big B) 1 0 := by
  have rescale : (cosetLaw (S.big B) σ 0).map (σ⁻¹ • ·) = cosetLaw (σ⁻¹ • S.big B) 1 0 := by
    simpa [hσ.ne'] using! map_smul_cosetLaw hn.isLat_big hσ (inv_pos.2 hσ) 0
  same_draws [← rescale, ← hn.map_tens_draw hσ]

/-- The discrete Gaussians of step 2 satisfy the condition of Fact 2.3 (e). -/
theorem klein (le : ∀ l, 2 * b * √(log (2 * n + 4) / π) ≤ S.q l * S.r l) : S.CanDraw B s := by
  intro σ hσ l
  have fine_le : maxGramSchmidtNorm (fam (S.fine B l)) ≤ (S.q l : ℝ)⁻¹ * maxGramSchmidtNorm (fam B) := by
    simpa [fine] using gsMax_scale_le (c := (S.q l : ℚ)⁻¹) (by positivity) B
  calc _ ≤ (S.q l : ℝ)⁻¹ * maxGramSchmidtNorm (fam B) * √(log (2 * n + 4) / π) := by
        gcongr
        exact_mod_cast (hn.indep_fine l).1.length_le
    _ ≤ S.r l * (maxGramSchmidtNorm (fam B) / (2 * b)) := by
      logs [le l, maxGramSchmidtNorm_nonneg (fam B), hn.one_le_b, hn.r_pos l]
    _ ≤ S.r l * s := mul_le_mul_of_nonneg_left hn.pair.le (hn.r_pos l).le
    _ ≤ S.r l * σ := mul_le_mul_of_nonneg_left hσ (hn.r_pos l).le

end Numbers

/-! ## The lattices `𝒩_σ` -/

/-- The measure `𝒳 ↦ Pr[the transcript is τ and X ∈ 𝒳]` at the width `σ`. -/
@[expose]
noncomputable def part (S : Scheme n m Z) (B : List (QVec n)) (K : (Fin m → QVec n) → PMF Tr) (σ : ℝ) (τ : Tr) :
    Measure (Pts n m) := ((S.law B K σ).restrict {w | w.o = τ}).map fun w => S.pt σ w.y

instance (τ : Tr) : IsFiniteMeasure (S.part B K σ τ) := by
  unfold part
  infer_instance

theorem integral_part (τ : Tr) {f : Pts n m → ℝ} (hf : Continuous f) :
    ∫ X, f X ∂S.part B K σ τ = ∫ w in {w | w.o = τ}, f (S.pt σ w.y) ∂S.law B K σ :=
  integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable

/-- The density of `part` with respect to the distribution of `X` is the conditional probability of `τ`. -/
theorem part_eq_withDensity (τ : Tr) {Φ : Pts n m → ℝ≥0∞} (hΦ : ∀ y ∈ (S.draw B σ).support, Φ (S.pt σ y) = K y τ) :
    S.part B K σ τ = ((S.draw B σ).map (S.pt σ)).toMeasure.withDensity Φ := by
  ext A hA
  rw [part, Measure.map_apply .of_discrete hA, Measure.restrict_apply .of_discrete, withDensity_apply _ hA,
    ← lintegral_indicator hA, PMF.lintegral_toMeasure, PMF.tsum_map_mul,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, raw_eq_bind, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (S.draw B σ).support
  · by_cases hA' : S.pt σ y ∈ A <;>
      simp [hA', hΦ y hy, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_mul_right, Set.preimage,
        PMF.toOuterMeasure_apply_singleton]
  · simp [(PMF.apply_eq_zero_iff ..).2 hy]

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s) (hk : S.Hides B run K res per) {y τ} (hτ : S.Occurs B K y τ)
  (ne : res τ ≠ none)
include hn hk hτ ne

omit hn hτ in
/-- The probability of `τ` is the same for all samples that differ by an element of `M ⊗ Π(τ)`. -/
private theorem apply_eq {y₁ y₂} (h₁ : S.Sample B y₁) (h₂ : S.Sample B y₂)
    (mem : S.tens y₂ - S.tens y₁ ∈ latTensor (latL B) (spannedLattice (per τ))) : K y₂ τ = K y₁ τ := by
  by_cases z₁ : τ ∈ (K y₁).support
  · exact hk.inv ⟨h₁, z₁⟩ ne _ h₂ mem
  by_cases z₂ : τ ∈ (K y₂).support
  · exact (hk.inv ⟨h₂, z₂⟩ ne _ h₁ (by simpa using neg_mem mem)).symm
  rw [(PMF.apply_eq_zero_iff ..).2 z₁, (PMF.apply_eq_zero_iff ..).2 z₂]

/-- Invariance under a lattice. -/
theorem condGauss (hσ : 0 < σ) : CondGauss (σ⁻¹ • latTensor (latL B) (spannedLattice (per τ))) (S.part B K σ τ) := by
  classical
  let Φ (X : Pts n m) : ℝ≥0∞ := if X ∈ σ⁻¹ • S.big B then K (Function.invFun (S.pt σ) X) τ else 0
  have value {y} (hy : S.Sample B y) : Φ (S.pt σ y) = K y τ := by
    simp only [Φ, (hn.pt_mem_scale hσ).2 hy, ite_true, Function.leftInverse_invFun (hn.pt_injective hσ) y]
  have le : σ⁻¹ • latTensor (latL B) (spannedLattice (per τ)) ≤ σ⁻¹ • S.big B := map_mono (hk.le hτ ne)
  have meas : Measurable Φ := by
    have countable : Countable ↥(σ⁻¹ • S.big B) := countable_of_isLat hn.isLat_scale_big
    exact measurable_zero.measurable_of_countable_ne ((Set.countable_coe_iff.1 countable).mono
      fun X hX => by_contra fun hX' => hX (ite_eq_right hX').symm)
  rw [part_eq_withDensity τ fun y hy => value ((hn.mem_support_draw hσ).1 hy), hn.map_pt_draw hσ]
  refine ((condGauss_cosetLaw hn.isLat_scale_big 0).mono le).withDensity meas fun v hv X => ?_
  by_cases hX : X ∈ σ⁻¹ • S.big B
  · obtain ⟨Y, hY, rfl⟩ := hX
    obtain ⟨V, hV, rfl⟩ := hv
    obtain ⟨y₁, h₁, rfl⟩ := hn.exists_sample hY
    obtain ⟨y₂, h₂, e⟩ := hn.exists_sample ((S.big B).add_mem hY (hk.le hτ ne hV))
    have shifted : σ⁻¹ • S.tens y₁ + σ⁻¹ • V = S.pt σ y₂ := by rw [pt, e, smul_add]
    calc _ = Φ (S.pt σ y₂) := congrArg Φ shifted
      _ = K y₂ τ := value h₂
      _ = K y₁ τ := apply_eq hk ne h₁ h₂ (by simpa [e] using hV)
      _ = _ := (value h₁).symm
  · have hX' : X + v ∉ σ⁻¹ • S.big B := fun h' => hX ((Submodule.add_mem_iff_left _ (le hv)).1 h')
    simp only [Φ, hX, hX', ite_false]

/-- The lattice `𝒩_σ = σ⁻¹ N ⊗ Π(τ)`, `σ = μ s`, spans `W ⊗ ℝ^m`, and `X` is conditionally Gaussian along it. -/
theorem sub_lattice (hμ : 1 ≤ μ) :
    let 𝒩 := (μ * s)⁻¹ • latTensor (smoothPart ε B s P) (spannedLattice (per τ))
    IsDiscreteLattice 𝒩 ∧ linearSpan 𝒩 = subTensor (smoothSpan ε B s P) (Fin m) ∧ CondGauss 𝒩 (S.part B K (μ * s) τ) ∧
      gaussianMass √2 ((dual 𝒩 : Set (Pts n m)) \ {0}) ≤ epsBar n m ε ^ (μ ^ 2) := by
  have hσ := inv_ne_zero (hn.mul_s_pos hμ).ne'
  obtain ⟨hp, hp'⟩ := hk.indep hτ ne
  obtain ⟨lattice, -, spans⟩ := isLat_latTensor (hn.isLat.mono (smoothTerm_le ε _ (s / P))) (isLat_span hp)
  refine ⟨lattice.smul _, (linearSpan_smul hσ _).trans (spans ?_),
    (hn.condGauss hk hτ ne (hn.mul_s_pos hμ)).mono (map_mono (span_mono ?_)), (hn.margin hn.pair hp hp' hμ).1⟩
  · exact (IsBasis.linearSpan_eq ⟨hp, rfl⟩).trans (hp.span_eq_top_of_card_eq_finrank' (by simp))
  · exact fun _ ⟨v, hv, e⟩ => ⟨v, smoothTerm_le _ _ _ hv, e⟩

end Numbers

end Scheme

end QL.P02
