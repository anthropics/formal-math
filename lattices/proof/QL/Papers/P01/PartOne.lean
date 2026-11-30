/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFour
public import PaperDefs.P01.PartOne
public import PaperDetails.Common.ProgramCode
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Model.Quantum
import QL.Papers.P01.Runs
import QL.Papers.P01.PartFour
import QL.Papers.P01.Qubits
public import QLStatement.P01.PartOne
public import QLStatement.P01.Data.Pairs
import QL.Close.Long.Quantum
import QL.Minimal.Units
import QL.P01.SharpEnds.Lattice
import QL.P01.Eight.End
import QL.P01.Witness.Inputs
import QL.Papers.P01.Setting
import QL.Papers.P01.Hermite

/-! # Paper 1: Theorems 1.1, 1.4, 38.3 and Corollaries 1.5, 38.4 in their minimal forms -/

public section

namespace QL.P01

open Crypto Matrix Real Program

variable {m : ℕ} {G X : Square m}

/-! ## Part 1 -/

open IntLat

theorem theorem_1_1 : Theorem_1_1 :=
  have ⟨P, C, h⟩ := thm_rotations
  have ⟨_, h⟩ := h _ (allows_TT le_rfl)
  ⟨P.prog, C + 81, fun m hm G rotation κ => ⟨.of fun input given => ((h m hm G rotation).1 κ input given).2,
    .of (h m hm G rotation).2 fun _ _ _ => id⟩⟩

theorem theorem_1_4a : Theorem_1_4a :=
  have ⟨P, C, h⟩ := thm_shortDual
  have ⟨_, h⟩ := h _ (allows_TT le_rfl)
  ⟨P.prog, C + 81, fun m hm G form κ => ⟨.of fun input given => ((h m hm G form.posDef).1 κ input given).2,
    .of (h m hm G form.posDef).2 fun _ _ _ => (isShortDualSet_iff form).2⟩⟩

theorem theorem_1_4b : Theorem_1_4b := by
  obtain ⟨P, C, h⟩ := thm_decoder
  obtain ⟨_, h⟩ := h _ (allows_TT le_rfl)
  refine ⟨P.prog, C + 81, fun m hm G X ε t form short pos le κ => .of (fun input given =>
    (h m hm G X ε t ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩ κ input given).2)
    fun μ ⟨sure, likely⟩ => ?_⟩
  exact ⟨(PMF.pr_le_one ..).antisymm sure, likely⟩

theorem theorem_1_4c : Theorem_1_4c :=
  have ⟨P, C, _, h⟩ := thm_sampler
  have ⟨_, h⟩ := h _ (allows_TT le_rfl)
  ⟨P.prog, C + 81, fun m hm G X ε Sg c form short pos le wide κ => .of (fun input given =>
    (h m hm G X ε Sg c ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩ ⟨wide.1, wide.2⟩ κ input given).2)
    samples_of⟩

theorem theorem_1_4d : Theorem_1_4d :=
  have ⟨P, C, h⟩ := thm_summands
  have ⟨_, h⟩ := h _ (allows_TT le_rfl)
  ⟨P.prog, C + 81, fun m hm G X ε form short pos le κ => .oneSided enc_generators (.of
    (fun input given => (h m hm G X ε ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩ κ input given).2)
    oneSided_of) (summands_of form) (allSummands_of form)⟩

theorem isSampler_of {A₀ A₁ : Prog Empty Empty} {N T : ℕ → ℕ → ℝ} {e₀ e : ℕ}
    {wide : ∀ {m}, Square m → Square m ℚ → ℚ → Prop} (le : ∀ m κ, 1 ≤ κ → N m (64 * κ) ≤ T m κ) (data : ShortData e₀)
    (first : ∀ m ≥ 1, ∀ G : Square m, Matrix.PosDef G → VegasGiven A₀ G (N m) (N m) (IsShortDual G · ((12 * m) ^ 2)))
    (second : ∀ m ≥ 1, ∀ (G χ : Square m) ε Sg c, IsInput G χ ε → wide G Sg ε →
      Program.ReturnsAfter A₁ (G, ε, Sg, c)
      (G, χ, ε, Sg, c) (N m) (N m) (Program.Samples (G, χ, ε, Sg, c) e id (gaussProb G Sg c) ε))
    {C : ℕ} (large : (2 * e₀ + 2) * (e + 1) + 1 ≤ C) : IsSampler A₀ A₁ T C wide := by
  have power {κ a b : ℕ} (hκ : 1 ≤ κ) (ha : a ≤ 64 * κ) (hb : b ≤ a + (a + 2) ^ e₀) :
      b + 2 ≤ (64 * κ) ^ (2 * e₀ + 2) := by
    have : (a + 2) ^ e₀ ≤ (64 * κ) ^ (2 * e₀) := pow_mul (64 * κ) 2 e₀ ▸ Nat.pow_le_pow_left (by nlinarith) _
    have : 1 ≤ (64 * κ) ^ (2 * e₀) := Nat.one_le_pow _ _ (by omega)
    have : 64 * κ + 3 ≤ (64 * κ) ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith
  have bits {κ n a : ℕ} (hκ : 1 ≤ κ) (ha : a ≤ e + 1) (hn : n ≤ 2 * ((64 * κ) ^ (2 * e₀ + 2)) ^ a) : n ≤ (64 * κ) ^ C :=
    calc n ≤ 64 * κ * ((64 * κ) ^ (2 * e₀ + 2)) ^ (e + 1) := hn.trans (by gcongr; omega)
      _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) large
  refine fun m hm G form => ⟨fun κ input given => ?_, fun χ ε Sg c short pos half w κ₀ fits κ few => ?_⟩
  · have length : (bitsOf G).length ≤ 64 * κ := given.2.length_le.trans_eq List.length_ofFn
    have hκ : 1 ≤ κ := by have := length_bitsOf G; omega
    obtain ⟨n, vegas⟩ := LasVegas.of (first m hm G form.posDef) (good' := fun χ => IsShortDualSet G χ ∧
      (bitsOf χ).length ≤ (64 * κ) ^ C) (fun _ _ χ short => ⟨(isShortDualSet_iff form).2 short, bits hκ (a := 1)
        (by omega) ((length_bitsOf_le χ).trans (by
          have := power hκ ((leafCount_le_length_bitsOf G).trans length)
            ((data m G χ form.posDef short).trans (Nat.le_add_left ..))
          rw [pow_one]
          omega))⟩) input given
    exact ⟨n, vegas.terminates, vegas.correct, fun t => (vegas.steps t).trans (le m κ hκ),
      fun fuel r hr => (vegas.qubits fuel r hr).trans (le m κ hκ)⟩
  · have ok : IsInput G χ ε := ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, half⟩
    have hκ : 1 ≤ κ₀ := by omega
    have long := power hκ ((leafCount_le_length_bitsOf _).trans fits.le) (data.after ok (ε, Sg, c))
    refine .of (fun input given => (second m hm G χ ε Sg c ok w κ₀ fits κ few input given).mono
      (le m κ₀ hκ) (le m κ₀ hκ) fun _ => id) fun μ law => ⟨samples_of μ law, (PMF.pr_le_one ..).antisymm (law.1.trans
        (PMF.pr_mono _ fun _ ⟨y, hy, small⟩ => ⟨y, hy, bits hκ e.le_succ ((length_bitsOf_le y).trans ?_)⟩))⟩
    exact Nat.mul_le_mul_left 2 (small.trans (Nat.pow_le_pow_left long e))

theorem corollary_1_5 : Corollary_1_5 := by
  obtain ⟨A₀, C₀, dual⟩ := thm_shortDual
  obtain ⟨A₁, C₁, e, samples⟩ := thm_sampler
  obtain ⟨e₀, data⟩ := exists_shortData
  let C := C₀ + C₁ * (e₀ + 2) + 81 + ((2 * e₀ + 2) * (e + 1) + 1)
  obtain ⟨⟨_, first⟩, data, -, second⟩ :=
    cor_sampler dual (data e₀ le_rfl) samples (TT C) (allows_TT (Nat.le_add_right ..))
  exact ⟨_, _, C, isSampler_of (fun _ _ _ => le_rfl) data (fun m hm G form => (first m hm G form).2)
    (fun m hm G χ ε Sg c ok w => second m hm G χ ε Sg c ok ⟨w.1, w.2⟩) (Nat.le_add_left ..),
    fun m hm G form κ => .of fun input given => ((first m hm G form.posDef).1 κ input given).2⟩

/-- The hypotheses can be met: `ℤ^m` with its standard basis. -/
example (hm : 1 ≤ m) :
    IsGramMatrix (1 : Square m) ∧ IsShortDualSet (1 : Square m) 1 ∧ IsDualInput (1 : Square m) 1 1 (1 / 2) := by
  have gram : IsGramMatrix (1 : Square m) := by simpa [IsGramMatrix] using PosDef.one
  have unit (i : Fin m) :
      form (1 : Square m) (dualVector 1 ((1 : Square m) i)) (dualVector 1 ((1 : Square m) i)) = 1 := by
    simp [form, dualVector, dotProduct, one_apply]
  have large : (1 : ℚ) ≤ (12 * m) ^ 2 := one_le_pow₀ (by linarith [Nat.one_le_cast (α := ℚ).2 hm])
  exact ⟨gram, ⟨by simp, fun i => (unit i).trans_le large⟩, gram, le_rfl, large,
    isDualFullRankSet_one, by norm_num, le_rfl⟩

/-- So can the conditions on the width. -/
example (hm : 1 ≤ m) (hG : IsGramMatrix G) (ε : ℚ) :
    ∃ Sigma, IsWideEnough G Sigma ε ∧ ∀ w, 1 ≤ w → IsWide G Sigma (28 * log (2 / ε)) w :=
  have ⟨Sg, wide, wideFor⟩ := Consistency.exists_wide hm hG.posDef ε
  ⟨Sg, ⟨wide.1, wide.2⟩, fun w hw => ⟨(wideFor w hw).1, (wideFor w hw).2⟩⟩

/-! ## The bounds of Part 5 -/

open Iso Sharp

private theorem IsDualInput.query (hm : 1 ≤ m) {R ε : ℚ} (h : IsDualInput G X R ε) : Iso.IsDualInput ⟨m, G, X, R, ε⟩ :=
  have ⟨form, one_le, le, reduced, eps⟩ := h
  ⟨hm, form.posDef, one_le, le, (isDualFullRankSet_iff form).1 reduced, eps⟩

private theorem radiusTime_eq (C κ : ℕ) (R ε τ : ℚ) :
    dualSteps C ⟨m, G, X, R, ε⟩ τ (64 * κ) = radiusTime G C R τ κ := by
  simp only [dualSteps, radiusTime, T, sharperTime, bigR, kForm, Sharp.rankTwo, rankModTwo, Nat.succ_ne_zero,
    ite_false, ite_true, one_mul]

theorem theorem_38_3a : Theorem_38_3a :=
  have ⟨_, _, good⟩ := exists_good
  have ⟨P, C, h⟩ := exists_dualVectors good
  have ⟨_, h⟩ := h C le_rfl
  ⟨P.prog, C, fun m hm G form _ => .of (h m hm G form.posDef).2 fun _ _ _ y =>
    ⟨(isShortDualSet_iff form).2 y.1, y.2.1, (isDualFullRankSet_iff form).2 y.2.2⟩⟩

theorem theorem_38_3b : Theorem_38_3b := by
  obtain ⟨P, C, h⟩ := exists_listDecodes
  obtain ⟨_, h⟩ := h C le_rfl
  refine ⟨P.prog, C, fun m hm G X R ε τ t ok nonneg half κ => ?_⟩
  have run input given := (h ⟨m, G, X, R, ε⟩ τ t (ok.query hm) nonneg half κ input given).2
  simp only [radiusTime_eq, Nat.cast_mul, Nat.cast_ofNat] at run
  exact .of run fun μ law => oneSided_of μ
    ⟨law.1.trans (PMF.pr_mono _ fun _ => .imp fun _ => .imp_right And.right), law.2⟩

private theorem IsRadiusInput.width {R ε τ : ℚ} {Sg} (h : IsRadiusInput G X R ε τ Sg) :
    IsWideFor G Sg ε ((1 - τ : ℚ) * √(8 * π)) :=
  ⟨h.2.2.2.1, by push_cast; exact h.2.2.2.2⟩

theorem theorem_38_3c_detailed : Theorem_38_3c_detailed := fun gates elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨_, W, C, h⟩ := exists_wideSuperposes words
  obtain ⟨F, prepares, writes⟩ := h C le_rfl
  have data := Poly.given (ι := Σ m, Square m × Square m × ℚ × ℚ × ℚ × Square m ℚ × (Fin m → ℚ)) (x := (·.2))
  have rank := data.fst.enum_of_matrix.un
  have rest := data.snd.snd.snd
  have wide := Ball.WideInput.poly_of rank data.fst data.snd.fst rest.snd.snd.fst rest.snd.snd.snd
  obtain ⟨L, C', layout⟩ :=
    exists_words rank wide (Poly.mk (Sharp.un_kForm rank data.fst) (rest.fst.mk data.snd.snd.fst)) rest.snd.fst
  refine ⟨W.prog, L, C, C', fun m hm G X R ε τ Sg c ok κ input given => ?_⟩
  obtain ⟨sharp, written⟩ := writes ⟨m, G, X, R, ε⟩ τ Sg c (ok.1.query hm) ok.2.1 ok.2.2.1 ok.width
  obtain ⟨_, steps, -, prints, size, qubits⟩ := written κ input given
  have state := (prepares m _ τ R ε _ ⟨_, sharp, le_rfl⟩).2.1
  rw [Ball.WideInput.of_Sg ok.1.1.posDef, Ball.WideInput.of_c ok.1.1.posDef] at state
  obtain ⟨width, small⟩ := layout ⟨m, G, X, R, τ, ε, Sg, c⟩ κ input given
  exact ⟨_, _, _, _, width, steps.trans_eq (radiusTime_eq ..), small, prints, size.trans_eq (radiusTime_eq ..),
    qubits.trans_eq (radiusTime_eq ..), state⟩

theorem theorem_38_3c : Theorem_38_3c := by
  refine ⟨?_, fun gates elementary => ?_⟩
  · obtain ⟨P, C, h⟩ := exists_wideSamples
    obtain ⟨_, h⟩ := h C le_rfl
    refine ⟨P.prog, C, fun m hm G X R ε τ Sg c ok κ => ?_⟩
    have run input given := (h ⟨m, G, X, R, ε⟩ τ Sg c (ok.1.query hm) ok.2.1 ok.2.2.1 ok.width κ input given).2
    simp only [radiusTime_eq] at run
    exact .of run samples_of
  obtain ⟨W, _, C, C', H⟩ := theorem_38_3c_detailed gates elementary
  exact ⟨W, C, C', fun m hm G X R ε τ Sg c h κ => (H m hm G X R ε τ Sg c h κ).writes⟩

theorem theorem_38_3d : Theorem_38_3d := by
  obtain ⟨_, _, good⟩ := exists_good
  obtain ⟨P, C, h⟩ := exists_unimodularSummands good
  obtain ⟨_, h⟩ := h C le_rfl
  refine ⟨P.prog, C, fun m hm G X R ε ok κ => .oneSided enc_generators (.of (fun input given => ?_) oneSided_of)
    (summands_of ok.1) (allSummands_of ok.1)⟩
  refine (h _ (ok.query hm) κ input given).2.mono ?_ (by simp) fun _ => id
  have radius : max R (min (1 / 1) (10 * m)) = R := max_eq_left ((min_le_left ..).trans (by simpa using ok.2.1))
  simp only [radiusTime_eq]
  split_ifs with long
  · exact (min_le_right ..).trans_eq (ite_eq_left ⟨long, rfl⟩)
  · exact (min_le_left ..).trans_eq (by rw [radiusTime, ite_eq_right (long ·.1), ite_eq_right one_ne_zero, radius])

theorem corollary_38_4 : Corollary_38_4 := by
  obtain ⟨_, _, good⟩ := exists_good
  obtain ⟨A₀, A₁, C, e₀, h⟩ := exists_sharpSampler good
  obtain ⟨⟨_, first⟩, data, _, second⟩ := h C le_rfl
  have radius : 1 / √2 * √(8 * π) = √(4 * π) := by
    rw [one_div_mul_eq_div, ← sqrt_div' _ zero_le_two]
    exact congrArg _ (by ring)
  refine ⟨_, _, C + ((2 * e₀ + 2) * (C + 1) + 1), isSampler_of (N := T C 1) (fun m κ hκ => ?_) data
    (fun m hm G form => (first m hm G form).2)
    (fun m hm G χ ε Sg c ok w => (second m hm G χ ε Sg c ok ⟨w.1, w.2.trans_eq radius⟩).2) (Nat.le_add_left ..)⟩
  have one_le : (1 : ℝ) ≤ (64 * κ : ℕ) := Nat.one_le_cast.2 (by omega)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le (Nat.le_add_right ..)) (by positivity)

end QL.P01
