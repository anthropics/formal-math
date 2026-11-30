/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Applications
public import QLStatement.P01.Lemmas.Basis
public import QL.LinAlg.Form.Integer
public import QLStatement.P01.Lemmas.PartFour
import QL.P01.LongCircuits.Bridge
import QL.P01.Sharp.Circuit.Bridge
import QL.NumberField.Cyclo.Field
import QL.Comb.Fun
import QL.P01.Ideal.Input
import QL.P01.Trace.Remarks
import QL.Num.Interval.Tactic
import QL.P01.Pair.Integral

/-! # Paper 1: the hypotheses on integral lattices, pairs, number fields and their words can be met

Every object can be written as an input (`Common.exists_gives`). -/

public section

namespace QL.Consistency

open Filter Matrix Real IntLat Iso

variable {m : ℕ}

/-! ## Words -/

/-- Every integer matrix is written at all large widths. -/
theorem eventually_written {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) :
    ∀ᶠ κ in atTop, ∃ x : MatrixInMemory κ r c, x.mat = A := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun p : Fin r × Fin c => (A p.1 p.2).natAbs
  filter_upwards [eventually_gt_atTop b] with κ hκ
  refine ⟨_, Long.mat_written (by omega) fun i j => ?_⟩
  have small : (A i j).natAbs < 2 ^ (64 * κ - 1) :=
    (hb (i, j)).trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  rw [← Int.natCast_natAbs]
  exact_mod_cast small

/-- Every rational matrix is written at all large widths. -/
theorem eventually_written_rat {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ) :
    ∀ᶠ κ in atTop, ∃ x : RatWord κ r c, x.mat = A := by
  filter_upwards [eventually_written (A.map Rat.num), eventually_written (A.map fun q => (q.den : ℤ))] with κ num den
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro num den
  exact ⟨(x, y), by ext i j; simp [RatWord.mat, hx, hy, Rat.num_div_den]⟩

theorem eventually_written_number (a : ℚ) : ∀ᶠ κ in atTop, ∃ x : RatWord κ 1 1, x.mat 0 0 = a :=
  (eventually_written_rat (of fun _ _ => a)).mono fun _ ⟨x, hx⟩ => ⟨x, by simp [hx]⟩

theorem isEps_half : SmallEps (1 / 2) := ⟨by norm_num, le_rfl⟩

/-! ## The lattices `√c ℤ^m` -/

private theorem ratM_scalar (c : ℤ) : ratM (diagonal fun _ : Fin m => c) = (c : ℚ) • 1 := by
  rw [smul_one_eq_diagonal, ratM, diagonal_map (map_zero _)]
  rfl

theorem isForm_scalar {c : ℤ} (hc : 0 < c) : Matrix.PosDef (diagonal fun _ : Fin m => c) :=
  posDef_map_intCast_iff.1 ((ratM_scalar c).symm.subst (motive := PosDef) (PosDef.one.smul (mod_cast hc)))

theorem isShortDual_scalar {c : ℤ} (hc : 0 < c) {R : ℚ} (hR : 1 ≤ R) :
    IsShortDual (diagonal fun _ : Fin m => c) 1 R := by
  have inv : (ratM (diagonal fun _ : Fin m => c))⁻¹ = (c⁻¹ : ℚ) • 1 :=
    inv_eq_left_inv (by rw [ratM_scalar]; simp [smul_smul, hc.ne'])
  have short : (c⁻¹ : ℚ) ≤ R := (inv_le_one_of_one_le₀ (mod_cast hc)).trans hR
  refine ⟨by simp, fun i => ?_⟩
  rw [dualSq, inv]
  simpa [quad_apply, dotProduct, one_apply, smul_mulVec] using short

theorem one_le_radius (hm : 1 ≤ m) : (1 : ℚ) ≤ (12 * m) ^ 2 :=
  one_le_pow₀ (by linarith [show (1 : ℚ) ≤ m from mod_cast hm])

/-- Integral forms with a full-rank set of norm at most one in the dual lattice: `ℤ^m`, of rank `m` modulo 2, and
`√2 ℤ^m`, of rank 0. -/
theorem exists_shortDual (m : ℕ) (even : Bool) : ∃ G X : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G ∧
    rankTwo G = (if even then 0 else m) ∧
    ∀ R : ℚ, 1 ≤ R → IsShortDual G X R ∧ Pair.IsFrame (ratM G) (Pair.dualLat G) (Pair.dualRows G X) R := by
  have scalar {c : ℤ} (hc : 0 < c) := isForm_scalar (m := m) hc
  have short {c : ℤ} (hc : 0 < c) (R : ℚ) (hR : 1 ≤ R) :=
    have short := isShortDual_scalar (m := m) hc hR
    And.intro short ((short.isGsDual (scalar hc)).isFrame (scalar hc))
  cases even
  · exact ⟨_, 1, scalar one_pos, by simp [rankTwo, Matrix.map_one], short one_pos⟩
  · have zero : (diagonal fun _ : Fin m => (2 : ℤ)).map (Int.cast : ℤ → ZMod 2) = 0 :=
      (diagonal_map Int.cast_zero).trans diagonal_zero
    exact ⟨_, 1, scalar two_pos, (congrArg rank zero).trans rank_zero, short two_pos⟩

/-- Lemma A.1, Theorem 5.2, Propositions 6.3, 27.1, 38.1 and Corollary 27.2: the circuits have inputs in every rank,
for every radius `R ≥ 1`, every `k ≥ 1` and all large `β`. -/
theorem eventually_nonempty_data (hm : 1 ≤ m) (k : ℕ) {R : ℚ} (hR : 1 ≤ R) : (∃ x : FullRank, x.n = m) ∧
    ∀ᶠ β in atTop, Nonempty (UnitsData m β R) ∧ Nonempty (DecoderData m β) ∧ Nonempty (DecoderData m β R) ∧
      Nonempty (SharpData m β k R) := by
  obtain ⟨G, X, form, rank, short⟩ := exists_shortDual m true
  refine ⟨⟨⟨m, 1, 1, .one, by simp⟩, rfl⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (leafCount (G, X)), eventually_ge_atTop (leafCount (G, X, (0 : Fin m → ℚ)))]
    with β two three
  exact ⟨⟨⟨G, X, two, form, (short R hR).1⟩⟩, ⟨⟨G, X, 0, three, form, (short _ (one_le_radius hm)).1⟩⟩,
    ⟨⟨G, X, 0, three, form, (short R hR).1⟩⟩, ⟨⟨G, X, 0, three, form, (short R hR).2, rank.trans_le (Nat.zero_le _)⟩⟩⟩

/-! ## Widths -/

private theorem exists_small (M : ℝ) : ∃ t : ℚ, 0 < t ∧ ∀ A ≤ M, √(A * t) ≤ 1 / 2 := by
  obtain ⟨t, pos, small⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / (4 * (|M| + 1)) by positivity)
  rw [lt_div_iff₀ (by positivity)] at small
  refine ⟨t, mod_cast pos, fun A hA => sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  nlinarith [le_abs_self M]

theorem sSup_spectrum_scalar (hm : 1 ≤ m) (t : ℚ) :
    sSup (spectrum ℝ (matR (t • (1 : Matrix (Fin m) (Fin m) ℚ)))) = t := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have cast : matR (t • (1 : Matrix (Fin m) (Fin m) ℚ)) = algebraMap ℝ _ (t : ℝ) := by
    rw [smul_one_eq_diagonal, matR, diagonal_map (map_zero _)]
    rfl
  rw [cast, spectrum.scalar_eq, csSup_singleton]

/-- Every integral form has, for every `ε`, a covariance matrix that is wide enough. -/
theorem exists_wide (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) (ε : ℚ) :
    ∃ Sg, IsWide G Sg ε ∧ ∀ w, 1 ≤ w → IsWideFor G Sg ε w := by
  obtain ⟨t, pos, small⟩ := exists_small (max m (max (4 * log (8 / ε)) (28 * log (2 / ε))))
  have inv : (t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℚ))⁻¹ = t • 1 := inv_eq_left_inv (by simp [smul_smul, pos.ne'])
  have definite : (ratM G * (t⁻¹ • 1 : Matrix _ _ ℚ)).PosDef := by
    simpa only [Matrix.mul_smul, Matrix.mul_one] using hG.map_intCast.smul (inv_pos.2 pos)
  have width {L w : ℝ} (hL : L ≤ max (4 * log (8 / ε)) (28 * log (2 / ε))) (hw : 1 ≤ w) :
      √(matR (t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℚ)))⁻¹.trace +
        √(L * sSup (spectrum ℝ (matR (t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℚ)))⁻¹)) ≤ w := by
    have trace : (matR (t • (1 : Matrix (Fin m) (Fin m) ℚ))).trace = m * t := by simp [trace]
    rw [inv_map_ringHom, inv, sSup_spectrum_scalar hm, trace]
    linarith [small m (le_max_left ..), small L (hL.trans (le_max_right ..))]
  exact ⟨_, ⟨definite, width (le_max_left ..) (one_le_sqrt.2 (by linarith [pi_gt_three]))⟩,
    fun w hw => ⟨definite, width (le_max_right ..) hw⟩⟩

/-- Theorems 1.4, 26.1, 38.3 (a), 31.7 (a), Propositions 7.4, 7.5 and Corollary 38.4: inputs exist in every rank,
with a covariance matrix that meets every condition on the width. -/
theorem exists_isInput (hm : 1 ≤ m) : ∃ (G X : Matrix (Fin m) (Fin m) ℤ) (Sg : Matrix (Fin m) (Fin m) ℚ),
    IsInput G X (1 / 2) ∧ IsWide G Sg (1 / 2) ∧ IsWideFor G Sg (1 / 2) √(4 * π) ∧ IsWideFor G Sg (1 / 2) √(8 * π) := by
  obtain ⟨G, X, form, -, short⟩ := exists_shortDual m false
  obtain ⟨Sg, wide, wideFor⟩ := exists_wide hm form (1 / 2)
  have root {a : ℝ} (ha : 1 ≤ a) : 1 ≤ √(a * π) := one_le_sqrt.2 (by nlinarith [pi_gt_three])
  exact ⟨G, X, Sg, ⟨form, (short _ (one_le_radius hm)).1, isEps_half.1, le_rfl⟩, wide,
    wideFor _ (root (by norm_num)), wideFor _ (root (by norm_num))⟩

/-- Theorem 1.4 (d): such inputs are given by words of all large widths. -/
example (hm : 1 ≤ m) :
    ∀ᶠ κ in atTop, ∃ (G X : MatrixInMemory κ m m) (ε : RatWord κ 1 1), IsInput G.mat X.mat (ε.mat 0 0) := by
  obtain ⟨G, X, -, ok, -⟩ := exists_isInput hm
  filter_upwards [eventually_written G, eventually_written X, eventually_written_number (1 / 2)]
    with κ ⟨G, hG⟩ ⟨X, hX⟩ ⟨ε, hε⟩ using ⟨G, X, ε, hG ▸ hX ▸ hε ▸ ok⟩

private theorem one_le_width {τ : ℚ} (hτ : τ ≤ 1 / 2) : 1 ≤ ((1 - τ : ℚ) : ℝ) * √(8 * π) := by interval

/-- Theorem 38.3 (b) to (d): inputs exist in every rank, for every radius `1 ≤ R₁² ≤ (12 m)²`, for `k = 1` and
`k = m + 1`, with a covariance matrix that is wide enough for every `τ ≤ 1/2`. -/
theorem exists_isDualInput (hm : 1 ≤ m) (even : Bool) {R : ℚ} (low : 1 ≤ R) (high : R ≤ (12 * m) ^ 2) :
    ∃ (G X : Matrix (Fin m) (Fin m) ℤ) (Sg : Matrix (Fin m) (Fin m) ℚ), IsDualInput ⟨m, G, X, R, 1 / 2⟩ ∧
      rankTwo G = (if even then 0 else m) ∧ ∀ τ : ℚ, τ ≤ 1 / 2 → IsWideFor G Sg (1 / 2) ((1 - τ : ℚ) * √(8 * π)) := by
  obtain ⟨G, X, form, rank, short⟩ := exists_shortDual m even
  obtain ⟨Sg, -, wide⟩ := exists_wide hm form (1 / 2)
  exact ⟨G, X, Sg, ⟨hm, form, low, high, (short _ low).2, isEps_half⟩, rank, fun τ hτ => wide _ (one_le_width hτ)⟩

/-- Theorems 26.1 (b) and 38.3 (c): the circuits have inputs in every rank, the second for `k = 1` and `k = m + 1`. -/
theorem exists_wideInput (hm : 1 ≤ m) (even : Bool) :
    ∃ y : Ball.WideInput m, IsNarrowInput (1 / 2) y ∧
      IsSharpInput ((if even then 0 else m) + 1) 0 ((12 * m) ^ 2) (1 / 2) y := by
  obtain ⟨G, X, form, rank, short⟩ := exists_shortDual m even
  obtain ⟨Sg, -, wide⟩ := exists_wide hm form (1 / 2)
  obtain ⟨set, frame⟩ := short _ (one_le_radius hm)
  rw [← nonsing_inv_mul_cancel_left (ratM G) Sg form.map_intCast.isUnit_det] at wide
  exact ⟨.of G X Sg 0, ⟨hm, form, set, isEps_half, wide _ (one_le_sqrt.2 (by linarith [pi_gt_three]))⟩, hm,
    ⟨(congrArg (· + 1) rank).le, by split_ifs <;> omega⟩, form, ⟨one_le_radius hm, le_rfl⟩, frame, isEps_half,
    ⟨le_rfl, by norm_num⟩, wide _ (one_le_width (by norm_num))⟩

/-- Propositions 30.1 and 38.2 (c): inputs exist in every rank, also with a Gram matrix that vanishes modulo 2. -/
theorem exists_isShape (hm : 1 ≤ m) (even : Bool) :
    ∃ q : NumberFields.ShapeQuery, q.m = m ∧ IsShape q ∧ rankTwo q.G = if even then 0 else m := by
  obtain ⟨G, X, form, rank, short⟩ := exists_shortDual m even
  obtain ⟨t, pos, small⟩ := exists_small (max m 17)
  have quotient : (t⁻¹ • ratM G)⁻¹ * ratM G = t • 1 := by
    rw [inv_eq_left_inv (B := t • (ratM G)⁻¹) (by simp [smul_smul, pos.ne', form.map_intCast.det_pos.ne']),
      smul_mul_assoc, nonsing_inv_mul _ form.map_intCast.isUnit_det]
  have trace : (matR (t • (1 : Matrix (Fin m) (Fin m) ℚ))).trace = m * t := by
    simp [Matrix.trace]
  have shape : IsShape ⟨m, G, X, t⁻¹ • ratM G, 1, 1 / 2⟩ := by
    refine ⟨form, (short _ (one_le_radius hm)).1, form.map_intCast.smul (inv_pos.2 pos), isEps_half, ?_⟩
    simp only [← Int.coe_castRingHom, ← Rat.coe_castHom, quotient, sSup_spectrum_scalar hm, trace, map_one, sqrt_one,
      mul_one]
    rw [Rat.coe_castHom]
    linarith [small m (le_max_left ..), small 17 (le_max_right ..),
      one_le_sqrt.2 (show 1 ≤ π / 2 by linarith [pi_gt_three])]
  exact ⟨_, rfl, shape, rank⟩

/-! ## Pairs of lattices, codes -/

private theorem rows_one : rows (1 : Matrix (Fin m) (Fin m) ℤ) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
  ext
  simp [one_apply, Pi.single_apply, eq_comm]

/-- Theorems 31.1, 31.2, 31.4, Proposition 39.3 and Corollary 42.4: `N = L = ℤ^m` with the standard basis as both
full-rank sets is an input, and `L ⊆ N♯`. -/
theorem exists_frameData (hm : 1 ≤ m) {R₁ R₂ : ℚ} (h₁ : 1 ≤ R₁) (h₂ : 1 ≤ R₂) : ∃ x : FrameData, x.r = m ∧
    x.Valid R₁ R₂ ∧ x.query.N = integerVectors _ ∧ x.query.L ≤ Pair.sharp x.query.S x.query.N := by
  have form : Matrix.PosDef (1 : Matrix (Fin m) (Fin m) ℤ) := isForm_scalar one_pos
  have frame {R : ℚ} (hR : 1 ≤ R) :=
    (IsShortDual.isGsDual (G := 1) (W := 1) (isShortDual_scalar one_pos hR) form).isFrame form
  have basis : Pair.dualRows (1 : Matrix (Fin m) (Fin m) ℤ) 1 = ratM (1 : Matrix (Fin m) (Fin m) ℤ) := by
    ext
    simp [Pair.dualRows, Matrix.map_one]
  have lattice : Pair.ratL (rows (1 : Matrix (Fin m) (Fin m) ℤ)) = integerVectors _ := by rw [rows_one, Pair.ratL_top]
  refine ⟨⟨⟨m, ratM 1, 1, 1 / 2⟩, 1, ratM 1⟩, rfl, ⟨⟨hm, form.map_intCast, by simp, isEps_half⟩,
    { basis ▸ frame h₁ with mem i j := ⟨_, rfl⟩ }, ?_⟩, lattice, ?_⟩ <;>
    simp only [FrameData.query, PairData.query, lattice]
  exacts [by simpa only [basis] using frame h₂, Pair.std_le_sharp]

/-- Theorem 41.3 (a): every integral form `X` with `L = X♯` is an input. -/
theorem exists_isOver {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) :
    ∃ B, rows B = Pair.dualLat G ∧ IsOver G B := by
  have dual : rows (ratM G)⁻¹ᵀ = Pair.dualLat G := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) fun y hy => ?_
    · exact (Pair.mem_dualLat hG).2 ⟨Pi.single i 1, by ext; simp [castVec_single]⟩
    · obtain ⟨n, rfl⟩ := (Pair.mem_dualLat hG).1 hy
      rw [mulVec_eq_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have row : n i • (ratM G)⁻¹ᵀ i ∈ rows (ratM G)⁻¹ᵀ := Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      simpa [ratV, ← Int.cast_smul_eq_zsmul ℚ, ← MulOpposite.op_intCast] using row
  exact ⟨_, dual, hG, dual.ge⟩

/-- Corollary 42.6 (a): for every `q` the code `(ℤ/q)^m`, whose lattice is `ℤ^m`, and every form are an input. -/
theorem exists_lipQuery (q : ℕ) (S' : Matrix (Fin m) (Fin m) ℚ) : ∃ S, let x : Codes.LipQuery := ⟨⟨m, S, 1 / 2⟩, q, S'⟩
    IsCodeLattice x.q x.G ∧ SmallEps x.ε :=
  ⟨ratM (1 * 1ᵀ), ⟨⊤, bot_unique fun y hy => funext fun i => by simpa using hy.2 (Pi.single i 1) trivial, 1,
    rows_one.trans (top_unique fun _ _ => trivial).symm, rfl⟩, isEps_half⟩

/-! ## Part 4: every number field and every ideal is an input -/

open Module NumberField NumberFields

variable {K : Type} [Field K] [NumberField K] {n k : ℕ}

/-- Theorems 26.3 and 38.5, Propositions 30.5 and 30.6: every number field, with any basis of its integers and any list
of its complex conjugations, has tables. -/
theorem exists_tables (o : Basis (Fin n) ℤ (𝓞 K)) (c : Fin k ≃ Conjugation K) : ∃ x : Tables n k, x.Gives o c := by
  let conj (a : Fin k) (j : Fin n) : 𝓞 K := RingOfIntegers.mapRingEquiv (c a).1.toRingEquiv (o j)
  refine ⟨(fun i => of fun l j => o.repr (o i * o j) l, fun a => of fun l j => o.repr (conj a j) l), fun i j => ?_,
    fun a j => ?_⟩
  · simpa using (o.sum_repr (o i * o j)).symm
  · simpa [conj] using congrArg (algebraMap (𝓞 K) K) (o.sum_repr (conj a j)).symm

/-- Every nonzero fractional ideal has a basis in coordinates, and a width as Proposition 30.6 asks. -/
theorem exists_idealBasis (o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) {I : FractionalIdealOf K} (hI : I ≠ 0) (C : ℝ) :
    ∃ (B : Matrix (Fin (finrank ℚ K)) (Fin (finrank ℚ K)) ℚ) (σ : ℚ),
      IsIdealBasis I (fun i => element o (B i)) ∧ WideEnough C I (1 / 2) σ := by
  let _ : Based K := Presents.based o
  let o' := o.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  obtain ⟨σ, wide⟩ : ∃ s : ℚ, WideEnough C I (1 / 2) s := (exists_rat_gt _).imp fun _ => le_of_lt
  have rows : (fun i => element o (o'.repr (NumberFields.idealBasis I i))) = NumberFields.idealBasis I :=
    funext fun i => by simpa [element, o'] using o'.sum_repr (NumberFields.idealBasis I i)
  exact ⟨of fun i => o'.repr (NumberFields.idealBasis I i), σ, rows.symm ▸ isIdealBasis_idealBasis hI, wide⟩

/-- Lemmas 29.8 (b) and 30.2, Proposition 30.4: the cyclotomic fields of degree `2^a` are inputs. -/
theorem exists_innerInp (a : ℕ) : ∃ x : InnerInp, x.n = 2 ^ a := by
  obtain ⟨K, _, _, degree⟩ := exists_cyclotomic (a := a) rfl
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {2 ^ (a + 1)} ℚ K
  have := galoisOverReal_of (K := K) (.inr (.inr this))
  let o := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  let c := (Fintype.equivFin (Conjugation K)).symm
  obtain ⟨x, gives⟩ := exists_tables o c
  have : Nonempty (Conjugation K) := ⟨conjAt (Classical.arbitrary _)⟩
  exact ⟨⟨⟨K, _, o, c, x, gives⟩, _, by positivity, le_rfl⟩, degree.symm⟩

end QL.Consistency
