/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.RankTwo.Objects
import QL.P01.RankTwo.Base
import QL.P01.Shape.Basic
import QL.P01.Square.Alpha
import QL.P01.Square.Theorem
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Square.Pieces
public import QLStatement.P01.Text.Three.Plane
import QL.LinAlg.Form.Rational
import QL.Lattice.Slope.RankTwo
public import QL.Text.Alg.Cost.Events

/-! # The case of rank two over `ℤ` (Section 18): notation, lines, Gauss reduction

`N = 1`, `δ = 2`, `g = 1`: the field is `EN 0`, the lattice `U : LatData (EN 0) (Fin 2)`. Vectors of a Weyl module are
given by their coordinates `x_Q`, as in Sections 17 to 22. -/

public section

namespace QL.Rank2

open Matrix NumberField Module Shape Square Tower RankTwo

/-- The place of `ℚ`. -/
noncomputable def onePlace : Place (EN 0) := Classical.arbitrary _

theorem row_ne_zero {l : ℕ} (h : 1 ≤ l) : row l ≠ 0 := smul_ω_ne_zero h one_pos one_le_two

private theorem sum_colLen (a : ℕ) (f : ℕ → Shape 2) : ∑ k ∈ Finset.range a, f ((row a).colLen k) = a • f 1 := by
  rw [Finset.sum_congr rfl fun k hk => by rw [colLen_smul_ω one_le_two, ite_eq_left (Finset.mem_range.1 hk)]]
  simp

theorem lamMinus_row (a : ℕ) : lamMinus 1 (row a) = 0 := by
  rw [lamMinus, cols_row, sum_colLen a fun c => ω 2 (1 - c)]
  simp

theorem lamPlus_row (a : ℕ) : lamPlus 1 (row a) = a • ω 2 2 := by
  rw [lamPlus, cols_row, sum_colLen a fun c => ω 2 (1 + c)]

theorem nu_eq (m a : ℕ) : nu m a = (2 * (m - a)) • ω 2 1 + a • ω 2 2 := by
  rw [nu, nuOf, lamMinus_row, lamPlus_row, cols_row, add_zero]

@[simp] theorem size_part {m a : ℕ} (h : a ≤ m) : (part h).size = a := size_row a

theorem eq_row {m : ℕ} (α : Alpha inRange m) : α.sh = row α.size := by
  have h : α.sh.row 1 = 0 := α.row_min
  have e : α.size = α.sh.row 0 := by
    simpa [Alpha.size] using size_eq_sum_row_of_mem α.mem (r := 1) le_rfl
  refine ext_row fun a ha => ?_
  interval_cases a <;> simp [row_ω one_le_two, e, h]

theorem size_le {m : ℕ} (α : Alpha inRange m) : α.size ≤ m := by
  have := α.cols_le
  rwa [eq_row α, cols_row] at this

theorem part_size {m : ℕ} (α : Alpha inRange m) : part (size_le α) = α := Alpha.ext (eq_row α).symm

/-- `𝒜_m = {(a) : 0 ≤ a ≤ m}`. -/
@[expose] def partEquiv (m : ℕ) : Fin (m + 1) ≃ Alpha inRange m where
  toFun a := part (Nat.le_of_lt_succ a.2)
  invFun α := ⟨α.size, Nat.lt_succ_of_le (size_le α)⟩
  left_inv _ := Fin.ext (size_part _)
  right_inv := part_size

theorem part_lt_part {m a b : ℕ} (h : a ≤ m) (h' : b ≤ m) : part h < part h' ↔ a < b := by
  refine ⟨fun e => lt_of_le_of_ne (by simpa using Alpha.size_mono e.le) ?_, fun e => Alpha.lt_of_size_lt (by simpa)⟩
  rintro rfl
  exact e.false

theorem part_zero (m : ℕ) : part (Nat.zero_le m) = ⊥ := Alpha.size_eq_zero.1 (size_part _)

variable (U : LatData (EN 0) (Fin 2))

/-- Beginning of Section 18: `N = 1` and `t_1 = τ = δ_0 = 1`. -/
theorem numbers : finrank ℚ (EN 0) = 1 ∧ tg 2 1 = 1 ∧ tau 2 = 1 ∧ delta0 2 = 1 := ⟨finrank_EN 0, rfl, rfl, rfl⟩

/-- `𝓞_1 = ℤ`. -/
theorem isIntegral_iff {x : EN 0} : IsIntegral ℤ x ↔ ∃ z : ℤ, x = z := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : EN 0) one_ne_zero).1 numbers.1 x
  rw [← Algebra.algebraMap_eq_smul_one, isIntegral_algebraMap_iff,
    IsIntegrallyClosed.isIntegral_iff]
  exact exists_congr fun z => ⟨by rintro rfl; simp, fun h => (algebraMap ℚ (EN 0)).injective (by simp [h])⟩

instance : Subsingleton (Place (EN 0)) :=
  ⟨fun v w => RingHom.ext fun x => (place_eq_tr numbers.1 v x).trans (place_eq_tr numbers.1 w x).symm⟩

theorem tr_intCast (n : ℤ) : tr (n : EN 0) = n := by
  have v := onePlace
  exact_mod_cast (place_eq_tr numbers.1 v n).symm.trans (map_intCast v n)

instance : IsPrincipalIdealRing (𝓞 (EN 0)) :=
  .of_surjective (Int.castRingHom _) fun x => (isIntegral_iff.1 x.2).imp fun _ h => Subtype.ext h.symm

/-- A fractional ideal of `ℚ` has a generator. -/
theorem exists_generator {𝔞 : FractionalIdealOf (EN 0)} (h : 𝔞 ≠ 0) :
    ∃ g : EN 0, g ≠ 0 ∧ ∀ {ι : Type} (x : ι → EN 0), idealLine 𝔞 x = idealLine 1 (g • x) := by
  obtain ⟨g, hg⟩ := (FractionalIdeal.isPrincipal 𝔞).principal
  refine ⟨g, fun zero => h (FractionalIdeal.coeToSubmodule_eq_bot.1 (by simp [hg, zero])), fun x => ?_⟩
  rw [idealLine_one, idealLine, hg, Submodule.map_span, Set.image_singleton]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_span_singleton {ι : Type} {w x : ι → EN 0} : x ∈ Submodule.span (𝓞 (EN 0)) {w} ↔ ∃ z : ℤ, x = z • w := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact (isIntegral_iff.1 a.2).imp fun z h => funext fun i => (congrArg (· * w i) h).trans (by simp)
  · rintro ⟨z, rfl⟩
    exact ⟨z, funext fun i => by simp [Algebra.smul_def]⟩

/-- A module of rank one over `ℤ` has a generator. -/
theorem exists_eq_span {ι : Type} {X : Submodule (𝓞 (EN 0)) (ι → EN 0)} (hX : X.FG) (h1 : moduleRank X = 1) :
    ∃ w, w ≠ 0 ∧ X = Submodule.span (𝓞 (EN 0)) {w} := by
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff X).1 fun e => by simp [e] at h1
  obtain ⟨𝔞, h𝔞, rfl⟩ := exists_eq_idealLine hX h1 (Submodule.subset_span hx) h0
  obtain ⟨g, g_ne, e⟩ := exists_generator h𝔞
  exact ⟨g • x, smul_ne_zero g_ne h0, (e x).trans (idealLine_one _)⟩

theorem IsPrimitive.line_eq {M : HermitianLattice (EN 0) ι} {w : ι → EN 0} (h : IsPrimitive M w) :
    (M.line w).1 = Submodule.span (𝓞 (EN 0)) {w} := h.2

theorem IsPrimitive.mem {M : HermitianLattice (EN 0) ι} {w : ι → EN 0} (h : IsPrimitive M w) : w ∈ M.carrierModule :=
  (M.line w).2.le (h.line_eq.ge (Submodule.mem_span_singleton_self w))

/-- A saturated submodule of rank one is `ℤ w` with `w` primitive. -/
theorem exists_isPrimitive {M : HermitianLattice (EN 0) ι} (W : M.Saturated) (h1 : moduleRank W.1 = 1) :
    ∃ w, IsPrimitive M w ∧ W = M.line w := by
  obtain ⟨w, h0, e⟩ := exists_eq_span (M.fg_of_le W.2.le) h1
  have : W = M.line w := by
    rw [← W.saturatedCut_span, Sat.span, e, linearSpan, Submodule.span_span_of_tower, HermitianLattice.line]
  exact ⟨w, ⟨h0, (congrArg Subtype.val this).symm.trans e⟩, this⟩

/-- Beginning of Section 18: `deg ℤ w = -(1/2) log h(w, w)` for a primitive vector `w`. -/
theorem IsPrimitive.deg_line {M : HermitianLattice (EN 0) ι} {w : ι → EN 0} (h : IsPrimitive M w) (v : Place (EN 0)) :
    M.metric.degree (M.line w).1 = -(1 / 2) * Real.log (M.metric.squaredNormAt v w) :=
  h.line_eq ▸ deg_span numbers.1 M.metric h.1 v

theorem rk_lat : U.lat.rank = 2 := U.lat.rk_eq_card

/-- Beginning of Section 18: a saturated submodule `W` with `0 ≠ W ≠ U` is a line `ℤ w` with `w` primitive, and
`deg W = -(1/2) log h(w, w)`. -/
theorem exists_eq_line {W : U.lat.Saturated} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : ∃ w, IsPrimitive U.lat w ∧
    W.1 = Submodule.span (𝓞 (EN 0)) {w} ∧ ∀ v : Place (EN 0),
      U.lat.metric.degree W.1 = -(1 / 2) * Real.log (v (w ⬝ᵥ U.T *ᵥ w)) := by
  obtain ⟨w, hw, rfl⟩ := exists_isPrimitive W (U.lat.degree.rk_eq_one (rk_lat U) h0 h1)
  exact ⟨w, hw, hw.2, fun v => U.over.squaredNormAt_eq v w ▸ hw.deg_line v⟩

/-- The lattice `U` has a basis over `ℤ`, the columns of a matrix `γ`. -/
theorem exists_basis : ∃ γ : Matrix (Fin 2) (Fin 2) (EN 0), IsPseudoBasis U.lat.carrierModule (fun _ => 1) γ.col := by
  choose g g_ne e using fun i => exists_generator (U.ne i)
  have basis := isPseudoBasis_directSumOfIdeals U.ne
  have indep := basis.indep.units_smul fun i => .mk0 _ (g_ne i)
  have scaled : IsPseudoBasis (directSumOfIdeals U.ideal) (fun _ => 1) fun i => g i • Pi.single i 1 :=
    ⟨fun _ => one_ne_zero, by simpa [Pi.smul_def'] using indep, basis.eq.trans (iSup_congr fun i => e i _)⟩
  exact ⟨(of fun i => g i • Pi.single i 1)ᵀ, U.lat_mod ▸ scaled⟩

variable {U} {γ : Matrix (Fin 2) (Fin 2) (EN 0)} (hγ : IsPseudoBasis U.lat.carrierModule (fun _ => 1) γ.col)
include hγ

/-- The first vector of a basis of `ℤ²` gives a primitive vector of `U`. -/
private theorem isPrimitive_fst {b : Pair} (hb : b.IsBasis) : IsPrimitive U.lat (γ *ᵥ fun i => (b.1 i : EN 0)) := by
  have inj : Function.Injective γ.mulVec := mulVec_injective_iff.2 hγ.indep
  have mem : (γ *ᵥ fun i => (b.1 i : EN 0)) ∈ U.lat.carrierModule :=
    hγ.eq_mapMat_col.ge ⟨_, mem_directSumOfIdeals.2 fun i => isIntegral_iff_mem_one.1 (isIntegral_intCast _), rfl⟩
  refine ⟨fun zero => hb.fst_ne_zero (funext fun i => ?_), le_antisymm ?_ ?_⟩
  · simpa using congrFun (inj (zero.trans (mulVec_zero _).symm)) i
  · rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, rfl⟩ := hγ.eq_mapMat_col.le hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx'
    obtain ⟨z, rfl⟩ := mem_span_singleton.1 ((cut_span_fst .std hb).le
      ⟨hy, Submodule.mem_span_singleton.2 ⟨c, inj ((mulVec_smul ..).trans hc)⟩⟩)
    exact mem_span_singleton.2 ⟨z, mulVec_smul γ z _⟩
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨mem, Submodule.mem_span_singleton_self _⟩)

/-- Beginning of Section 18: the canonical filtration of `U` can be computed by Gauss reduction. The algorithm is run on
the Gram matrix `G` of a basis of `U` (the columns of `γ`; see `exists_basis`); it terminates, and for the reduced basis
`(b_1, b_2)` that it returns the filtration is `0 ⊊ ℤ b_1 ⊊ U` if `h(b_1, b_1) < 1`, and `0 ⊊ U` otherwise. -/
theorem gauss_filtration (hU : U.lat.deg = 0) :
    (∀ L, (gaussReduce ((γᵀ * U.T * γ).map tr)).events L < ⊤) ∧ (gaussReduce ((γᵀ * U.T * γ).map tr)).Sure ⊤ fun b =>
      if val ((γᵀ * U.T * γ).map tr) b.1 b.1 < 1 then U.lat.degree.len = 2 ∧
        (U.lat.degree.term 1).1 = Submodule.span (𝓞 (EN 0)) {γ *ᵥ fun i => (b.1 i : EN 0)}
      else U.lat.degree.len = 1 := by
  have v := onePlace
  have hT : TotPos (γᵀ * U.T * γ) := (U.over.pullBack γ (mulVec_injective_iff.2 hγ.indep)).totPos
  have value := sqAt_eq_val numbers.1 U.over γ v
  have pos : ((γᵀ * U.T * γ).map tr).PosDef := Matrix.posDef_map_ratCast_iff.1 <| by
    convert hT v using 1
    exact Matrix.ext fun _ _ => (place_eq_tr numbers.1 v _).symm
  refine ⟨fun L => (wp_gaussRound fun _ => exchanges_le pos le_rfl).trans_lt (by finiteness),
    (gaussReduce_sure pos).mono fun b ⟨hb, hr⟩ => ?_⟩
  have primitive := isPrimitive_fst hγ hb
  split_ifs with short
  · have deg_pos : 0 < U.lat.degree.deg (U.lat.line (γ *ᵥ fun i => (b.1 i : EN 0))) := by
      rw [HermitianLattice.degree_deg, primitive.deg_line v]
      linarith [Real.log_neg (U.lat.metric.squaredNormAt_pos v primitive.1) ((value b.1).trans_lt (mod_cast short))]
    obtain ⟨len, term⟩ :=
      U.lat.degree.term_one_eq (rk_lat U) hU (U.lat.rk_line (U.lat.mem_span _) primitive.1) deg_pos
    exact ⟨len, term ▸ primitive.line_eq⟩
  · refine U.lat.degree.len_eq_one_iff.2 (U.lat.degree.semistable_of_lines (rk_lat U) hU fun W h1 => ?_)
    obtain ⟨w, hw, rfl⟩ := exists_isPrimitive W h1
    obtain ⟨y, hy, rfl⟩ := mem_imageUnder.1 (hγ.eq_mapMat_col.le hw.mem)
    choose z hz using fun i => isIntegral_iff.1 (isIntegral_iff_mem_one.2 (mem_directSumOfIdeals.1 hy i))
    obtain rfl := funext hz
    have z_ne : z ≠ 0 := fun zero => hw.1 (by simp [zero, ← Pi.zero_def])
    have one_le : (1 : ℝ) ≤ val ((γᵀ * U.T * γ).map tr) z z :=
      mod_cast (not_lt.1 short).trans (hr.fst_le (hT.isSymm.map _) hb z_ne)
    rw [HermitianLattice.degree_deg, hw.deg_line v]
    linarith [Real.log_nonneg (one_le.trans_eq (value z).symm)]

end QL.Rank2
