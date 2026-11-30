/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sharp.Circuit.Two
import QL.Analysis.Asymp.Tactic.Rules
import QL.P01.Claims.SharpFirst
import QL.P01.Sharp.Remarks.Gaps
import QL.P01.Sharp.Circuit.Numbers
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import QL.P01.Sharp.Circuit.Bridge
import QL.P01.Pair.Signs
public import QL.P01.Codes.Hull
import QL.Lattice.Ideal.Basic
import QL.Num.Logs.Basic
public import QL.Algebra.RootsOfUnity

/-! # More claims in the running text of Sections 31 and 38 -/

public section

namespace QL.Sharp

open Matrix QL.Pair QL.Four Filter
open scoped Pointwise Topology
open Iso (T)

section
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
  {h : GL ι ℚ}

/-! ## After Definition 31.3 -/

/-- PAPER. Section 31.1: `O(L; 𝔮)` is a finite `2`-group, by 35.3 (c). -/
theorem exists_orthQ (hP : IsPair S N L) {Ω q f} (hq : IsNil (rr L N Ω) q f) :
    ∃ H : Subgroup (GL ι ℚ), (H : Set _) = OrthQ S L Ω q ∧ Finite H ∧ IsPGroup 2 H :=
  have h := (Setup.embedding (κ := 2) ⟨hP, ⟨f, hq⟩, le_rfl⟩).1
  ⟨orthQ hP Ω hq.mul_le, rfl, h.1, h.2.1⟩

/-- PAPER. Section 31.1: for `Ω = ∅` the group `𝔮 = 2 Hom(L, N)` satisfies (31.2), and `O(L; 𝔮)` consists of the
isometries with `(h - 1) L ⊆ 2 N`; for `N = L` it is the principal congruence subgroup of level `2`. -/
theorem mem_orthQ_two (le : N ≤ L) : IsNil (rr L N []) ((2 : ℤ) • nn L N) 1 ∧
    (h ∈ OrthQ S L [] ((2 : ℤ) • nn L N) ↔ IsIsometry S L S L h.1 ∧ ∀ y ∈ L, h.1 *ᵥ y - y ∈ (2 : ℤ) • N) := by
  refine ⟨⟨?_, by simp, ?_, le_rfl, by simp⟩, ?_⟩
  · rw [rr_nil]; exact Submodule.smul_le_self_of_tower ..
  · rw [smul_mul_assoc]
    exact Submodule.map_mono ((mul_le_mul_right (Submodule.smul_le_self_of_tower ..) _).trans (nn_mul_nn le))
  · simp only [mem_OrthQ, OrthE_nil, smul_nn two_ne_zero, mem_nn, sub_mulVec, one_mulVec]
    rfl

section
variable {A : Type} [Ring A] {s : List A} {ρ : A →+* Matrix ι ι ℚ}

/-- PAPER. Section 31.1: an action `ρ` of a ring with the generators `s` gives rise to an endomorphism structure. -/
theorem valid_ringStr : EndStr.Valid (s.map fun a => {ρ a}) := by simp [EndStr.Valid]

/-- PAPER. Section 31.1: an isometry respects such structures if and only if it is linear over the ring. -/
theorem respects_ringStr (hs : Subring.closure {a | a ∈ s} = ⊤) [DecidableEq ι'] {ρ' : A →+* Matrix ι' ι' ℚ}
    {g : Matrix ι' ι ℚ} :
    Respects g (s.map fun a => {ρ a}) (s.map fun a => {ρ' a}) ↔ ∀ a, g * ρ a = ρ' a * g := by
  simp only [Respects, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same,
    Finset.coe_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff]
  refine ⟨fun H a => ?_, fun H a _ => H a⟩
  induction hs.ge (Subring.mem_top a) using Subring.closure_induction with
  | mem a h => exact H a h
  | zero => simp
  | one => simp
  | add _ _ _ _ e e' => simp [Matrix.mul_add, Matrix.add_mul, e, e']
  | neg _ _ e => simp [e]
  | mul _ _ _ _ e e' => rw [map_mul, map_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, e', Matrix.mul_assoc]

/-- PAPER. Definition 31.3: for such a structure `𝔯` consists of the linear maps in `𝔫`. -/
theorem mem_rr_ringStr (hs : Subring.closure {a | a ∈ s} = ⊤) {X} :
    X ∈ rr L N (s.map fun a => {ρ a}) ↔ X ∈ nn L N ∧ ∀ a, X * ρ a = ρ a * X := by
  rw [← respects_ringStr hs]
  simp [mem_rr, Respects, EndStr.IsOp]

end

/-! ## Section 31.3 -/

/-- PAPER. Section 31.3, and the Overview (pairs of lattices): for a pair `N ⊆ L` of lattices of the same rank, the
isometries `h` of `L` with `(h - 1) L ⊆ 2 N` are the maps that are `-1` on an orthogonal summand `P ⊆ N` of `L` and `1`
on its orthogonal complement (Theorem 33.2 (b), (d)). -/
theorem _root_.QL.Pair.fixes_iff_signChange (hP : IsPair S N L) {h : Matrix ι ι ℚ} :
    (IsIsometry S L S L h ∧ ∀ y ∈ L, h *ᵥ y - y ∈ (2 : ℤ) • N) ↔ ∃ P, S.bilin.IsSummand P L ∧ P ≤ N ∧
      (∀ y ∈ P, h *ᵥ y = -y) ∧ ∀ y ∈ S.bilin.perp P, h *ᵥ y = y := by
  have := hP.latL
  refine ⟨fun ⟨isometry, fixes⟩ => ?_, fun ⟨P, summand, le, neg, fix⟩ => ?_⟩
  · obtain ⟨h', left_inv, right_inv⟩ := isometry.exists_inv hP.posDef
    obtain ⟨p, hp, e⟩ := hP.levelTwo.bijection.surjOn
      ⟨⟨h, h', right_inv, left_inv⟩, (mem_orthQ_two hP.le).2.2 ⟨isometry, fixes⟩, rfl⟩
    have := hP.levelTwo.summands.mapsTo hp
    obtain rfl : 1 - 2 • p = h := e
    exact ⟨_, this.1, this.2, hP.changeOfSign hp⟩
  · obtain ⟨p, hp, rfl⟩ := hP.levelTwo.summands.surjOn ⟨summand, le⟩
    obtain ⟨g, hg, e⟩ := hP.levelTwo.bijection.mapsTo hp
    refine (e.trans (ext_of_lattice (L := L) fun y hy => ?_) : g.1 = h) ▸ (mem_orthQ_two hP.le).2.1 hg
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (summand.ge hy)
    rw [mulVec_add, mulVec_add, neg u hu, fix v hv.2, (hP.changeOfSign hp).1 u hu,
      (hP.changeOfSign hp).2 v hv.2]

/-- PAPER. Section 31.3: the `X ∈ 𝔫` with `X 𝔫 + 𝔫 X ⊆ 2 𝔫` form a subgroup of index at most `2^(2 k r)`. -/
theorem relIndex_ctilde_le (hP : IsPair S N L) : ∃ d ≤ 2 * kOf L N * Fintype.card ι,
    (ctilde (nn L N)).toAddSubgroup.relIndex (nn L N).toAddSubgroup = 2 ^ d := by
  refine ⟨_, ?_, relIndex_eq_two_pow (rr_nil (L := L) ▸ hP.fg_rr) (two_smul_le_ctilde (nn_mul_nn hP.le))⟩
  exact (rr_nil (L := L) ▸ dimTwo_ctilde_nil hP :).trans_le
    ((Nat.mul_le_mul (le_max_right 1 _) (Nat.sub_le ..)).trans_eq (by rw [kOf, mul_left_comm, mul_assoc]; rfl))

/-! ## The form `2 b` (after Corollary 38.4, and its proof) -/

omit [DecidableEq ι] in
/-- PAPER. Section 38.2: distance `1` with respect to `2 b` is distance `1/√2` with respect to `b`. -/
theorem sqrt_quad_two_smul (z : ι → ℚ) : √(quad ((2 : ℚ) • S) z : ℚ) = 1 ↔ √(quad S z : ℚ) = 1 / √2 := by
  rw [map_smul, eq_div_iff (by positivity), mul_comm √_, ← Real.sqrt_mul zero_le_two]
  simp

/-- PAPER. Section 38.2: (Width for radius `1`) is (Width for radius `1/√2`) with `(8π)^(1/2)` in place of `(4π)^(1/2)`,
hence a weaker condition. -/
theorem traceCond_one {Sg : Matrix ι ι ℝ} {ε : ℝ} (h : Ball.TraceCond Sg ε √(4 * Real.pi)) :
    Ball.TraceCond Sg ε √(8 * Real.pi) :=
  h.trans (by gcongr; norm_num)

end

/-- PAPER. Section 38.2: neither of the conditions (Width for radius `1/√2`) and (Width) implies the other; for `Σ = s²`
the first is the weaker one for fixed `ε` and large `m`, and the stronger one for fixed `m` and small `ε`. -/
theorem halfCond_widthCond :
    let half (m : ℕ) (ε : ℝ) := {s > (0 : ℝ) | Ball.TraceCond (s ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) ε √(4 * Real.pi)}
    let width (m : ℕ) (ε : ℝ) := {s > (0 : ℝ) | Sampler.WidthCond (s ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) ε}
    (∀ ε : ℝ, ∀ᶠ m : ℕ in atTop, width m ε ⊂ half m ε) ∧ ∀ m ≥ 1, ∀ᶠ ε : ℝ in 𝓝[>] 0, half m ε ⊂ width m ε := by
  intro half width
  have pos {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) : 0 < widthHalf m ε ∧ 0 < Part1.leastWidth m ε := by
    unfold widthHalf Part1.leastWidth
    constructor <;> positivity
  have rays {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
      half m ε = Set.Ici (widthHalf m ε) ∧ width m ε = Set.Ici (Part1.leastWidth m ε) :=
    ⟨Set.ext fun _ => ⟨fun h => (halfCond_scalar hm h.1).1.1 h.2, fun le =>
        have := (pos hm ε).1.trans_le le; ⟨this, (halfCond_scalar hm this).1.2 le⟩⟩,
      Set.ext fun _ => ⟨fun h => (halfCond_scalar hm h.1).2.1 h.2, fun le =>
        have := (pos hm ε).2.trans_le le; ⟨this, (halfCond_scalar hm this).2.2 le⟩⟩⟩
  refine ⟨fun ε => ?_, fun m hm => ?_⟩
  · filter_upwards [widthHalf_lt ε, eventually_ge_atTop 1] with m lt hm
    rw [(rays hm ε).1, (rays hm ε).2]
    exact Set.Ici_ssubset_Ici.2 lt
  · filter_upwards [leastWidth_lt m] with ε lt
    rw [(rays hm ε).1, (rays hm ε).2]
    exact Set.Ici_ssubset_Ici.2 lt

/-! ## The pair `J ⊆ J♯` and the numbers `k` and `R` of Section 38 -/

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {τ : ℚ}

/-- PAPER. Section 38: the indecomposable orthogonal summands of `J♯` that lie in `J` are the indecomposable unimodular
summands of `J`. -/
theorem indecomposable_iff_unimodular (hG : Matrix.PosDef G) (Q : Submodule ℤ (Fin m → ℤ)) :
    (ratM G).bilin.IsSummand (ratL Q) (dualLat G) ∧ (ratM G).bilin.IsIndecomposable (ratL Q) ↔
      IntLat.IsUnimodularSummand G Q ∧ G.bilin.IsIndecomposable Q := by
  rw [indecomposable_dualLat_iff hG ratL_le_std, toInt_ratL]

/-- PAPER. Section 31.5: `k = m + 1` for forms of odd determinant. -/
theorem kForm_of_odd (h : Odd G.det) : kForm G = m + 1 := by rw [kForm, rankTwo_of_odd h, Fintype.card_fin]

/-- PAPER. Section 31.5: `k = m + 1` for unimodular lattices. -/
theorem kForm_of_unimodular (hG : Matrix.PosDef G) (h : dualLat G = integerVectors _) : kForm G = m + 1 := by
  obtain ⟨_, inverse⟩ := (Sieve.mem_nn hG (X := 1)).1 fun y hy => by simpa using h.le hy
  refine kForm_of_odd ?_
  rcases Int.isUnit_iff.1 (isUnit_det_of_left_inverse inverse.symm) with e | e <;> simp [e]

/-- PAPER. Section 31.5: for `k - 1 ≥ m/C'` and `R₁ = 12 m` the leading term `4 lg m` of the exponent is not improved in
`T_(k,R)`. -/
theorem le_rpow_bigR (C : ℕ) {C' : ℝ} (hC : 1 ≤ C') {k β : ℕ} (hm : 1 ≤ m) (hk : m / C' ≤ k - 1) :
    (m : ℝ) ^ (4 * Real.logb 2 m - 2 * Real.logb 2 C') * β ^ C ≤
      (k * m : ℝ) ^ Real.logb 2 (Iso.bigR m τ ((12 * m) ^ 2)) * T C 0 m β := by
  have rank : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have one_le : (1 : ℝ) ≤ k := by linarith [show 0 ≤ m / C' by positivity]
  rw [(bigR_le hm le_rfl).2, T_zero]
  refine (le_T C hC hm hk).trans ((T_of_pos (by exact_mod_cast one_le)).trans_le ?_)
  logs

/-- PAPER. Section 31: on inputs of polynomial bit length `T_k(m, β)` is of the form `m^O(log m)`. -/
theorem T_le_rpow {C a k β : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) (hβ : β ≤ m ^ a) :
    T C k m β ≤ (m : ℝ) ^ ((4 + a * C) * Real.logb 2 m) := by
  refine (T_mono le_rfl hk le_rfl hβ (Nat.one_le_pow _ _ (by omega))).trans ?_
  rw [T_self _ _ (by omega)]
  logs

/-- PAPER. Table 31.1, caption, fifth row; `c` is the number of complex conjugations. -/
theorem rpow_mul_T_lt (C C' a : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ c β : ℕ, 1 ≤ c → 2 ≤ β → β ≤ n ^ a →
    (c : ℝ) ^ Real.logb 2 n * T C 1 n β < c ^ Real.logb 2 n * IntLat.TT C' n β :=
  (T_lt C C' a).mono fun _ h _ β _ hβ hβ' => mul_lt_mul_of_pos_left (h 1 (by omega) β hβ hβ') (by positivity)

/-! ## Section 31.4 -/

/-- PAPER. Section 31.4: on inputs of polynomial bit length the bounds of Theorems 31.1, 31.7 and Corollary 42.6 are
less than `2^(c n)`. -/
theorem eventually_lt_two_rpow (C a : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ β ≤ n ^ a,
    T C n n β + 2 ^ Real.logb 2 (2 * n) ^ C * β ^ C < 2 ^ (c * n) := by
  have room : ∀ᶠ n : ℕ in atTop, ∀ β ≤ n ^ a,
      (n : ℝ) ^ ((4 + a * C) * Real.logb 2 n) + 2 ^ Real.logb 2 (2 * n) ^ C * β ^ C < 2 ^ (c * n) := by asymp
  filter_upwards [room, eventually_ge_atTop 2] with n room hn β hβ
  exact (add_le_add_left (T_le_rpow hn le_rfl hβ) _).trans_lt (room β hβ)

/-- P01 Section 31.4: for primes `p ≥ n` the probability in Corollary 42.6 (b) is `1 - o(1)`; a step of the claim on
random codes. -/
theorem eventually_le_pr_gap {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, Even n → ∀ (p : ℕ) [Fact p.Prime], n ≤ p →
    1 - δ ≤ Codes.Grass.pr fun C : Codes.Grass p n (n / 2) =>
      Codes.hull C.code = ⊥ ∧ 1 / 2 ≤ Codes.gap (Codes.consA C.code) ∧ Codes.gap (Codes.consA C.code) < 4 := by
  have room : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, n ≤ p → 1 - δ ≤ 1 - 3 / p - 2 ^ (1 - n : ℤ) := by asymp
  filter_upwards [room, eventually_ge_atTop 71] with n room hn he p _ hp
  exact (room p hp).trans (pr_gap_consA (by omega) he (max_le hp (hn.trans hp)))

/-! ## The ring `ℤ[ζ]` -/

section
open Polynomial

variable {K : Type} [Field K] [CharZero K] {ζ : K} {a : ℕ}

/-- PAPER. Section 31.1: `ℤ[ζ] ≅ ℤ[x]/(x^e + 1)`. -/
theorem exists_equiv_adjoin (hζ : IsPrimitiveRoot ζ (2 * 2 ^ a)) :
    ∃ φ : AdjoinRoot (X ^ 2 ^ a + 1 : ℤ[X]) ≃+* Algebra.adjoin ℤ {ζ}, φ (.root _) = ζ := by
  have minimal : minpoly ℤ ζ = X ^ 2 ^ a + 1 := by
    rw [← cyclotomic_eq_minpoly hζ (by positivity), ← pow_succ', cyclotomic_two_pow]
  rw [← minimal]
  exact ⟨(minpoly.equivAdjoin (hζ.isIntegral (by positivity))).toRingEquiv, by simp⟩

/-- PAPER. Section 31.6: `ℚ(ζ)` has no real embedding for `e ≥ 2`. -/
theorem isEmpty_real (hζ : IsPrimitiveRoot ζ (2 * 2 ^ a)) (ha : 1 ≤ a) : IsEmpty (K →+* ℝ) := ⟨fun φ => by
  have h : ζ ^ 2 ^ a = -1 := (hζ.pow (by positivity) (mul_comm ..)).eq_neg_one_of_two_right
  have := (Nat.even_pow.2 ⟨even_two, by omega⟩ : Even (2 ^ a)).pow_nonneg (φ ζ)
  rw [← map_pow, h, map_neg, map_one] at this
  linarith⟩

end

end QL.Sharp
