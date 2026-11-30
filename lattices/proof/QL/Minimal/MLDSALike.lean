/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Executes
import Mathlib.NumberTheory.Bertrand
import QL.P01.KEM.Poly
import QL.Minimal.MLKEMLike
import QL.P01.Main.ModuleLWE
import QL.Minimal.Secret
public import QL.P01.MLWE.Words

/-! # Key recovery for schemes like ML-DSA, in coefficient form

The program runs the algorithm of Theorem C (a) on `(A, 2^13 t₁)` and keeps the first member of the list within the
bounds of the family, as in Section 12.5. It is told `n` and the number of rows and is run twice. -/

open scoped QL.P01.ModuleLWE

namespace QL.Minimal.MLDSALike

open Crypto Machine MLWE MeasureTheory ProbabilityTheory
open KEM (CoefLe Draws dsaKey highPart listPick lowPart polys)
open MLKEMLike (matrixOf)

theorem oracular_keyText {k l η₁ Q : ℕ} {ωsq γ₀ η : ℚ} (num : ∀ q, 2 ≤ q → Numbers l k q √ωsq ωsq γ₀ η)
    (hQ : 1 ≤ Q) : OracularTold Q (findK (l + k) γ₀) (keyText k l η₁ ωsq γ₀ η) := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk l)) (.const (UnaryNumber.mk k)) told_bits fun _ hq hA hu =>
    KEM.oracular_listPick hn.weakenSub (by poly) (KEM.oracular_picking hn.weakenSub.weakenSub (num 2 le_rfl).one_lt
      (fun p => num _ p.2) hq.weakenSub hA.weakenSub (by poly) (by poly) ?_)
  poly [Poly.rowsOf]

variable {p : ParameterSet} {n q : ℕ} [NeZero n] [NeZero q]

instance : MeasurableSpace (KeyCoins p n q) := ⊤
instance : DiscreteMeasurableSpace (KeyCoins p n q) := ⟨fun _ => trivial⟩
instance : Nonempty (KeyCoins p n q) := ⟨⟨0, 0, 0⟩⟩

theorem draws_key : Draws (unif (KeyCoins p n q)) (KEM.flat p.η) (KEM.flat p.η) (fun key => matrixOf key.A)
    (fun key => polys key.s₁) fun key => polys key.s₂ := by
  let parts : KeyCoins p n q ≃ _ × _ × _ :=
    ⟨fun key => (key.A, key.first, key.second), fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have : IsProbabilityMeasure (unif (KeyCoins p n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have := (KEM.centered_flat p.η).prob
  have law : HasLaw (fun key : KeyCoins p n q => (matrixOf key.A, key.first, key.second)) (unif _) (unif _) := by
    simpa only [Function.comp_def, parts, Equiv.coe_fn_mk] using
      (MLKEMLike.hasLaw_matrixOf _).comp (hasLaw_unif_equiv parts)
  exact KEM.Draws.of_coins (KEM.hasLaw_flat _) (KEM.hasLaw_flat _) law

namespace KeyCoins

variable (key : KeyCoins p n q)

/-- The bit words of the public key. -/
abbrev instanceWord : InstanceWord n p.columns p.rows n := (modulusWord n q, matrixWord n key.A, spell n key.t₁)

/-- The error of the rounded sample. -/
noncomputable abbrev error : Fin p.rows → Negacyclic ℤ n :=
  roundedErr (fun y : ZMod q => -lowPart y) (matrixOf key.A) (polys key.s₁) (polys key.s₂)

omit [NeZero n] [NeZero q] in
theorem abs_sub_le {η : ℕ} (b : Fin (2 * η + 1)) : |(η : ℤ) - (b : ℕ)| ≤ η := by
  have := b.isLt
  rw [abs_le]
  omega

omit [NeZero n] in
theorem t_mem (i j) : 0 ≤ key.t i j ∧ key.t i j < q :=
  have q_pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  ⟨Int.emod_nonneg _ q_pos.ne', Int.emod_lt_of_pos _ q_pos⟩

omit [NeZero n] in
theorem t₁_eq (i j) : key.t₁ i j = highPart (key.t i j : ZMod q) := by
  have value : (((key.t i j : ZMod q).val : ℕ) : ℤ) = key.t i j := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (key.t_mem i j).1 (key.t_mem i j).2]
  have high := KEM.mul_highPart (key.t i j : ZMod q)
  have low := KEM.lowPart_spec (key.t i j : ZMod q)
  rw [value] at high
  change (key.t i j + 2 ^ 12 - 1) / 2 ^ 13 = _
  omega

variable (high : q ≤ 2 ^ n)
include high

omit [NeZero q] in
theorem matOfRows_instanceWord : matOfRows q key.instanceWord.2.1.mat = matrixOf key.A :=
  congrArg _ (Matrix.ext ((fits_of_le NeZero.one_le high).mat_matrixWord key.A))

theorem mat_t₁ : key.instanceWord.2.2.mat = .of key.t₁ :=
  (fits_of_le NeZero.one_le high).mat_spell fun i j => by
    have := key.t_mem i j
    change 0 ≤ (key.t i j + 2 ^ 12 - 1) / 2 ^ 13 ∧ (key.t i j + 2 ^ 12 - 1) / 2 ^ 13 ≤ q
    omega

omit [NeZero q] in
theorem modQ_t : reduceVector q (Negacyclic.ofRows (.of key.t)) =
    MLWE.sample (matrixOf key.A) (polys key.s₁) (polys key.s₂) := by
  have sample : IsModuleSample q key.instanceWord.2.1.mat (.of key.s₁) (.of key.s₂) (.of key.t) := by
    refine fun i => mem_span_iff.2 fun j => ?_
    have product := (fits_of_le NeZero.one_le high).coef_mulVec key.A key.s₁ i j
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply,
      Negacyclic.coefficients_ofCoefficients,
      Negacyclic.coefficients_ofCoefficients]
    exact product ▸ Int.dvd_emod_sub_self
  exact key.matOfRows_instanceWord high ▸ (isModuleSample_iff ..).1 sample

/-- `2^13 t₁` is the rounded sample. -/
theorem rounded : (fun i => ((2 ^ 13 : ℕ) : NegacyclicMod n q) *
      reduceVector q (Negacyclic.ofRows key.instanceWord.2.2.mat) i) =
    MLWE.sample (matrixOf key.A) (polys key.s₁) key.error := by
  refine Eq.trans (funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)) (KEM.isSolution_highPart ..)
  rw [key.mat_t₁ high, ← key.modQ_t high, Negacyclic.coefficients_natCast_mul]
  simp only [Negacyclic.coefficients_reduce, Pi.smul_apply, map_smul, roundBy, Negacyclic.coefficients_ofRows,
    Negacyclic.coefficients_ofCoefficients, Matrix.of_apply, smul_eq_mul]
  rw [key.t₁_eq]
  push_cast
  rfl

end KeyCoins

omit [NeZero n] in
/-- If the list contains `s₁` and small solutions are unique, the rows of `s₁` are written after the first row. -/
theorem sure_keyText {a L : ℕ} {ωsq γ₀ ε : ℚ} (num : Numbers p.columns p.rows q √ωsq ωsq γ₀ ε)
    (high : q ≤ 2 ^ 2 ^ a) (small : p.η + 2 ^ 12 < q) {key : KeyCoins p (2 ^ a) q}
    (room : 2 ^ a * (1 + p.rows * p.columns * 2 ^ a + p.rows * 2 ^ a) ≤ L)
    (contains : (listDecode (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s₁) key.error) ωsq γ₀ ε).Sure
      filtAns (Contains γ₀ (polys key.s₁, key.error)))
    (one : KEM.OneSmall p.η (p.η + 2 ^ 12) (matrixOf key.A)) :
    (keyText p.rows p.columns p.η ωsq γ₀ ε a (2 ^ a) (inputBits L key.instanceWord.words)).Sure filtAns fun l =>
      MatrixInMemory.mat (κ := 2 ^ a) (r := p.columns) (c := 2 ^ a) (word _ (l.drop (64 * 2 ^ a * 2 ^ a))) =
        .of key.s₁ := by
  have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
  have secret : CoefLe p.η (KEM.rows (polys key.s₁)) := by
    rw [KEM.rows_polys]
    exact fun _ _ => KeyCoins.abs_sub_le _
  have low (y : ZMod q) : |(-lowPart y)| ≤ (2 ^ 12 : ℕ) := (abs_neg _).trans_le (KEM.abs_lowPart_le y)
  have error : CoefLe (p.η + 2 ^ 12) (KEM.rows key.error) :=
    CoefLe.rows_roundedErr (fun _ _ => KeyCoins.abs_sub_le _) low _ _
  rw [keyText, onInstance_words key.instanceWord room fits.mat_modulusWord num.two_le,
    key.matOfRows_instanceWord high, key.rounded high]
  refine (MLKEMLike.listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
  rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := one _ _ _ _ solves secret error hs he
  have short {x : ℤ} (h : |x| ≤ (p.η + 2 ^ 12 : ℕ)) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
    h.trans_lt (by exact_mod_cast small.trans fits.lt)
  rw [MLKEMLike.mat_drop_keyBits (x := MLWE.rowsOf (polys key.s₁, key.error)) fits.pos
    (fun i j => short ((secret i j).trans (by exact_mod_cast Nat.le_add_right ..))) fun i j => short (error i j)]
  exact congrArg Matrix.of (KEM.rows_polys key.s₁)

omit [NeZero n] [NeZero q] in
theorem successProb_eq (P : Prog Empty Empty) (T : ℕ) (key : KeyCoins p n q) :
    (keyRecovery p n q).successProb P.withCoin [n, p.rows] T key =
      outputWeight P [n, p.rows] T key.instanceWord.words fun y => ∀ i j, read n y i j = key.s₁ i j :=
  successProb_winScore P _ T key (win := fun key y => ∀ i j, read n y i j = key.s₁ i j)

theorem exists_numbers (hp : p ∈ parameterSets) : p.η ≤ 4 ∧ ∃ k' ≤ 2 ^ 15, ∃ E,
    (dsaKey p.rows p.columns p.η).Meets E 0.95 (widthRatioSq p.η) (26 / 25) (1 / 100) 30 k' := by
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [⟨by decide, _, le_rfl, _, KEM.meets_dsa44⟩, ⟨by decide, _, by norm_num, _, KEM.meets_dsa65⟩,
    ⟨by decide, _, by norm_num, _, KEM.meets_dsa87⟩]

/-- Key recovery in quantum time `2^(c lg² n)` for `n ≥ 2^30` and all coins but `2^(-n / 2^15)`, by ONE program, which
executes `keyText`. Nothing is assumed. -/
public theorem exists_keyFinder : ∃ᵈ (P : Source) (c : ℕ), ExecutesKeyText P.long.withCoin ∧
    ∀ p ∈ parameterSets, ∀ a ≥ 30, ∀ q ∈ Set.Icc (32736 * 2 ^ a) (2 ^ 2 ^ a), q.Prime →
      QuantumProgram.SolvesAllInstancesButFraction P.long.withCoin (keyRecovery p (2 ^ a) q) [2 ^ a, p.rows]
        (2 ^ (c * a ^ 2)) (2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 15)) := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have pos : 1 ≤ 72 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice budgeted.certifies (r₁ := 4) (r₂ := 6) (r₃ := 8) pos
    ((oracular_keyText (k := 4) (l := 4) (η₁ := 2) KEM.meets_dsa44.numbers_sqrt pos).withoutFirstRow pos)
    ((oracular_keyText (k := 6) (l := 5) (η₁ := 4) KEM.meets_dsa65.numbers_sqrt pos).withoutFirstRow pos)
    ((oracular_keyText (k := 8) (l := 7) (η₁ := 2) KEM.meets_dsa87.numbers_sqrt pos).withoutFirstRow pos)
    (by decide) (by decide) le_rfl
  have runs p (hp : p ∈ parameterSets) : RunsTwice stop P c p.rows (1 + p.rows * p.columns + p.rows + p.columns)
      (withoutFirstRow (keyText p.rows p.columns p.η (widthRatioSq p.η) (26 / 25) (1 / 100))) := by
    simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [first.mono (by decide), second.mono (by decide), third]
  refine ⟨P, c, listsTwice budgeted runs, fun p hp a ha q ⟨low, high⟩ prime => ?_⟩
  obtain ⟨narrow, k', rare, E, h⟩ := exists_numbers hp
  have := NeZero.mk prime.ne_zero
  obtain ⟨input, output⟩ := room_le ((runs p hp).room a)
  have degree : 2 ^ 30 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  refine forAllButFraction_of_pow_le (by exact_mod_cast rare) (h.count_le_rounded
    (KEM.member_lowPart _ _ _ (by omega) prime low) ha (log2_le high) draws_key fun key contains one => ?_)
  rw [successProb_eq]
  refine le_trans (by norm_num) ((runs p hp).output budgeted.certifies (by omega) output ?_)
  rintro _ ⟨l, out, rfl⟩ i j
  rw [read_eq, sure_keyText (h.numbers_sqrt q prime.two_le) high (by omega) input contains one l out, Matrix.of_apply]

omit [NeZero n] [NeZero q] in
/-- The families are not empty: every degree from `32` on has a prime modulus in the range. -/
public theorem exists_prime_modulus (hn : 32 ≤ n) : ∃ q ∈ Set.Icc (32736 * n) (2 ^ n), q.Prime := by
  obtain ⟨q, prime, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (32736 * n) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have growth : j < 2 ^ j := Nat.lt_two_pow_self
  exact ⟨q, ⟨low.le, by rw [pow_add]; omega⟩, prime⟩

end QL.Minimal.MLDSALike
