/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Rows
public import QL.Minimal.Executes
public import QL.P01.KEM.Key
public import QL.P01.Main.Dictionary
import Mathlib.NumberTheory.Bertrand
import QL.P01.KEM.Poly
import QL.P01.Main.ModuleLWE
import QL.Minimal.Secret
import QL.Comb.List.Blocks
public import QL.P01.MLWE.Words

/-! # Key recovery for schemes like ML-KEM, in coefficient form

The program runs the algorithm of Theorem C (a) on `(A, t)` and keeps the first member of the list whose coefficients
are small, as in Section 12.5. It is told `n` and the rank and is run twice. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.Minimal.MLKEMLike

open Crypto Machine MLWE MeasureTheory ProbabilityTheory
open KEM (CoefLe Draws KeyNumbers binomial listPick pick polys)

/-! ## The sampler -/

variable {n q d m η η' : ℕ}

instance : MeasurableSpace (SamplerBits η) := ⊤
instance : DiscreteMeasurableSpace (SamplerBits η) := ⟨fun _ => trivial⟩
instance : Nonempty (SamplerBits η) := ⟨⟨fun _ => false, fun _ => false⟩⟩

theorem abs_centeredBinomial_le (bits : SamplerBits η) : |centeredBinomial bits| ≤ η :=
  KEM.abs_ones_sub bits.first bits.second

private theorem hasLaw_centeredBinomial : HasLaw centeredBinomial (binomial η) (unif (SamplerBits η)) := by
  let strings : SamplerBits η ≃ (Fin η → Bool) × (Fin η → Bool) :=
    ⟨fun bits => (bits.first, bits.second), fun b => ⟨b.1, b.2⟩, fun _ => rfl, fun _ => rfl⟩
  have law : HasLaw (fun b : (Fin η → Bool) × (Fin η → Bool) => ∑ j, (b.1 j).toInt - ∑ j, (b.2 j).toInt) (binomial η)
      (unif _) := ⟨Measurable.aemeasurable .of_discrete, rfl⟩
  exact law.comp (hasLaw_unif_equiv strings)

private theorem rows_bijective : Function.Bijective (rows : (Fin m → Fin d → Fin n → Fin q) → _) :=
  ⟨rows_injective, fun B => ⟨fun i j => B (finProdFinEquiv (i, j)), funext fun row =>
    congrArg B (finProdFinEquiv.apply_symm_apply row)⟩⟩

variable [NeZero n] [NeZero q]

/-- The matrix over `R_q` with the given coefficients. -/
@[expose] noncomputable def matrixOf (A : Fin m → Fin d → Fin n → Fin q) : Matrix (Fin m) (Fin d) (NegacyclicMod n q) :=
  matOfRows q (.of fun row t => (rows A row t : ℕ))

theorem hasLaw_matrixOf (β : Type) [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β] :
    HasLaw (fun x : (Fin m → Fin d → Fin n → Fin q) × β => (matrixOf x.1, x.2)) (unif _) (unif _) :=
  hasLaw_unif_equiv ((Equiv.ofBijective matrixOf (bijective_matOfRows.comp rows_bijective)).prodCongr (.refl β))

/-- A uniform matrix and uniform bits have the laws of the families of Section 12.5. -/
theorem draws_centeredBinomial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Fin m → Fin d → Fin n → Fin q} {b : Ω → Fin d → Fin n → SamplerBits η}
    {c : Ω → Fin m → Fin n → SamplerBits η'} (h : HasLaw (fun x => (A x, b x, c x)) (unif _) P) :
    Draws P (binomial η) (binomial η') (fun x => matrixOf (A x)) (fun x => polys fun i j => centeredBinomial (b x i j))
      fun x => polys fun i j => centeredBinomial (c x i j) := by
  have (η : ℕ) := (KEM.centered_binomial η).prob
  have law : HasLaw (fun x => (matrixOf (A x), b x, c x)) (unif _) P := by
    simpa only [Function.comp_def] using (hasLaw_matrixOf _).comp h
  exact KEM.Draws.of_coins hasLaw_centeredBinomial hasLaw_centeredBinomial law

/-! ## The algorithm -/

omit [NeZero n] in
/-- If the list contains a member that passes the test, the member picked is a solution that passes the test. -/
theorem listPick_solution {a : ℕ} {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)} {u} {ω : ℝ} {ωsq γ₀ ε : ℚ}
    (num : Numbers d m q ω ωsq γ₀ ε) {T : Prop} [Decidable T] (hT : T) {test : Sol (2 ^ a) d m → Prop} {out p₀}
    (h : (listDecode A u ωsq γ₀ ε).Sure filtAns (Contains γ₀ p₀)) (h₀ : test p₀) :
    (listPick T A u ωsq γ₀ ε test out).Sure filtAns fun l =>
      ∃ p, IsSolution A u p.1 p.2 ∧ test p ∧ l = out p ++ [true] := by
  rw [listPick, ite_eq_left hT]
  refine .step_bind (.bind (fun y out => And.intro (h y out) (listDecode_sure num y out)) ?_)
  rintro _ ⟨⟨l, rfl, hl, -⟩, isList⟩
  obtain ⟨p, hp, picked⟩ := (KEM.pick_cases l).resolve_left fun h => h.2 _ hl h₀
  have solves := ((IsList.mem isList p).1 (List.mem_of_find?_eq_some picked)).1
  exact .step_bind (.step ⟨p, solves, hp, by rw [Sum.elim_inl, picked]⟩)

omit [NeZero n] [NeZero q] in
/-- What follows the bits that are read does not matter. -/
theorem word_append {l : List Bool} (h : n ≤ l.length) (r : List Bool) : word n (l ++ r) = word n l :=
  congrArg BitVec.ofFnLE (funext fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (i.isLt.trans_le h)])

omit [NeZero n] [NeZero q] in
private theorem length_keyBits {κ : ℕ} (x : Pair d m n) : (keyBits κ x).length = matrixBits κ (1 + (d + m)) n := by
  rw [keyBits, rowsBits, List.length_flatMap_ofFn (k := 64 * κ * n) fun _ => by simp [intBits, Nat.mul_comm]]
  simp only [matrixBits, wordBits]
  ring

omit [NeZero n] [NeZero q] in
/-- After the row of ones come the rows of `s`. -/
theorem mat_drop_keyBits {κ : ℕ} (hκ : 1 ≤ κ) {x : Pair d m n} (secret : ∀ i j, |x.1 i j| < 2 ^ (64 * κ - 1))
    (error : ∀ i j, |x.2 i j| < 2 ^ (64 * κ - 1)) :
    MatrixInMemory.mat (κ := κ) (r := d) (c := n) (word _ ((keyBits κ x ++ [true]).drop (64 * κ * n))) = x.1 := by
  have spelt := isKeyWord_keyBits hκ secret error
  rw [← word_append (length_keyBits x).ge [true]] at spelt
  exact mat_drop spelt

private theorem oracular_keyText {k η₁ Q : ℕ} {γ₀ ε : ℚ} (num : ∀ q, 2 ≤ q → Numbers k k q √(1 : ℚ) 1 γ₀ ε)
    (hQ : 1 ≤ Q) : OracularTold Q (findK (k + k) γ₀) (keyText k η₁ γ₀ ε) := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk k)) (.const (UnaryNumber.mk k)) told_bits fun _ hq hA hu =>
    KEM.oracular_listPick hn.weakenSub (by poly) (KEM.oracular_picking hn.weakenSub.weakenSub (num 2 le_rfl).one_lt
      (fun p => num _ p.2) hq.weakenSub hA.weakenSub hu.weakenSub (by poly) ?_)
  poly [Poly.rowsOf]

/-! ## The keys -/

variable {p : ParameterSet}

instance : MeasurableSpace (KeyCoins p n q) := ⊤
instance : DiscreteMeasurableSpace (KeyCoins p n q) := ⟨fun _ => trivial⟩
instance : Nonempty (KeyCoins p n q) := ⟨⟨0, Classical.arbitrary _, Classical.arbitrary _⟩⟩

private theorem draws_key : Draws (unif (KeyCoins p n q)) (binomial p.η₁) (binomial p.η₁) (fun key => matrixOf key.A)
    (fun key => polys key.s) fun key => polys key.e := by
  let parts : KeyCoins p n q ≃ _ × _ × _ :=
    ⟨fun key => (key.A, key.secretBits, key.errorBits), fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have : IsProbabilityMeasure (unif (KeyCoins p n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  exact draws_centeredBinomial (hasLaw_unif_equiv parts)

/-- The bit words of the public key. -/
abbrev KeyCoins.instanceWord (key : KeyCoins p n q) : InstanceWord n p.rank p.rank n :=
  (modulusWord n q, matrixWord n key.A, spell n key.t)

namespace KeyCoins

variable (key : KeyCoins p n q) (high : q ≤ 2 ^ n)
include high

omit [NeZero q] in
theorem mat_modulus : key.instanceWord.1.mat 0 0 = q := (fits_of_le NeZero.one_le high).mat_modulusWord

omit [NeZero q] in
theorem matOfRows_instanceWord : matOfRows q key.instanceWord.2.1.mat = matrixOf key.A :=
  congrArg _ (Matrix.ext ((fits_of_le NeZero.one_le high).mat_matrixWord key.A))

theorem mat_t : key.instanceWord.2.2.mat = .of key.t :=
  have q_pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  (fits_of_le NeZero.one_le high).mat_spell fun _ _ => ⟨Int.emod_nonneg _ q_pos.ne', (Int.emod_lt_of_pos _ q_pos).le⟩

/-- The public key spells the samples `t = A s + e`. -/
theorem modQ_t :
    reduceVector q (Negacyclic.ofRows key.instanceWord.2.2.mat) =
      MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e) := by
  have sample : IsModuleSample q key.instanceWord.2.1.mat (.of key.s) (.of key.e) key.instanceWord.2.2.mat := by
    refine fun i => mem_span_iff.2 fun j => ?_
    have product := (fits_of_le NeZero.one_le high).coef_mulVec key.A key.s i j
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, key.mat_t high,
      Negacyclic.coefficients_ofCoefficients,
      Negacyclic.coefficients_ofCoefficients]
    exact product ▸ Int.dvd_emod_sub_self
  exact key.matOfRows_instanceWord high ▸ (isModuleSample_iff ..).1 sample

end KeyCoins

omit [NeZero n] in
/-- If the list contains `(s, e)` and small solutions are unique, the rows of `s` are written after the first row. -/
private theorem sure_keyText {a L : ℕ} {ω : ℝ} {γ₀ ε : ℚ} (num : Numbers p.rank p.rank q ω 1 γ₀ ε)
    (high : q ≤ 2 ^ 2 ^ a) (small : p.η₁ < q) {key : KeyCoins p (2 ^ a) q}
    (room : 2 ^ a * (1 + p.rank * p.rank * 2 ^ a + p.rank * 2 ^ a) ≤ L)
    (contains : (listDecode (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 γ₀ ε).Sure
      filtAns (Contains γ₀ (polys key.s, polys key.e)))
    (one : KEM.OneSmall p.η₁ p.η₁ (matrixOf key.A)) :
    (keyText p.rank p.η₁ γ₀ ε a (2 ^ a) (inputBits L key.instanceWord.words)).Sure filtAns fun l =>
      MatrixInMemory.mat (κ := 2 ^ a) (r := p.rank) (c := 2 ^ a) (word _ (l.drop (64 * 2 ^ a * 2 ^ a))) =
        .of key.s := by
  have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
  have secret : CoefLe p.η₁ (KEM.rows (polys key.s)) := by
    rw [KEM.rows_polys]
    exact fun _ _ => abs_centeredBinomial_le _
  have error : CoefLe p.η₁ (KEM.rows (polys key.e)) := by
    rw [KEM.rows_polys]
    exact fun _ _ => abs_centeredBinomial_le _
  rw [keyText, onInstance_words key.instanceWord room (key.mat_modulus high) num.two_le,
    key.matOfRows_instanceWord high, key.modQ_t high]
  refine (listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
  rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := one _ _ _ _ solves secret error hs he
  have short {x : ℤ} (h : |x| ≤ p.η₁) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
    h.trans_lt (by exact_mod_cast small.trans fits.lt)
  rw [mat_drop_keyBits (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos (fun i j => short (secret i j))
    fun i j => short (error i j)]
  exact congrArg Matrix.of (KEM.rows_polys key.s)

omit [NeZero n] [NeZero q] in
private theorem successProb_eq (P : Prog Empty Empty) (T : ℕ) (key : KeyCoins p n q) :
    (keyRecovery p n q).successProb P.withCoin [n, p.rank] T key =
      outputWeight P [n, p.rank] T key.instanceWord.words fun y => ∀ i j, read n y i j = key.s i j :=
  successProb_winScore P _ T key (win := fun key y => ∀ i j, read n y i j = key.s i j)

omit [NeZero n] [NeZero q] in
/-- The families are not empty: every degree from `16` on has a prime modulus in the range. -/
theorem exists_prime_modulus (hn : 16 ≤ n) : ∃ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime := by
  obtain ⟨q, prime, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (13 * n) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have growth : j < 2 ^ j := Nat.lt_two_pow_self
  exact ⟨q, ⟨low.le, by rw [pow_add]; omega⟩, prime⟩

private theorem exists_keyNumbers (hp : p ∈ parameterSets) :
    ∃ k' ≤ 2 ^ 17, ∃ E, KeyNumbers p.rank p.η₁ 29 k' E 0.86 (keyRadius p.rank).1 (keyRadius p.rank).2 := by
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [⟨_, by norm_num, _, KEM.keyNumbers512⟩, ⟨_, by norm_num, _, KEM.keyNumbers768⟩,
    ⟨_, le_rfl, _, KEM.keyNumbers1024⟩]

/-- Key recovery in quantum time `2^(c lg² n)` for `n ≥ 2^29` and all coins but `2^(-n / 2^17)`, by ONE program, which
executes `keyText`. Nothing is assumed. -/
theorem exists_keyFinder : ∃ᵈ (P : Source) (c : ℕ), ExecutesKeyText P.long.withCoin ∧
    ∀ p ∈ parameterSets, ∀ a ≥ 29, ∀ q ∈ Set.Icc (13 * 2 ^ a) (2 ^ 2 ^ a), q.Prime →
      QuantumProgram.SolvesAllInstancesButFraction P.long.withCoin (keyRecovery p (2 ^ a) q) [2 ^ a, p.rank]
        (2 ^ (c * a ^ 2)) (2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 17)) := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have pos : 1 ≤ 25 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice budgeted.certifies (r₁ := 2) (r₂ := 3) (r₃ := 4) pos
    ((oracular_keyText (k := 2) (η₁ := 3) KEM.keyNumbers512.meets.numbers_sqrt pos).withoutFirstRow pos)
    ((oracular_keyText (k := 3) (η₁ := 2) KEM.keyNumbers768.meets.numbers_sqrt pos).withoutFirstRow pos)
    ((oracular_keyText (k := 4) (η₁ := 2) KEM.keyNumbers1024.meets.numbers_sqrt pos).withoutFirstRow pos)
    (by decide) (by decide) (by decide)
  have runs p (hp : p ∈ parameterSets) : RunsTwice stop P c p.rank ((p.rank + 1) ^ 2)
      (withoutFirstRow (keyText p.rank p.η₁ (keyRadius p.rank).1 (keyRadius p.rank).2)) := by
    simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [first.mono (by decide), second.mono (by decide), third]
  refine ⟨P, c, listsTwice budgeted runs, fun p hp a ha q ⟨low, high⟩ prime => ?_⟩
  obtain ⟨k', rare, E, h⟩ := exists_keyNumbers hp
  have := NeZero.mk prime.ne_zero
  obtain ⟨input, output⟩ := room_le (D := p.rank) (m := p.rank) (R := p.rank) (n := 2 ^ a) (κ := 2 ^ a)
    (le_of_eq_of_le (by ring) ((runs p hp).room a))
  have degree : 2 ^ 29 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have mem : (KEM.kemKey p.rank p.η₁).Member a (0 : ZMod q → ℤ) := KEM.member_kemKey _ _ (by omega) prime low
  have draws := draws_key (p := p) (n := 2 ^ a) (q := q)
  have num := h.meets.numbers prime.two_le
  obtain ⟨-, independent, bounded⟩ := h.meets.rounded mem draws
  have bound := prob_listDecode (isT0_tZero prime.ne_zero) num draws.uniform independent (h.meets.large mem ha)
    (h.meets.smallRate mem)
  have lt : 2 * p.η₁ < q := KEM.two_mul_lt h.meets.listed mem
  refine forAllButFraction_of_pow_le (by exact_mod_cast rare)
    (h.meets.count_le mem ha (log2_le high) draws h.tail (bound.trans ?_) fun key contains one => ?_)
  · rw [bounded]
    gcongr
    · exact le_mul_of_one_le_left (Real.exp_pos _).le one_le_two
    · positivity
  · rw [successProb_eq]
    refine le_trans (by norm_num) ((runs p hp).output budgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    rw [read_eq, sure_keyText num high (by omega) input contains one l out, Matrix.of_apply]

end QL.Minimal.MLKEMLike
