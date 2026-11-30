/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Main.ModuleLWE
import QL.P01.Main.Dictionary
public import QL.P01.Main.Returns
import QL.Num.Logs.Basic
import QL.P01.MLWE.Lattice
import QL.P01.MLWE.Rates
import QL.P01.MLWE.Poly
public import QL.P01.Zero.Told
import QL.P01.MLWE.Words

/-! # Theorem 9.1 on the trusted machine: the program on tables of words, then the program on strings -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open Machine hiding rowsOf

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

/-- The numbers that the program is told: `n = 2^a`, `κ` and `D, m ≥ 1`. -/
private structure Told : Type where
  (a κ D m : ℕ)
  one_le_D : 1 ≤ D
  one_le_m : 1 ≤ m

private abbrev searchCtx : Ctx := toldAll (ι := Told) true 1 4 (2 * 13) (2 ^ ·.a) (·.κ) (·.D) (·.m)

private theorem oracular_search : Oracular searchCtx (2 ^ ·.1.a) (fun p => p.1.D + p.1.m + 1)
    (fun p => 1 + (2 ^ p.1.a).log2) fun p => search p.1.a p.1.κ p.1.D p.1.m p.2 := by
  have hn : PolyU searchCtx (2 ^ ·.1.a) := toldAll_n le_rfl (by decide)
  have hκ : PolyU searchCtx (·.1.κ) := toldAll_κ le_rfl (by decide)
  have hD : PolyU searchCtx (·.1.D) := toldAll_D le_rfl (by decide)
  have hm : PolyU searchCtx (·.1.m) := toldAll_m le_rfl (by decide)
  refine oracular_onInstance hn hκ hD hm toldAll_bits fun two_le hq hA hu => Oracular.map ?_
    (by poly [Poly.rowsOf])
  exact oracular_searchText hn.weakenSub hq hD.weakenSub hm.weakenSub hA hu (·.1.1.one_le_D) (·.1.1.one_le_m) two_le

/-- The time is `2^(C (k² lg n + k⁴)²) β^C` for `k = D + m`. -/
private theorem time_le {a κ D m : ℕ} (T e : ℕ) (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hm : 1 ≤ m) :
    2 ^ T * (levelAll true 1 2 13 (2 ^ a) κ D m + 2) ^ e ≤
      2 ^ (max (2 * 13 * e) (T + 14 * e) * ((D + m) ^ 2 * a + (D + m) ^ 4) ^ 2) *
        instanceBits κ D m (2 ^ a) ^ max (2 * 13 * e) (T + 14 * e) := by
  have bits : 2 ^ a + κ + D + m + 2 ≤ instanceBits κ D m (2 ^ a) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := a))
    obtain ⟨κ, rfl⟩ := Nat.exists_eq_add_of_le' hκ
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hD
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [hn, instanceBits, matrixBits, Crypto.wordBits]
    ring_nf
    omega
  exact levelAll_pow_le T e bits le_rfl

/-- From the rank `k_* = k + 1` to `k`: `(3/2)⁸ < 26`. -/
private theorem succ_exponent_le {k : ℕ} (a : ℕ) (hk : 2 ≤ k) :
    ((k + 1) ^ 2 * a + (k + 1) ^ 4) ^ 2 ≤ 2 * 13 * (k ^ 2 * a + k ^ 4) ^ 2 := by
  have ratio : 16 * ((k + 1) ^ 2 * a + (k + 1) ^ 4) ≤ 81 * (k ^ 2 * a + k ^ 4) := by
    have real := succ_rank_le (k := k) (mod_cast hk) a.cast_nonneg
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  have squares := Nat.pow_le_pow_left ratio 2
  rw [mul_pow, mul_pow] at squares
  omega

/-- Proof of Theorem 9.1, first item: the time has the form `2^(C log² m_*) β^C` of Theorem C (a) for `k_* = k + 1`, and
`log m_* ≤ C (k² log 2n + k⁴) ≤ C (k² log n + k⁴)`. -/
private theorem time_le_log {k : ℕ} (a C : ℕ) {β : ℕ} (hk : 2 ≤ k) (hβ : 1 ≤ β) :
    (2 ^ (C * (k ^ 2 * a + k ^ 4) ^ 2) * β ^ C : ℕ) ≤
      (2 : ℝ) ^ ((225 * C : ℕ) * (k ^ 2 * Real.log (2 ^ a : ℕ) + k ^ 4) ^ 2) * β ^ (225 * C) := by
  have clock : (k : ℝ) ^ 2 * a + k ^ 4 ≤ 1.45 * Real.log (ModuleLattices.samplingRank 1 (2 ^ a) (k + 1)) := by
    have larger : k ^ 2 * a + k ^ 4 ≤ 1 * ((k + 1) ^ 2 * (a + 1) + (k + 1) ^ 4) := by
      rw [one_mul]
      gcongr <;> omega
    rw [ModuleLattices.mStar_two_pow, Nat.cast_pow, Real.log_pow]
    refine le_trans (mod_cast larger) ((le_mul_of_one_le_right (by positivity) ?_).trans_eq (mul_left_comm ..))
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
  have star := log_mStar_succ_le 1 (Nat.one_le_two_pow (n := a)) hk
  rw [Nat.cast_one, mul_one] at star
  have exponent : (k : ℝ) ^ 2 * a + k ^ 4 ≤ 15 * (k ^ 2 * Real.log (2 ^ a : ℕ) + k ^ 4) := by
    linarith [show 0 ≤ (k : ℝ) ^ 2 * Real.log (2 ^ a : ℕ) + k ^ 4 by positivity]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  gcongr
  · norm_num
  · push_cast at exponent ⊢
    calc _ ≤ C * (15 * (k ^ 2 * Real.log (2 ^ a) + k ^ 4)) ^ 2 := by gcongr
      _ = _ := by ring
  · exact_mod_cast hβ
  · omega

variable (stop) in
/-- Told `n = 2^a`, `κ`, `D` and `m`, the program of `P` carries out `search` within `N` steps and `N` further qubits,
the queries being answered by `stop`. -/
structure Searches (P : Source) (N : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ) : Prop where
  fast : ∀ a κ D m : ℕ, 1 ≤ κ → 1 ≤ D → 1 ≤ m → N (2 ^ a) κ D m ≤
    (2 : ℝ) ^ (C * ((D + m) ^ 2 * Real.log (2 ^ a : ℕ) + (D + m) ^ 4) ^ 2) * instanceBits κ D m (2 ^ a) ^ C
  pos : ∀ n κ D m, 1 ≤ N n κ D m
  room : ∀ n κ D m, (n + κ + D + m + 2) ^ 4 ≤ P.words [n, κ, D, m]
  consults : ∀ a κ D m, 1 ≤ D → 1 ≤ m →
    Consults stop P [2 ^ a, κ, D, m] (N (2 ^ a) κ D m) (1 + a) (search a κ D m)

private theorem exists_searches (hs : Certifies stop) : ∃ᵈ (P : Source) (N) (C), Searches stop P N C := by
  have budget : Room searchCtx (2 ^ ·.1.a) fun p => p.1.D + p.1.m + 1 :=
    .of_two_pow ((toldAll_pow le_rfl).of_le fun p => by
      have two_le : 2 ≤ p.1.D + p.1.m := add_le_add p.1.one_le_D p.1.one_le_m
      rw [wideExp, max_eq_left (le_add_right two_le)]
      exact Nat.pow_le_pow_right two_pos (succ_exponent_le _ two_le))
  have asking := oracular_search.asking
  obtain ⟨P, N, T, d, bounds, conducts⟩ :=
    exists_conducts_four (prompt_answered (oracular_search.prompt_queried hs budget))
  refine ⟨P, N, 225 * max (2 * 13 * d) (T + 14 * d), fun a κ D m hκ hD hm => ?_, bounds.pos, bounds.room,
    fun a κ D m hD hm => ⟨fun x => ?_, ?_⟩⟩
  · have bits : 1 ≤ instanceBits κ D m (2 ^ a) := by
      simp only [instanceBits, matrixBits, Crypto.wordBits]
      omega
    simpa only [Nat.cast_add] using (Nat.cast_le.2 ((bounds.fast ..).trans (time_le T d hκ hD hm))).trans
      (time_le_log a _ (add_le_add hD hm) bits)
  · simpa only [Nat.log2_two_pow] using asking (⟨a, κ, D, m, hD, hm⟩, x)
  · simpa only [Nat.log2_two_pow] using conducts ⟨a, κ, D, m, hD, hm⟩

/-- The program reads the words of the input and has room for a key. -/
private theorem Searches.room_le {P N C} (h : Searches stop P N C) (n κ D m : ℕ) :
    κ * (1 + m * D * n + m * n) ≤ P.words [n, κ, D, m] ∧ matrixBits κ (1 + (D + m)) n ≤ 64 * P.words [n, κ, D, m] := by
  refine ⟨le_trans ?_ (h.room ..), (Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left 64 (le_trans ?_ (h.room ..)))⟩
  all_goals
    ring_nf
    omega

variable {a κ D m L q : ℕ}

/-- The coefficients of a pair of norm at most the radius are below `q`. -/
private theorem abs_coef_lt {n : ℕ} [NeZero n] {γ₀ η ϱ : ℝ} (h : IsRadius q D m 1 γ₀ η ϱ) (hq : 1 ≤ q) (hγ : 1 < γ₀)
    (hη : 0 ≤ η) {p : Sol n D m} (hp : normW 1 p.1 p.2 ≤ ϱ) (i) : |coef p.1 p.2 i| < q := by
  have radius_pos : 0 < ϱ := h.pos (by omega) one_pos (one_pos.trans hγ)
  have lam_pos : 0 < lamq D m q 1 := lamq_pos (by omega) one_pos
  have weight_eq (j) : weight D m 1 j = 1 := by cases j <;> rfl
  have sq_le : (coef p.1 p.2 i : ℝ) ^ 2 ≤ normW 1 p.1 p.2 ^ 2 := by
    simp only [normW_sq, weight_eq, one_mul]
    exact Finset.single_le_sum (f := fun j => (coef p.1 p.2 j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_natCast]
  calc |(coef p.1 p.2 i : ℝ)| ≤ normW 1 p.1 p.2 := abs_le_of_sq_le_sq sq_le (norm_nonneg _)
    _ ≤ ϱ := hp
    _ < γ₀ * ϱ := lt_mul_of_one_lt_left radius_pos hγ
    _ ≤ Real.exp (-η / 4) * lamq D m q 1 := h.ge
    _ ≤ lamq D m q 1 := mul_le_of_le_one_left lam_pos.le (Real.exp_le_one_iff.2 (by linarith))
    _ ≤ q := by
      rw [lamq, Real.one_rpow, one_mul]
      exact Real.rpow_le_self_of_one_le (mod_cast hq) (div_le_one_of_le₀ (by simp) (by positivity))

/-- The algorithm never writes the zero word, and it writes `p` if `searchText` returns `p`. -/
private theorem sure_search (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hm : 1 ≤ m) (x : InstanceWord κ D m (2 ^ a))
    (hL : κ * (1 + m * D * 2 ^ a + m * 2 ^ a) ≤ L) (hx : x.1.mat 0 0 = q) (hq : 2 ≤ q) :
    (search a κ D m (Machine.inputBits L x.words)).Sure filtAns fun l =>
      word (matrixBits κ (1 + (D + m)) (2 ^ a)) l ≠ 0 ∧ ∀ p, (searchText (matOfRows (D := D) q x.2.1.mat)
        (reduceVector q (Negacyclic.ofRows x.2.2.mat))).Sure filtAns (· = p) →
          IsKeyWord (κ := κ) (word _ l) (rowsOf p).1 (rowsOf p).2 := by
  have : NeZero q := ⟨by omega⟩
  have numbers := numbers_search hD hm hq
  rw [search, onInstance_words x hL hx hq]
  rintro _ ⟨p, out, rfl⟩
  have short : normW 1 p.1 p.2 ≤ √(radiusSq q D m 1 (21 / 10) (1 / 2)) := by
    obtain rfl | ⟨-, short⟩ := searchText_sure hD hm hq _ _ p out
    · simp [normW, point, Sum.elim_zero_zero]
    · exact short
  have fits (i) : |coef p.1 p.2 i| < 2 ^ (64 * κ - 1) :=
    (abs_coef_lt numbers.isRadius (by omega) numbers.one_lt_cast (by norm_num) short i).trans (hx ▸ mat_lt x.1 0 0)
  have key : IsKeyWord (κ := κ) (word _ (keyBits κ (rowsOf p))) (rowsOf p).1 (rowsOf p).2 :=
    isKeyWord_keyBits hκ (fun i j => fits (.inl i, j)) fun i j => fits (.inr i, j)
  refine ⟨fun zero => ?_, fun p' only => only p out ▸ key⟩
  have first_entry := congrFun₂ ((show word _ _ = _ from zero) ▸ key) (Fin.castAdd _ 0) 0
  simp [MatrixInMemory.mat, Crypto.blocks] at first_entry

open MeasureTheory

/-- The probability of Theorem 9.1, for the algorithm with a filtration oracle; for any `t₀` with (12.2) (Remark 9.2,
third item). -/
private theorem prob_search {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ B : ℝ}
    {A s e} {b : Ω → ModuleLattices.Rows m (2 ^ a)} (h : IsNormalForm μ q σ B A s e)
    (sample : ∀ ω, IsModuleSample q (ModuleLattices.lift (A ω)) (s ω) (e ω) (b ω))
    (hD : 1 ≤ D) (hm : 1 ≤ m) (hσ : 0 ≤ σ) (hB : 1 ≤ B) :
    μ.real {ω | ¬(searchText (matOfRows (D := D) q (ModuleLattices.lift (A ω)))
      (reduceVector q (Negacyclic.ofRows (b ω)))).Sure filtAns
      (· = (Negacyclic.ofRows (s ω), Negacyclic.ofRows (e ω)))} ≤
      13 * (3 / 2) ^ (D + m) * Real.log (2 * q) * Real.exp (-(2 ^ a : ℕ) / (10 * B ^ 4)) := by
  have : NeZero q := ⟨h.prime.ne_zero⟩
  have vector (ω) := ModuleLattices.modQ_eq_sample (sample ω)
  have integrable (p) : Integrable (fun ω => (allCoeffs (s ω) (e ω) p : ℝ) ^ 2) μ := by
    have measurable := (measurable_from_top (f := fun z : ℤ => (z : ℝ) ^ 2)).comp_aemeasurable (h.measurable p)
    refine .of_bound measurable.aestronglyMeasurable ((B * σ) ^ 2) ?_
    filter_upwards [h.bounded p] with ω bounded
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) bounded 2
  obtain ⟨t₀, number, large⟩ := h.large
  have isT0 : IsT0 a q t₀ := by
    obtain rfl | ⟨_, degree, isT0⟩ := number
    exacts [isT0_tZero h.prime.ne_zero, Nat.pow_right_injective le_rfl degree ▸ isT0]
  simp only [vector]
  refine prob_searchText isT0 hD hm hσ hB h.prime large h.small
    (ModuleLattices.hasLaw_matOfRows h.uniform) ?_ ?_ (fun p => ?_) ?_ <;> simp only [ModuleLattices.coef_ofRows_pair]
  exacts [h.measurable, h.independent, ⟨integrable p, h.moment p⟩, h.bounded]

/-- Theorem 9.1 on tables, of a program that carries out `search`. -/
private theorem Searches.searchMLWE {P N C} (hP : Searches stop P N C) (hs : Certifies stop) :
    SearchMLWE P.long N C where
  halts a κ D m T _ hD hm :=
    (hP.consults a κ D m hD hm).halts
  fast := hP.fast
  answers a κ D m T hκ hD hm hT x hq := by
    obtain ⟨input, output⟩ := hP.room_le (2 ^ a) κ D m
    obtain ⟨q, modulus⟩ := Int.eq_ofNat_of_zero_le (zero_le_two.trans hq)
    exact ((hP.consults a κ D m hD hm).finds hT hs output
      ((sure_search hκ hD hm x input modulus (by omega)).mono fun _ => And.left)).succeeds
  correct a κ D m T hκ hD hm hT Ω _ μ _ q σ B hσ hB x A s e h := by
    obtain ⟨input, output⟩ := hP.room_le (2 ^ a) κ D m
    have matrix (ω) : (x ω).2.1.mat = ModuleLattices.lift (A ω) := Matrix.ext (h.spells ω).2.1
    refine le_trans (measureReal_mono ?_)
      (prob_search h.toIsNormalForm (fun ω => matrix ω ▸ (h.spells ω).2.2) hD hm hσ hB)
    rintro ω ⟨r, hr, occurs, ne_zero, wrong⟩ only
    obtain ⟨l, out, written⟩ := ((hP.consults a κ D m hD hm).out hT hs output r hr occurs).resolve_left ne_zero
    have key := (sure_search hκ hD hm (x ω) input (h.spells ω).1 h.prime.two_le l out).2 _ (matrix ω ▸ only)
    rw [rowsOf_ofRows (s ω, e ω), ← written] at key
    exact wrong key

/-- Theorem 9.1 on tables, of a program that carries out the paper's algorithm. -/
theorem exists_searchMLWE (hs : Certifies stop) :
    ∃ᵈ (P : Source) (N) (C), SearchMLWE P.long N C ∧ Searches stop P N C :=
  have ⟨P, N, C, h⟩ := exists_searches hs
  ⟨P, N, C, h.searchMLWE hs, h⟩

/-! ## The input as a string -/

/-- An input `(n, D, m, q, A, b)` with `n = 2^a`. -/
structure Instance : Type where
  (a D m q : ℕ)
  A : ModuleLattices.Rows (m * D) (2 ^ a)
  b : ModuleLattices.Rows m (2 ^ a)
  one_le_D : 1 ≤ D
  one_le_m : 1 ≤ m
  two_le : 2 ≤ q

/-- The algorithm of Theorem 9.1; it asks at most `1 + lg n` queries, in ranks at most `k_* = k + 1`. -/
@[expose, reducible] noncomputable def searchProblem :
    FiltProblem (fun x : Instance => type_of% (2 ^ x.a, x.D, x.m, x.q, x.A, x.b)) fun x => Pair x.D x.m (2 ^ x.a) where
  n x := 2 ^ x.a
  k x := x.D + x.m + 1
  queries x := 1 + x.a
  ρ _ := 1
  data x := (2 ^ x.a, x.D, x.m, x.q, x.A, x.b)
  text x := (searchText (matOfRows x.q x.A) (reduceVector x.q (Negacyclic.ofRows x.b))).bind fun p => .pure (rowsOf p)
  key x := enc (2 ^ x.a, x.D + x.m + 1)

/-- The degree and the ranks are at most the size of the matrix. -/
private theorem un_sizes {Γ : Ctx} {x : Γ.ι → Instance} (h : Poly Γ fun i => searchProblem.data (x i)) :
    PolyU Γ (fun i => 2 ^ (x i).a) ∧ PolyU Γ (fun i => (x i).D) ∧ PolyU Γ fun i => (x i).m := by
  have matrix : Poly Γ fun i => (x i).A := h.snd.snd.snd.snd.fst
  have rows : PolyU Γ fun i => (x i).m * (x i).D := by poly
  have row : Poly Γ fun i => (x i).A ⟨0, Nat.mul_pos (x i).one_le_m (x i).one_le_D⟩ := by poly
  exact ⟨by poly, .of_le h.snd.fst rows fun i => Nat.le_mul_of_pos_left _ (x i).one_le_m,
    .of_le h.snd.snd.fst rows fun i => Nat.le_mul_of_pos_right _ (x i).one_le_D⟩

private theorem feasible_searchProblem : searchProblem.Feasible := by
  have input : Poly (roomy searchProblem.ρ searchProblem.data) searchProblem.data := poly_roomy
  have given : Poly (.given searchProblem.data) searchProblem.data := .given
  obtain ⟨hn, hD, hm⟩ := un_sizes input
  have hq := input.snd.snd.snd.fst
  have oracular := oracular_searchText hn hq hD hm (.matOfRows hq hD hm input.snd.snd.snd.snd.fst)
    (.modQ hq input.snd.snd.snd.snd.snd.cyc_ofRows) (·.one_le_D) (·.one_le_m) (·.two_le)
  simp only [Nat.log2_two_pow] at oracular
  exact
    { oracular := oracular.map (by poly [Poly.rowsOf])
      n_pos _ := Nat.one_le_two_pow
      two_le x := Nat.succ_le_succ (le_add_right x.one_le_D)
      room_pos _ := le_rfl
      room_le _ := Nat.one_le_two_pow
      room_le_rpow _ := Nat.cast_one.trans_le (Real.one_le_rpow one_le_two (sq_nonneg _))
      degree := given.fst
      rank := ⟨_, (given.snd.fst.nat_add given.snd.snd.fst).nat_succ,
        fun _ => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by norm_num)⟩, .of_enc id⟩ }

/-- Proof of Theorem 9.1: `log m_* ≤ C (k² log n + k⁴)` for `k_* = k + 1`, so the bound of Theorem C (a) has the
asserted form. -/
theorem steps_le_searchSteps (C : ℕ) {n k κ : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hκ : 1 ≤ κ) :
    ModuleLattices.steps C n (k + 1) κ ≤ ModuleLattices.searchSteps (103 * C ^ 3) n k κ := by
  have star := log_mStar_succ_le C hn hk
  have exponent :
      C * Real.log (ModuleLattices.samplingRank C n (k + 1)) ^ 2 ≤
        (103 * C ^ 3 : ℕ) * (k ^ 2 * Real.log n + k ^ 4) ^ 2 :=
    calc _ ≤ C * (81 / 8 * C * (k ^ 2 * Real.log n + k ^ 4)) ^ 2 := by gcongr
      _ = (81 / 8) ^ 2 * C ^ 3 * (k ^ 2 * Real.log n + k ^ 4) ^ 2 := by ring
      _ ≤ _ := by
        push_cast
        gcongr
        norm_num
  have words : (1 : ℝ) ≤ 64 * κ := mod_cast (by omega)
  rw [ModuleLattices.steps, ModuleLattices.searchSteps]
  gcongr
  · norm_num
  · nlinarith [Nat.le_self_pow three_ne_zero C]

/-- Theorem 9.1 on the machine: the algorithm of Corollary 9.11 for `searchText`. -/
theorem exists_normalForm (hs : Certifies stop) : ∃ᵈ (P : Long.Source) (C : ℕ),
    ModuleLattices.SolvesNormalForm P.prog C ∧ searchProblem.ReadBy stop (fun _ => some) P := by
  obtain ⟨P, C, reads, solves⟩ := feasible_searchProblem.exists_readBy hs (f := fun _ => some) (.some .var)
  have within (x : Instance) {κ} (hκ : 1 ≤ κ) {good} (sure : (searchProblem.text x).Sure filtAns good) :
      SolvesWithin P.prog κ (searchProblem.data x)
        (ModuleLattices.searchSteps (103 * stepsConst C ^ 3) (2 ^ x.a) (x.D + x.m) κ) good :=
    (solves x κ good (sure.mono fun _ h => ⟨_, rfl, h⟩)).mono
      ((ModuleLattices.budgetTime_le_steps Nat.one_le_two_pow hκ le_rfl).trans
        (steps_le_searchSteps _ Nat.one_le_two_pow (add_le_add x.one_le_D x.one_le_m) hκ)) fun _ => id
  refine ⟨P, 103 * stepsConst C ^ 3, ⟨fun a D m q A b κ hD hm hq hκ => ?_,
    fun a D m q hD hm Ω _ μ _ σ B hσ hB A s e b h sample => ?_⟩, reads⟩
  · exact within ⟨a, D, m, q, A, b, hD, hm, hq⟩ hκ fun _ _ => trivial
  · refine le_trans (measureReal_mono fun ω => mt fun only κ hκ => ?_) (prob_search h sample hD hm hσ hB)
    exact within ⟨a, D, m, q, _, b ω, hD, hm, h.prime.two_le⟩ hκ
      (only.bind fun _ same => .pure (same ▸ rowsOf_ofRows (s ω, e ω)))

end QL.MLWE
