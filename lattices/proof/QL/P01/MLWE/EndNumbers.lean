/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Keys
public import QL.P01.MLWE.Data
import QL.Num.Logs.Basic
import QL.NumberField.Cyclo.Divisors

/-! # From the trusted statements to the terms of Section 12

Tables of residues as matrices over `R_q`, keys as
solutions of small norm, and the numbers `γ₀`, `η`, `n₀`, `M`, `k`. -/

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open Real

variable {D m n : ℕ}

public theorem isModuleSample_iff [NeZero n] (q : ℕ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) (s : Matrix (Fin D) (Fin n) ℤ)
    (e b : Matrix (Fin m) (Fin n) ℤ) : IsModuleSample q A s e b ↔
      IsSolution (matOfRows q A) (reduceVector q (Negacyclic.ofRows b)) (Negacyclic.ofRows s)
      (Negacyclic.ofRows e) := by
  simp only [IsModuleSample, IsSolution, funext_iff, Int.cast_natCast, ← Negacyclic.reduce_eq_reduce_iff, map_add,
    map_sum,
    map_mul]
  rfl

public theorem normW_ofRows_sq [NeZero n] (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) :
    normW 1 (Negacyclic.ofRows s) (Negacyclic.ofRows e) ^ 2 = keyNormSq s e := by
  simp [normW_sq, Fintype.sum_prod_type, coef, weight, keyNormSq]

public theorem isKey_iff_mem_keys (C : ℕ) (q : ℤ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) (b : Matrix (Fin m) (Fin n) ℤ)
    (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) : IsKey C q A b s e ↔ (s, e) ∈ keys C q A b := by
  simp only [IsKey, keys, Set.mem_ofPred_eq]
  norm_cast

/-- A key has norm below the radius. -/
public theorem normW_lt_of_mem_keys [NeZero n] {C : ℚ} {q : ℕ} {γ₀ η ϱ : ℝ} (hk : D + m ≠ 0) (hγ : 0 < γ₀)
    (hC : (γ₀ * exp (η / 3)) ^ (D + m) ≤ C) (hϱ : IsRadius q D m 1 γ₀ η ϱ) {A : Matrix (Fin (m * D)) (Fin n) ℤ}
    {b : Matrix (Fin m) (Fin n) ℤ} {p : Pair D m n} (hp : p ∈ keys C q A b) :
    normW 1 (Negacyclic.ofRows p.1) (Negacyclic.ofRows p.2) < ϱ := by
  set r := normW 1 (Negacyclic.ofRows p.1) (Negacyclic.ofRows p.2)
  have hr : 0 ≤ r := norm_nonneg _
  have h1 : (C * r ^ (D + m)) ^ 2 < ((q : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (D + m), pow_mul, normW_ofRows_sq, ← pow_mul, mul_comm m]
    exact_mod_cast hp.2
  have h2 : (γ₀ * exp (η / 3) * r) ^ (D + m) < lamq D m q 1 ^ (D + m) := by
    rw [lamq_pow hk zero_le_one, one_pow, one_mul, mul_pow]
    exact lt_of_le_of_lt (by gcongr) (lt_of_pow_lt_pow_left₀ 2 (by positivity) h1)
  have h3 := mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ _ (by unfold lamq; positivity) h2) (exp_pos (-η / 3))
  rw [show exp (-η / 3) * (γ₀ * exp (η / 3) * r) = γ₀ * r * exp (-η / 3 + η / 3) by rw [exp_add]; ring,
    show -η / 3 + η / 3 = 0 by ring, exp_zero, mul_one] at h3
  exact lt_of_mul_lt_mul_left (h3.trans_le hϱ.le) hγ.le

/-- The coefficients of a key are below `q` in absolute value: they fit the words that hold `q`. -/
public theorem abs_lt_of_mem_keys {C : ℚ} (hC : 1 ≤ C) {q : ℤ} (hq : 1 ≤ q) {A : Matrix (Fin (m * D)) (Fin n) ℤ}
    {b : Matrix (Fin m) (Fin n) ℤ} {p : Pair D m n} (hp : p ∈ keys C q A b) (hD : 1 ≤ D) :
    (∀ i j, |p.1 i j| < q) ∧ ∀ i j, |p.2 i j| < q := by
  have h0 {l : ℕ} (s : Matrix (Fin l) (Fin n) ℤ) : 0 ≤ ∑ i, normSq (s i) := by positivity
  have h1 {l : ℕ} (s : Matrix (Fin l) (Fin n) ℤ) (i j) : s i j ^ 2 ≤ ∑ i, normSq (s i) :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (s i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => normSq (s i)) (fun i _ => by positivity) (Finset.mem_univ i))
  have hN : 0 ≤ keyNormSq p.1 p.2 := add_nonneg (h0 _) (h0 _)
  have h2 : keyNormSq p.1 p.2 ^ (D + m) < (q ^ 2) ^ (D + m) := by
    have : (keyNormSq p.1 p.2 : ℚ) ^ (D + m) < q ^ (2 * m) :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)) hp.2
    rw [← pow_mul]
    exact lt_of_lt_of_le (by exact_mod_cast this) (pow_le_pow_right₀ hq (by omega))
  have h3 := lt_of_pow_lt_pow_left₀ _ (sq_nonneg q) h2
  rw [keyNormSq] at h3
  exact ⟨fun i j => abs_lt_of_sq_lt_sq (by linarith [h1 p.1 i j, h0 p.2]) (by omega),
    fun i j => abs_lt_of_sq_lt_sq (by linarith [h1 p.2 i j, h0 p.1]) (by omega)⟩

theorem card_matrix_Rq [NeZero n] (q : ℕ) :
    Nat.card (Matrix (Fin m) (Fin D) (NegacyclicMod n q)) = q ^ (m * D * n) := by
  rw [Matrix, Nat.card_fun, Nat.card_fun, Negacyclic.card_mod, ← pow_mul, ← pow_mul]
  simp [mul_comm, mul_left_comm]

/-- Tables of residues are the matrices over `R_q`. -/
public theorem bijective_matOfRows [NeZero n] {q : ℕ} [NeZero q] : Function.Bijective
    fun A : Fin (m * D) → Fin n → Fin q => matOfRows (D := D) q (.of fun i t => ((A i t : ℕ) : ℤ)) := by
  refine Function.Injective.bijective_of_nat_card_le (fun A A' h => ?_) ?_
  · funext i t
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    have := congrArg (fun B => (B i j).coefficients t) h
    simp only [matOfRows, Matrix.of_apply, Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients,
      Int.cast_natCast,
      ZMod.natCast_eq_natCast_iff'] at this
    rwa [Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _), Fin.val_inj] at this
  · rw [card_matrix_Rq]
    simp [← pow_mul, mul_comm]

/-- All tables `A` but a fraction `2^(-n / probK η)` are good … -/
@[expose] public def probK (η : ℚ) : ℕ := ⌈10 / η⌉₊

/-- … if `n ≥ fromN (D + m) η`. -/
@[expose] public def fromN (k : ℕ) (η : ℚ) : ℕ := max (2 ^ 11) (probK η * (k + (probK η).log2 + 6))

public theorem gammaOf_spec {C : ℚ} (hC : 1 < C) {k : ℕ} (hk : k ≠ 0) : 1 < gammaOf C k ∧ 0 < etaOf C k ∧
    etaOf C k ≤ 1 ∧ ((gammaOf C k : ℝ) * exp (etaOf C k / 3)) ^ k ≤ C ∧ (2 ^ k < C → 2 < gammaOf C k) := by
  obtain ⟨hb1, hb, hb2⟩ : 1 ≤ baseOf C k ∧ baseOf C k ^ k < C ∧ (2 ^ k < C → 2 ≤ baseOf C k) := by
    unfold baseOf; split <;> simp [*]
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hη : etaOf C k * (3 * k) = min 1 (C / baseOf C k ^ k - 1) := div_mul_cancel₀ _ (by positivity)
  have h0 : 0 < etaOf C k := div_pos (lt_min one_pos (sub_pos.2 ((one_lt_div (by positivity)).2 hb))) (by positivity)
  have h1 := hη.trans_le (min_le_left ..)
  have h2 := hη.trans_le (min_le_right ..)
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h2
  rw [gammaOf]
  generalize etaOf C k = η, baseOf C k = b at *
  refine ⟨by nlinarith, h0, by nlinarith, ?_, fun h => by nlinarith [hb2 h]⟩
  have h0' : (0 : ℝ) ≤ η * k := by positivity
  have h1' : (η * (3 * k) : ℝ) ≤ 1 := by exact_mod_cast h1
  calc _ ≤ exp (4 / 3 * (η * k)) * b ^ k := by logs [add_one_le_exp (η : ℝ)]
    _ ≤ (η * (3 * k) + 1) * b ^ k := by
        gcongr
        refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    _ ≤ C := by exact_mod_cast h2

public theorem tZero_two_pow_le (a : ℕ) : tZero (2 ^ a) ≤ 7 * a + 20 := by logs [tZero]

/-- (Large modulus) holds for `q ≥ (7 lg n + 20)^(3 (D + m))` and `n ≥ 2¹¹`. -/
public theorem largeModulus_of_pow_le (hD : 1 ≤ D) (hm : 1 ≤ m) {a q : ℕ} (ha : 11 ≤ a)
    (hq : (7 * a + 20) ^ (3 * (D + m)) ≤ q) : LargeModulus (2 ^ a) q D m 1 (tZero (2 ^ a)) := by
  have h2 : 1 / (2 ^ a : ℝ) + 1 / log (2 * 2 ^ a) ≤ 1 / 8 := by
    have : (2 : ℝ) ^ 11 ≤ 2 ^ a := pow_le_pow_right₀ one_le_two ha
    have : (8.3 : ℝ) ≤ log (2 * 2 ^ a) := by logs
    calc _ ≤ 1 / 2 ^ 11 + (1 / 8.3 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have h3 : 1 / 8 + 3 / 8 ≤ (D * m : ℝ) / (D + m) := by logs
  have h1 : (2 * (7 * a + 20) ^ (D + m) : ℝ) ≤ (q : ℝ) ^ (3 / 8 : ℝ) := by logs [16 ≤ 7 * a + 20]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.one_le_pow _ _ (by omega)) hq
  have ht0 : 0 ≤ tZero (2 ^ a) := by unfold tZero; positivity
  rw [LargeModulus, div_one]
  calc _ ≤ 2 * (q : ℝ) ^ (1 / 8 : ℝ) * (7 * a + 20) ^ (D + m) := by
        gcongr
        exacts [(thetaQ_le (by rintro rfl; norm_num at hq1)).trans (by gcongr), tZero_two_pow_le a]
    _ ≤ (q : ℝ) ^ (1 / 8 + 3 / 8 : ℝ) := by logs
    _ ≤ _ := by gcongr

/-- A share `bad ≤ 2^(-n/k) all` in natural numbers. -/
theorem count_of_share {k bad all : ℕ} (hk : 0 < k) (hb : (bad : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / k) * all) :
    2 ^ n * bad ^ k ≤ all ^ k := by
  have := pow_le_pow_left₀ (by positivity) hb k
  rw [mul_pow, ← rpow_mul_natCast two_pos.le, div_mul_cancel₀ _ (by positivity), rpow_neg two_pos.le, rpow_natCast,
    le_inv_mul_iff₀ (by positivity)] at this
  exact_mod_cast this

/-- From a probability to a count. -/
public theorem count_le_of_prob {α : Type} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] {p : α → Prop}
    {k : ℕ} (hk : 1 ≤ k) (h : (unif α).real {x | p x} ≤ 2 ^ (-(n : ℝ) / k)) :
    2 ^ n * Nat.card {x // p x} ^ k ≤ Nat.card α ^ k := by
  obtain hα | hα := isEmpty_or_nonempty α
  · simp [show k ≠ 0 by omega]
  rw [unif_real, div_le_iff₀ (mod_cast Nat.card_pos)] at h
  exact count_of_share hk h

public theorem log_two_mul_le_of_log2 {q : ℕ} (hq : 2 ≤ q) (h : q.log2 ≤ n) : log (2 * q) ≤ (n + 2 : ℕ) * log 2 := by
  logs

/-- The bound of Proposition 12.7 as the count of the trusted statements. -/
public theorem count_le {η : ℚ} (hη : 0 < η) {a q : ℕ} [NeZero q] (ha : fromN (D + m) η ≤ 2 ^ a) (hq : 2 ≤ q)
    (hL : q.log2 ≤ 2 ^ a) {bad : Set (Matrix (Fin m) (Fin D) (NegacyclicMod (2 ^ a) q))}
    (hbad : (unif _).real bad ≤ 12 * (3 / 2) ^ (D + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)))
    (p : (Fin (m * D) → Fin (2 ^ a) → Fin q) → Prop)
    (hp : ∀ A, p A → matOfRows q (.of fun i t => ((A i t : ℕ) : ℤ)) ∈ bad) :
    2 ^ 2 ^ a * Nat.card {A // p A} ^ probK η ≤ (q ^ (m * D * 2 ^ a)) ^ probK η := by
  have hk : 0 < probK η := Nat.ceil_pos.2 (by positivity)
  refine count_of_share hk ?_
  have hcard : Nat.card {A // p A} ≤ Nat.card bad := Nat.card_le_card_of_injective (fun A => ⟨_, hp A.1 A.2⟩)
    fun A A' h => Subtype.ext (bijective_matOfRows.1 (congrArg Subtype.val h))
  rw [unif_real, card_matrix_Rq, div_le_iff₀ (by positivity)] at hbad
  refine (Nat.cast_le.2 hcard).trans (hbad.trans ?_)
  gcongr
  have hlog := log_two_mul_le_of_log2 hq hL
  have hk' : (10 : ℝ) ≤ probK η * η := by exact_mod_cast (div_le_iff₀ hη).1 (Nat.le_ceil (10 / η))
  obtain ⟨hn, hX⟩ := max_le_iff.1 ha
  have h1 : 32 * (3 / 2) ^ (D + m) * (probK η : ℝ) ≤ exp (D + m + (probK η).log2 + 6 : ℕ) := by
    have : (probK η : ℝ) ≤ 2 ^ ((probK η).log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
    calc _ ≤ 2 ^ 5 * 2 ^ (D + m) * (2 : ℝ) ^ ((probK η).log2 + 1) := by gcongr <;> norm_num
      _ = 2 ^ (D + m + (probK η).log2 + 6) := by ring
      _ ≤ _ := by
        rw [← exp_one_pow]
        gcongr
        linarith [add_one_le_exp 1]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul] at hX
  replace hn : (2048 : ℝ) ≤ (2 ^ a : ℕ) := by exact_mod_cast hn
  replace hk : (0 : ℝ) < probK η := by exact_mod_cast hk
  rw [Nat.cast_add, Nat.cast_ofNat] at hlog
  generalize ((2 ^ a : ℕ) : ℝ) = N, (probK η : ℝ) = k, ((D + m + (probK η).log2 + 6 : ℕ) : ℝ) = X, (η : ℝ) = η at *
  have hN : 10 * N ≤ k * (η * N) := by nlinarith
  have h2 : 12 * log (2 * q) ≤ 32 * k * exp (3 / 100 * (η * N)) := by
    nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_left (add_one_le_exp (3 / 100 * (η * N))) hk.le]
  calc _ ≤ 32 * (3 / 2) ^ (D + m) * k * exp (3 / 100 * (η * N)) * exp (-(η / 5) * N) := by
        gcongr ?_ * _
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 / 2) ^ (D + m))]
    _ ≤ exp X * exp (3 / 100 * (η * N)) * exp (-(η / 5) * N) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, rpow_def_of_pos two_pos, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hk]
      nlinarith [log_two_lt_d9]

end QL.MLWE
