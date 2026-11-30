/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.PartOne
import QL.Crypto.Lwe.Gadget
public import QL.Quantum.Texts.Gates.Kit
import QL.P03.PartOne.Bridge
import QL.Quantum.Built.Tables
import QL.Gauss.Int.Floor
import QL.P03.PartOne.Checks
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
import QL.Prob.Tail.Hoeffding
import Mathlib.NumberTheory.Bertrand

/-! # Paper 3: the hypotheses of Theorem A, Corollaries 5.2, 12.1 and Remarks 12.2, 12.3 can be satisfied -/

public section

namespace QL.P03

open QL.Common Matrix Real Filter

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G]

section
variable {α : Type} {a : ℕ} {bits : α → List Bool}

/-- Every set of inputs is accepted by a test. -/
theorem exists_tests_mem (inj : bits.Injective) (len : ∀ x, (bits x).length = a) (F : α → Bool) :
    ∃ D : QuantumCircuit G, IsTest D a ∧ Tests D bits fun x => .pure (F x) := by
  classical
  obtain ⟨w, steps, wf, -, law⟩ :=
    Gates.Tabular.exists_law (G := G) (a := a) (o := 1) fun y _ => decide (∃ x, bits x = .ofFn y ∧ F x)
  refine ⟨_, ⟨wf, rfl, rfl⟩, fun x => .trans ?_ (QuantumCircuit.law_real wf ..)⟩
  have read : List.ofFn (fun i : Fin a => (bits x).getD i false) = bits x := ofFn_padTo_of_length (len x)
  rw [law]
  cases h : F x <;> simp [PMF.real, funext_iff, read, inj.eq_iff, h, -List.getD_eq_getElem?_getD]

variable (inj : bits.Injective) (len : ∀ x, (bits x).length = a) {μ ν : PMF α} {δ : ℝ}
include inj len

/-- A circuit attains the statistical distance. -/
private theorem exists_test_le_tv (h : δ ≤ μ.totalVariation ν) :
    ∃ D : QuantumCircuit G, IsTest D a ∧ ∃ acc, Tests D bits acc ∧ δ ≤ Cryptography.testAdvantage acc μ ν := by
  obtain ⟨D, hD, tests⟩ := exists_tests_mem G inj len fun x => decide (ν.real x ≤ μ.real x)
  have accept (κ : PMF α) : Cryptography.acceptProbability (κ.bind fun x => .pure (decide (ν.real x ≤ μ.real x))) =
      κ.prob {x | ν.real x ≤ μ.real x} := (PMF.pr_map ..).trans (congrArg _ (Set.ext fun y => by simp))
  refine ⟨D, hD, _, tests, h.trans ?_⟩
  rw [Cryptography.testAdvantage, Cryptography.signedAdvantage, accept, accept, PMF.tv_eq_pr_sub]
  exact le_abs_self _

/-- A circuit does as well as any test. -/
theorem exists_test_le_gap {acc : α → PMF Bool} (h : δ ≤ Cryptography.testAdvantage acc μ ν) :
    ∃ D : QuantumCircuit G, IsTest D a ∧ ∃ acc, Tests D bits acc ∧ δ ≤ Cryptography.testAdvantage acc μ ν :=
  exists_test_le_tv G inj len (h.trans (Cryptography.adv_le_tv ..))

end

variable {n m q g N t : ℕ}

private theorem modBits_injective [NeZero N] : (modBits : (Fin n → ZMod N) → _).Injective :=
  List.ofFn_injective.comp (vecBits_injective (Nat.le_pow_clog one_lt_two N))

/-- The secret `s` explains the key with the errors `e`, of size at most `t`. -/
private def Explains (t : ℕ) (k : Keys n m q 1) (s : Fin n → ZMod q) (e : Fin m → ℤ) : Prop :=
  ∀ i, |e i| ≤ t ∧ ZMod.castHom (Nat.dvd_mul_left q 1) (ZMod q) (k.2 i) = (s ᵥ* k.1) i + e i

/-- A secret and errors that explain the key, if there are any. -/
private noncomputable def explanation (t : ℕ) (k : Keys n m q 1) : (Fin n → ZMod q) × (Fin m → ℤ) :=
  Classical.epsilon fun p => Explains t k p.1 p.2

/-- The number `z` is within `q/8` of the mean of `⟨e, 𝐫⟩`. -/
private def Typical (q : ℕ) (e : Fin m → ℤ) (z : ℤ) : Prop := |z - ∑ i, (e i : ℝ) / 2| < q / 8

/-- The key is explained, and this secret decrypts the ciphertext to `0`. -/
private def Zeros (n m q t : ℕ) : Set (Views n m q) := {v | let p := explanation t v.1
  Explains t v.1 p.1 p.2 ∧ ∃ z, Typical q p.2 z ∧ ZMod.castHom (Nat.dvd_mul_left q 1) (ZMod q) v.2.2 = p.1 ⬝ᵥ v.2.1 + z}

private theorem Explains.decrypt {k : Keys n m q 1} {s e} (h : Explains t k s e) (μ : Bool) (r : Fin m → Bool) :
    ZMod.castHom (Nat.dvd_mul_left q 1) (ZMod q) (viewOf μ r k).2.2 =
      s ⬝ᵥ (viewOf μ r k).2.1 + (∑ i, e i * (r i).toNat + (μ.toNat * (q / 2) : ℕ) : ℤ) := by
  simp only [viewOf, dotProduct_mulVec]
  simp only [dotProduct, map_add, map_sum, map_mul, map_natCast, (h _).2, add_mul, Finset.sum_add_distrib]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, add_assoc]

/-- Hoeffding's inequality for `⟨e, 𝐫⟩`. -/
private theorem pr_not_typical {e : Fin m → ℤ} (he : ∀ i, |e i| ≤ t) (h : 0 < m * t ∧ 512 * m * t ^ 2 ≤ q ^ 2) :
    (uniformLaw (Fin m → Bool)).prob {r | ¬Typical q e (∑ i, e i * (r i).toNat)} ≤ 1 / 16 := by
  have bounded (i) (b : Bool) : (e i * b.toNat : ℝ) ∈ Set.Icc (-t : ℝ) t := by
    cases b
    · simp
    · simpa using abs_le.1 (mod_cast he i : |(e i : ℝ)| ≤ t)
  have mean (i) : (uniformLaw Bool).expectation (fun b => (e i * b.toNat : ℝ)) = e i / 2 := by
    simp [PMF.ex_fintype, PMF.real, div_eq_inv_mul]
  have hoeffding := PMF.pr_pi_le_abs_sum (fun _ : Fin m => uniformLaw Bool) bounded (t := q / 8) (by positivity)
  simp only [mean, Finset.sum_sub_distrib, PMF.pi_uniform] at hoeffding
  obtain ⟨pos, le⟩ := h
  have exponent : 4 ≤ 2 * (q / 8 : ℝ) ^ 2 / ∑ _ : Fin m, (t - -t : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_neg_eq_add, ← two_mul]
    logs [Nat.pos_of_mul_pos_right pos, Nat.pos_of_mul_pos_left pos]
  calc _ ≤ _ := PMF.pr_mono _ fun r far => by simpa [Typical] using far
    _ ≤ _ := hoeffding
    _ ≤ 2 * exp (-4) := by rw [neg_mul, neg_div]; gcongr
    _ ≤ 1 / 16 := by logs

private theorem pr_zeros_true (hq : 2 ≤ q) (h : 0 < m * t ∧ 512 * m * t ^ 2 ≤ q ^ 2) (ν : PMF (Keys n m q 1)) :
    (ν.bind (encrypt true)).prob (Zeros n m q t) ≤ 1 / 16 := by
  refine PMF.pr_bind_le_of_forall fun k _ => ?_
  rw [encrypt, PMF.pr_map]
  by_cases he : Explains t k (explanation t k).1 (explanation t k).2
  case neg => exact (PMF.pr_eq_zero fun r _ zero => he zero.1).trans_le (by norm_num)
  refine (PMF.pr_mono _ ?_).trans (pr_not_typical (fun i => (he i).1) h)
  rintro r ⟨-, z, near : Typical q (explanation t k).2 z, zero⟩ near'
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (add_left_cancel (zero.symm.trans (he.decrypt true r)))
  generalize ∑ i, (explanation t k).2 i * (r i).toNat = z' at near' dvd
  have close : |4 * (z - z')| < q := by
    obtain ⟨_, _⟩ := abs_lt.1 near
    obtain ⟨_, _⟩ := abs_lt.1 near'
    exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ : |4 * (z - z' : ℝ)| < q)
  rw [abs_lt] at close
  have le := Int.le_of_dvd (by simp; omega) dvd
  simp at le
  omega

private theorem le_pr_floorLaw {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (h : √(log (16 * m)) * s ≤ t) :
    1 - 1 / (8 * m) ≤ (floorLaw s (1 / 2)).prob {z | |z| ≤ t} := by
  have tail := floorLaw_half_tail (t := √(log (16 * m))) hs (sqrt_nonneg _)
  have small : 2 * exp (-π * √(log (16 * m)) ^ 2) ≤ 1 / (8 * m) := by
    rw [sq_sqrt (by logs)]
    logs
  refine (sub_le_sub_left (tail.trans small) 1).trans ((PMF.pr_compl ..).ge.trans (PMF.pr_mono _ fun z hz => ?_))
  have near : |(z : ℝ)| < √(log (16 * m)) * s + 1 / 2 := not_le.1 hz
  exact Int.lt_add_one_iff.1 (mod_cast (by linarith : |(z : ℝ)| < t + 1))

section
variable [NeZero q]

private theorem keyBits_injective [NeZero g] : (keyBits : Keys n m q g → _).Injective :=
  Function.LeftInverse.injective unKey_keyBits

private theorem viewBits_injective : (viewBits : Views n m q → _).Injective := fun v v' h => by
  obtain ⟨front, last⟩ := List.append_inj' h (by simp [modBits])
  obtain ⟨key, middle⟩ := List.append_inj' front (by simp [modBits])
  exact Prod.ext (keyBits_injective key) (Prod.ext (modBits_injective middle) (congrFun (modBits_injective last) 0))

variable {α : ℝ} (hm : 1 ≤ m) (hα : 0 < α)
include hm hα

private theorem pr_zeros_false (h : √(log (16 * m)) * (α * q) ≤ t) (h' : 0 < m * t ∧ 512 * m * t ^ 2 ≤ q ^ 2) :
    7 / 8 - 1 / 16 ≤ ((keyLaw n m q 1 α).bind (encrypt false)).prob (Zeros n m q t) := by
  have tail := le_pr_floorLaw (s := (1 : ℕ) * (α * q)) hm (by num) (by simpa using h)
  have errors := PMF.le_pr_pi_forall (μ := fun _ : Fin m => floorLaw ((1 : ℕ) * (α * q)) (1 / 2)) fun _ => tail
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, show m * (1 / (8 * m) : ℝ) = 1 / 8 by field_simp] at errors
  have keys : 7 / 8 ≤ (keyLaw n m q 1 α).prob {k | ∃ p : _ × _, Explains t k p.1 p.2} := by
    refine PMF.le_pr_bind_of_forall fun A _ => ?_
    rw [PMF.pr_map]
    refine PMF.le_pr_bind_of_forall fun s _ => ?_
    rw [roundedAt, PMF.pr_map]
    refine le_trans (by linarith) (errors.trans (PMF.pr_mono _ fun e he => ⟨(s, e), fun i => ⟨he i, ?_⟩⟩))
    simp only [liftT, mulVec, vecMul, dotProduct, map_intCast, of_apply]
    simp [mul_comm]
  refine (sub_le_sub_right keys _).trans (PMF.le_pr_bind _ _ (by norm_num) fun k explained => ?_)
  have he : Explains t k (explanation t k).1 (explanation t k).2 := Classical.epsilon_spec explained
  rw [encrypt, PMF.pr_map]
  refine (sub_le_sub_left (pr_not_typical (fun i => (he i).1) h') 1).trans
    ((PMF.pr_compl ..).ge.trans (PMF.pr_mono _ fun r typical => ⟨he, _, not_not.1 typical, ?_⟩))
  simpa [viewOf] using he.decrypt false r

/-- With small noise, decryption by exhaustive search breaks Regev's cryptosystem. -/
theorem exists_breaksRegev_of_small (hq : 2 ≤ q) (small : 512 * m * (√(log (16 * m)) * (α * q) + 1) ^ 2 ≤ q ^ 2) :
    ∃ D : QuantumCircuit G, BreaksRegev n m q α (3 / 4) D := by
  let t := ⌈√(log (16 * m)) * (α * q)⌉₊
  have t_le : 0 < m * t ∧ 512 * m * t ^ 2 ≤ q ^ 2 := by
    have ceil_le : (t : ℝ) ≤ √(log (16 * m)) * (α * q) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have cast : (512 * m * t ^ 2 : ℝ) ≤ q ^ 2 := le_trans (by gcongr) small
    exact ⟨Nat.mul_pos hm (Nat.ceil_pos.2 (by logs [0 < log (16 * m)])), mod_cast cast⟩
  refine exists_test_le_tv G viewBits_injective
    (fun v => by simp [viewBits, viewLen, length_keyBits, modBits, add_assoc])
    (le_trans ?_ ((le_abs_self _).trans (PMF.abs_pr_sub_le_tv _ _ (Zeros n m q t))))
  linarith [pr_zeros_true (n := n) hq t_le (keyLaw n m q 1 α), pr_zeros_false (n := n) hm hα (Nat.le_ceil _) t_le]

end

/-- Regev's parameters admit decryption. -/
private theorem eventually_breaks {t : ℝ} (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], n ^ 2 ≤ q →
    q ≤ 2 * n ^ 2 → ∃ D : QuantumCircuit G, BreaksRegev n (regevM t n q) q √(regevAlphaSq n) (3 / 4) D := by
  have noise : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ regevM t n (2 * n ^ 2) →
      512 * m * (√(log (16 * m)) * √(regevAlphaSq n) + 1 / n ^ 2) ^ 2 ≤ 1 := by asymp [regevM, regevAlphaSq]
  obtain ⟨_, params⟩ := regev_params 0 0 ht
  filter_upwards [noise, params, eventually_ge_atTop 1] with n noise params hn q _ hq hq'
  obtain ⟨⟨-, hm, two_le, α_pos, -⟩, -⟩ := (params q hq hq').2.2 1 (by simp) le_rfl
  refine exists_breaksRegev_of_small G (by omega) (by positivity) two_le ?_
  have one_le : 1 ≤ 1 / (n : ℝ) ^ 2 * q := by logs
  calc _ ≤ 512 * regevM t n q * (√(log (16 * regevM t n q)) * (√(regevAlphaSq n) * q) + 1 / n ^ 2 * q) ^ 2 := by gcongr
    _ = 512 * regevM t n q * (√(log (16 * regevM t n q)) * √(regevAlphaSq n) + 1 / n ^ 2) ^ 2 * q ^ 2 := by ring
    _ ≤ 1 * q ^ 2 := by gcongr; exact noise _ (by omega) (regevM_le (by omega) hq' ht)
    _ = _ := one_mul _

/-- Witness (non-vacuity): the hypotheses of Remark 12.3, third and fifth sentence, can be satisfied for all large
`n`. -/
theorem eventually_exists_breaksRegev {c : ℕ} {t : ℝ} (hc : 1 ≤ c) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∃ (q : ℕ) (_ : NeZero q) (D : QuantumCircuit G), q.Prime ∧ n ^ 2 ≤ q ∧ q ≤ 2 * n ^ 2 ∧
      BreaksRegev n (regevM t n q) q √(regevAlphaSq n) (1 / n ^ c) D := by
  filter_upwards [eventually_breaks G ht, eventually_ge_atTop 2] with n breaks hn
  obtain ⟨q, prime, hq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (n ^ 2) (by positivity)
  have : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨D, hD, acc, tests, adv⟩ := breaks q hq.le hq'
  exact ⟨q, this, D, prime, hq.le, hq', hD, acc, tests, le_trans (by logs) adv⟩

/-- The hypotheses of Corollary 12.1 (b) and of Remark 12.2 can be satisfied, for every constant. -/
theorem exists_breaksRegev (C : ℕ) : ∃ (n m q : ℕ) (_ : NeZero q) (α2 δ : ℚ) (D : QuantumCircuit G),
    CvpParams C n m q α2 δ ∧ C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q ∧
      BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D := by
  have wide : ∀ᶠ n : ℕ in atTop, C * √(n * regevM 1 n (n ^ 2) * logb 2 n) * logb 2 (regevM 1 n (n ^ 2) / (1 / 8 : ℚ)) ≤
      √(regevAlphaSq n) * (n ^ 2 : ℕ) := by asymp [regevM, regevAlphaSq]
  obtain ⟨_, params⟩ := regev_params C 1 one_pos
  obtain ⟨n, wide, params, breaks, hn⟩ :=
    (wide.and (params.and ((eventually_breaks G one_pos).and (eventually_ge_atTop 8)))).exists
  have : NeZero (n ^ 2) := ⟨by positivity⟩
  obtain ⟨-, hash, range⟩ := params (n ^ 2) le_rfl (by omega)
  obtain ⟨D, hD, acc, tests, adv⟩ := breaks (n ^ 2) le_rfl (by omega)
  have small : hashErr n (regevM 1 n (n ^ 2)) (n ^ 2) ≤ 1 / 4 := hash.trans (by logs)
  refine ⟨n, _, n ^ 2, this, _, 1 / 8, D, (range _ (by logs) (by norm_num)).1, wide, hD, acc, tests, le_trans ?_ adv⟩
  push_cast
  linarith

/-- The hypotheses of Corollary 12.1 (a) and of Remark 12.2 can be satisfied, for every constant. -/
theorem exists_breaksLWE (C : ℕ) : ∃ (n m q g : ℕ) (_ : NeZero q) (_ : NeZero g) (α2 δ : ℚ) (D : QuantumCircuit G),
    CvpParams C n m q α2 δ ∧ C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q ∧ BreaksLWE n m q g √α2 δ D := by
  obtain ⟨n, m, q, _, α2, δ, -, h, h', -, acc, -, adv⟩ := exists_breaksRegev G C
  obtain ⟨D, hD⟩ := exists_test_le_gap G keyBits_injective length_keyBits (le_adv_guessing adv)
  exact ⟨n, m, q, 1, ‹_›, inferInstance, α2, δ, D, h, h', hD⟩

/-- The hypotheses of Corollary 5.2 can be satisfied with a bound on the length that is less than `q`. -/
theorem exists_fixed_input (C : ℕ) :
    ∃ (m n q g : ℕ) (_ : NeZero q) (_ : NeZero g) (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit G),
    1 ≤ m ∧ 1 ≤ n ∧ 2 ≤ q ∧ 0 < α2 ∧ 0 < δ ∧ δ ≤ 1 ∧ IsTest D (m * Nat.clog 2 (g * q)) ∧
      (∃ acc, Tests D modBits acc ∧ δ ≤ Cryptography.testAdvantage acc (rounded q g √α2 A) (uniformLaw _)) ∧
        C * √m * log (2 * m / δ) / √α2 < q := by
  obtain ⟨n, m, q, g, _, _, α2, δ, -, h, -, -, acc, -, adv⟩ := exists_breaksLWE G (3 * C + 1)
  have δ_pos : (0 : ℝ) < δ := mod_cast h.δ0
  have lg : 1 ≤ logb 2 (m / δ) := h.one_le_logb
  obtain ⟨A, hA⟩ :
      ∃ A, (δ : ℝ) / 2 ≤ Cryptography.testAdvantage (fun b => acc (A, b)) (rounded q g √α2 (liftT A))
        (uniformLaw _) := by
    by_contra none
    linarith [(half_le_pr_key adv).trans_eq (PMF.pr_eq_zero fun A _ hA => none ⟨A, hA⟩)]
  obtain ⟨D, hD, tests⟩ := exists_test_le_gap G modBits_injective (fun _ => List.length_ofFn) hA
  refine ⟨m, n, q, g, ‹_›, ‹_›, liftT A, α2, δ / 2, D, one_le_two.trans h.m2, one_le_two.trans h.n2, h.q2, h.α0,
    half_pos h.δ0, by linarith [h.δ1, h.δ0], hD, by simpa using tests, ?_⟩
  have log_le : log (2 * m / (δ / 2 : ℚ)) ≤ 3 * logb 2 (m / δ) := by
    logs [log_le_logb (x := m / δ) (by num [h.m2, h.δ1])]
  rw [div_lt_iff₀' (sqrt_pos.2 (mod_cast h.α0))]
  calc _ ≤ C * √m * (3 * logb 2 (m / δ)) := by gcongr
    _ < (3 * C + 1 : ℕ) * √m * logb 2 (m / δ) := by logs
    _ ≤ _ := h.wide

/-- The hypothesis of Theorem A can be satisfied. -/
theorem exists_instance : ∃ I : Instance G, I.δ ≤ advantage I.B I.p √I.τ2 I.acc := by
  obtain ⟨m, n, q, g, _, _, A, α2, δ, -, hm, -, -, hα, δ0, δ1, -, ⟨acc, -, adv⟩, -⟩ := exists_fixed_input G 0
  obtain ⟨D, hD, acc', tests, le⟩ := exists_test_le_gap G (bits := fun y => List.ofFn (vecBits _ y))
    (List.ofFn_injective.comp (vecBits_injective le_rfl)) (fun _ => List.length_ofFn) (half_le_advantage hm hα δ0 adv)
  have hq : 0 < q := NeZero.pos q
  refine ⟨⟨m, _, qBasisQ q A, α2 * q ^ 2, δ / 2, D, acc', hm, isBasis_iff.2 (isUnit_det_qBasisQ hq), by positivity,
    half_pos δ0, by linarith, hD, tests⟩, ?_⟩
  simpa [advantage, sqrt_mul' _ (sq_nonneg (q : ℝ))] using le

end QL.P03
