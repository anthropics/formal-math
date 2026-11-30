/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.End.Main
import QL.Cited.Reg09.Scheme
import QL.Text.Alg.Law.Chance
import QL.Prob.Test.Solvers
import QL.Prob.Test.Planted
import QL.Analysis.Negligible.Basic

/-! # Paper 4, Section 8.1: Regev's encryption scheme -/

public section

namespace QL.P04

open Real End Common Reg09

/-! ## Lemma 8.2 -/

section
variable {k n m q : ℕ}

/-- The procedure of Lemma 8.2 (b). -/
@[expose] noncomputable def fromAdversary (A : View n m q → PMF Bool) :
    RandomFunction (PublicKey n m q) fun _ => Bool :=
  fun pk => (uniformLaw Bool).bind fun μ => (encrypt pk μ).bind fun c => (A (pk, c)).map fun b => some (b == μ)

private theorem fromAdversary_eq (A : View n m q → PMF Bool) :
    fromAdversary A = fun pk => ((guesser pk).call A).map some := by
  have call_query x : Cryptography.Process.call (α := Bool) A (Cryptography.Process.query (S := advSig n m q) x) =
      A x := Cryptography.Process.call_query ..
  same_draws [guesser, Cryptography.Process.call_bind, Cryptography.Process.call_lift, Cryptography.Process.call_ret,
    call_query]

private theorem dist_guessText (𝒜 : RandomFunction (View n m q) fun _ => Bool) (pk) :
    (guessText pk).Dist (askLaws (fun _ => 8) 𝒜.spec) (fromAdversary (fun x => (𝒜 x).map (· == some true)) pk) := by
  have bit : uniformLaw Bool = (PMF.uniformOfFintype (Fin 1 → Bool)).map (· 0) :=
    (PMF.map_uniform_of_bijective (Equiv.funUnique (Fin 1) Bool).bijective).symm
  have unclipped : 𝒜.clip (fun _ => 8) = 𝒜 := 𝒜.clip_bool fun _ => by norm_num
  refine ((dist_toss 1).bind fun μ _ => (dist_toss m).bind fun S _ => fun f =>
    (dist_query (𝒪 := 𝒜) (pk, encryptWith pk (μ 0) S)).map_step (l := [8, 2, 2])
      (fun o => some ((o == some true) == μ 0)) f).congr ?_
  simp only [fromAdversary, bit, encrypt, PMF.bind_map, PMF.map_comp, Function.comp_def, unclipped]

variable [NeZero q]

/-- Proof of Lemma 8.2 (a): the sum `z` of `j ≤ m` rounded errors is a Gaussian of width at most `q/(8l)`, which is less
than `q/8` but for the probability `2 exp(-π l²)`, plus at most `m/2 ≤ q/16`; so `2|z| < ⌊q/2⌋`. -/
private theorem le_pr_sum {l : ℝ} (hl : 0 < l) (hm : 0 < m) (hq : 8 * m ≤ q) {j : ℕ} (hj : j ≤ m) :
    1 - 2 * exp (-π * l ^ 2) ≤
      (sumLaw (psiBar q (1 / (8 * l * √m))) j).prob {e | (Lwe.absoluteResidue e : ℝ) < (q / 2 : ℕ) / 2} := by
  refine le_pr_sumLaw_of_le (by positivity) hl.le (by omega) ?_
  calc l * (√j * (1 / (8 * l * √m) * q)) + j / 2 ≤ l * (√m * (1 / (8 * l * √m) * q)) + m / 2 := by gcongr
    _ = q / 8 + m / 2 := by field_simp
    _ ≤ 3 / 16 * q := by num
    _ ≤ (q - 1) / 4 := by num

/-- The bound `(q^(n'+1) / 2^m)^(1/2) ≤ 2^(-n)` in the proof of Lemma 8.2 (b). -/
private theorem slack_le_inv {N : ℕ} (hm : m = ⌈(N + 1) * logb 2 q⌉₊ + 2 * n) : Reg09.slack N m q ≤ 1 / 2 ^ n := by
  logs [Reg09.slack]

/-- P04 Lemma 8.2, items (a) and (b). Nothing is assumed. -/
theorem lem_enc (_hk : 1 ≤ k) (hn : 2 ≤ n) (hm : m = ⌈(k * n + 1) * logb 2 q⌉₊ + 2 * n) (hq : 8 * m ≤ q) :
    (∀ μ, wrong (rate n m) (k * n) m q μ ≤ 2 * exp (-π * Nat.clog 2 n ^ 2)) ∧
    ∀ (p : ℝ) (A : View (k * n) m q → PMF Bool), 1 ≤ p → p ≤ 2 ^ (n - 2) → 1 / p ≤ advantage (rate n m) A →
      1 / (4 * p) ≤ |(fromAdversary A).signedAdvantage (lweRounded (k * n) m q (rate n m)) (uniformLaw _)| := by
  refine ⟨fun μ => le_of_forall_pos_le_add fun δ hδ => ?_, fun p A hp hp' adv => ?_⟩
  · -- [Reg09, Lemma 5.1] asks for a strict bound: it is applied with an additional `δ > 0`
    have l_pos : (0 : ℝ) < Nat.clog 2 n := Nat.cast_pos.2 (Nat.clog_pos one_lt_two hn)
    refine (PMF.pr_compl ..).trans_le (sub_le_comm.1 (Reg09.correct (fun j hj => ?_) μ))
    exact lt_of_lt_of_le (by linarith) (le_pr_sum l_pos (by omega) hq hj)
  · have inv_le : (1 : ℝ) / 2 ^ n ≤ 1 / (4 * p) := by logs
    rw [fromAdversary_eq, RandomFunction.signedAdvantage, accepts_map_some, accepts_map_some]
    calc 1 / (4 * p) = 1 / (2 * p) - 1 / (4 * p) := by field_simp; ring
      _ ≤ 1 / (2 * p) - 1 / 2 ^ n := by gcongr
      _ ≤ advantage (rate n m) A / 2 - Reg09.slack (k * n) m q :=
          sub_le_sub (by rw [← one_div_mul_one_div]; linarith) (slack_le_inv (by rw [hm, Nat.cast_mul]))
      _ ≤ _ := le_adv_guesser

end

/-- Lemma 8.2 in the trusted form: the procedure is the text `guessText`. -/
theorem lemEnc : LemEnc := fun k n q m _ hk hn hm hq => by
  obtain ⟨decrypts, distinguishes⟩ := lem_enc hk hn hm hq
  refine ⟨decrypts, fun p 𝒜 hp hp' adv => ⟨_, fun pk => Alg.Law.distributed ?_, distinguishes p _ hp hp' adv⟩⟩
  have laws : Laws.one (besideBits 𝒜) = askLaws (fun _ => 8) 𝒜.spec := by
    rw [askLaws_spec_eq_add, 𝒜.clip_bool fun _ => by norm_num]
    exact funext fun | .inl _ | .inr _ => rfl
  exact laws ▸ dist_guessText 𝒜 pk

@[poly] private theorem brisk_guessText {Γ : Ctx} {n m q : Γ.ι → ℕ} {pk : ∀ i, PublicKey (n i) (m i) (q i)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hpk : Poly Γ pk) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => guessText (pk i) := by
  poly [guessText, encryptWith, half]

/-! ## Proof of Corollary 1.4: the numbers -/

/-- What the proof of Corollary 1.4 uses of large `n`. -/
@[sign] structure EncLarge (k : ℕ → ℕ) (c e n : ℕ) : Prop where
  eight : 8 ≤ n
  pos : 1 ≤ k n
  le : k n ≤ n ^ e
  log : log n ^ k n ≤ n ^ e
  pow : n ^ (2 * (c + e + 5)) ≤ 2 ^ n

namespace EncLarge

variable {k : ℕ → ℕ} {c e n : ℕ} (h : EncLarge k c e n)
include h

/-- The numbers in the proof of Corollary 1.4. -/
private abbrev numbers : Numbers := encNumbers (k n) n c (by have := h.eight; omega)

private theorem α_eq : h.numbers.α = rate n (pairCount (k n) n) := by
  have root : √(64 * Nat.clog 2 n ^ 2) = 8 * Nat.clog 2 n := (sqrt_eq_iff_mul_self_eq (by num) (by num)).2 (by ring)
  simp only [Numbers.α, encNumbers, rate]
  push_cast
  rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul (by positivity), root]

private theorem three : 3 ≤ n := le_trans (by norm_num) h.eight

private theorem pow_le {i j : ℕ} (le : i ≤ j := by omega) : n ^ i ≤ n ^ j :=
  Nat.pow_le_pow_right (by have := h.eight; omega) le

/-- `8 m ≤ n^C` -/
private theorem count_le : 8 * pairCount (k n) n ≤ n ^ (e + 4) := by logs [h.eight, h.pos, h.le, pairCount]

/-- `1/α ≤ n^C` -/
private theorem inv_rate_le_pow : 1 / rate n (pairCount (k n) n) ≤ (n : ℝ) ^ (e + 5) := by
  rw [rate, one_div_one_div]
  logs [h.count_le, Nat.clog_le_self 2 n]

private theorem rate_mem : 0 < rate n (pairCount (k n) n) ∧ rate n (pairCount (k n) n) < 1 := by
  have root_ge : 1 ≤ pairCount (k n) n := by logs [h.eight, pairCount]
  logs [h.eight, 1 ≤ Nat.clog 2 n, rate]

private theorem basic : h.numbers.Basic where
  n := h.three
  k := h.pos
  m := by
    have := h.eight
    change 1 ≤ pairCount (k n) n
    unfold pairCount
    omega
  p := by
    change 0 < 4 * n ^ c
    positivity
  pos := h.α_eq ▸ h.rate_mem.1
  lt := h.α_eq ▸ h.rate_mem.2
  modulus := h.α_eq ▸ modulus_of_inv_le h.rate_mem.1
    (h.inv_rate_le_pow.trans (pow_le_two_rpow_half (h.pow_le.trans h.pow)))

private theorem bounded : h.numbers.Bounded (c + e + 5 : ℕ) := by
  simp only [Numbers.Bounded, h.α_eq, rpow_natCast]
  refine ⟨mod_cast h.le.trans h.pow_le, mod_cast ?_, mod_cast ?_, h.inv_rate_le_pow.trans (mod_cast h.pow_le)⟩
  · exact show pairCount (k n) n ≤ n ^ (c + e + 5) by logs [h.count_le]
  · exact show 4 * n ^ c ≤ n ^ (c + e + 5) by logs

private theorem factor_le (C : ℕ) {T y : ℝ}
    (le : √n * (√(k n * n) * T * (T / rate n (pairCount (k n) n)) ^ (1 / k n : ℝ)) ≤ y) :
    C * √n * h.numbers.factor T ≤ C * y := by
  rw [Numbers.factor, h.α_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left le C.cast_nonneg

/-- Lemma 8.2 applies. -/
private theorem enc {α : ℝ} (hα : α = rate n (pairCount (k n) n) := by rfl) :
    (∀ μ, wrong α (k n * n) (pairCount (k n) n) (2 ^ n) μ ≤ 2 * exp (-π * Nat.clog 2 n ^ 2)) ∧
    ∀ (p : ℝ) A, 1 ≤ p → p ≤ 2 ^ (n - 2) → 1 / p ≤ advantage α A →
      1 / (4 * p) ≤ |(fromAdversary A).signedAdvantage (lweRounded (k n * n) (pairCount (k n) n) (2 ^ n) α)
      (uniformLaw _)| := by
  subst hα
  refine lem_enc h.pos (le_trans (by norm_num) h.eight) ?_ (h.count_le.trans (h.pow_le.trans h.pow))
  rw [logb_cast_two_pow]
  exact_mod_cast (by rw [Nat.ceil_natCast]; rfl)

/-- The oracle of Lemma 8.2 has advantage at least `1/p`. -/
private theorem good {A : View (k n * n) (pairCount (k n) n) (2 ^ n) → PMF Bool} {c' : ℝ} (hc : ⌈c'⌉₊ = c)
    (adv : (n : ℝ) ^ (-c') ≤ advantage (rate n (pairCount (k n) n)) A) : h.numbers.Good (fromAdversary A) := by
  have eight := h.eight
  have inv_le : 1 / (n : ℝ) ^ c ≤ (n : ℝ) ^ (-c') := by logs [Nat.ceil_le.1 hc.le]
  have pow_le : n ^ c ≤ 2 ^ (n - 2) := by logs [h.pow]
  refine le_of_eq_of_le ?_ ((h.enc h.α_eq).2 _ A (one_le_pow₀ (by num)) (mod_cast pow_le) (h.α_eq ▸ inv_le.trans adv))
  simp [encNumbers]

end EncLarge

/-! ## Proof of Corollary 1.4: the algorithm -/

section
variable {k : ℕ → ℕ} {c e n : ℕ} {t : Texts} {bound T₀ : Numbers → ℝ} {C : ℕ}

/-- An algorithm `t` for Theorem 1.2 or 1.3, with the oracle of Lemma 8.2. -/
private noncomputable def boxed (t : Texts) (h : EncLarge k c e n) (y : RatMatrix n n × ℚ) :
    Alg (Ask (View (k n * n) (pairCount (k n) n) (2 ^ n)) fun _ => Bool) (Option Bool) :=
  ((t h.numbers h.basic y.1 y.2).via (fun _ => 8) guessText).bind fun b => .pure (some b)

private theorem EncLarge.encText (h : EncLarge k c e n) {c' : ℝ} (hc : ⌈c'⌉₊ = c) (y : RatMatrix n n × ℚ) :
    EncText t (k n) n c' y (boxed t h y) := by
  subst hc
  exact ⟨_, h.basic, rfl⟩

/-- «We may suppose … that `n` is so large»: in the other ranks there is no output. -/
private noncomputable def fromRank (t : Texts) {n₀ : ℕ} (large : ∀ {n}, n₀ ≤ n → EncLarge k c e n) (n : ℕ)
    (y : RatMatrix n n × ℚ) : Alg (Ask (View (k n * n) (pairCount (k n) n) (2 ^ n)) fun _ => Bool) (Option Bool) :=
  if h : n₀ ≤ n then boxed t (large h) y else .pure none

private theorem polyU_count {Γ : Ctx} {k n : Γ.ι → ℕ} (hk : PolyU Γ k) (hn : PolyU Γ n) :
    PolyU Γ fun i => pairCount (k i) (n i) := by poly [pairCount]

private theorem poly_data {Γ : Ctx} {n k m : Γ.ι → ℕ} (hn : PolyU Γ n) (hk : PolyU Γ k) (hm : PolyU Γ m) (c : ℕ) :
    Poly Γ fun i => (n i, 2 ^ n i, k i, m i, 4 * n i ^ c, (1 / (64 * Nat.clog 2 (n i) ^ 2 * m i) : ℚ)) := by poly

/-- Adversaries against the scheme in the dimensions `k(n) n`. -/
abbrev Adversary (k : ℕ → ℕ) : Type := ∀ n, View (k n * n) (pairCount (k n) n) (2 ^ n) → PMF Bool

/-- The hypothesis of `Secure`: `V` is the program of `A`, with the exponents `l` and `r`. -/
abbrev Adversary.RunBy (A : Adversary k) (V : Crypto.Prog Empty Empty) (l r : ℕ) : Prop :=
  Cryptography.PPTBy V l r (ι := Σ n, View (k n * n) (pairCount (k n) n) (2 ^ n))
    (fun p => (unary p.1, p.2)) fun p => A p.1 p.2

/-- The conclusion of `Secure`, of one program `P` for all exponents `c'` with `⌈c'⌉ = c`. -/
@[expose] def Adversary.Yields (A : Adversary k) (V : Crypto.Prog Empty Empty) (l r : ℕ) (P : PolyOracleProgram)
    (t : Texts) (c n₀ : ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ c' : ℝ, ⌈c'⌉₊ = c → HaltsOnBases P ∧ ∀ n ≥ n₀, RunsBy t P (k n) n c' V l r ∧
    ((n : ℝ) ^ (-c') ≤ advantage (rate n (pairCount (k n) n)) (A n) → SolvesAlone P n (γ n))

/-- For `n ≥ n₀`, the algorithm `t` with the oracle of Lemma 8.2 is fast and solves GapSVP within `γ n`. -/
private structure Suited (t : Texts) {n₀ : ℕ} (large : ∀ {n}, n₀ ≤ n → EncLarge k c e n) (γ : ℕ → ℝ) : Prop where
  fast : Fast Gap.ctx (fun _ _ => 8) fun i => fromRank t large i.n i.y
  wins : ∀ {n} (h : EncLarge k c e n) {c' : ℝ} {𝒜 : RandomFunction _ fun _ => Bool} {y μ}, ⌈c'⌉₊ = c →
    (n : ℝ) ^ (-c') ≤ advantage (rate n (pairCount (k n) n)) (fun x => (𝒜 x).map (· == some true)) →
    HasIndependentColumns y.1 → 0 < y.2 → Alg.Below (boxed t h y) (askLaws (fun _ => 8) 𝒜.spec) μ →
      GapAnswered (γ n) y μ

variable {n₀ j : ℕ} {γ : ℕ → ℝ} {large : ∀ {n}, n₀ ≤ n → EncLarge k c e n}

/-- The numbers are computed once; then `t` is run with the oracle of Lemma 8.2. -/
private theorem brisk_boxed (H : DeciderMin t (·.Bounded (c + e + 5 : ℕ)) bound C T₀) {Γ : Ctx} {n : Γ.ι → ℕ}
    {y : ∀ i, RatMatrix (n i) (n i) × ℚ} (h : ∀ i, EncLarge k c e (n i)) (hn : PolyU Γ n)
    (hk : PolyU Γ fun i => k (n i)) (hy : Poly Γ y) (ok : ∀ i, HasIndependentColumns (y i).1 ∧ 0 < (y i).2)
    (time : ∀ i, bound (h i).numbers ≤ (n i ^ j : ℕ)) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => boxed t (h i) (y i) := by
  refine .share hk fun level => .share (polyU_count level hn.weaken) fun count => ?_
  refine .share (poly_data hn.weaken⁺ level.weaken count c) fun data => ?_
  have decides := H.time (fun p => (h _).basic) (fun p => (h _).bounded) (hn.bd.pow j).weaken⁺ (fun p => time _) data
    hy.fst.weaken⁺ hy.snd.weaken⁺ (fun p => (ok _).1) fun p => (ok _).2
  refine .bind (decides.via_ask (s := fun _ => guessText) quick_ask (.un_const 8) ?_)
    (k := fun _ b => .pure (some b)) (.pure Poly.var.some)
  exact brisk_guessText (level.un_mul hn.weaken).weaken⁺ count.weaken⁺ data.snd.fst.weaken .var

/-- An algorithm as in Theorem 1.2 is applied, with time at most `n^j` and approximation factor at most `γ n`. -/
private theorem suited (H : DeciderMin t (·.Bounded (c + e + 5 : ℕ)) bound C T₀)
    (hk : PolyU (Gap.ctx.sub (n₀ ≤ ·.n)) fun i => k i.1.n)
    (time : ∀ {n} (h : EncLarge k c e n), bound h.numbers ≤ (n ^ j : ℕ))
    (factor : ∀ {n} (h : EncLarge k c e n), C * √n * h.numbers.factor (T₀ h.numbers) ≤ γ n) :
    Suited t large γ where
  fast := .of_brisk (P := fun _ _ => True) (.dite ((Poly.const n₀).nat_le Gap.polyU_rank.toPoly)
    (brisk_boxed H (Γ := Gap.ctx.sub (n₀ ≤ ·.n)) (fun i => large i.2) Gap.polyU_rank.weakenSub hk
      Gap.poly_input.weakenSub (fun i => ⟨i.1.basis, i.1.pos⟩) fun i => time (large i.2)) (.pure (.const none)))
    ⟨.un_const 8, .bool⟩
  wins h _ 𝒜 y _ hc adv hB hd hμ := by
    refine (gapAnswered (fun near => ?_) (fun far => ?_) hμ).mono (factor h) hd
    · exact (prob_via_le fair_ask (dist_guessText 𝒜) true).trans (H.accepts h.basic h.bounded _ hB hd near)
    · exact (prob_via_le fair_ask (dist_guessText 𝒜) false).trans
        (H.rejects h.basic h.bounded hB hd far (h.good hc adv))

/-- The adversary is an oracle. -/
private theorem Suited.exists_reduction (H : Suited t large γ) :
    ∃ᵈ s : Made, ∀ c' : ℝ, ⌈c'⌉₊ = c → SecureBox t s.oalg n₀ k c' γ := by
  obtain ⟨s, hs⟩ := H.fast.exists_oalg
  have carried {n} (hn : n₀ ≤ n) {y : RatMatrix n n × ℚ} (hB : HasIndependentColumns y.1) (hd : 0 < y.2) :
      Carries s.oalg 0 y (fun _ => 8) (boxed t (large hn) y) := by
    simpa only [fromRank, dite_eq_left hn] using hs ⟨n, y, hB, hd⟩
  refine ⟨s, fun _ hc => ⟨fun n y hB hd => (hs ⟨n, y, hB, hd⟩).halts, fun n hn =>
    ⟨fun y hB hd => ⟨_, (large hn).encText hc y, (carried hn hB hd).executes⟩, fun _ adv y hB hd => ?_⟩⟩⟩
  exact (carried hn hB hd).law fun _ => H.wins _ hc adv hB hd

/-- The program of the adversary answers the calls of the oracle of Lemma 8.2. -/
private theorem Suited.exists_solver (H : Suited t large γ) {A : Adversary k} {V l r} (hA : A.RunBy V l r) :
    ∃ᵈ s : Made, A.Yields V l r s.oalg t c n₀ γ := by
  obtain ⟨s, hs⟩ := exists_draws (brisk_called hA Gap.polyU_rank H.fast)
  refine ⟨s, fun c' hc => ⟨fun n y hB hd => ((hs ⟨n, y, hB, hd⟩).2.2 ⊤ fun _ _ => trivial).halts, fun n hn =>
    ⟨⟨_, tabulates_course hA, fun y hB hd => ?_⟩, fun adv y hB hd => ?_⟩⟩⟩
  · obtain ⟨executes, -, -⟩ := hs ⟨n, y, hB, hd⟩
    rw [fromRank, dite_eq_left hn] at executes
    exact ⟨_, (large hn).encText hc y, executes⟩
  · obtain ⟨-, -, returns⟩ := hs ⟨n, y, hB, hd⟩
    rw [fromRank, dite_eq_left hn] at returns
    refine returns _ fun ν hν => H.wins _ hc (adv.trans_eq ?_) hB hd (below_called hA hν)
    simp only [PMF.map_comp, show (· == some true) ∘ some = id from funext (by decide), PMF.map_id]

end

/-! ## Corollary 1.4 -/

/-- The number `C` of Corollary 1.4 (a). -/
@[expose] def cFixed (c k : ℕ) : ℕ := 10 ^ 4 * Numbers.cMain (c + k + 5) ^ 2 * (192 * k ^ 4)

/-- The same, if Theorem 1.3 is applied. -/
@[expose] def cFixedEasy (c k : ℕ) : ℕ := 10 ^ 4 * Numbers.cEasy (c + k + 5) ^ 2 * (192 * k ^ 4)

/-- The number `C` of Corollary 1.4 (b); `768 = 8 · 96` and `3^97 = 3 · 3^24 · (3^24)³` come from `factor_growing`. -/
@[expose] def cGrowing (c e : ℕ) : ℕ := 10 ^ 4 * Numbers.cMain (c + e + 5) ^ 2 * (768 * e ^ 4 * 3 ^ 97)

/-- The number `n₀` of Corollary 1.4. -/
@[expose] def encStart (c e : ℕ) : ℕ := max 36 ((2 * (c + e + 5)) ^ 2)

section
variable {c k c₀ n : ℕ}

private theorem large_fixed (hk : 1 ≤ k) (hn : encStart c k ≤ n) : EncLarge (fun _ => k) c k n :=
  have ⟨big, square⟩ := max_le_iff.1 hn
  { eight := by omega
    pos := hk
    le := (Nat.lt_pow_self (by omega)).le
    log := pow_le_pow_left₀ (log_natCast_nonneg n) (log_le_self n.cast_nonneg) k
    pow := pow_le_two_pow big square }

private theorem large_growing (h₀ : 1 ≤ c₀) (hn : encStart c c₀ ≤ n) : EncLarge (growing c₀) c c₀ n :=
  have ⟨big, square⟩ := max_le_iff.1 hn
  { eight := by omega
    pos := one_le_growing (by omega) h₀
    le := growing_le (by omega)
    log := log_pow_growing_le (by omega)
    pow := pow_le_two_pow big square }

/-- Theorem 1.2 is applied, in time `n (ln n)^k ≤ n^(e + 1)`. -/
private theorem suited_main {k : ℕ → ℕ} {e : ℕ} {γ : ℕ → ℝ} (b : Bool)
    (large : ∀ {n}, encStart c e ≤ n → EncLarge k c e n) (hk : Poly Gap.ctx fun i => k i.n)
    (factor : ∀ {n} (h : EncLarge k c e n), (10 ^ 4 * Numbers.cMain (c + e + 5) ^ 2 : ℕ) * √n *
      h.numbers.factor (lnLead b n + √(k n * log (log n))) ≤ γ n) : Suited (mainText b) large γ := by
  refine suited (j := e + 1) (decider_main _ b)
    (.of_bd hk.weakenSub ((Gap.polyU_rank.bd.pow e).weakenSub.of_le fun i => (large i.2).le)) (fun h => ?_) factor
  rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left h.log (Nat.cast_nonneg _)

private theorem suited_fixed (hk : 1 ≤ k) : Suited (mainText false) (large_fixed (c := c) hk)
    fun n => cFixed c k * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ) := by
  refine suited_main false (large_fixed hk) (.const k) fun h => ?_
  refine (h.factor_le _ (factor_fixed h.three hk h.rate_mem.1 (inv_rate_le h.three hk)
    (log_le_self (log_natCast_nonneg _)))).trans_eq ?_
  push_cast [cFixed]
  ring

private theorem suited_growing (h₀ : 1 ≤ c₀) (b : Bool) : Suited (mainText b) (large_growing (c := c) h₀)
    fun n => cGrowing c c₀ * n * log n ^ ((bif b then 1 else 3 / 2) + 1 / c₀ : ℝ) := by
  refine suited_main b (large_growing h₀) (by have := Gap.polyU_rank; poly [growing]) fun {n} h => ?_
  have hn : 4 ≤ n := le_trans (by norm_num) h.eight
  -- `1/α ≤ C n (ln n)²`, and so `T₀/α ≤ C n (ln n)³`
  have inv_le : 1 / rate n (pairCount (growing c₀ n) n) ≤ 96 * c₀ * (n : ℝ) ^ (1 : ℝ) * log n ^ 2 := by
    grw [inv_rate_le h.three h.pos, growing_le_log hn, rpow_one]
    exact le_of_eq (by ring)
  refine (h.factor_le _ (factor_growing hn h₀ b h.rate_mem.1 zero_le_one (by num) inv_le)).trans_eq ?_
  push_cast [cGrowing, rpow_one]
  ring

variable (c k c₀)

/-- P04 Corollary 1.4, item (a) (as `Secure` of a named program: `fixedSolver_spec`). The program is a function of the
program of the adversary and of the exponents of its time and of its random tape. Nothing is assumed. -/
theorem cor_enc_fixed (hk : 1 ≤ k) {V t r} {A : Adversary fun _ => k} (hA : A.RunBy V t r) :
    ∃ᵈ s : Made, A.Yields V t r s.oalg (mainText false) c (encStart c k)
      fun n => cFixed c k * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ) :=
  (suited_fixed hk).exists_solver hA

/-- P04 Corollary 1.4 (b), in the same form (`growingSolver_spec`); with `b = true`, Remark 1.5. Nothing is assumed. -/
theorem cor_enc_growing (h₀ : 1 ≤ c₀) (b : Bool) {V t r} {A : Adversary (growing c₀)} (hA : A.RunBy V t r) :
    ∃ᵈ s : Made, A.Yields V t r s.oalg (mainText b) c (encStart c c₀)
      fun n => cGrowing c c₀ * n * log n ^ ((bif b then 1 else 3 / 2) + 1 / c₀ : ℝ) :=
  (suited_growing h₀ b).exists_solver hA

/-- P04 Table 1.1, the row for Corollary 1.4 (a) (`fixedReduction_spec`). Nothing is assumed. Not vacuous:
`Common.RandomFunction.exists_obeys`, `adversariesExist`. -/
theorem table_fixed (hk : 1 ≤ k) :
    ∃ᵈ s : Made, ∀ c' : ℝ, ⌈c'⌉₊ = c → TableFixed s.oalg (encStart c k) k c' (cFixed c k) :=
  (suited_fixed hk).exists_reduction

/-- P04 Table 1.1, the row for Corollary 1.4 (b) (`growingReduction_spec`); with `b = true`, Remark 1.5. Nothing is
assumed. Not vacuous: as `table_fixed`. -/
theorem table_growing (h₀ : 1 ≤ c₀) (b : Bool) :
    ∃ᵈ s : Made, ∀ c' : ℝ, ⌈c'⌉₊ = c → TableGrowing s.oalg (encStart c c₀) c₀ c' (cGrowing c c₀) b :=
  (suited_growing h₀ b).exists_reduction

/-- P04, after Lemma 8.2: part (a) of Corollary 1.4 also follows from Theorem 1.3, by Lemma 8.2 (`easySolver_spec`). -/
theorem cor_enc_fixed_easy (hk : 1 ≤ k) {V t r} {A : Adversary fun _ => k} (hA : A.RunBy V t r) :
    ∃ᵈ s : Made, A.Yields V t r s.oalg (easyText false) c (encStart c k)
      fun n => cFixedEasy c k * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ) := by
  refine (suited (j := k) (large := large_fixed hk) (decider_easy _ false).toMin
    (.of_bd (.const k) (.const k)) (fun _ => (Nat.cast_pow ..).ge) fun h => ?_).exists_solver hA
  refine (h.factor_le _ (factor_fixed h.three hk h.rate_mem.1 (inv_rate_le h.three hk) le_rfl)).trans_eq ?_
  push_cast [cFixedEasy]
  ring

end

/-- PAPER. P04, after the proof of Corollary 1.4: a public key consists of `m = kn² + 3n` pairs of `(kn + 1) n` bits
each, about `k² n⁴` bits in all. -/
theorem key_size (k n : ℕ) : pairCount k n = k * n ^ 2 + 3 * n ∧
    Fintype.card (PublicKey (k * n) (pairCount k n) (2 ^ n)) = 2 ^ (pairCount k n * ((k * n + 1) * n)) ∧
    pairCount k n * ((k * n + 1) * n) = k ^ 2 * n ^ 4 + 4 * k * n ^ 3 + 3 * n ^ 2 := by
  refine ⟨by unfold pairCount; ring, ?_, by unfold pairCount; ring⟩
  rw [Fintype.card_prod, Fintype.card_congr Matrix.of.symm]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Fintype.card_fin]
  ring

/-- PAPER. P04, after Definition 8.1: the advantage is twice the absolute difference of `1/2` and the probability that
the guess of a uniformly random bit is correct. -/
theorem advantage_eq_guess {n m q : ℕ} [NeZero q] (α : ℝ) (A : View n m q → PMF Bool) : advantage α A =
    2 * Cryptography.guessAdvantage fun μ => (view ((keyGen n m (psiBar q α)).map Prod.fst) μ).bind A := by
  rw [Cryptography.guessAdv_eq_adv, Cryptography.adv_comm, mul_div_cancel₀ _ two_ne_zero]
  rfl

private theorem negligible_bound : Crypto.Negligible fun n => 2 * exp (-π * Nat.clog 2 n ^ 2) := by asymp

private theorem correct {k : ℕ → ℕ} {e : ℕ} (large : ∀ᶠ n in Filter.atTop, EncLarge k 0 e n) : Correct k :=
  ⟨large.mono fun _ h => h.enc.1, fun μ => negligible_bound.of_eventually_le
    (large.mono fun _ h => (abs_of_nonneg (PMF.pr_nonneg ..)).trans_le (h.enc.1 μ))⟩

/-- P04 the abstract; after Corollary 1.4: decryption errors, for the constant `k` of part (a) and for `c₀ = k` in part
(b) of Corollary 1.4 (`scheme_correct`). Nothing is assumed. -/
theorem wrong_le {k : ℕ} (hk : 1 ≤ k) : Correct (fun _ => k) ∧ Correct (growing k) :=
  have large := Filter.eventually_ge_atTop (encStart 0 k)
  ⟨correct (large.mono fun _ => large_fixed hk), correct (large.mono fun _ => large_growing hk)⟩

end QL.P04
