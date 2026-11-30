/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Compression
public import QL.Minimal.MLKEMLike
public import QL.P01.KEM.Message

/-! # Message recovery for schemes like ML-KEM, in coefficient form

The program runs the algorithm of Theorem C (a) on `Aᵀ` and the decompressed `u`, keeps the first member `(y, e)` of the
list whose coefficients are small, and computes the message from `v`, `t` and `y`, as in Section 12.5. It is told `n`
and the rank and is run twice. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.Minimal.MLKEMLike

open Crypto Machine MLWE Matrix MeasureTheory ProbabilityTheory
open KEM (CoefLe Draws MessageNumbers OneSmall binomial decompress kemCipher listPick polys roundErr)

/-! ## The algorithm -/

section

variable {Γ : Ctx} {n q d : Γ.ι → ℕ} {k : ℕ} [∀ i, NeZero (n i)] [∀ i, NeZero (q i)]
  (hn : PolyU Γ n) (hq : Poly Γ q)
include hn hq

private theorem poly_received {u : ∀ i, Fin k → Fin (n i) → ℤ} (hd : PolyU Γ d) (hu : Poly Γ u) :
    Poly Γ fun i => received (q i) (d i) (u i) := by
  refine KEM.Poly.polys (.resize_small ?_ (.finPi (.const k) (.finPi hn.bd (.zmod hq))) fun _ _ _ => trivial)
  poly

omit [∀ i, NeZero (q i)] in
private theorem poly_messageFrom (dv : ℕ) {t : ∀ i, Fin k → NegacyclicMod (n i) (q i)} {v : ∀ i, Fin (n i) → ℤ}
    {y : ∀ i, Fin k → Negacyclic ℤ (n i)} (ht : Poly Γ t) (hv : Poly Γ v) (hy : Poly Γ y) :
    Poly Γ fun i => messageFrom dv (t i) (v i) (y i) := by
  have mask : Poly Γ fun i => t i ⬝ᵥ reduceVector (q i) (y i) := by poly
  poly [messageFrom]

end

private theorem oracular_messageText {Q k η₁ B dv : ℕ} {ωsq γ₀ η : ℚ} (hQ : 1 ≤ Q)
    (num : ∀ q, 2 ≤ q → Numbers k k q √ωsq ωsq γ₀ η) :
    OracularTold Q (findK (k + k) γ₀) (messageText k η₁ B dv ωsq γ₀ η) := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  have un (j : ℕ) : PolyU (toldCtx Q) fun _ => j := .const _
  have block {o r c} (ho : PolyU (toldCtx Q) o) (hr : PolyU (toldCtx Q) r) (hc : PolyU (toldCtx Q) c) :=
    Poly.matAt hκ told_bits ho hr hc
  have vector := (un k).un_mul hn
  have afterMatrix := (un 1).un_add (((un k).un_mul (un k)).un_mul hn)
  have afterKey := afterMatrix.un_add vector
  have afterBits := afterKey.un_add (un 1)
  have hq := ((block (un 0) (un 1) (un 1)).mapp (.const 0) (.const 0)).int_toNat
  have hd := ((block afterKey (un 1) (un 1)).mapp (.const 0) (.const 0)).int_toNat
  have hA := Poly.matOfRows hq (un k) (un k) (block (un 1) ((un k).un_mul (un k)) hn)
  have ht := Poly.modQ hq (.cyc_ofRows (block afterMatrix (un k) hn))
  have hu := block afterBits (un k) hn
  have hv := (block (afterBits.un_add vector) (un 1) hn).matrix_app (.const 0)
  refine KEM.oracular_listPick hn (by poly) (KEM.oracular_picking hn.weakenSub (num 2 le_rfl).one_lt
    (fun p => num _ p.2.1) hq.weakenSub ?_ ?_ (by poly) ?_)
  · poly
  · exact @poly_received _ _ _ _ _ _ (fun p => ⟨by have := p.2.1; omega⟩) hn.weakenSub hq.weakenSub _
      (.of_le hd.weakenSub hn.weakenSub fun p => p.2.2) hu.weakenSub
  · exact .ofFn_fun (poly_messageFrom hn.weakenSub.weaken hq.weakenSub.weaken dv
      ht.weakenSub.weaken hv.weakenSub.weaken Poly.var.fst)

/-! ## Ciphertexts are rounded samples -/

section

variable {p : ParameterSet} {n q d : ℕ} [NeZero n] [NeZero q] (key : KeyCoins p n q) (coins : EncryptionCoins p n)

/-- `Aᵀ` over `R_q`. -/
private noncomputable abbrev transposed : Matrix (Fin p.rank) (Fin p.rank) (NegacyclicMod n q) :=
  matrixOf fun i j => key.A j i

/-- The error `e₁ - c`, where `c` is the rounding error of `Aᵀ y + e₁`. -/
private noncomputable abbrev totalError (d : ℕ) : Fin p.rank → Negacyclic ℤ n :=
  roundedErr (fun x => -roundErr d x) (transposed key) (polys coins.y) (polys coins.e₁)

omit [NeZero q] in
private theorem coef_red_mul (f g : Fin n → ℤ) (j) :
    (Negacyclic.reduceCoefficients q (ofCoefficients f) * Negacyclic.reduceCoefficients q
      (ofCoefficients g)).coefficients j = negacyclic f g j := by
  rw [← map_mul, Negacyclic.coefficients_reduce, Negacyclic.coefficients_mul, Negacyclic.coefficients_ofCoefficients,
    Negacyclic.coefficients_ofCoefficients, negacyclic]

omit [NeZero n] [NeZero q] in
private theorem matrixOf_apply {k : ℕ} (A : Fin k → Fin k → Fin n → Fin q) (i j) :
    matrixOf A i j = Negacyclic.reduceCoefficients q (ofCoefficients fun t => (A i j t : ℕ)) :=
  congrArg (fun f : Fin n → Fin q => Negacyclic.reduceCoefficients q (ofCoefficients fun t => (f t : ℕ)))
    (rows_apply A i j)

omit [NeZero n] [NeZero q] in
private theorem transpose_matrixOf : (matrixOf key.A)ᵀ = transposed key :=
  Matrix.ext fun i j => by rw [transpose_apply, transposed, matrixOf_apply, matrixOf_apply]

/-- Section 12.5, samples in ML-KEM, second item: the first part of a ciphertext gives rounded samples. -/
private theorem received_u :
    received q d (coins.u key d) = MLWE.sample (transposed key) (polys coins.y) (totalError key coins d) := by
  refine funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)
  have product : ((transposed key *ᵥ reduceVector q (polys coins.y)) i).coefficients j =
      negacyclicMulVec (fun i i' => key.A i' i) coins.y i j := by
    simp only [mulVec, dotProduct, matrixOf_apply, reduceVector, polys, map_sum, Finset.sum_apply,
      coef_red_mul, negacyclicMulVec, Int.cast_sum]
  simp [received, compress_eq, MLWE.sample, roundedErr, MLWE.roundBy, product, polys, KEM.decompress_compress,
    sub_eq_add_neg, add_assoc]

/-- Section 12.5, samples in ML-KEM, second item: the message is computed from the ciphertext, `t` and `y`. -/
private theorem messageFrom_v (hv : 2 ≤ p.dv) (hq : 8 * p.η₂ + 12 ≤ q) (message : BitVec n) (j : Fin n) :
    messageFrom p.dv (reduceVector q (Negacyclic.ofRows (.of key.t))) (coins.v key message) (polys coins.y) j =
      message[j] := by
  have mask : (reduceVector q (Negacyclic.ofRows (.of key.t)) ⬝ᵥ reduceVector q (polys coins.y)).coefficients j =
      (∑ i, negacyclic (key.t i) (coins.y i) j : ℤ) := by
    simp only [dotProduct, map_sum, Finset.sum_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => coef_red_mul (key.t i) (coins.y i) j
  set v : ZMod q := ↑(∑ i, negacyclic (key.t i) (coins.y i) j + coins.e₂ j + decompressBit q message[j]) with hv'
  have noise : |coins.e₂ j| ≤ p.η₂ := abs_centeredBinomial_le _
  have rounding : 8 * |roundErr p.dv v| ≤ q + 4 := eight_mul_abs_roundErr_le hv v
  have unmasked : decompress q p.dv (KEM.compress p.dv v) - (∑ i, negacyclic (key.t i) (coins.y i) j : ℤ) =
      decompress q 1 message[j].toNat + ((coins.e₂ j - roundErr p.dv v : ℤ) : ZMod q) := by
    rw [KEM.decompress_compress, ← decompressBit_eq, Int.cast_sub]
    nth_rw 1 [hv']
    rw [Int.cast_add, Int.cast_add]
    ring
  have total := abs_sub (coins.e₂ j) (roundErr p.dv v)
  rw [messageFrom, mask, EncryptionCoins.v, compress_eq, Int.toNat_natCast, unmasked, KEM.compress_one _ (by omega)]
  cases message[j] <;> rfl

instance : MeasurableSpace (EncryptionCoins p n) := ⊤
instance : DiscreteMeasurableSpace (EncryptionCoins p n) := ⟨fun _ => trivial⟩
instance : Nonempty (EncryptionCoins p n) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩⟩

/-- The matrix is `Aᵀ`, the secret `y`, the error `e₁`. -/
private theorem draws_encryption : Draws (unif (KeyCoins p n q × EncryptionCoins p n)) (binomial p.η₁) (binomial p.η₂)
    (fun x => transposed x.1) (fun x => polys x.2.y) fun x => polys x.2.e₁ := by
  let regroup : KeyCoins p n q × EncryptionCoins p n ≃ (_ × _ × _) × _ × _ × _ :=
    { toFun := fun (⟨A, s, e⟩, ⟨y, e₁, e₂⟩) => ((fun i j => A j i, y, e₁), s, e, e₂)
      invFun := fun ((A, y, e₁), s, e, e₂) => (⟨fun i j => A j i, s, e⟩, ⟨y, e₁, e₂⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  have law := hasLaw_unif_equiv regroup
  rw [KEM.unif_prod] at law
  have : IsProbabilityMeasure (unif (KeyCoins p n q × EncryptionCoins p n)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  exact draws_centeredBinomial (measurePreserving_fst.hasLaw.comp law)

end

/-! ## The input is read, the message is written -/

variable {p : ParameterSet} {a q d L : ℕ}

private theorem compress_mem {n e : ℕ} (he : e ≤ n) (x : ℤ) : 0 ≤ compress q e x ∧ compress q e x ≤ (2 ^ n : ℕ) :=
  ⟨Int.emod_nonneg _ (by positivity), (Int.emod_lt_of_pos _ (by positivity)).le.trans (by push_cast; gcongr; norm_num)⟩

/-- Six matrices, one after the other. -/
private theorem matAt_six {n k : ℕ} (q d : MatrixInMemory n 1 1) (A : MatrixInMemory n (k * k) n)
    (t u : MatrixInMemory n k n) (v : MatrixInMemory n 1 n) (hL : n * (1 + k * k * n + k * n + 1 + k * n + 1 * n) ≤ L)
    {x : List Bool}
    (hx : x = inputBits L (toWords q ++ toWords A ++ toWords t ++ toWords d ++ toWords u ++ toWords v)) :
    matAt n x 0 1 1 = q.mat ∧ matAt n x 1 (k * k) n = A.mat ∧ matAt n x (1 + k * k * n) k n = t.mat ∧
      matAt n x (1 + k * k * n + k * n) 1 1 = d.mat ∧ matAt n x (1 + k * k * n + k * n + 1) k n = u.mat ∧
      matAt n x (1 + k * k * n + k * n + 1 + k * n) 1 n = v.mat := by
  have part {r c o : ℕ} (y : MatrixInMemory n r c) (before after : List Crypto.Word) (length : before.length = n * o)
      (inside : o + r * c ≤ 1 + k * k * n + k * n + 1 + k * n + 1 * n) :=
    matAt_of_infix y before after length ((Nat.mul_le_mul_left _ inside).trans hL)
  subst hx
  refine ⟨?_, ?_, ?_, ?_, part u _ _ ?_ (by omega), ?_⟩
  · simpa using part q [] (toWords A ++ toWords t ++ toWords d ++ toWords u ++ toWords v) (o := 0) rfl (by omega)
  · simpa using part A _ (toWords t ++ toWords d ++ toWords u ++ toWords v) (length_toWords_mat q) (by omega)
  · rw [List.append_assoc _ (toWords u), List.append_assoc _ (toWords d)]
    exact part t _ _ (by simp only [List.length_append, length_toWords_mat, mul_add]) (by omega)
  · rw [List.append_assoc _ (toWords u)]
    exact part d _ _ (by simp only [List.length_append, length_toWords_mat, mul_add]) (by omega)
  · simp only [List.length_append, length_toWords_mat, mul_add]
  · rw [← List.append_nil (_ ++ toWords v)]
    exact part v _ _ (by simp only [List.length_append, length_toWords_mat, mul_add]) le_rfl

/-- The six parts of the input. -/
private theorem matAt_input {n : ℕ} [NeZero n] [NeZero q] (high : q ≤ 2 ^ n) (hd : d ≤ n) (hv : p.dv ≤ n)
    (message : BitVec n) (key : KeyCoins p n q) (coins : EncryptionCoins p n)
    (hL : n * (1 + p.rank * p.rank * n + p.rank * n + 1 + p.rank * n + 1 * n) ≤ L) :
    let x := inputBits L ((messageRecovery p n q d message).input (key, coins))
    let k := p.rank
    matAt n x 0 1 1 0 0 = q ∧ matOfRows q (matAt n x 1 (k * k) n) = matrixOf key.A ∧
      matAt n x (1 + k * k * n) k n = .of key.t ∧ matAt n x (1 + k * k * n + k * n) 1 1 0 0 = d ∧
      matAt n x (1 + k * k * n + k * n + 1) k n = .of (coins.u key d) ∧
      matAt n x (1 + k * k * n + k * n + 1 + k * n) 1 n 0 = coins.v key message := by
  intro x k
  have wide : Fits n (2 ^ n) := fits_of_le NeZero.one_le le_rfl
  have bits : Fits n d := fits_of_le NeZero.one_le (hd.trans Nat.lt_two_pow_self.le)
  obtain ⟨modulus, matrix, vector, count, first, second⟩ := matAt_six key.instanceWord.1 (modulusWord n d)
    key.instanceWord.2.1 key.instanceWord.2.2 (spell n (coins.u key d)) (spell n fun _ => coins.v key message) hL
    (x := x) rfl
  rw [modulus, matrix, vector, count, first, second]
  exact ⟨key.mat_modulus high, key.matOfRows_instanceWord high, key.mat_t high, bits.mat_modulusWord,
    wide.mat_spell fun _ _ => compress_mem hd _, congrFun (wide.mat_spell fun _ _ => compress_mem hv _) 0⟩

variable {R a₀ k' : ℕ} {M ωsq γ₀ η : ℚ} {E : ErrParams} {c₀ : ℝ}

/-- The message is written if the list contains `y` and small solutions are unique. -/
private theorem sure_messageText [NeZero q] (h : MessageNumbers p.rank p.η₁ p.dv R a₀ k' M E c₀ ωsq γ₀ η)
    (low : 8 * p.η₂ + 12 ≤ q) (high : q ≤ 2 ^ 2 ^ a) (hd : d ≤ 2 ^ a) (hv : p.dv ≤ 2 ^ a)
    (hR : ∀ x : ZMod q, |(-roundErr d x)| ≤ R) (message : BitVec (2 ^ a)) (key : KeyCoins p (2 ^ a) q)
    (coins : EncryptionCoins p (2 ^ a))
    (hL : 2 ^ a * (1 + p.rank * p.rank * 2 ^ a + p.rank * 2 ^ a + 1 + p.rank * 2 ^ a + 1 * 2 ^ a) ≤ L)
    (listed : (listDecode (transposed key) (MLWE.sample (transposed key) (polys coins.y) (totalError key coins d))
      ωsq γ₀ η).Sure filtAns (Contains γ₀ (polys coins.y, totalError key coins d)))
    (one : OneSmall p.η₁ (p.η₂ + R) (transposed key)) :
    (messageText p.rank p.η₁ (p.η₂ + R) p.dv ωsq γ₀ η a (2 ^ a)
      (inputBits L ((messageRecovery p (2 ^ a) q d message).input (key, coins)))).Sure filtAns
      fun l => word (2 ^ a) l = message := by
  obtain ⟨modulus, matrix, vector, bits, first, second⟩ := matAt_input high hd hv message key coins hL
  have two : 2 ≤ q := by omega
  have secret : CoefLe p.η₁ (KEM.rows (polys coins.y)) := by
    rw [KEM.rows_polys]
    exact fun _ _ => abs_centeredBinomial_le _
  have error : CoefLe (p.η₂ + R) (KEM.rows (totalError key coins d)) :=
    CoefLe.rows_roundedErr (fun _ _ => abs_centeredBinomial_le _) hR _ _
  unfold messageText
  dsimp only
  rw [modulus, bits, Int.toNat_natCast, Int.toNat_natCast, matrix, vector, first, second]
  rw [← received_u, ← transpose_matrixOf] at listed
  refine (listPick_solution (h.meets.numbers_sqrt q two) ⟨two, hd⟩ listed ⟨secret, error⟩).mono ?_
  rintro _ ⟨y, solves, small, rfl⟩
  rw [received_u, transpose_matrixOf] at solves
  rw [← (one _ _ _ _ solves secret error small.1 small.2).1]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [getLsbD_word, BitVec.getLsbD_eq_getElem hj]
  simpa [hj, List.getElem?_append_left] using messageFrom_v key coins h.two_le low message ⟨j, hj⟩

private theorem successProb_eq {n : ℕ} (P : Prog Empty Empty) (T : ℕ) (message : BitVec n) (x) :
    (messageRecovery p n q d message).successProb P.withCoin [n, p.rank] T x =
      outputWeight P [n, p.rank] T ((messageRecovery p n q d message).input x) (· = message) :=
  successProb_winScore P _ T x (win := fun _ y => y = message)

/-- A program that runs `messageText` with the numbers `ω²`, `γ₀`, `η` and the bound `R` for the rounding errors. -/
private theorem solves_of_runs {stop P c} (hs : Certifies stop) (second : p.η₂ = 2)
    (runs : RunsTwice stop P c p.rank ((p.rank + 1) ^ 2) (messageText p.rank p.η₁ (p.η₂ + R) p.dv ωsq γ₀ η))
    (h : MessageNumbers p.rank p.η₁ p.dv R 30 k' M E c₀ ωsq γ₀ η) (rare : k' ≤ 2 ^ 19) (ha : 30 ≤ a)
    (low : 13 * 2 ^ a ≤ q) (high : q ≤ 2 ^ 2 ^ a) (hd : d ≤ 2 ^ a)
    (mem : (kemCipher p.rank p.η₁ R M).Member a fun x : ZMod q => -roundErr d x) (message) :
    QuantumProgram.SolvesAllInstancesButFraction P.long.withCoin (messageRecovery p (2 ^ a) q d message)
      [2 ^ a, p.rank] (2 ^ (c * a ^ 2)) (2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 19)) := by
  have room := runs.room a
  have := NeZero.mk mem.prime.ne_zero
  have degree : 2 ^ 30 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have input : 2 ^ a * (1 + p.rank * p.rank * 2 ^ a + p.rank * 2 ^ a + 1 + p.rank * 2 ^ a + 1 * 2 ^ a) ≤
      P.words [2 ^ a, p.rank] := by
    refine le_trans ?_ room
    generalize 2 ^ a = n
    ring_nf
    omega
  have output : 2 ^ a ≤ 64 * P.words [2 ^ a, p.rank] := by
    have : 2 ^ a * 1 ≤ P.words [2 ^ a, p.rank] := le_trans (Nat.mul_le_mul_left _ (by omega)) input
    omega
  have draws := draws_encryption (p := p) (n := 2 ^ a) (q := q)
  rw [show binomial p.η₂ = binomial 2 by rw [second]] at draws
  have le_two := h.le_two
  have le_word := h.le_word
  refine forAllButFraction_of_pow_le (by exact_mod_cast rare)
    (h.meets.count_le_rounded mem ha (log2_le high) draws fun x listed one => ?_)
  rw [successProb_eq]
  exact le_trans (by norm_num) (runs.output hs (by omega) output (sure_messageText h (by omega) high hd (by omega)
    (fun x => abs_le.2 (mem.range x)) message x.1 x.2 input listed (by rw [second]; exact one)))

/-- The rule for `uBits` can be met at every modulus. -/
theorem exists_uBits (hp : p ∈ parameterSets) {n : ℕ} (high : q ≤ 2 ^ n) :
    ∃ uBits ≤ n, 2 ^ p.du * q ≤ 3329 * 2 ^ uBits := by
  refine ⟨n, le_rfl, Nat.mul_le_mul ?_ high⟩
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Message recovery in the families of ML-KEM-512, -768 and -1024 for `n ≥ 2^30` and all coins but `2^(-n / 2^19)`,
by ONE program, which executes `messageText`. Nothing is assumed. -/
theorem exists_messageFinder : ∃ᵈ (P : Source) (c : ℕ), ExecutesMessageText P.long.withCoin ∧
    ∀ p ∈ parameterSets, ∀ a, 30 ≤ a → ∀ q ∈ Set.Icc (13 * 2 ^ a) (2 ^ 2 ^ a), q.Prime →
      ∀ uBits ≤ 2 ^ a, 2 ^ p.du * q ≤ 3329 * 2 ^ uBits → ∀ message,
        QuantumProgram.SolvesAllInstancesButFraction P.long.withCoin (messageRecovery p (2 ^ a) q uBits message)
          [2 ^ a, p.rank] (2 ^ (c * a ^ 2)) (2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 19)) := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have hs := budgeted.certifies
  have pos : 1 ≤ 25 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice hs (r₁ := 2) (r₂ := 3) (r₃ := 4) pos
    (oracular_messageText (k := 2) (η₁ := 3) (B := 2 + 2) (dv := 4) pos KEM.messageNumbers512.meets.numbers_sqrt)
    (oracular_messageText (k := 3) (η₁ := 2) (B := 2 + 2) (dv := 4) pos KEM.messageNumbers768.meets.numbers_sqrt)
    (oracular_messageText (k := 4) (η₁ := 2) (B := 2 + 1) (dv := 5) pos KEM.messageNumbers1024.meets.numbers_sqrt)
    (by decide) (by decide) (by decide)
  replace first := first.mono (Q' := (2 + 1) ^ 2) (by decide)
  replace second := second.mono (Q' := (3 + 1) ^ 2) (by decide)
  have cases {p} (hp : p ∈ parameterSets) : p = ⟨2, 3, 2, 10, 4⟩ ∨ p = ⟨3, 2, 2, 10, 4⟩ ∨ p = ⟨4, 2, 2, 11, 5⟩ := by
    simpa [parameterSets] using hp
  refine ⟨P, c, listsTwice budgeted (c := c) fun p hp => ?_, fun p hp a ha q ⟨low, high⟩ prime uBits hd fine => ?_⟩
  · rcases cases hp with rfl | rfl | rfl
    exacts [first, second, third]
  have degree : 8 ≤ a := by omega
  rcases cases hp with rfl | rfl | rfl
  · exact solves_of_runs (R := 2) hs rfl first KEM.messageNumbers512 (by norm_num) ha low high hd
      (member_ten degree prime low fine)
  · exact solves_of_runs (R := 2) hs rfl second KEM.messageNumbers768 (by norm_num) ha low high hd
      (member_ten degree prime low fine)
  · exact solves_of_runs (R := 1) hs rfl third KEM.messageNumbers1024 (by norm_num) ha low high hd
      (member_eleven degree prime low fine)

end QL.Minimal.MLKEMLike
