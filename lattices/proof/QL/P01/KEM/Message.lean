/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Poly
public import QL.P01.KEM.Table
import QL.Comb.List.Blocks

/-! Ciphertexts of ML-KEM as rounded samples (Section 12.5); message recovery in the families, `n ≥ 2^30`. -/

public section

namespace QL.KEM

open MLWE

section

variable {n q k d du dv η₁ η₂ B : ℕ} {ζ : ZMod q} {ek c : List Bool} {m : Fin n → Bool}
  {y : Fin k → Fin n → ℤ}

theorem near_iff {x : ZMod q} {c : ℕ} : Near d B x c ↔ ∃ z : ℤ, |z| ≤ B ∧ compress d (x + (z : ZMod q)) = c := by
  constructor
  · rintro ⟨z, hz, e⟩
    rw [List.mem_range] at hz
    exact ⟨z - B, by rw [abs_le]; omega, by rw [← e]; push_cast; rw [add_sub_assoc]⟩
  · rintro ⟨z, hz, e⟩
    rw [abs_le] at hz
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z + B by omega)
    refine ⟨w, List.mem_range.2 (by omega), ?_⟩
    rw [← e, show z = w - B by omega]
    push_cast
    rw [add_sub_assoc]

/-- The vector `y` of an encryption. -/
@[expose] def EncCoins.secret (r : EncCoins n k η₁ η₂) : Fin k → Fin n → ℤ := fun i => samplePolyCBD (r.1 i)

/-- The vector `e₁` of an encryption. -/
@[expose] def EncCoins.error (r : EncCoins n k η₁ η₂) : Fin k → Fin n → ℤ := fun i => samplePolyCBD (r.2.1 i)

/-- A string of the length of a ciphertext is determined by the numbers that are read from it. -/
private theorem eq_parts (h : c.length = k * (n * du) + n * dv) :
    (List.ofFn (firstPart (n := n) (k := k) du c)).flatMap (byteEncode du) ++
      byteEncode dv (byteDecode (n := n) dv (c.drop (k * (n * du)))) = c := by
  have first : (List.ofFn (firstPart (n := n) (k := k) du c)).flatMap (byteEncode du) = c.take (k * (n * du)) :=
    flatMap_blocks (fun _ => byteEncode_byteDecode) (by omega)
  rw [first, byteEncode_byteDecode (by simp; omega), List.take_of_length_le (l := c.drop _) (by simp; omega),
    List.take_append_drop]

variable [NeZero n] {r : EncCoins n k η₁ η₂}

theorem firstPart_encrypt :
    firstPart du (encrypt du dv ζ ek m r) = fun i j =>
      compress du (maskVec ζ ek r.secret i j + (r.error i j : ZMod q)) :=
  firstPart_flatMap (F := fun (f : Arr n q) j => compress du (f j)) (fun _ _ => compress_lt _) _

theorem secondPart_encrypt : byteDecode dv ((encrypt du dv ζ ek m r).drop (k * (n * du))) =
    fun j => compress dv (mask ζ ek r.secret j + (samplePolyCBD r.2.2 j : ZMod q) + decompress q 1 (m j).toNat) := by
  rw [encrypt, List.drop_left' (List.length_flatMap_ofFn (fun _ => length_byteEncode _) _),
    ← List.append_nil (byteEncode ..)]
  exact byteDecode_byteEncode (fun _ => compress_lt _) _

/-- A string that `Opens` under `y` is an encryption of the message that is computed from it. -/
theorem Opens.exists_encrypt (h : Opens η₁ η₂ du dv ζ ek c y) (hc : c.length = k * (n * du) + n * dv) :
    ∃ r : EncCoins n k η₁ η₂, encrypt du dv ζ ek (message dv ζ ek (c.drop (k * (n * du))) y) r = c := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  simp only [near_iff] at h₁ h₂
  choose e₁ he₁ h₁ using h₁
  choose e₂ he₂ h₂ using h₂
  choose b₀ hb₀ using fun i => exists_samplePolyCBD (h₀ i)
  choose b₁ hb₁ using fun i => exists_samplePolyCBD (he₁ i)
  obtain ⟨b₂, hb₂⟩ := exists_samplePolyCBD he₂
  refine ⟨(b₀, b₁, b₂), ?_⟩
  have hy : EncCoins.secret (b₀, b₁, b₂) = y := funext hb₀
  rw [← eq_parts length_encrypt, firstPart_encrypt, secondPart_encrypt, hy]
  refine .trans ?_ (eq_parts hc)
  congr 3
  · funext i j
    rw [← h₁, EncCoins.error, hb₁, maskVec]
  · funext j
    rw [← h₂, hb₂, add_right_comm]

theorem message_encrypt (hv : 2 ≤ dv) (hq : 8 * η₂ + 12 ≤ q) :
    message dv ζ ek ((encrypt du dv ζ ek m r).drop (k * (n * du))) r.secret = m := by
  have : NeZero q := ⟨by omega⟩
  funext j
  set v := mask ζ ek r.secret j + (samplePolyCBD r.2.2 j : ZMod q) + decompress q 1 (m j).toNat
  have h₁ : |samplePolyCBD r.2.2 j| ≤ η₂ := coefLe_samplePolyCBD (k := 1) (fun _ => r.2.2) 0 j
  have h₂ : 8 * |roundErr dv v| ≤ q + 4 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hv
    have h := abs_roundErr_le (d := 2 + i) v
    have h' : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    rw [pow_succ, pow_add] at h
    refine le_of_mul_le_mul_left (a := 2 ^ i) ?_ (by positivity)
    nlinarith [Int.natCast_nonneg q]
  have e : decompress q dv (compress dv v) - mask ζ ek r.secret j =
      decompress q 1 (m j).toNat + ((samplePolyCBD r.2.2 j - roundErr dv v : ℤ) : ZMod q) := by
    rw [decompress_compress]
    push_cast
    ring
  have h₃ := abs_sub (samplePolyCBD r.2.2 j) (roundErr dv v)
  rw [message, congrFun secondPart_encrypt j, e, compress_one _ (by omega)]
  cases m j <;> rfl

/-- PAPER. Section 12.5, samples in ML-KEM, second item: «the message is computed from the ciphertext, `t` and `y`». -/
theorem message_of_ciphertext {n : ℕ} [NeZero n] {m : Fin n → Bool} {r : EncCoins n k η₁ η₂} (hv : 2 ≤ dv)
    (hq : 8 * η₂ + 12 ≤ q) :
    message dv ζ ek ((encrypt du dv ζ ek m r).drop (k * (n * du))) (fun i => samplePolyCBD (r.1 i)) = m :=
  message_encrypt hv hq

/-- An encryption `Opens` under its own `y`. -/
theorem opens_encrypt (hv : 2 ≤ dv) (hq : 8 * η₂ + 12 ≤ q) :
    Opens η₁ η₂ du dv ζ ek (encrypt du dv ζ ek m r) r.secret := by
  refine ⟨coefLe_samplePolyCBD _, fun i j => near_iff.2 ⟨_, coefLe_samplePolyCBD r.2.1 i j, ?_⟩,
    fun j => near_iff.2 ⟨_, coefLe_samplePolyCBD (k := 1) (fun _ => r.2.2) 0 j, ?_⟩⟩
  · rw [firstPart_encrypt]
    rfl
  · rw [message_encrypt hv hq, secondPart_encrypt, add_right_comm]

end

section

variable {a q k du dv η₁ η₂ : ℕ} {ζ : ZMod q} {ek c : List Bool} {y : Fin k → Negacyclic ℤ (2 ^ a)}

private theorem IsRoot.received_eq (h : IsRoot a ζ) {e : Fin k → Fin (2 ^ a) → ℤ}
    (he : firstPart du c = fun i j => compress du (maskVec ζ ek (rows y) i j + (e i j : ZMod q))) :
    IsSolution (matOf (nttInv ζ) fun i j => decodeMat 1 ek j i) (received q du c) y
      (roundedErr (fun x => -roundErr du x) (matOf (nttInv ζ) fun i j => decodeMat 1 ek j i) y (polys e)) := by
  funext i
  refine Negacyclic.coefficients_injective (funext fun j => ?_)
  have := congrArg (Negacyclic.coefficients <| · i) (h.polys_mulVecNTT (fun i j => decodeMat 1 ek j i) (rows y))
  simp only [polys_rows, coef_polys, Function.comp] at this
  simp [received, he, MLWE.sample, roundedErr, MLWE.roundBy, ← this, polys, decompress_compress, maskVec, mulVecNTT,
    sub_eq_add_neg, add_assoc]

/-- A ciphertext gives rounded samples with `χ = -c`, where `c` is the rounding error. -/
theorem IsRoot.received_encrypt (h : IsRoot a ζ) (m : Fin (2 ^ a) → Bool) (r : EncCoins (2 ^ a) k η₁ η₂) :
    received q du (encrypt du dv ζ ek m r) = MLWE.sample (matOf (nttInv ζ) fun i j => decodeMat 1 ek j i)
    (polys r.secret)
      (roundedErr (fun x => -roundErr du x) (matOf (nttInv ζ) fun i j => decodeMat 1 ek j i) (polys r.secret)
        (polys r.error)) :=
  h.received_eq (by rw [firstPart_encrypt, rows_polys])

open Matrix in
/-- PAPER. Section 12.5, samples in ML-KEM, second item: a ciphertext determines `u = ŭ - c(ŭ)` for `ŭ = Aᵀ y + e₁`,
where `c(ŭ)` is the rounding error. -/
theorem received_of_ciphertext (ha : 1 ≤ a) (hq : q.Prime) (hζ : IsPrimitiveRoot ζ (2 ^ a)) (m : Fin (2 ^ a) → Bool)
    (r : EncCoins (2 ^ a) k η₁ η₂) :
    let A : Matrix (Fin k) (Fin k) (NegacyclicMod (2 ^ a) q) := matOf (nttInv ζ) (decodeMat 1 ek)
    let ŭ := Aᵀ *ᵥ reduceVector q (polys fun i => samplePolyCBD (r.1 i)) +
      reduceVector q (polys fun i => samplePolyCBD (r.2.1 i))
    received q du (encrypt du dv ζ ek m r) =
      ŭ - reduceVector q (polys fun i j => roundErr du ((ŭ i).coefficients j)) := by
  intro A ŭ
  refine ((IsRoot.mk ha hq hζ).received_encrypt m r).trans ?_
  change Aᵀ *ᵥ reduceVector q (polys fun i => samplePolyCBD (r.1 i)) +
    reduceVector q ((polys fun i => samplePolyCBD (r.2.1 i)) + MLWE.roundBy (fun x => -roundErr du x) ŭ) = _
  refine funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)
  simp [MLWE.roundBy, ŭ, polys, sub_eq_add_neg, add_assoc]

/-- If the matrix has at most one small solution, the string `Opens` under at most one `y`. -/
theorem Opens.unique (h : IsRoot a ζ) {R : ℕ} (hR : ∀ x : ZMod q, |roundErr du x| ≤ R)
    (hA : OneSmall η₁ (η₂ + R) (matOf (n := 2 ^ a) (nttInv ζ) fun i j : Fin k => decodeMat 1 ek j i))
    {y' : Fin k → Negacyclic ℤ (2 ^ a)}
    (hy : Opens η₁ η₂ du dv ζ ek c (rows y)) (hy' : Opens η₁ η₂ du dv ζ ek c (rows y')) : y = y' := by
  have h₁ := hy.2.1
  have h₂ := hy'.2.1
  simp only [near_iff] at h₁ h₂
  choose e he h₁ using h₁
  choose e' he' h₂ using h₂
  have hχ (x : ZMod q) : |(-roundErr du x)| ≤ R := by rw [abs_neg]; exact hR x
  exact (hA _ _ _ _ ((h.received_eq (funext₂ h₁).symm).symm.trans (h.received_eq (funext₂ h₂).symm)) hy.1
    (CoefLe.rows_roundedErr he hχ _ _) hy'.1 (CoefLe.rows_roundedErr he' hχ _ _)).1

end

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
  {k η₁ dv R a₀ k' : ℕ} {M ωsq γ₀ η : ℚ} {E : ErrParams}
  {c₀ : ℝ} {P : QuasiProg}

/-- What is used of a family of ciphertexts. -/
structure MessageNumbers (k η₁ dv R a₀ k' : ℕ) (M : ℚ) (E : ErrParams) (c₀ : ℝ) (ωsq γ₀ η : ℚ) : Prop where
  meets : (kemCipher k η₁ R M).Meets E c₀ ωsq γ₀ η a₀ k'
  le_two : R ≤ 2
  two_le : 2 ≤ dv
  le_word : dv ≤ 64

theorem messageNumbers512 :
    MessageNumbers 2 3 4 2 30 (2 ^ 18) (3076 / 3329) errCipher512 0.86 (193 / 150) (171 / 125) (1 / 80) := by
  refine ⟨meets_cipher512, ?_, ?_, ?_⟩ <;> norm_num

theorem messageNumbers768 :
    MessageNumbers 3 2 4 2 30 (2 ^ 19) (3076 / 3329) errCipher768 0.86 (193 / 100) (1241 / 1000) (1 / 128) := by
  refine ⟨meets_cipher768, ?_, ?_, ?_⟩ <;> norm_num

theorem messageNumbers1024 :
    MessageNumbers 4 2 5 1 30 (2 ^ 19) (1281 / 3329) errCipher1024 0.86 (1387 / 1000) (117 / 100) (1 / 200) := by
  refine ⟨meets_cipher1024, ?_, ?_, ?_⟩ <;> norm_num

variable (hs : Certifies stop) (h : MessageNumbers k η₁ dv R a₀ k' M E c₀ ωsq γ₀ η)
  (hP : Serves stop k P (messageText k η₁ 2 dv ωsq γ₀ η))

include hs h hP in
/-- The message is found if the list contains `y` and no other vector opens the ciphertext. -/
private theorem Serves.recovers_message {a q du : ℕ} {ζ : ZMod q} (root : IsRoot a ζ) (hq : 8 * 2 + 12 ≤ q)
    (hu : du ≤ q.size) (hR : ∀ x : ZMod q, |roundErr du x| ≤ R) (m : Fin (2 ^ a) → Bool)
    (r : Coins (2 ^ a) q k η₁) (ρ : EncCoins (2 ^ a) k η₁ 2) {A e} (hA : A = matOf (nttInv ζ) fun i j => r.1 j i)
    (he : e = roundedErr (fun x => -roundErr du x) A (polys ρ.secret) (polys ρ.error))
    (sure : (listDecode A (MLWE.sample A (polys ρ.secret) e) ωsq γ₀ η).Sure filtAns (Contains γ₀ (polys ρ.secret, e)))
    (one : OneSmall η₁ (2 + R) A) :
    Recovers P.prog P.steps (2 ^ a) ζ (given q du (r.ek ζ) (encrypt du dv ζ (r.ek ζ) m ρ)) (List.ofFn m) := by
  have : NeZero q := ⟨by omega⟩
  intro κ T x hκ hT hx hxζ hb
  refine hP.finds_of_prefix hs hκ hT hx hxζ hb (by simpa using succ_le_room)
    (length_given_le (r.length_ek ζ) length_encrypt hu h.le_word) fun b hb => ?_
  obtain ⟨e₁, e₂, e₃⟩ := read_given hb hu (r.length_ek ζ) length_encrypt
  simp only [messageText, e₁, e₂, e₃]
  rw [← decodeMat_ek ζ r] at hA
  subst hA he
  have opens := opens_encrypt (du := du) (ζ := ζ) (ek := r.ek ζ) (m := m) (r := ρ) h.two_le hq
  rw [← rows_polys ρ.secret] at opens
  rw [← root.received_encrypt (dv := dv) (m := m)] at sure
  have two : 2 ≤ q := by omega
  refine (listPick_complete ⟨two, hu⟩ sure ?_).mono fun _ ⟨p, hp, e⟩ => ?_
  · exact opens
  rw [Opens.unique root hR one hp opens, rows_polys, message_encrypt h.two_le hq] at e
  exact ⟨_, rfl, fun _ => id, e⟩

include hs h hP in
theorem Serves.messageRecoveryInFamily :
    MessageRecoveryInFamily k η₁ 2 dv R (1.005 * M) P.prog P.steps (2 ^ a₀) k' P.K P.d P.c where
  halts _ _ _ := hP.halts
  fast := hP.fast
  never_wrong a κ T x hκ hT y hy occurs := by
    refine (hP.never_wrong hs hκ hT (good := fun g o => ∃ (du : ℕ) (ek : List Bool) (m : Fin (2 ^ a) → Bool)
      (ρ : EncCoins (2 ^ a) k η₁ 2), du ≤ (modulus κ x).size ∧
        ek.length = (k + 1) * (k * (2 ^ a * (modulus κ x).size)) ∧
        given (modulus κ x) du ek (encrypt du dv (root κ x : ZMod (modulus κ x)) ek m ρ) = g ∧ List.ofFn m = o)
      succ_le_room
      (fun b hb => ?_) y hy occurs).imp_right ?_
    · refine listPick_sound.mono fun _ h' => h'.imp_right ?_
      rintro ⟨⟨-, hu⟩, p, hp, e⟩
      obtain ⟨hek, hc, hg⟩ := given_prefix hb hu h.le_word
      obtain ⟨ρ, hρ⟩ := hp.exists_encrypt hc
      exact ⟨_, _, hg, by simp, ⟨_, _, _, ρ, hu, hek, by rw [hρ], rfl⟩, e⟩
    · rintro ⟨_, _, ⟨du, ek, m, ρ, h₁, h₂, rfl, rfl⟩, h⟩
      exact ⟨du, ek, m, ρ, h₁, h₂, h⟩
  most_of_large_degree a q du ζ m ha hq hn hlog hζ hu hR hM := by
    have : NeZero q := ⟨hq.ne_zero⟩
    replace ha : a₀ ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 ha
    have ha' : 29 ≤ a := h.meets.le_degree.trans ha
    have root : IsRoot a ζ := ⟨by omega, hq, hζ⟩
    have mem : (kemCipher k η₁ R M).Member a fun x : ZMod q => -roundErr du x :=
      member_kemCipher k η₁ (by omega) hq hn hR hM
    have h28 : 8 * 2 + 12 ≤ q := by have := Nat.pow_le_pow_right two_pos ha'; omega
    exact h.meets.count_le_rounded mem ha hlog root.draws_enc fun c =>
      hP.recovers_message hs h root h28 hu hR m c.1 c.2 rfl rfl

theorem exists_messageRecoveryInFamily {stop} (hs : Certifies stop) (k η₁ dv : ℕ) (ωsq γ₀ η : ℚ) (R a₀ k' M E c₀)
    (hn : MessageNumbers k η₁ dv R a₀ k' M E c₀ ωsq γ₀ η) :
    ∃ᵈ P : QuasiProg, Serves stop k P (messageText k η₁ 2 dv ωsq γ₀ η) ∧
      MessageRecoveryInFamily k η₁ 2 dv R (1.005 * M) P.prog P.steps (2 ^ a₀) k' P.K P.d P.c :=
  have ⟨P, hP⟩ := exists_serves hs k (reduces_messageText (k := k) hn.meets.numbers_sqrt)
  ⟨P, hP, hP.messageRecoveryInFamily hs hn⟩

end QL.KEM
