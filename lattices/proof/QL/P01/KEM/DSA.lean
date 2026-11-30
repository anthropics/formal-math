/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Poly
public import QL.P01.KEM.Table
import QL.Cited.FIPS204.Main
import QL.Algebra.Negacyclic.Norm

/-! # ML-DSA: signing with another decomposition of `s₂ - t_l`; signing keys in the families with `n ≥ 2^30` -/

public section

namespace QL.DSA

open MLWE KEM

/-! ## Section 12.5, «Samples in ML-KEM and ML-DSA», third item: signing with another decomposition of `s₂ - t_l` -/

section

variable {n q k l η : ℕ} {C : Type}

private theorem red_centered [NeZero q] (v : Fin k → KEM.Arr n q) : red q (centered v) = v :=
  funext₂ fun _ _ => cast_modPm _

variable [NeZero n]

/-- `‖c s‖∞ ≤ τ η`. -/
private theorem abs_coef_mul_le_of_ball {c x : Negacyclic ℤ n} {τ η : ℕ} (h₁ : ∀ j, |c.coefficients j| ≤ 1)
    (h₂ : (Finset.univ.filter fun j => c.coefficients j ≠ 0).card ≤ τ) (h : ∀ j, |x.coefficients j| ≤ η) (j) :
    |(c * x).coefficients j| ≤ τ * η := by
  refine (Negacyclic.abs_coefficients_mul_le c x h j).trans (mul_le_mul_of_nonneg_right ?_ η.cast_nonneg)
  rw [← Finset.sum_filter_of_ne fun i _ (hi : |c.coefficients i| ≠ 0) => abs_ne_zero.1 hi]
  exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ => h₁ i).trans (by simpa using h₂)

namespace IsRoot

variable {a : ℕ} {ζ : ZMod q} (h : IsRoot a ζ) (S : Signing (2 ^ a) q k C)
include h

/-- Every signature that a round makes with `(s₁, s₂, t₀)` is accepted for `(A, t₁)`, if `A s₁ + s₂ = 2^13 t₁ + t₀`
modulo `q` and `‖s₂‖∞ ≤ η`. -/
private theorem accepts {A : Fin k → Fin l → KEM.Arr (2 ^ a) q} {s₁ : Fin l → Fin (2 ^ a) → ℤ}
    {s₂ t₀ t₁ : Fin k → Fin (2 ^ a) → ℤ}
    (ht : mulVec ζ A (red q s₁) + red q s₂ = red q (fun i j => t₁ i j * 2 ^ 13) + red q t₀)
    (hs : ∀ i j, |s₂ i j| ≤ η) {y σ} (hσ : S.Returns ζ η A s₁ s₂ t₀ y σ) : S.Accepts ζ η A t₁ σ := by
  obtain ⟨m, hm⟩ := S.dvd
  have hq := h.prime.one_lt
  have : NeZero q := ⟨by omega⟩
  have hγ : 0 < S.γ₂ := Nat.pos_of_ne_zero fun h => by rw [h] at hm; omega
  have hm₀ : (0 : ℤ) < m := Int.natCast_pos.2 (Nat.pos_of_ne_zero fun h => by rw [h] at hm; omega)
  replace hq : (q : ℤ) = 2 * S.γ₂ * m + 1 := by exact_mod_cast (show q = 2 * S.γ₂ * m + 1 by omega)
  obtain ⟨short, low, small, few, rfl⟩ := hσ
  refine ⟨few, short, congrArg S.hash (funext₂ fun i j => ?_)⟩
  generalize S.hash _ = c at *
  let times (v : Fin k → Fin (2 ^ a) → ℤ) := scale ζ (fun j => S.ball c j) (red q v)
  have verifier_eq : mulVec ζ A (y + scale ζ (fun j => S.ball c j) (red q s₁)) - times (fun i j => t₁ i j * 2 ^ 13) =
      mulVec ζ A y - times s₂ + times t₀ := by
    apply polys_injective
    replace ht := congrArg polys ht
    simp only [times, polys_add, polys_sub, h.polys_mulVec, h.polys_scale] at ht ⊢
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, eq_sub_of_add_eq ht]
    module
  let r := (mulVec ζ A y - times s₂) i j
  let ct₀ := times t₀ i j
  have cs₂_eq : times s₂ i j = (ofCoefficients (S.ball c) * polys s₂ i).coefficients j := by
    rw [← Negacyclic.coefficients_reduce, map_mul (Negacyclic.reduceCoefficients q),
      ← congrFun (coef_polys (times s₂) i) j, h.polys_scale, polys_red]
    rfl
  have cs₂_le : |(ofCoefficients (S.ball c) * polys s₂ i).coefficients j| ≤ S.τ * η :=
    abs_coef_mul_le_of_ball (by simpa using S.abs_le c) (by simpa using S.card_le c) (by simpa [polys] using hs i) j
  have same_high : highBits S.γ₂ (mulVec ζ A y i j) = highBits S.γ₂ r := by
    rw [← highBits_add (r := r) hq hγ hm₀ cs₂_le (low i j), ← cs₂_eq]
    simp only [r, Pi.sub_apply, sub_add_cancel]
  have hint : useHint S.γ₂ (makeHint S.γ₂ (-ct₀) (r + ct₀)) (r + ct₀) = highBits S.γ₂ r := by
    have moved := useHint_makeHint hq hγ hm₀ (r + ct₀) (z := -modPm ct₀.val q) ((abs_neg _).trans_lt (small i j))
    rwa [Int.cast_neg, cast_modPm, add_neg_cancel_right] at moved
  dsimp only
  rw [red_centered, verifier_eq]
  exact same_high.trans hint.symm

/-- Section 12.5, «Samples in ML-KEM and ML-DSA», third item, last sentence: for a key `t = A s₁ + s₂`,
`(t₁, t_l) = Power2Round(t)` (Algorithm 6, lines 5 and 6), signing with `(s₁, s₂', t_l')` is correct for every
decomposition `s₂ - t_l = s₂' - t_l'` in which the coefficients of `s₂'` lie in `[-η, η]`. The range of `t_l'` is not
needed here; the standard needs it for the encoding of the private key. -/
theorem accepts_of_decomposition (c : Coins (2 ^ a) q k l η) {s₂' t₀'} (hd : c.s₂ - c.t₀ ζ = s₂' - t₀')
    (hs : ∀ i j, |s₂' i j| ≤ η) {y σ} (hσ : S.Returns ζ η c.1 c.s₁ s₂' t₀' y σ) : S.Accepts ζ η c.1 (c.t₁ ζ) σ := by
  have := NeZero.mk h.prime.ne_zero
  refine h.accepts S (funext₂ fun i j => ?_) hs hσ
  have split : (mulVec ζ c.1 (red q c.s₁) + red q c.s₂) i j = (c.t₁ ζ i j * 2 ^ 13 + c.t₀ ζ i j : ℤ) :=
    (power2Round_spec 13 (c.t ζ i j)).1
  have same : ((c.s₂ - c.t₀ ζ) i j : ZMod q) = (s₂' - t₀') i j := by rw [hd]
  simp only [red, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub] at split same ⊢
  linear_combination split - same

/-- A key with the public key and the `s₁` of `c` replaces `c`: every key that key generation makes signs correctly. -/
theorem replaces {c' c : Coins (2 ^ a) q k l η} (hp : c'.pk ζ = c.pk ζ) (hs : c'.s₁ = c.s₁) : Replaces ζ c' c := by
  have := NeZero.mk h.prime.ne_zero
  obtain ⟨h₁, h₂⟩ := c.eq_of_pk ζ hp
  refine ⟨hp, hs, fun _ S _ _ hσ => ?_⟩
  rw [← h₁, ← h₂]
  exact h.accepts_of_decomposition S c' rfl (coefLe_s₂ c') hσ

end IsRoot

theorem signingIsCorrect : SigningIsCorrect := fun _ _ _ _ _ _ c _ _ hq hζ hd hs _ _ S _ _ =>
  IsRoot.accepts_of_decomposition ⟨hq, hζ⟩ S c hd hs

end

/-! ## Signing keys in the families -/

section

variable {a q k l η : ℕ} [NeZero q] {ζ : ZMod q} (h : IsRoot a ζ) (c : DSA.Coins (2 ^ a) q k l η)
include h

/-- `2^13 t₁` is the rounded sample. -/
private theorem IsRoot.highSample_pk : highSample q l (c.pk ζ) = MLWE.sample (matOf (nttInv ζ) c.1) (polys c.s₁)
    (roundedErr (fun y => -lowPart y) (matOf (nttInv ζ) c.1) (polys c.s₁) (polys c.s₂)) := by
  have ht : polys (c.t ζ) = MLWE.sample (matOf (nttInv ζ) c.1) (polys c.s₁) (polys c.s₂) := by
    rw [Coins.t, polys_add, h.polys_mulVec, polys_red, polys_red, MLWE.sample]
  refine Eq.trans (funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)) (isSolution_highPart ..)
  have e := decodeHigh_pk ζ c i j
  simp only [Coins.t₁, power2Round_eq] at e
  simp only [highSample, ← ht, coef_polys, Negacyclic.coefficients_reduce, Pi.smul_apply, map_smul,
    MLWE.roundBy,
    Negacyclic.coefficients_ofCoefficients, smul_eq_mul, ← e]
  push_cast
  rfl

private theorem IsRoot.s₁_eq {c' : DSA.Coins (2 ^ a) q k l η} (hA : OneSmall η (η + 2 ^ 12) (matOf (nttInv ζ) c.1))
    (hp : c'.pk ζ = c.pk ζ) : c'.s₁ = c.s₁ := by
  have hs := h.highSample_pk c'
  rw [hp, (c.eq_of_pk ζ hp).1, h.highSample_pk c] at hs
  have low (y : ZMod q) : |(-lowPart y)| ≤ (2 ^ 12 : ℕ) := (abs_neg _).trans_le (abs_lowPart_le y)
  simpa only [rows_polys] using congrArg KEM.rows (hA _ _ _ _ hs.symm (by simpa using coefLe_s₁ c')
    ((coefLe_s₂ c').rows_roundedErr low _ _) (by simpa using coefLe_s₁ c) ((coefLe_s₂ c).rows_roundedErr low _ _)).1

end

private theorem fits {n q k l η : ℕ} (hl : l ≤ k) (hη : η ≤ 4) :
    k * (l * (n * q.size)) + k * (n * highLen q) ≤ bitRoom k n q ∧
      ((l + k) * (2 * η).size + 13 * k) * n + 1 ≤ bitRoom k n q := by
  have h₂ : k * (l * (n * q.size)) ≤ k * (k * (n * q.size)) := by gcongr
  have h₃ : k * (n * highLen q) ≤ k * (n * q.size) := by
    gcongr
    exact Nat.size_le_size (by omega)
  have h₄ : ((l + k) * (2 * η).size + 13 * k) * n ≤ ((k + k) * 4 + 13 * k) * n := by
    gcongr
    exact Nat.size_le.2 (by omega)
  rw [bitRoom]
  constructor <;> nlinarith [Nat.zero_le (k * n), Nat.zero_le (k * (n * q.size)), Nat.zero_le (k * (k * (n * q.size)))]

section

variable {stop} {k l η₁ : ℕ} {ωsq γ₀ η : ℚ} {P : QuasiProg} (hs : Certifies stop)
  (hP : KEM.Serves stop k P (keyText k l η₁ ωsq γ₀ η))
include hs hP

/-- A signing key is found if the list contains `s₁` and no other small vector explains the rounded sample. -/
private theorem findsKey {a q : ℕ} {ζ : ZMod q} (root : IsRoot a ζ) (hl : l ≤ k) (hη : η₁ ≤ 4)
    (r : DSA.Coins (2 ^ a) q k l η₁) {A e} (hA : A = matOf (nttInv ζ) r.1)
    (he : e = roundedErr (fun y => -lowPart y) A (polys r.s₁) (polys r.s₂))
    (sure : (listDecode A (MLWE.sample A (polys r.s₁) e) ωsq γ₀ η).Sure filtAns (Contains γ₀ (polys r.s₁, e)))
    (one : OneSmall η₁ (η₁ + 2 ^ 12) A) : Forges ζ P.prog P.steps r := by
  have := NeZero.mk root.prime.ne_zero
  intro κ T x hκ hT hx hxζ hb
  obtain ⟨pk_fits, sk_fits⟩ := fits (n := 2 ^ a) (q := q) hl hη
  refine hP.finds_of_prefix hs hκ hT hx hxζ hb (r.length_sk ζ ▸ sk_fits) (r.length_pk ζ ▸ pk_fits) fun b hb => ?_
  rw [keyText, ← r.length_pk ζ, ← List.prefix_iff_eq_take.1 hb]
  subst hA he
  have contains := sure
  rw [← root.highSample_pk r, ← decodeMat_pk ζ r] at contains
  refine (listPick_complete root.prime.two_le contains ?_).mono fun _ ⟨p, hp, e⟩ => ?_
  · simp only [rows_polys, pk_complete]
  · have replaces := root.replaces hp (root.s₁_eq r one hp)
    exact ⟨_, by rw [Coins.length_sk, Coins.length_sk], fun _ hy => ⟨_, replaces, hy⟩, e⟩

theorem keyRecoveryInFamily_of_serves {k' : ℕ} {E c₀}
    (h : (dsaKey k l η₁).Meets E c₀ ωsq γ₀ η 30 k') (hη : η₁ ≤ 4) :
    DSA.KeyRecoveryInFamily k l η₁ P.prog P.steps (2 ^ 30) k' P.K P.d P.c where
  halts _ _ _ := hP.halts
  fast := hP.fast
  never_wrong a κ T x hκ hT y hy occurs := by
    refine (hP.never_wrong hs hκ hT (good := fun g o => ∃ c : DSA.Coins (2 ^ a) (modulus κ x) k l η₁,
      c.pk (root κ x) = g ∧ c.sk (root κ x) = o) (fits h.samples hη).2 (fun b _ => ?_) y hy occurs).imp_right ?_
    · refine listPick_sound.mono fun _ h => h.imp_right ?_
      rintro ⟨-, p, hp, e⟩
      exact ⟨_, _, List.take_prefix .., Coins.length_sk .., ⟨_, hp, rfl⟩, e⟩
    · rintro ⟨_, _, ⟨c, rfl, rfl⟩, h⟩
      exact ⟨c, h⟩
  most_of_large_degree a q ζ ha hq hn hlog hζ := by
    have : NeZero q := ⟨hq.ne_zero⟩
    have root : IsRoot a ζ := ⟨hq, hζ⟩
    replace ha : 30 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 ha
    have mem := member_lowPart k l η₁ (a := a) (by omega) hq hn
    exact h.count_le_rounded mem ha hlog (draws_dsa root) fun r =>
      findsKey hs hP root h.samples hη r rfl rfl

end

theorem exists_keyRecoveryInFamily {stop} (hs : Certifies stop) (k l η₁ : ℕ) (ωsq γ₀ η : ℚ) (k' E c₀)
    (hn : (dsaKey k l η₁).Meets E c₀ ωsq γ₀ η 30 k') (hη : η₁ ≤ 4) : ∃ᵈ P : QuasiProg,
      KEM.Serves stop k P (keyText k l η₁ ωsq γ₀ η) ∧
        DSA.KeyRecoveryInFamily k l η₁ P.prog P.steps (2 ^ 30) k' P.K P.d P.c :=
  have ⟨P, hP⟩ := exists_serves hs k (reduces_keyText (k := k) (l := l) hn.numbers_sqrt)
  ⟨P, hP, keyRecoveryInFamily_of_serves hs hP hn hη⟩

end QL.DSA
