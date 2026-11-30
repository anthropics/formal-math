/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.KEM.Poly
public import QL.P01.KEM.Table
public import QL.P01.KEM.Text

/-! Key recovery in the families of ML-KEM, `n ≥ 2^29`. -/

public section

namespace QL.KEM

open MLWE

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
  {k η₁ η₂ dv a₀ k' : ℕ} {γ₀ η : ℚ} {E : ErrParams} {c₀ : ℝ}
  {P : QuasiProg}

/-- What is used of a family of keys; the bound of Theorem C (a) is at most `2^(-n/k')`. -/
structure KeyNumbers (k η₁ a₀ k' : ℕ) (E : ErrParams) (c₀ : ℝ) (γ₀ η : ℚ) : Prop where
  meets : (kemKey k η₁).Meets E c₀ 1 γ₀ η a₀ (2 * k')
  tail : Decays k' (k + k) η (E.B₀ ^ 4)

theorem keyNumbers512 : KeyNumbers 2 3 29 (2 ^ 15) errKey512 0.86 (291 / 200) (1 / 64) :=
  ⟨meets_key512, by norm_num [errKey512, errOf, decays_iff]⟩

theorem keyNumbers768 : KeyNumbers 3 2 29 (2 ^ 8) errKey768 0.86 (137 / 100) (1 / 10) :=
  ⟨meets_key768, by norm_num [errKey768, errOf, decays_iff]⟩

theorem keyNumbers1024 : KeyNumbers 4 2 29 (2 ^ 17) errKey768 0.86 (1271 / 1000) (1 / 256) :=
  ⟨meets_key1024, by norm_num [errKey768, errOf, decays_iff]⟩

private theorem Explains.exists_coins {n q : ℕ} [NeZero n] {ζ : ZMod q} {ek : List Bool} {s e : Fin k → Fin n → ℤ}
    (h : Explains η₁ ζ ek s e) : ∃ c : Coins n q k η₁, c.ek ζ = ek ∧ c.dk ζ = encodeVec (nttVec ζ s) := by
  obtain ⟨hs, he, hb⟩ := h
  choose s hs using fun i => exists_samplePolyCBD (hs i)
  choose e he using fun i => exists_samplePolyCBD (he i)
  exact ⟨(decodeMat 1 ek, s, e), by rwa [← funext hs, ← funext he] at hb, by rw [← funext hs]; rfl⟩

private theorem solveKey_sound {n q : ℕ} [NeZero n] {ζ : ZMod q} {ek : List Bool} :
    (solveKey n k η₁ γ₀ η ζ ek).Sure filtAns fun l =>
      l = [] ∨ ∃ c : Coins n q k η₁, c.ek ζ = ek ∧ l = c.dk ζ ++ [true] :=
  listPick_sound.mono fun _ h => h.imp_right fun ⟨_, _, hp, e⟩ =>
    have ⟨c, h₁, h₂⟩ := hp.exists_coins
    ⟨c, h₁, h₂ ▸ e⟩

variable {a q : ℕ} {ζ : ZMod q}

theorem IsRoot.isSolution_key (h : IsRoot a ζ) (c : Coins (2 ^ a) q k η₁) :
    IsSolution (matOf (nttInv ζ) (decodeMat 1 (c.ek ζ))) (polys (nttInv ζ ∘ decodeVec (c.ek ζ))) (polys c.s)
      (polys c.e) ∧ polys (nttInv ζ ∘ decodeVec (c.dk ζ)) = reduceVector q (polys c.s) := by
  have := NeZero.mk h.prime.ne_zero
  refine ⟨?_, by rw [decodeVec_dk, h.polys_nttVec]⟩
  rw [IsSolution, decodeMat_ek, Coins.ek, decodeVec_encodeVec, MLWE.sample, ← h.polys_mulVecNTT, ← h.polys_nttVec c.e,
    ← polys_add]
  exact congrArg polys (funext fun _ => h.isNTT.inv_add ..)

open Matrix in
/-- PAPER. Section 12.5, samples in ML-KEM, first item: the decryption key encodes the vector `s` of a solution `(s, e)`
of `t = A s + e`. -/
theorem secret_of_key (ha : 1 ≤ a) (hq : q.Prime) (hζ : IsPrimitiveRoot ζ (2 ^ a)) (c : Coins (2 ^ a) q k η₁) :
    let A : Matrix (Fin k) (Fin k) (NegacyclicMod (2 ^ a) q) := matOf (nttInv ζ) (decodeMat 1 (c.ek ζ))
    let t : Fin k → NegacyclicMod (2 ^ a) q := polys (nttInv ζ ∘ decodeVec (c.ek ζ))
    t = A *ᵥ reduceVector q (polys c.s) + reduceVector q (polys c.e) ∧
      polys (nttInv ζ ∘ decodeVec (c.dk ζ)) = reduceVector q (polys c.s) :=
  (IsRoot.mk ha hq hζ).isSolution_key c

/-- The list of Theorem C contains `(s, e)`, and `ek` determines `dk`. -/
structure Picks (γ₀ η : ℚ) (ζ : ZMod q) (r : Coins (2 ^ a) q k η₁) : Prop where
  isRoot : IsRoot a ζ
  contains : (listDecode (matOf (nttInv ζ) r.1) (MLWE.sample (matOf (nttInv ζ) r.1) (polys r.s) (polys r.e)) 1
    γ₀ η).Sure
    filtAns (Contains γ₀ (polys r.s, polys r.e))
  unique : ∀ r' : Coins (2 ^ a) q k η₁, r'.ek ζ = r.ek ζ → r'.dk ζ = r.dk ζ

private theorem Picks.solveKey {r : Coins (2 ^ a) q k η₁} (h : Picks γ₀ η ζ r) :
    (solveKey (2 ^ a) k η₁ γ₀ η ζ (r.ek ζ)).Sure filtAns (· = r.dk ζ ++ [true]) := by
  have := NeZero.mk h.isRoot.prime.ne_zero
  refine (listPick_complete h.isRoot.prime.two_le (p₀ := (polys r.s, polys r.e)) ?_ ?_).mono fun _ ⟨_, hp, e⟩ => ?_
  · rw [(h.isRoot.isSolution_key r).1, decodeMat_ek]
    exact h.contains
  · rw [rows_polys, rows_polys]
    exact ⟨coefLe_samplePolyCBD _, coefLe_samplePolyCBD _, by rw [decodeMat_ek]; rfl⟩
  · obtain ⟨c, h₁, h₂⟩ := hp.exists_coins
    rw [e, ← h₂, h.unique c h₁]

theorem OneSmall.dk_eq (hζ : IsRoot a ζ) {r : Coins (2 ^ a) q k η₁} (h : OneSmall η₁ η₁ (matOf (nttInv ζ) r.1))
    (r' : Coins (2 ^ a) q k η₁) (e : r'.ek ζ = r.ek ζ) : r'.dk ζ = r.dk ζ := by
  have := NeZero.mk hζ.prime.ne_zero
  have hs := (hζ.isSolution_key r').1
  rw [e, IsSolution, (hζ.isSolution_key r).1, decodeMat_ek] at hs
  have small (b : Fin k → Fin (2 ^ a * (2 * η₁)) → Bool) : CoefLe η₁ (rows (polys fun i => samplePolyCBD (b i))) :=
    (rows_polys fun i => samplePolyCBD (b i)).symm ▸ coefLe_samplePolyCBD b
  have := congrArg rows (h _ _ _ _ hs (small _) (small _) (small _) (small _)).1
  rw [Coins.dk, Coins.dk, ← rows_polys r'.s, ← this, rows_polys]

/-- `dk` is picked for all keys but `2^(-n/k')`. -/
private theorem KeyNumbers.picks_most (h : KeyNumbers k η₁ a₀ k' E c₀ γ₀ η) (ha : 2 ^ a₀ ≤ 2 ^ a) (hq : q.Prime)
    (h13 : 13 * 2 ^ a ≤ q) (hlog : q.log2 ≤ 2 ^ a) (hζ : IsPrimitiveRoot ζ (2 ^ a)) {good : Coins (2 ^ a) q k η₁ → Prop}
    (hg : ∀ r, Picks γ₀ η ζ r → good r) :
    2 ^ 2 ^ a * Nat.card {r // ¬good r} ^ k' ≤ Nat.card (Coins (2 ^ a) q k η₁) ^ k' := by
  have := NeZero.mk hq.ne_zero
  have ha' : a₀ ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 ha
  have large : 29 ≤ a := h.meets.le_degree.trans ha'
  replace hζ : IsRoot a ζ := ⟨by omega, hq, hζ⟩
  have mem : (kemKey k η₁).Member a (0 : ZMod q → ℤ) := member_kemKey k η₁ (by omega) hq h13
  have draws := hζ.draws_key (k := k) (η := η₁)
  obtain ⟨-, hi, h0⟩ := h.meets.rounded mem draws
  have bound := prob_listDecode (isT0_tZero hq.ne_zero) (h.meets.numbers hq.two_le) draws.uniform hi
    (h.meets.large mem ha') (h.meets.smallRate mem)
  refine h.meets.count_le mem ha' hlog draws h.tail (bound.trans ?_) fun r hr one =>
    hg r ⟨hζ, hr, one.dk_eq hζ⟩
  rw [h0]
  gcongr
  · exact le_mul_of_one_le_left (Real.exp_pos _).le one_le_two
  · positivity

private theorem Serves.recovers (hc : Certifies stop) (hP : Serves stop k P (keyText k η₁ γ₀ η))
    (r : Coins (2 ^ a) q k η₁) (hs : Picks γ₀ η ζ r) : Recovers P.prog P.steps (2 ^ a) ζ (r.ek ζ) (r.dk ζ) := by
  intro κ T x hκ hT hq hx hek
  refine hP.finds_of_prefix hc hκ hT hq hx hek (r.length_dk ζ ▸ key_le_room.2)
    (r.length_ek ζ ▸ key_le_room.1) fun b hb => ?_
  rw [keyText, ← r.length_ek ζ, ← List.prefix_iff_eq_take.1 hb]
  exact hs.solveKey.mono fun _ e => ⟨_, rfl, fun _ => id, e⟩

theorem Serves.keyRecoveryInFamily (hc : Certifies stop) (h : KeyNumbers k η₁ a₀ k' E c₀ γ₀ η)
    (hP : Serves stop k P (keyText k η₁ γ₀ η)) : KeyRecoveryInFamily k η₁ P.prog P.steps (2 ^ a₀) k' P.K P.d P.c where
  halts _ _ _ := hP.halts
  fast := hP.fast
  never_wrong a κ T x hκ hT y hy occurs := by
    refine (hP.never_wrong hc hκ hT (good := fun g o => ∃ r : Coins (2 ^ a) (modulus κ x) k η₁,
      r.ek (root κ x) = g ∧ r.dk (root κ x) = o) (mul_assoc k .. ▸ key_le_room.2) (fun b _ => ?_)
      y hy occurs).imp_right ?_
    · refine solveKey_sound.mono fun _ h => h.imp_right ?_
      rintro ⟨r, h₁, h₂⟩
      exact ⟨_, _, List.take_prefix .., by simp [mul_assoc], ⟨r, h₁, rfl⟩, h₂⟩
    · rintro ⟨_, _, ⟨r, rfl, rfl⟩, h⟩
      exact ⟨r, h⟩
  most_of_large_degree _ _ _ ha hq h13 hlog hζ := h.picks_most ha hq h13 hlog hζ (hP.recovers hc)

theorem exists_keyRecoveryInFamily {stop} (hs : Certifies stop) (k η₁ : ℕ) (γ₀ η : ℚ) (a₀ k' E c₀)
    (hn : KeyNumbers k η₁ a₀ k' E c₀ γ₀ η) : ∃ᵈ P : QuasiProg,
      Serves stop k P (keyText k η₁ γ₀ η) ∧ KeyRecoveryInFamily k η₁ P.prog P.steps (2 ^ a₀) k' P.K P.d P.c :=
  have ⟨P, hP⟩ := exists_serves hs k (reduces_keyText (k := k) hn.meets.numbers_sqrt)
  ⟨P, hP, hP.keyRecoveryInFamily hs hn⟩

end QL.KEM
