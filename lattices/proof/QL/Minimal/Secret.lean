/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Executes
import QL.P01.Main.ModuleLWE
import QL.P01.Decode.Lattice.VJ
public import QL.P01.MLWE.Words

/-! # Module-LWE: a program that is told `n` and the shape of the matrix and writes the secret alone

The algorithm is that of `QL.ModuleLWE` with `n` words for a coefficient; it is run twice. -/

public section

namespace QL.Minimal

open Crypto Machine MLWE

variable {D m n κ : ℕ}

/-- Told `n` and the shape of `A`, `P` returns the secret of every key at `A` with probability at least `3/4`. -/
@[expose] def ReturnsSecrets (P : Prog Empty Empty) (T C : ℕ) {q : ℕ} (A : Fin (m * D) → Fin n → Fin q) : Prop :=
  ∀ (x : InstanceWord n D m n) (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ),
    x.1.mat 0 0 = q → (∀ i t, x.2.1.mat i t = (A i t : ℕ)) → IsKey C q x.2.1.mat x.2.2.mat s e →
      3 / 4 ≤ outputWeight P [n, m, D] T x.words fun y : MatrixInMemory n D n => y.mat = s

/-- After the row of ones come the rows of `s`. -/
theorem mat_drop {l : List Bool} {s : Matrix (Fin D) (Fin n) ℤ} {e : Matrix (Fin m) (Fin n) ℤ}
    (h : IsKeyWord (κ := κ) (word _ l) s e) :
    MatrixInMemory.mat (κ := κ) (r := D) (c := n) (word _ (l.drop (64 * κ * n))) = s := by
  ext j t
  have entry := congrFun (congrFun h ((j.castAdd m).natAdd 1)) t
  simp only [MatrixInMemory.mat, Matrix.of_apply, Fin.append_right] at entry
  refine (congrArg BitVec.toInt ?_).trans (entry.trans (congrFun (Fin.append_left s e j) t))
  ext b hb
  have inside {r : ℕ} (i : Fin r) : wordBits * κ * i + b < wordBits * κ * r :=
    (Nat.add_lt_add_left hb _).trans_le (Nat.mul_le_mul_left _ i.isLt)
  simp only [blocks, BitVec.getElem_extractLsb', getLsbD_word, matrixBits, inside, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  simp only [finProdFinEquiv_apply_val, Fin.val_natAdd, Fin.val_castAdd, wordBits]
  ring

private theorem two_pow_lt_five_pow (hD : 1 ≤ D) : 2 ^ (D + D) < 5 ^ D := by
  rw [pow_add, ← mul_pow]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

private theorem one_lt_five_pow (hD : 1 ≤ D) : (1 : ℚ) < (5 ^ D : ℕ) :=
  mod_cast Nat.one_le_two_pow.trans_lt (two_pow_lt_five_pow hD)

/-- For `C = 5^D` decoding is unique. -/
private theorem two_lt_gammaOf (hD : 1 ≤ D) : 2 < gammaOf (5 ^ D : ℕ) (D + D) :=
  (gammaOf_spec (one_lt_five_pow hD) (by omega)).2.2.2.2 (mod_cast two_pow_lt_five_pow hD)

/-- The situations of the program: `n = 2^a` and a rank `D ≥ 1`. -/
private abbrev rankCtx : Ctx := shapeCtx (ι := {p : ℕ × ℕ // 1 ≤ p.2}) 3281 (·.1.1) (·.1.2) (·.1.2)

/-- The numbers `C`, `γ₀` and `η` are computed from the rank. -/
private theorem oracular_secretText : Oracular rankCtx (2 ^ ·.1.1.1) (fun p => p.1.1.2 + p.1.1.2 + 1)
    (fun p => 1 + (2 ^ p.1.1.1).log2) fun p =>
      withoutFirstRow (keyText p.1.1.2 p.1.1.2 (5 ^ p.1.1.2)) p.1.1.1 (2 ^ p.1.1.1) p.2 := by
  have hn : PolyU rankCtx (2 ^ ·.1.1.1) := shape_degree (c := 3281)
  have hD : PolyU rankCtx (·.1.1.2) := shape_columns (c := 3281)
  have hC : Poly rankCtx fun p => ((5 ^ p.1.1.2 : ℕ) : ℚ) := by poly
  have base : Poly rankCtx fun p => baseOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [baseOf]
  have hη : Poly rankCtx fun p => etaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [etaOf]
  have hγ : Poly rankCtx fun p => gammaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [gammaOf]
  have one (p : rankCtx.ι) : leastListIndex (gammaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2)) = 1 :=
    leastJ_eq_one (mod_cast two_lt_gammaOf p.1.2)
  unfold withoutFirstRow keyText keysText listThen
  refine Oracular.map (oracular_onInstance hn hn hD hD (shape_bits (c := 3281)) fun two_le hq hA hu =>
    Oracular.map ?_ ?_) (by poly)
  · have decode := oracular_listDecode (ω := fun _ => 1) hn.weakenSub hq hD.weakenSub hD.weakenSub hA hu (.const 1)
      hγ.weakenSub hη.weakenSub (fun p => numbers_gammaOf p.1.1.2 p.1.1.2 (one_lt_five_pow p.1.1.2) (two_le p))
      ((PBd.const 16).of_le fun p => by rw [listRoom, one]; rfl)
    exact { decode with
      within p := (decode.within p).mono fun _ within => by
        rwa [ModuleLattices.decodingRank, one, max_eq_left (by omega)] at within }
  · poly [keep, writeKey, Poly.rowsOf]

/-- From the rank `k_* = 2 D + 1 ≤ 3 D` to `D`: `3⁸ < 2 · 3281`. -/
private theorem wideExp_le (n : ℕ) (hD : 1 ≤ D) :
    wideExp n (D + D + 1) ^ 2 ≤ 2 * 3281 * (D ^ 2 * n.log2 + D ^ 4) ^ 2 := by
  have rank : max (D + D + 1) 2 ≤ 3 * D := by omega
  calc wideExp n (D + D + 1) ^ 2 ≤ ((3 * D) ^ 2 * n.log2 + (3 * D) ^ 4) ^ 2 := by unfold wideExp; gcongr
    _ ≤ (81 * (D ^ 2 * n.log2 + D ^ 4)) ^ 2 := by gcongr; ring_nf; omega
    _ ≤ _ := (mul_pow ..).trans_le (Nat.mul_le_mul_right _ (by norm_num))

/-- ONE program takes time `2^(c D⁸ lg² n)` and returns the secrets at all square matrices `A` of rank `D` but a
fraction `2^(-n/k)`, `k = probK (etaOf (5^D) (D + D))`, in the range of `QL.ModuleLWETheorem`. It executes `keyText`. -/
theorem exists_returnsSecrets : ∃ᵈ (P : Source) (c : ℕ), ExecutesSecretText P.long.withCoin ∧
    ∀ D a q, 1 ≤ D → 1 ≤ a → fromN (D + D) (etaOf (5 ^ D : ℕ) (D + D)) ≤ 2 ^ a → 2 ≤ q →
      (7 * a + 20) ^ (3 * (D + D)) ≤ q → q.log2 ≤ 2 ^ a → 2 ^ 2 ^ a * Nat.card {A : Fin (D * D) → Fin (2 ^ a) → Fin q //
        ¬ReturnsSecrets P.long (2 ^ (c * D ^ 8 * a ^ 2)) (5 ^ D) A} ^ probK (etaOf (5 ^ D : ℕ) (D + D)) ≤
          (q ^ (D * D * 2 ^ a)) ^ probK (etaOf (5 ^ D : ℕ) (D + D)) := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have budget : Room rankCtx (2 ^ ·.1.1.1) fun p => p.1.1.2 + p.1.1.2 + 1 :=
    .of_two_pow ((shape_pow (c := 3281)).of_le fun p => Nat.pow_le_pow_right two_pos (wideExp_le _ p.1.2))
  obtain ⟨P, c, runs⟩ := exists_conducts_shape
    (prompt_twice (prompt_answered (oracular_secretText.prompt_queried budgeted.certifies budget)))
  simp only [Nat.log2_two_pow] at runs
  have asking {D} (hD : 1 ≤ D) a x : Asking (withoutFirstRow (keyText D D (5 ^ D)) a (2 ^ a) x) (1 + a) := by
    simpa only [Nat.log2_two_pow] using oracular_secretText.asking (⟨(a, D), hD⟩, x)
  have room {D} (hD : 1 ≤ D) a : (D ^ 2 + 3 * D + 2) * (2 * 2 ^ a + 2) ^ 2 ≤ P.words [2 ^ a, D, D] := by
    refine le_trans ?_ (runs ⟨(a, D), hD⟩).1
    have mean : 4 * ((2 ^ a + 1) * (2 * D + 1)) ≤ (2 ^ a + D + D + 2) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((2 : ℤ) ^ a - 2 * D)]
    calc _ ≤ (2 * (2 * D + 1)) ^ 2 * (2 * 2 ^ a + 2) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (4 * ((2 ^ a + 1) * (2 * D + 1))) ^ 2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left mean 2).trans_eq (pow_mul ..).symm
  refine ⟨P, c, ⟨budgeted.choices, inferInstance, _, ModuleLattices.quickRadius, sameText_long P, fun D hD =>
    queriesTwiceTold budgeted (room hD) (asking hD) fun a => (runs ⟨(a, D), hD⟩).2.imp fun _ => And.left⟩,
    fun D a q hD ha degree hq range small => ?_⟩
  obtain ⟨_, run, time⟩ := (runs ⟨(a, D), hD⟩).2
  obtain ⟨input, output⟩ := room_le (D := D) (m := D) (R := 1 + (D + D)) (n := 2 ^ a) (κ := 2 ^ a)
    (le_of_eq_of_le (by ring) (room hD a))
  have one_lt := one_lt_five_pow hD
  refine count_le_of_good hD hD one_lt degree hq range (by simpa using small)
    fun A good x s e modulus matrix isKey => ?_
  have sure : (withoutFirstRow (keyText D D (5 ^ D)) a (2 ^ a) (P.reads [2 ^ a, D, D] x.words)).Sure filtAns fun l =>
      MatrixInMemory.mat (κ := 2 ^ a) (r := D) (c := 2 ^ a) (word _ l) = s := by
    rintro _ ⟨o, out, rfl⟩
    obtain ⟨l, rfl, short, all_keys⟩ :=
      (sure_keysText hD hD one_lt hq x input modulus _ o out).2 (by rwa [Matrix.ext matrix])
    have mem : (s, e) ∈ l := all_keys.ge (modulus ▸ (isKey_iff_mem_keys ..).1 isKey)
    obtain rfl : l = [(s, e)] := by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem mem
      rw [listLen_eq_one (two_lt_gammaOf hD)] at short
      cases u <;> cases v <;> simp_all
    obtain ⟨secret, error⟩ := keys_fit hD one_lt (by omega) (all_keys.le List.mem_cons_self)
    exact mat_drop (isKeyWord_keyBits Nat.one_le_two_pow secret error)
  obtain ⟨zeroError, fail⟩ := answered_zeroError budgeted.certifies (asking hD a _) sure
  exact three_quarters_le run (time ha hD le_rfl)
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) output) zeroError fail

end QL.Minimal
