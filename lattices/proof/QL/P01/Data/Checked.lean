/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Input.Input
import QL.P01.Data.Input.Place
import QL.P01.Data.Poly.Mod
public import QL.Data.Algebra.RealSubfield
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QL.P01.Data.Input.Basic
public import QL.LinAlg.Field.Pinv

/-! # The bit length of elements with a bounded image (Lemma C.5)

In the rules `Small.*` the bound `Y` for the absolute values is a power `2 ^ y` with `y` polynomially bounded. -/

public section

namespace QL

open Matrix Real

section Element

variable {k a b : ℕ} {x : EN k}

/-- Proof of C.5: the coordinates of `d x` have absolute values at most `2 d |x|`, by (C.1). -/
theorem abs_coord_mul_le (d : ℕ) {Z : ℝ} (h : ∀ v : Place (EN k), |v x| ≤ Z) (j) :
    |(coord ((d : EN k) * x) j : ℝ)| ≤ 2 * d * Z := by
  refine (abs_coord_le (c := d * Z) (fun v => ?_) j).trans_eq (mul_assoc ..).symm
  rw [map_mul, map_natCast, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (h v) d.cast_nonneg

/-- The coordinates of an element `x` such that `d x` is integral. -/
private theorem coord_le {d : ℕ} (pos : 0 < d) (int : IsIntegral ℤ (d * x))
    (h : ∀ v : Place (EN k), |v x| ≤ 2 ^ b) (j) :
    (coord x j).den ≤ d ∧ |coord x j| ≤ 2 ^ (b + 1) := by
  obtain ⟨z, hz⟩ := isIntegral_iff_coord.1 int j
  have le := abs_coord_mul_le d h j
  rw [coord_natCast_mul] at hz le
  refine ⟨Rat.den_le_of_mul_eq pos hz, (Rat.cast_le (K := ℝ)).1 (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos))⟩
  push_cast at le ⊢
  rw [abs_mul, Nat.abs_cast] at le
  exact le.trans_eq (by ring)

theorem bits_en_le {d : ℕ} (pos : 0 < d) (hd : d ≤ 2 ^ a) (int : IsIntegral ℤ (d * x))
    (h : ∀ v : Place (EN k), |v x| ≤ 2 ^ b) : bits x ≤ 2 ^ k * (2 * a + b + 3) :=
  (bits_fun_le fun j => bits_rat_le ((coord_le pos int h j).1.trans hd) (coord_le pos int h j).2).trans_eq
    (by simp; omega)

/-- The encoding of a vector: the lists of the indices, and at most four times the bit length. -/
theorem leafCount_vec_le_bits {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι] (x : ι → EN k) : leafCount x ≤
    leafCount (Enumeration.list : List ι) +
      (Fintype.card ι * leafCount (Enumeration.list : List (Fin (2 ^ k))) + 4 * bits x) := by
  have rat (q : ℚ) : leafCount q ≤ 4 * bits q := by
    have := leafCount_rat_le_size q
    have := Nat.size_pos.2 q.pos
    rw [bits_rat]
    omega
  have entry (y : EN k) : leafCount y ≤ leafCount (Enumeration.list : List (Fin (2 ^ k))) + 4 * bits y := by
    rw [show leafCount y = _ from leafCount_fun (coord y), Enumeration.sum_map_list, bits_en, Finset.mul_sum]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => rat _) _
  rw [leafCount_fun, Enumeration.sum_map_list]
  refine Nat.add_le_add_left ((Finset.sum_le_sum fun a _ => entry (x a)).trans_eq ?_) _
  simp [Finset.sum_add_distrib, bits_fun, Finset.mul_sum]

private theorem leafCount_le_uncurry {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι] (F : Matrix ι ι (EN k)) :
    leafCount F ≤
    leafCount (Enumeration.list : List ι) +
      (leafCount (Enumeration.list : List ι) * leafCount (Enumeration.list : List ι) + leafCount F.uncurry) := by
  rw [leafCount_matrix, leafCount_fun F.uncurry]
  simp only [Enumeration.sum_map_list, Fintype.sum_prod_type_right]
  gcongr
  exacts [(length_lt_leafCount _).le, Nat.le_add_left ..]

theorem Small.en_den {Γ : Ctx} {k y : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i) (hy : PBd Γ y) :
    Small Γ (fun i => EN (k i)) fun i x =>
      (∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ y i ∧ IsIntegral ℤ (d * x)) ∧ ∀ v : Place (EN (k i)), |v x| ≤ 2 ^ y i :=
  (Small.finPi hk.bd (.rat hy (hy.add (.const 1)))).of_leafCount_le fun _ x ⟨⟨_, pos, hd, int⟩, h⟩ =>
    ⟨coord x, fun j => ⟨(coord_le pos int h j).1.trans hd, (coord_le pos int h j).2⟩, le_rfl⟩

end Element

section Tested

variable {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (g : κ → ι → EN k)

/-- The product `d` of the denominators of the generators. -/
@[expose] noncomputable def genDen : ℕ := ∏ j, ∏ a, ∏ l, (coord (g j a) l).den

theorem genDen_pos : 0 < genDen g := by unfold genDen; positivity

/-- Proof of C.5: `d ≤ 2^β`. -/
theorem genDen_le : genDen g ≤ 2 ^ bits g := by
  simp only [bits_fun, bits_en, ← Finset.prod_pow_eq_pow_sum, genDen]
  gcongr with j _ a _ l
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))

variable {g} {x : ι → EN k}

/-- Proof of C.5: the coordinates of the entries of `d x` are integers. -/
theorem exists_int_genDen (hx : x ∈ Submodule.span ℤ (Set.range g)) (a l) :
    ∃ z : ℤ, coord ((genDen g : EN k) * x a) l = z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have e (j) : ∃ z : ℤ, genDen g * coord (g j a) l = z := Rat.exists_int_mul_iff.2
    (((Finset.dvd_prod_of_mem (fun l => (coord (g j a) l).den) (Finset.mem_univ l)).trans
      (Finset.dvd_prod_of_mem (fun a => ∏ l, (coord (g j a) l).den) (Finset.mem_univ a))).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ a, ∏ l, (coord (g j a) l).den) (Finset.mem_univ j)))
  choose z hz using e
  refine ⟨∑ j, c j * z j, ?_⟩
  simp only [coord_natCast_mul, ← Int.cast_smul_eq_zsmul ℚ, Finset.sum_apply, Pi.smul_apply, coord_sum_smul]
  simp [← hz, Finset.mul_sum, mul_left_comm]

/-- Proof of C.5: the bit length of `x` for `|x| ≤ 2^n`. -/
theorem bits_le_of_mem_span (hx : x ∈ Submodule.span ℤ (Set.range g)) {n : ℕ} (h : PlaceLe x (2 ^ n)) :
    bits x ≤ Fintype.card ι * (2 ^ k * (2 * bits g + n + 3)) :=
  bits_fun_le fun a => bits_en_le (genDen_pos g) (genDen_le g)
    (isIntegral_iff_coord.2 (exists_int_genDen hx a)) (h · a)

end Tested

/-- A power of two above `Z > 0`, by its natural logarithm. -/
theorem le_two_pow_ceil_log {Z : ℝ} (h : 0 < Z) : Z ≤ 2 ^ (2 * ⌈log Z⌉₊) :=
  ((log_le_iff_le_exp h).1 (Nat.le_ceil _)).trans (exp_natCast_le_two_pow _)

variable {Γ : Ctx} {k y : Γ.ι → ℕ} {ι κ σ : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (σ i)]

/-- The left inverses `pinv L` of injective matrices of small height have small height. -/
theorem exists_ht_pinv {L : ∀ i, Matrix (κ i) (ι i) (EN (k i))} (hk : PBd Γ fun i => 2 ^ k i)
    (hι : PBd Γ fun i => Fintype.card (ι i)) (hy : PBd Γ y) (h : ∀ i, Ht (y i) (L i))
    (rows : ∀ i, Fintype.card (κ i) ≤ 2 ^ y i) (inj : ∀ i, Function.Injective (L i).mulVec) :
    ∃ n, PBd Γ n ∧ ∀ i, Ht (n i) (pinv (L i)) := ⟨_, by poly, fun i => (h i).pinv (rows i) (inj i)⟩

variable [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]

/-- Proof of C.5, first sentence: a left inverse of `L` is computed in polynomial time; hence its height is small. -/
theorem exists_left_inverse [∀ i, Enc.Injective (ι i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {L : ∀ i, Matrix (κ i) (ι i) (EN (k i))} (hk : PolyU Γ fun i => 2 ^ k i)
    (hι : PolyEnum Γ ι) (hL : Poly Γ L) (inj : ∀ i, Function.Injective (L i).mulVec) :
    ∃ (L' : ∀ i, Matrix (ι i) (κ i) (EN (k i))) (p : Γ.ι → ℕ), PBd Γ p ∧ ∀ i, L' i * L i = 1 ∧ Ht (p i) (L' i) :=
  have computed : Poly Γ fun i => pinv (L i) := .pinv (.en_one hk) hι hL
  ⟨_, _, computed.leafCount, fun i => ⟨pinv_mul_eq_one (inj i), .of_leafCount _⟩⟩

/-- Lemma C.5, for families of maps `L` with left inverses `L'` of height `p` and generators `g` of the group `Λ`. -/
theorem exists_bits_tested {L : ∀ i, Matrix (κ i) (ι i) (EN (k i))} {L' : ∀ i, Matrix (ι i) (κ i) (EN (k i))}
    {g : ∀ i, σ i → ι i → EN (k i)} {p : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι)
    (hκ : PBd Γ fun i => Fintype.card (κ i)) (hp : PBd Γ p) (left : ∀ i, L' i * L i = 1 ∧ Ht (p i) (L' i))
    (hg : PBd Γ fun i => bits (g i)) : ∃ m, PBd Γ m ∧ ∀ i (c : ι i → EN (k i)) (Y : ℝ), 1 ≤ Y →
      ∀ x ∈ Submodule.span ℤ (Set.range (g i)), placeAbs (L i *ᵥ (x - c)) ≤ Y →
        bits x ≤ m i + 2 * Fintype.card (ι i) * 2 ^ k i * log (Y + placeAbs c) := by
  have hn := hκ.add hp
  refine ⟨_, hι.card_bd.mul (hk.bd.mul ((((PBd.const 2).mul hg).add hn).add (.const 5))), fun i c Y hY x hx h => ?_⟩
  set n := Fintype.card (κ i) + p i
  have hc := placeAbs_nonneg c
  have inverse : PlaceLe x (2 ^ n * Y + placeAbs c) := by
    refine (placeLe_of_left_inverse (left i).1 (left i).2.placeLe (placeLe_placeAbs c)
      ((placeAbs_le_iff (by linarith)).1 h)).mono ?_
    rw [pow_add, mul_assoc]
    gcongr
    exact_mod_cast Nat.lt_two_pow_self.le
  have digits : 2 ^ n * Y + placeAbs c ≤ 2 ^ (n + 2 * ⌈log (Y + placeAbs c)⌉₊) :=
    calc _ ≤ 2 ^ n * (Y + placeAbs c) := by
          rw [mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left hc (one_le_pow₀ one_le_two))
      _ ≤ _ := by
        rw [pow_add _ n]
        gcongr
        exact le_two_pow_ceil_log (by linarith)
  have ceil := (Nat.ceil_lt_add_one (log_nonneg (le_add_of_le_of_nonneg hY hc))).le
  calc (bits x : ℝ) ≤ Fintype.card (ι i) * (2 ^ k i * (2 * bits (g i) + (n + 2 * ⌈log (Y + placeAbs c)⌉₊) + 3)) :=
        mod_cast bits_le_of_mem_span hx (inverse.mono digits)
    _ ≤ Fintype.card (ι i) * (2 ^ k i * (2 * bits (g i) + (n + 2 * (log (Y + placeAbs c) + 1)) + 3)) := by gcongr
    _ = _ := by push_cast; ring

/-- The data of Lemma C.5: an injective map `L` on `E^r`, `r > 0`, and generators `g` of a subgroup. -/
private structure Tested where
  (k r r' n : ℕ)
  [pos : NeZero r]
  L : Matrix (Fin r') (Fin r) (EN k)
  inj : Function.Injective L.mulVec
  g : Fin n → Fin r → EN k

attribute [local instance] Tested.pos in
/-- PAPER. Lemma C.5; `Λ` is generated by the `g j`. -/
theorem tested_bits : ∃ C : ℕ, ∀ k r r' n (L : Matrix (Fin r') (Fin r) (EN k)) (g : Fin n → Fin r → EN k) β,
    Function.Injective L.mulVec → bitLength (L, g) ≤ β → ∀ (c : Fin r → EN k) (Y : ℝ), 1 ≤ Y →
      ∀ x ∈ Submodule.span ℤ (Set.range g), placeAbs (L *ᵥ (x - c)) ≤ Y →
        (bitLength x : ℝ) ≤ β ^ C + C * r * 2 ^ k * log (Y + placeAbs c) := by
  have h : (Ctx.ofBits fun p : Tested => (p.L, p.g)).Has fun p => (p.L, p.g) := .self
  have rows (p : Tested) : 0 < p.r' :=
    (NeZero.pos p.r).trans_le (by simpa using (mulVec_injective_iff.1 p.inj).fintype_card_le_finrank)
  have two (p : Tested) : 2 ≤ bits (p.L, p.g) := (Nat.le_mul_of_pos_left _ p.k.two_pow_pos).trans
    ((two_pow_le_bits _).trans ((bits_entry_le p.L ⟨0, rows p⟩ 0).trans (Nat.le_add_right ..)))
  have row := h.fst.poly.matrix_app (j := fun p => ⟨0, rows p⟩) (.const (0 : ℕ))
  have hk := (row.app (j := fun _ => 0) (.const (0 : ℕ))).en_degree
  obtain ⟨_, _, few, left⟩ := exists_left_inverse hk row.enum_of_fun h.fst.poly Tested.inj
  obtain ⟨m, hm, le⟩ := exists_bits_tested hk row.enum_of_fun h.fst.poly.enum_of_matrix.card_bd few left h.snd.bits
  obtain ⟨C, hC⟩ := hm.exists_le_pow two
  refine ⟨C + 2, fun k r r' n L g β inj short c Y hY x hx hL => ?_⟩
  have log0 := log_nonneg (le_add_of_le_of_nonneg hY (placeAbs_nonneg c))
  obtain ⟨pos, digits⟩ := max_le_iff.1 short
  rw [bitLength, Nat.cast_max, Nat.cast_one]
  refine max_le (le_add_of_le_of_nonneg (mod_cast Nat.one_le_pow _ _ pos) (by positivity)) ?_
  obtain rfl | hr := eq_or_ne r 0
  · simp [bits_fun x]
  have : NeZero r := ⟨hr⟩
  have poly : m { k, r, r', n, L, inj, g } ≤ β ^ (C + 2) :=
    (hC _).trans ((Nat.pow_le_pow_left digits C).trans (Nat.pow_le_pow_right pos (by omega)))
  refine (le { k, r, r', n, L, inj, g } c Y hY x hx hL).trans (add_le_add (mod_cast poly) ?_)
  rw [Fintype.card_fin]
  gcongr
  exact_mod_cast Nat.le_add_left 2 C

omit [∀ i, DecidableEq (ι i)] in
/-- A matrix is small if the vector of its entries is. -/
theorem Small.of_uncurry {P : ∀ i, (ι i × ι i → EN (k i)) → Prop} (hι : PolyEnum Γ ι) (h : Small Γ _ P) :
    Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i))) fun i F => P i F.uncurry :=
  have ⟨_, hm, le⟩ := h
  .of_le (hι.leafCount.add ((hι.leafCount.mul hι.leafCount).add hm)) fun i F h =>
    (leafCount_le_uncurry F).trans (by gcongr; exact le i _ h)

variable (hk : PolyU Γ fun i => 2 ^ k i) (hy : PBd Γ y)
include hk hy

/-- Lemma C.5 for `Y = 2^y` and `|c| ≤ 2^y`, in the encodings of the programs. -/
theorem Small.tested_of_left {L : ∀ i, Matrix (κ i) (ι i) (EN (k i))} {L' : ∀ i, Matrix (ι i) (κ i) (EN (k i))}
    {g : ∀ i, σ i → ι i → EN (k i)} {p : Γ.ι → ℕ} (hι : PolyEnum Γ ι) (hκ : PBd Γ fun i => Fintype.card (κ i))
    (hp : PBd Γ p) (left : ∀ i, L' i * L i = 1 ∧ Ht (p i) (L' i)) (hg : PBd Γ fun i => HasBits.bits (g i)) :
    Small Γ (fun i => ι i → EN (k i)) fun i x => x ∈ Submodule.span ℤ (Set.range (g i)) ∧
      ∃ c, PlaceLe c (2 ^ y i) ∧ PlaceLe (L i *ᵥ (x - c)) (2 ^ y i) := by
  obtain ⟨m, hm, le⟩ := exists_bits_tested hk hι hκ hp left hg
  have bits_bd := hm.add ((((PBd.const 2).mul hι.card_bd).mul hk.bd).mul (hy.add (.const 1)))
  refine .of_le (hι.leafCount.add ((hι.card_bd.mul (PolyEnum.fin hk).leafCount).add ((PBd.const 4).mul bits_bd)))
    fun i x ⟨hx, c, hc, h⟩ => (leafCount_vec_le_bits x).trans ?_
  gcongr
  refine (Nat.cast_le (α := ℝ)).1 ?_
  rw [← placeAbs_le_iff (by positivity)] at hc h
  have log_le : log (2 ^ y i + placeAbs c) ≤ y i + 1 :=
    calc _ ≤ log (2 ^ (y i + 1)) := log_le_log (by have := placeAbs_nonneg c; positivity) (by rw [pow_succ]; linarith)
      _ = (y i + 1) * log 2 := by rw [log_pow, Nat.cast_succ]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
  refine (le i c _ (one_le_pow₀ one_le_two) x hx h).trans ?_
  push_cast
  gcongr

/-- The same for injective maps `L` of height `l`, which no program has to form. -/
theorem Small.tested {L : ∀ i, Matrix (κ i) (ι i) (EN (k i))} {g : ∀ i, σ i → ι i → EN (k i)} {l : Γ.ι → ℕ}
    (hι : PolyEnum Γ ι) (hκ : PBd Γ fun i => Fintype.card (κ i)) (hl : PBd Γ l) (hL : ∀ i, Ht (l i) (L i))
    (hg : PBd Γ fun i => HasBits.bits (g i)) (inj : ∀ i, Function.Injective (L i).mulVec) :
    Small Γ (fun i => ι i → EN (k i)) fun i x => x ∈ Submodule.span ℤ (Set.range (g i)) ∧
      ∃ c, PlaceLe c (2 ^ y i) ∧ PlaceLe (L i *ᵥ (x - c)) (2 ^ y i) :=
  have ⟨_, hp, left⟩ := exists_ht_pinv hk.bd hι.card_bd (hl.add hκ) (fun i => (hL i).mono (Nat.le_add_right ..))
    (fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))) inj
  tested_of_left hk hy hι hκ hp (fun i => ⟨pinv_mul_eq_one (inj i), left i⟩) hg

/-- The same for the identity map, which is its own left inverse, and `c = 0`. -/
theorem Small.mem_span {g : ∀ i, σ i → ι i → EN (k i)} (hι : PolyEnum Γ ι) (hg : PBd Γ fun i => HasBits.bits (g i)) :
    Small Γ (fun i => ι i → EN (k i)) fun i x => x ∈ Submodule.span ℤ (Set.range (g i)) ∧ PlaceLe x (2 ^ y i) :=
  (tested_of_left hk hy hι hι.card_bd (.const 0) (L := fun _ => 1) (fun _ => ⟨Matrix.one_mul 1, .one⟩) hg).mono
    fun _ _ h => ⟨h.1, 0, fun _ _ => by simp, by simpa using h.2⟩

end QL

