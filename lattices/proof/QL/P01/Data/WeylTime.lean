/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Flag
import QL.P01.Data.Poly.Mod
public import QL.P01.Data.Input.Input
public import QL.P01.Data.Input.Entries
public import QL.P01.Data.Weyl
import QL.Data.Sizes.Rules
import QL.P01.Shape.Basic
import QL.LinAlg.Tensor.Exterior
import QL.P01.Shape.Poly
import QL.P01.Weyl.Poly
import QL.P01.Weyl.Word
public import QLStatement.P01.Lemmas.Three.Row
import QL.P01.Weyl.Full
public import QL.P01.Data.Input.Ideals

/-! # The procedure of Lemma C.8 runs in time polynomial in `work ν` and the size of the lattice

The tableaux column by column, the matrices `γ`, the first basis `(w_k)`; all matrices on `V_ν` are found from their
values at the `w_k` by means of `𝖸⁻¹`. -/

public section

namespace QL

/-! ## The ideals `𝔞^σ` -/

namespace Weyl

open Finset

variable {k δ l β : ℕ}

/-- Proof of C.8 (a), last sentence: `σ_a ≤ l` for the weights of tableaux. -/
theorem wt_le {ν : Shape δ} (A : Tab ν) (a : Fin δ) : A.wt a ≤ ν.cols := by
  rw [Word.wt, Finset.sum_apply]
  exact (sum_le_card_nsmul _ _ 1 fun _ _ => by unfold indicatorVector; split <;> simp).trans (by simp)

/-- Proof of C.8 (a), last sentence: `𝔞^σ` is a product of at most `δ l` factors. -/
theorem sum_le {σ : Fin δ → ℕ} (hσ : ∀ a, σ a ≤ l) : ∑ a, σ a ≤ δ * l :=
  (sum_le_card_nsmul _ _ l fun a _ => hσ a).trans_eq (by simp)

/-- Proof of C.8 (a), last sentence: `d 𝔞^σ = ∏_a (d_a 𝔞_a)^(σ_a)` for `d = ∏_a d_a^(σ_a)`. -/
theorem idealScale_idealPow (d σ : Fin δ → ℕ) (𝔞 : Fin δ → FractionalIdealOf (EN k)) :
    idealScale (∏ a, d a ^ σ a) (idealPow 𝔞 σ) = ∏ a, idealScale (d a) (𝔞 a) ^ σ a := by
  simp only [idealScale, idealPow, mul_pow, prod_mul_distrib, Nat.cast_prod, Nat.cast_pow,
    FractionalIdeal.spanSingleton_pow]
  congr 1
  induction (univ : Finset (Fin δ)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [prod_cons, prod_cons, ← ih, FractionalIdeal.spanSingleton_mul_spanSingleton]

variable {U : LatData (EN k) (Fin δ)} {σ : Fin δ → ℕ} (hβ : bits U ≤ β) (hσ : ∀ a, σ a ≤ l)
include hβ hσ

private theorem prod_pow_le {x : Fin δ → ℚ} (h0 : ∀ a, 0 ≤ x a) (h : ∀ a, x a ≤ 2 ^ bits (U.ideal a)) :
    ∏ a, x a ^ σ a ≤ 2 ^ (δ * l * β) :=
  have le (a) : bits (U.ideal a) ≤ β := (bits_apply_le U.ideal a).trans ((Nat.le_add_right ..).trans hβ)
  calc _ ≤ ∏ a, (2 ^ β : ℚ) ^ σ a := prod_le_prod₀ (fun a _ => pow_nonneg (h0 a) _) fun a _ =>
        pow_le_pow_left₀ (h0 a) ((h a).trans (pow_le_pow_right₀ one_le_two (le a))) _
    _ ≤ _ := by
        rw [prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (sum_le hσ))

/-- Proof of C.8 (a), last sentence: `d 𝔞^σ' ⊆ 𝓞` for `d = ∏_a d_a^(σ'_a) ≤ 2^(δ l β)`, and the norm
`∏_a Nm(d_a 𝔞_a)^(σ'_a)` of `d 𝔞^σ'` is at most `2^(δ l β)`; here `σ` stands for `σ'`, with `σ'_a ≤ σ_a ≤ l`. -/
theorem idealHt_idealPow : IdealHt (δ * l * β) (idealPow U.ideal σ) := by
  refine ⟨∏ a, idealDen (U.ideal a) ^ σ a, prod_pos fun a _ => pow_pos (idealDen_pos _) _, ?_, ?_, ?_⟩
  · exact_mod_cast prod_pow_le hβ hσ (x := fun a => idealDen (U.ideal a)) (fun _ => Nat.cast_nonneg _)
      fun a => mod_cast (IdealHt.of_bits (U.ideal a)).le.1
  · rw [idealScale_idealPow]
    exact prod_le_one fun _ _ => pow_le_one' (idealScale_le_one_iff.2 (isLeast_idealDen _).1.2) _
  · simp only [idealScale_idealPow, map_prod, map_pow]
    exact prod_pow_le hβ hσ (fun _ => FractionalIdeal.absNorm_nonneg _) fun _ => absNorm_idealScale_le _

omit hβ hσ

/-- PAPER. Proof of Lemma C.8 (a), last sentence: the partial products have `poly(δ l β)` bits, by C.1 (a); the
bit length depends on the ideal only ((Canonical encoding), `bits_ideal_eq`). -/
theorem bits_idealPow_le {k δ l β : ℕ} {U : LatData (EN k) (Fin δ)} {σ : Fin δ → ℕ} (given : bitLength U ≤ β)
    (hσ : ∀ a, σ a ≤ l) (hδ : 1 ≤ δ) (hl : 1 ≤ l) : bitLength (idealPow U.ideal σ) ≤ 2 * (δ * l * β) ^ 3 := by
  have hβ : bits U ≤ β := (le_max_right ..).trans given
  have hN : 2 ^ k * 2 ≤ δ * l * β := (two_pow_le_bits _).trans ((bits_entry_le U.T ⟨0, hδ⟩ ⟨0, hδ⟩).trans
    ((Nat.le_add_left ..).trans (hβ.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hδ hl)))))
  refine (max_eq_right (BitsPos.pos _)).trans_le ((idealHt_idealPow hβ hσ).bits_le.trans ?_)
  generalize δ * l * β = B at *
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have entry : k + 2 * B + 2 ≤ 3 * B := by omega
  have square : 4 * (2 ^ k * 2 ^ k) ≤ B * B := (by ring : _ = 2 ^ k * 2 * (2 ^ k * 2)).trans_le (Nat.mul_le_mul hN hN)
  have four : 2 * 2 ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
  calc _ ≤ 2 * B + 2 ^ k * (2 ^ k * (3 * B)) := by gcongr; omega
    _ = (2 + 3 * (2 ^ k * 2 ^ k)) * B := by ring
    _ ≤ (2 * (B * B)) * B := by gcongr; omega
    _ = _ := by ring

section
variable {Γ : Ctx} {k δ l : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {σ : ∀ i, Fin (δ i) → ℕ}
  (hk : PolyU Γ fun i => 2 ^ k i) (hJ : Idx Γ fun i => Fin (δ i)) (hU : Poly Γ U) (hl : PBd Γ l)
  (h : ∀ i a, σ i a ≤ l i)
include hk hJ hU hl h

omit h in
/-- Proof of C.8 (a), last sentence: the partial products `𝔞^σ'`, `σ'_a ≤ l`, are small in the encodings of the
programs, by the same bounds for `d` and for the norm. -/
theorem small_idealPow : Small Γ (fun i => FractionalIdealOf (EN (k i))) fun i 𝔞 =>
    ∃ σ', (∀ a, σ' a ≤ l i) ∧ 𝔞 = idealPow (U i).ideal σ' :=
  have hδ : PBd Γ δ := hJ.card_bd.of_le fun _ => (Fintype.card_fin _).ge
  (Small.idealHt hk ((hδ.mul hl).mul hU.bits_bd)).mono fun _ _ ⟨_, le, e⟩ => e ▸ idealHt_idealPow le_rfl le

open Poly in
/-- Proof of C.8 (a), last sentence: the ideals `𝔞^σ`, `σ_a ≤ l`, are computed by at most `δ l` multiplications. -/
theorem poly_partials (hσ : Poly Γ σ) : Poly Γ fun i => partials (U i).ideal (σ i) := by
  have hI := LatData.poly_ideal hU
  have hδ : PBd Γ δ := hJ.card_bd.of_le fun _ => (Fintype.card_fin _).ge
  have hF : Poly Γ fun i => factorList (σ i) := list_flatMap hJ.enum
    (list_replicate (.of_bd (hσ.weaken.app var) (hl.weaken.of_le fun _ => h ..)) var)
  refine scanl (f := fun i x a => x * (U i).ideal a) hF ((hδ.mul hl).of_le fun i => ?_)
    (Poly.ideal_one hk)
    (Poly.ideal_mul hk.weaken var.fst (hI.weaken.app var.snd))
      ((small_idealPow hk hJ hU hl).mono ?_)
  · refine le_trans (le_of_eq ?_) (sum_le (h i))
    simp [factorList, List.length_flatMap, Fin.sum_univ_def]
  · rintro i _ ⟨u, v, e, rfl⟩
    refine ⟨_, fun a => le_trans ?_ (h i a), foldl_mul_eq ..⟩
    rw [← count_factorList (σ i) a, e, List.count_append]
    exact Nat.le_add_right ..

/-- The ideal `𝔞^σ` is the last partial product. -/
theorem poly_idealPow (kept : Poly Γ fun i => partials (U i).ideal (σ i)) :
    Poly Γ fun i => QL.idealPow (U i).ideal (σ i) :=
  ((kept.list_getLastD (Poly.ideal_one hk)).congr fun _ => getLastD_partials ..).resize_small
    (small_idealPow hk hJ hU hl) fun i => ⟨_, h i, rfl⟩

end

end Weyl

/-! ## Tableaux, the basis `(w_k)`, matrices on `V_ν` -/

open Matrix Finset Shape Weyl Poly

variable {Γ : Ctx} {k δ l : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
  {R K : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R]
  [∀ i, Field (K i)] [∀ i, CharZero (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]

section Points

variable {P : ∀ i, Finset (Fin (δ i) × Fin (δ i))}

private theorem poly_pos (hν : Poly Γ ν) : Poly Γ fun i => pos (ν i) := by
  have rank := PolyU.shape_rank hν
  poly [pos, IsPower, block, below]

private theorem poly_ptMat {u : ∀ i, Pts (P i) (l i)} (h1 : Poly Γ fun i => (1 : R i)) (hδ : PolyU Γ δ) (hP : Poly Γ P)
    (hu : Poly Γ u) : Poly Γ fun i => ptMat (R i) (u i) := by
  refine matrix_ext (.fin hδ) (.fin hδ) ?_
  simp only [ptMat, units_apply]
  poly

private theorem exists_ptMat_eq {δ l : ℕ} {P : Finset (Fin δ × Fin δ)} {R : Type} [CommRing R] (u : Pts P l) (b a) :
    ∃ n ≤ l + 1, ptMat R u b a = n := by
  rw [ptMat, units_apply]
  split_ifs with e h h
  exacts [⟨1 + u ⟨_, h⟩, by omega, by simp⟩, ⟨1, by omega, by simp⟩, ⟨u ⟨_, h⟩, by omega, by simp⟩,
    ⟨0, by omega, by simp⟩]

private theorem bits_le {δ : ℕ} {ν : Shape δ} (u : Pts (pos ν) ν.cols) (A : Tab ν) :
    bits (wordVal ν.len (ptMat ℤ u) A) ≤ 6 * (δ * ν.cols) ^ 2 + 2 := by
  obtain rfl | h := eq_or_ne ν 0
  · rw [wordVal, prod_eq_one fun i _ => absurd i.2 (by simp)]
    exact le_add_self.trans' (by simp [bits_int])
  have e := (bits_coord_le h (ptMat_mem (pos_subset ν) (cols_pos.2 h) u).2 A).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
  exact le_self_add.trans' (Nat.cast_le.1 (e.trans_eq (by push_cast; ring)))

private theorem mul_self_le (n : ℕ) : n * n ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => nlinarith [Nat.lt_two_pow_self (n := n), pow_succ 2 n]

/-- The rank and the number of digits of `l + 1` are at most a number `w` with `2^w ≤ 4 · work ν`. -/
private theorem exists_digits {δ : ℕ} (ν : Shape δ) : ∃ w, 2 ^ w ≤ 4 * work ν ∧ δ ≤ w ∧ (ν.cols + 1).size ≤ w := by
  have pos := work_pos ν
  obtain ⟨w, size⟩ : ∃ w, (2 * work ν).size = w + 1 := Nat.exists_eq_add_one.2 (Nat.size_pos.2 (by omega))
  have power : 2 ^ w ≤ 2 * work ν := Nat.lt_size.1 (size ▸ w.lt_succ_self)
  refine ⟨w + 1, by omega, size ▸ (Nat.lt_size.2 ((two_pow_le_work ν).trans (by omega))).le, ?_⟩
  exact size ▸ Nat.size_le_size (by have := cols_le_work ν; omega)

/-- A list of at most `dim V_ν` tableaux: a tableau has `l` times `O(log² work)` bits, and `dim V_ν ≤ √work`. -/
private theorem leafCount_tableaux_le {δ : ℕ} {ν : Shape δ} {L : List (Tab ν)} (h : L.length ≤ dimV ν) :
    leafCount L ≤ 4000 * (ν.cols * work ν) + work ν + 1 := by
  obtain ⟨w, power, rank, cols⟩ := exists_digits ν
  have pos : 1 ≤ w := (Nat.size_pos.2 ν.cols.succ_pos).trans_le cols
  have labels : leafCount (List.finRange ν.cols) ≤ ν.cols * (2 * w + 1) + 1 := by
    simpa using leafCount_le_mul (u := List.finRange ν.cols) fun j _ =>
      leafCount_nat_le_of_lt (j.2.trans (ν.cols.lt_succ_self.trans (Nat.size_le.1 cols)))
  have entry (A : Tab ν) : leafCount A ≤ ν.cols * (7 * (w * w)) + 1 := by
    refine (leafCount_fun_le A fun j => (leafCount_finset_le_enum (A j).1).trans (leafCount_finRange_le _)).trans ?_
    have : 2 * w + 1 + (3 * (δ * δ) + 1) ≤ 7 * (w * w) := by nlinarith [Nat.mul_le_mul rank rank]
    rw [Enumeration.card_fin]
    nlinarith [Nat.mul_le_mul_left ν.cols this, show leafCount (Enumeration.list : List (Fin ν.cols)) ≤ _ from labels]
  have fourth : w * w * (w * w) ≤ 512 * work ν := by
    have half : w * w ≤ 8 * 2 ^ ((w + 1) / 2) := by
      nlinarith [mul_self_le ((w + 1) / 2), show w ≤ 2 * ((w + 1) / 2) by omega]
    have double : 2 ^ ((w + 1) / 2) * 2 ^ ((w + 1) / 2) ≤ 2 * 2 ^ w := by
      rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right two_pos (by omega)
    nlinarith [Nat.mul_le_mul half half]
  have dim := dimV_sq_le_work ν
  have mixed : dimV ν * (w * w) ≤ 512 * work ν := by nlinarith [sq_nonneg ((dimV ν : ℤ) - w * w)]
  have count : dimV ν ≤ work ν := (Nat.le_self_pow two_ne_zero _).trans dim
  refine (leafCount_le_mul fun A _ => entry A).trans ?_
  nlinarith [Nat.mul_le_mul_right (ν.cols * (7 * (w * w)) + 1) h, Nat.mul_le_mul_left ν.cols mixed]

end Points

section Columns

variable {δ : ℕ} {ν : Shape δ} {P : Tab ν → Prop}

private theorem segments_eq : segments ν P = Enumeration.list.scanl (piStep P) [top ν] := by
  unfold segments piStep
  congr!

open Classical in
/-- The finished list consists of all tableaux with the property, if this passes to the initial sequences. -/
theorem Weyl.getLastD_segments (start : P (top ν))
    (closed : ∀ A, P A → ∀ n, P (extendTop (min_le_right n _) fun j => A (j.castLE (min_le_right ..)))) :
    (segments ν P).getLastD [] = (Enumeration.list : List (Tab ν)).filter P := by
  have initial A (hA : P A) u (hu : u <+: Enumeration.list) : P fun j => if j ∈ u then A j else top ν j := by
    convert extendTop_take A u.length ▸ closed A hA u.length using 3 with j
    rw [List.prefix_iff_eq_take.1 hu]
    simp [List.mem_take_iff_getElem, Enumeration.list, Fin.ext_iff]
  have first : [top ν] = [top ν].filter P := by simp [start]
  rw [segments_eq, List.getLastD_eq_getLast?, List.getLast?_scanl, Option.getD_some, first,
    foldl_piStep _ Enumeration.nodup (by simpa using fun A hA u hu => by convert initial A hA u hu)]
  simp [piChanges]
  rfl

end Columns

/-- The shape `ν` is computed, and the numbers of the proof of C.8 are polynomially bounded. -/
structure Shaped (Γ : Ctx) {δ : Γ.ι → ℕ} (ν : ∀ i, Shape (δ i)) : Prop where
  shape : Poly Γ ν
  work : PBd Γ fun i => work (ν i)

namespace Shaped

private theorem card_sst (i) : Nat.card (SST (ν i)) ≤ dimV (ν i) :=
  Nat.card_eq_fintype_card.trans_le (dimV_eq_card _).ge

private theorem closed_sst (i) (A : Tab (ν i)) (hA : A.Semistandard) (n) :
    Word.Semistandard (extendTop (min_le_right n _) fun j => A (j.castLE (min_le_right ..))) :=
  semistandard_extend _ fun _ _ e => hA _ _ e

variable (h : Shaped Γ ν)
include h

local_rules [le, weaken] Shaped

theorem bd_two_pow : PBd Γ fun i => 2 ^ δ i := h.work.of_le fun _ => two_pow_le_work _

theorem bd_dimV : PBd Γ fun i => dimV (ν i) :=
  h.work.of_le fun _ => (Nat.le_self_pow two_ne_zero _).trans (dimV_sq_le_work _)

/-- The rank of `L_ν`, by (20.2). -/
theorem dim : Poly Γ fun i => dimV (ν i) :=
  ((rat_dimV h.shape).rat_num.int_natAbs.congr fun _ => by simp).resize_small (.nat_le_two_pow h.bd_dimV)
    fun _ => Nat.lt_two_pow_self.le

theorem bd_cols : PBd Γ fun i => (ν i).cols := h.work.of_le fun _ => cols_le_work _

theorem bd_rank : PBd Γ δ := h.work.of_le fun _ => rank_le_work _

theorem bd_rank_sq : PBd Γ fun i => δ i * δ i := ((PBd.const 2).mul h.bd_two_pow).of_le fun _ => mul_self_le _

/-- The rank times the number of digits of `l + 1`. -/
theorem bd_rank_digits : PBd Γ fun i => δ i * ((ν i).cols + 1).size := by
  refine ((PBd.const 8).mul h.work).of_le fun i => ?_
  obtain ⟨w, power, rank, cols⟩ := exists_digits (ν i)
  exact (Nat.mul_le_mul rank cols).trans ((mul_self_le _).trans (by omega))

theorem rank : PolyU Γ δ := (PolyU.shape_rank h.shape).resize_min (.un h.bd_rank) fun _ => le_rfl

theorem fin : Idx Γ fun i => Fin (δ i) := .fin h.rank h.bd_rank h.bd_rank_sq

/-- The at most `2^δ` possibilities for a column are listed. -/
theorem col {c : Γ.ι → ℕ} (hc : Poly Γ c) : Idx Γ fun i => IndexSubset (δ i) (c i) := by
  have list : PolyEnum Γ fun i => IndexSubset (δ i) (c i) :=
    .powersetCard h.fin.enum hc (h.bd_two_pow.of_le fun _ => by simp)
  have card := h.bd_two_pow.of_le fun i => (Enumeration.card_eq _).trans_le (card_col_le (δ := δ i) (c i))
  exact .of_small list card (card.mul card) (.of_le h.fin.enum.leafCount fun _ S _ => leafCount_finset_le_enum S.1)

theorem tab {A : ∀ i, Tab (ν i)} (hA : Poly Γ A) : Poly Γ A :=
  hA.resize_small (.tableau h.bd_rank_sq h.bd_cols) fun _ => trivial

theorem top : Poly Γ fun i => ssTop (ν i) := h.tab (tab_top h.shape h.bd_cols)

private theorem small_tableaux : Small Γ (fun i => List (Tab (ν i))) fun i L => L.length ≤ dimV (ν i) :=
  .of_le (by poly [bd_cols]) fun _ _ => leafCount_tableaux_le

section
variable {P : ∀ i, Tab (ν i) → Prop} (start : ∀ i, P i (QL.top (ν i)))
  (card : ∀ i, Nat.card {A // P i A} ≤ dimV (ν i))
include start card

open Classical in
/-- Tableaux are enumerated column by column: at most `dim V_ν` sequences, each with at most `2^δ` next columns. -/
theorem segments (hP : Poly (Γ.all fun i => Tab (ν i)) fun p => P p.1 p.2.1) :
    Poly Γ fun i => segments (ν i) (P i) := by
  have column : PolyEnum (Γ.all fun i => Fin (ν i).cols) fun p => IndexSubset (δ p.1) ((ν p.1).len p.2.1) :=
    (h.weaken.col (shape_len h.shape.weaken var).toPoly).enum
  have places : PolyEnum Γ fun i => Fin (ν i).cols := h.top.val.enum_of_fun
  simp only [segments_eq]
  refine scanl_inv (fun i u L => L.Nodup ∧ ∀ A ∈ L, P i A ∧ ∀ j ∉ u, A j = QL.top (ν i) j) places
    (h.bd_cols.of_le fun _ => (Enumeration.card_fin _).le) (h.top.val.cons nil) (by simpa using start)
    (fun i u j v L split ⟨nodup, members⟩ => ?_) (h.small_tableaux.mono fun i L ⟨u, _, nodup, members⟩ => ?_)
    (by poly [piStep])
  · have new : j ∉ u := fun hj => (List.nodup_append.1 (split ▸ Enumeration.nodup)).2.2 j hj j (by simp) rfl
    refine ⟨nodup_piStep _ nodup fun A hA => (members A hA).2 j new, fun A' hA' => ?_⟩
    obtain ⟨changed, pass⟩ := List.mem_filter.1 hA'
    obtain ⟨A, hA, changed⟩ := List.mem_flatMap.1 changed
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 changed
    refine ⟨of_decide_eq_true pass, fun k hk => ?_⟩
    rw [List.mem_append, List.mem_singleton, not_or] at hk
    simpa [hk.2] using (members A hA).2 k hk.1
  · exact length_le_dimV (card i) nodup fun A hA => (members A hA).1

variable (closed : ∀ i A, P i A → ∀ n, P i (extendTop (min_le_right n _) fun j => A (j.castLE (min_le_right ..))))
include closed

/-- The finished list. -/
theorem finished (kept : Poly Γ fun i => Weyl.segments (ν i) (P i)) :
    Poly Γ fun i => (Weyl.segments (ν i) (P i)).getLastD [] := by
  refine (kept.list_getLastD nil).resize_small h.small_tableaux fun i => le_trans ?_ (card i)
  classical
  rw [getLastD_segments (start i) (closed i), Nat.card_eq_fintype_card, ← Enumeration.card_eq]
  exact (List.length_filterMap_eq_countP.trans
    ((List.countP_congr fun A _ => by simp).trans List.countP_eq_length_filter)).ge

/-- The finished list is the list of the tableaux. -/
theorem tableaux (list : Poly Γ fun i => (Weyl.segments (ν i) (P i)).getLastD []) : Idx Γ fun i => {A // P i A} := by
  classical
  have le i : Enumeration.card {A // P i A} ≤ dimV (ν i) :=
    (Enumeration.card_eq _).trans_le (Nat.card_eq_fintype_card.ge.trans (card i))
  exact ⟨list.of_enc fun i => by rw [getLastD_segments (start i) (closed i), enc_enum_subtype], h.bd_dimV.of_le le,
    h.work.of_le fun i => (Nat.mul_le_mul (le i) (le i)).trans ((sq _).ge.trans (dimV_sq_le_work _)),
    (Small.tableau h.bd_rank_sq h.bd_cols).of_leafCount_le fun _ A _ => ⟨A.1, trivial, le_rfl⟩⟩

end

/-- Lemma C.8, second paragraph of the proof: the sequences with `A_(j+1) ≤ A_j`. -/
theorem sstSegments : Poly Γ fun i => Weyl.segments (ν i) Word.Semistandard :=
  h.segments (fun _ => semistandard_top _) card_sst (h.weaken.tab var).word_semistandard

/-- The list of the semistandard tableaux, from the lists of sequences. -/
theorem sstList (kept : Poly Γ fun i => Weyl.segments (ν i) Word.Semistandard) :
    Poly Γ fun i => (Weyl.segments (ν i) Word.Semistandard).getLastD [] :=
  h.finished (fun _ => semistandard_top _) card_sst closed_sst kept

/-- The semistandard tableaux as an index set, from their list. -/
theorem sst_of (list : Poly Γ fun i => (Weyl.segments (ν i) Word.Semistandard).getLastD []) :
    Idx Γ fun i => SST (ν i) := h.tableaux (fun _ => semistandard_top _) card_sst closed_sst list

/-- Lemma C.8, first item, second paragraph of the proof: the semistandard tableaux. -/
theorem sst : Idx Γ fun i => SST (ν i) := h.sst_of (h.sstList h.sstSegments)

end Shaped

/-- The list is read off a table with these indices. -/
theorem Idx.indexing {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {β : ∀ i, J i → Type}
    [∀ i j, Enc (β i j)] {f : ∀ i j, β i j} (h : Idx Γ J) (hf : Poly Γ f) : Idx Γ J :=
  { h with enum := Poly.resize hf.enum_of_fun h.enum.leafCount }

/-- The list of the semistandard tableaux is at hand as well. -/
structure Flags (Γ : Ctx) {δ : Γ.ι → ℕ} (ν : ∀ i, Shape (δ i)) : Prop extends Shaped Γ ν where
  enum : PolyEnum Γ fun i => SST (ν i)

namespace Flags

/-- Lemma C.8, first item: the list of the semistandard tableaux is computed from the shape. -/
theorem ofShape (shape : Poly Γ ν) (work : PBd Γ fun i => work (ν i)) : Flags Γ ν :=
  ⟨⟨shape, work⟩, shape.share fun shape => (Shaped.sst ⟨shape, work.weaken⟩).enum⟩

variable (h : Flags Γ ν)
include h

local_rules [le, weaken] Flags

/-- The list is read off a table that is indexed by the tableaux. -/
theorem indexing {β : ∀ i, SST (ν i) → Type} [∀ i Q, Enc (β i Q)] {f : ∀ i Q, β i Q} (hf : Poly Γ f) : Flags Γ ν :=
  ⟨h.toShaped, (h.toShaped.sst.indexing hf).enum⟩

/-- The semistandard tableaux as an index set. -/
theorem sst : Idx Γ fun i => SST (ν i) := { h.toShaped.sst with enum := h.enum }

private theorem places : Poly Γ fun i => pos (ν i) :=
  (poly_pos h.shape).resize ((h.fin.prod h.fin).enum.leafCount.of_le fun _ => leafCount_finset_le_enum _)

/-- The points of `{0, …, l}^P` are listed. -/
theorem pts : Idx Γ fun i => Pts (pos (ν i)) (ν i).cols := by
  have places : Idx Γ fun i => pos (ν i) := (h.fin.prod h.fin).subtype (by poly [places])
  have values := (PolyU.of_bd h.shape.shape_cols h.bd_cols).un_succ
  have card := h.work.of_le fun i => (Enumeration.card_eq _).trans_le (card_pts_le_work (ν i))
  have list : PolyEnum Γ fun i => Pts (pos (ν i)) (ν i).cols := .pi places.enum (.fin values.weaken)
    (h.work.of_le fun _ => Nat.card_eq_fintype_card.trans_le (card_pts_le_work _))
  exact .of_small list card (card.mul card)
    ((places.small_pi (Idx.fin values values.bd (values.bd.mul values.bd)).label).mono (by simp))

/-- Proof of C.8 (a), third paragraph: the coordinates of the `γ 𝗉_ν` are products of minors (`coord_eq_prod`) and
integers of few bits (`bits_coord_le`). -/
private theorem coord {u : ∀ i, Pts (pos (ν i)) (ν i).cols} {A : ∀ i, Tab (ν i)} (hu : Poly Γ u) (hA : Poly Γ A) :
    Poly Γ fun i => wordVal (ν i).len (ptMat ℚ (u i)) (A i) := by
  have few : PBd Γ fun i => bits (wordVal (ν i).len (ptMat ℤ (u i)) (A i)) :=
    (((PBd.const 6).mul (h.bd_rank_sq.mul (h.bd_cols.mul h.bd_cols))).add (.const 2)).of_le
      fun _ => (bits_le ..).trans_eq (by ring)
  have int := (Poly.wordVal_apply (const 1) (poly_ptMat (const (1 : ℤ)) h.rank h.places hu) hA).resize_small
    (.int_abs_le_two_pow few) fun i => mod_cast
      (abs_lt_two_pow_bits (wordVal (ν i).len (ptMat ℤ (u i)) (A i) : ℤ)).le.trans
        (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))
  refine int.rat_intCast.congr fun _ => ?_
  rw [← ptMat_map (Int.castRingHom ℚ), wordVal_map]
  rfl

/-- The coordinates `x_Q` of the tensors `γ 𝗉_ν`. -/
theorem coords (points : Idx Γ fun i => Pts (pos (ν i)) (ν i).cols) :
    Poly Γ fun i => of fun u : Pts (pos (ν i)) (ν i).cols => ssVal (ν i) (ptMat ℚ u) :=
  (PolyMat.ext (const 1) points h.sst (h.weaken.coord var₁ var₂.val)).poly

omit h in
/-- Proof of C.8 (a), end of the third paragraph: the lexicographically first basis is determined from the coordinates
`x_Q` by linear algebra. -/
theorem first (points : Idx Γ fun i => Pts (pos (ν i)) (ν i).cols)
    (coords : Poly Γ fun i => of fun u : Pts (pos (ν i)) (ν i).cols => ssVal (ν i) (ptMat ℚ u)) :
    Poly Γ fun i => first (ν i) := Poly.indepRows (const 1) coords.rows

/-- The points of the first basis, numbered by the semistandard tableaux. -/
theorem numbered (points : Idx Γ fun i => Pts (pos (ν i)) (ν i).cols) (first : Poly Γ fun i => Weyl.first (ν i)) :
    Poly Γ fun i Q => (num (ν i) Q).1 := by
  have chosen : PolyEnum Γ fun i => Weyl.first (ν i) := .subtype points.enum (finset_mem var first.weaken)
  have point : Poly (Γ.all fun i => SST (ν i)) fun p => num (ν p.1) p.2.1 :=
    equiv_trans (equiv_trans (enumEquiv chosen.weaken (enumEquiv_symm h.enum.weaken var).equiv_finCongr))
  exact h.sst.lam (point.val.resize_small points.label.weaken fun _ => trivial)

/-- The coordinate of a flag vector at a tableau is a product of minors. -/
theorem wordVal {A : ∀ i, Tab (ν i)} {x : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (R i)} (h1 : Poly Γ fun i => (1 : R i))
    (hx : Poly Γ x) (hA : Poly Γ A) : Poly Γ fun i => wordVal (ν i).len (x i) (A i) := wordVal_of h1 hx hA h.bd_cols

variable [∀ i, Height (R i)]

omit h [PRing R] in
theorem htOn_gam (i) : HtOn ((ν i).cols + 1).size fun x => ∃ Q a b, x = Weyl.gam (ν i) (R i) Q a b :=
  (HtOn.natCast (Nat.lt_size_self _).le).mono fun _ ⟨_, _, _, e⟩ => e ▸ exists_ptMat_eq ..

/-- Lemma C.8, second item: the matrix `γ_k`, over a ring (`Weyl.gam_spec`). -/
theorem gam_of {Q : ∀ i, SST (ν i)} (point : Poly Γ fun i => (num (ν i) (Q i)).1) (h1 : Poly Γ fun i => (1 : R i)) :
    PolyMat Γ fun i => gam (ν i) (R i) (Q i) :=
  .of h1 h.fin h.fin ⟨_, (h.bd_cols.add (.const 1)).of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self,
    fun i => (htOn_gam i).ht fun a b => ⟨Q i, a, b, rfl⟩⟩
    (poly_ptMat h1 h.rank h.places (point.resize_small h.pts.label fun _ => trivial))

/-- A table of coordinates of flag vectors, for matrices of height `m`. -/
private theorem table {κ κ' : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enumeration (κ' i)]
    [∀ i, Enc (κ' i)] {x : ∀ i, κ i → κ' i → Matrix (Fin (δ i)) (Fin (δ i)) (R i)} {A : ∀ i, κ i → Tab (ν i)}
    {m : Γ.ι → ℕ} {S : ∀ i, R i → Prop} (h1 : Poly Γ fun i => (1 : R i)) (hκ : Idx Γ κ) (hκ' : Idx Γ κ')
    (hm : PBd Γ fun i => δ i * m i) (ht : ∀ i, HtOn (m i) (S i)) (mem : ∀ i j j' a b, S i (x i j j' a b))
    (hx : Poly (Γ.all fun i => κ i × κ' i) fun p => x p.1 p.2.1.1 p.2.1.2)
    (hA : Poly (Γ.all fun i => κ i × κ' i) fun p => A p.1 p.2.1.1) :
    PolyMat Γ fun i => of fun j j' => QL.wordVal (ν i).len (x i j j') (A i j) :=
  have bits := h.bd_cols.mul (hm.add h.bd_rank_sq)
  .of h1 hκ hκ' ⟨_, bits.of_le fun _ => by rw [mul_add],
    fun i => ((ht i).wordVal (ν i)).ht fun j j' => ⟨_, _, mem i j j', rfl⟩⟩
    (matrix_ext hκ.enum hκ'.enum (h.weaken.wordVal h1.weaken hx hA))

/-- The matrix `𝖸` from the `γ_k`. -/
private theorem flagY_table (hγ : Poly Γ fun i => Weyl.gam (ν i) ℚ) : PolyMat Γ fun i => flagY (ν i) :=
  h.table (const 1) h.sst h.sst h.bd_rank_digits htOn_gam (fun _ _ k a b => ⟨k, a, b, rfl⟩) (hγ.weaken.app var₂)
    var₁.val

/-- The same; the list of the `γ_k` is formed once. -/
theorem flagY_of (hγ : Poly Γ fun i => Weyl.gam (ν i) ℚ) : PolyMat Γ fun i => flagY (ν i) :=
  { h.flagY_table hγ with poly := hγ.share fun hγ => (h.weaken.flagY_table hγ).poly }

/-- The list of the `γ_k` over `ℚ`, from the points. -/
theorem gam_rat (points : Poly Γ fun i Q => (num (ν i) Q).1) : Poly Γ fun i => Weyl.gam (ν i) ℚ := by
  exact h.sst.lam (h.weaken.gam_of (points.weaken.app var) (const 1)).poly

/-- The list of the `γ_k`, from the beginning. -/
private theorem gam_all : Poly Γ fun i => Weyl.gam (ν i) ℚ :=
  h.gam_rat (h.numbered h.pts (first h.pts (h.coords h.pts)))

/-- Lemma C.8, second item: the matrix `𝖸` of the coordinates `x_Q` of the `w_k`. -/
theorem flagY : PolyMat Γ fun i => flagY (ν i) := h.flagY_of h.gam_all

/-- The matrix `𝖸` is read off the coordinates of all the tensors `γ 𝗉_ν`. -/
theorem flagY_read (coords : Poly Γ fun i => of fun u : Pts (pos (ν i)) (ν i).cols => ssVal (ν i) (ptMat ℚ u))
    (points : Poly Γ fun i Q => (num (ν i) Q).1) : PolyMat Γ fun i => Weyl.flagY (ν i) :=
  have row := var₁ (Γ := Γ) (α := fun i => SST (ν i)) (β := fun i => SST (ν i))
  have column := var₂ (Γ := Γ) (α := fun i => SST (ν i)) (β := fun i => SST (ν i))
  have entry := coords.weaken.mapp (points.weaken.app column) row
  have entries : Poly Γ fun i => Weyl.flagY (ν i) := matrix_ext h.enum h.enum entry
  { h.flagY with poly := entries.resize h.flagY.poly.leafCount }

end Flags

/-- The matrices `γ_k` and `𝖸⁻¹` are at hand. -/
structure Flagged (Γ : Ctx) {δ : Γ.ι → ℕ} (ν : ∀ i, Shape (δ i)) : Prop extends Flags Γ ν where
  γ : Poly Γ fun i => Weyl.gam (ν i) ℚ
  inv : PolyMat Γ fun i => (Weyl.flagY (ν i))⁻¹

theorem Flags.flagged (h : Flags Γ ν) : Flagged Γ ν := ⟨h, h.gam_all, h.flagY.inv⟩

namespace Flagged

variable (h : Flagged Γ ν)
include h

local_rules [le, weaken] Flagged

/-- The matrix `γ_k` over a field. -/
theorem gam {Q : ∀ i, SST (ν i)} (h1 : Poly Γ fun i => (1 : K i)) (hQ : Poly Γ Q) :
    PolyMat Γ fun i => gam (ν i) (K i) (Q i) :=
  .of h1 h.fin h.fin ⟨_, (h.bd_cols.add (.const 1)).of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self,
    fun i => (Flags.htOn_gam i).ht fun a b => ⟨Q i, a, b, rfl⟩⟩
    (((h.γ.app hQ).matrix_map (h1.weaken.field_ratCast var)).congr fun _ => gam_map _ (Rat.castHom _) _)

/-- The matrix `𝖸⁻¹`. -/
theorem flagInv (h1 : Poly Γ fun i => (1 : K i)) : PolyMat Γ fun i => flagInv (ν i) (K i) := h.inv.ratCast h1

/-- A matrix on `V_ν` from its values at the `w_k`. -/
theorem matrix {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
    {M : ∀ i, Matrix (κ i) (SST (ν i)) (K i)}
    (hM : PolyMat Γ fun i => of fun a Q => (M i *ᵥ ssVal (ν i) (Weyl.gam (ν i) (K i) Q)) a) : PolyMat Γ M :=
  (hM.mul (h.flagInv hM.unit)).congr fun i => (eq_mul_flagInv (M i)).symm

/-- A form on `V_ν` from its values at the `(w_k, w_k')`. -/
theorem form {Φ : ∀ i, Matrix (SST (ν i)) (SST (ν i)) (K i)} (hΦ : PolyMat Γ fun i => of fun Q Q' =>
    ssVal (ν i) (Weyl.gam (ν i) (K i) Q) ⬝ᵥ Φ i *ᵥ ssVal (ν i) (Weyl.gam (ν i) (K i) Q')) : PolyMat Γ Φ :=
  (((h.flagInv hΦ.unit).transpose.mul hΦ).mul (h.flagInv hΦ.unit)).congr fun i => (eq_conj_flagInv (Φ i)).symm

/-- A functional on `V_ν` from its values at the `w_k`. -/
theorem functional {u : ∀ i, SST (ν i) → K i} (h1 : Poly Γ fun i => (1 : K i))
    (hu : Poly (Γ.all fun i => SST (ν i)) fun p => u p.1 ⬝ᵥ ssVal (ν p.1) (Weyl.gam (ν p.1) (K p.1) p.2.1)) :
    Poly Γ u := by
  have row := h.matrix (M := fun i => replicateRow Unit (u i)) (.ext h1 .unit h.sst
    (hu.atExt (f := fun i Q => u i ⬝ᵥ ssVal (ν i) (Weyl.gam (ν i) (K i) Q)) var₂ fun _ => trivial))
  exact row.poly.matrix_app (const ())

/-- Lemma C.8, third item, over a field: the functional `x ↦ x_A` on `V_ν`. -/
theorem yM_row {A : ∀ i, Tab (ν i)} (h1 : Poly Γ fun i => (1 : K i)) (hA : Poly Γ A) :
    Poly Γ fun i => yM (ν i) (K i) (A i) := by
  have values := h.toFlags.table (A := fun i (_ : Unit) => A i) h1 .unit h.sst h.bd_rank_digits Flags.htOn_gam
    (fun _ _ k a b => ⟨k, a, b, rfl⟩) (h.weaken.gam h1.weaken var₂).poly hA.weaken
  have row := h.matrix (M := fun i => replicateRow Unit (yM (ν i) (K i) (A i)))
    (values.congr fun _ => Matrix.ext fun _ _ => (congrFun (yM_mulVec_ssVal _) _).symm)
  exact row.poly.matrix_app (const ())

/-- The vectors `γ_k 𝗉_μ`, for the `γ_k` of `ν`. -/
theorem points {μ : ∀ i, Shape (δ i)} (hμ : Flags Γ μ) :
    PolyMat Γ fun i => of fun (p : SST (μ i)) k => ssVal _ (Weyl.gam (ν i) ℚ k) p := by
  have hγ : Poly (Γ.all fun i => SST (μ i) × SST (ν i)) fun p => Weyl.gam (ν p.1) ℚ p.2.1.2 :=
    (h.weaken.gam (K := fun _ => ℚ) (const 1) var₂).poly
  have table := hμ.table (x := fun i _ k => Weyl.gam (ν i) ℚ k) (A := fun _ p => p.1) (const (1 : ℚ)) hμ.sst h.sst
    h.bd_rank_digits (Flags.htOn_gam (ν := ν)) (fun _ _ k a b => ⟨k, a, b, rfl⟩) hγ var₁.val
  refine table.congr fun _ => ?_
  ext p k
  simp only [of_apply, ssVal]

variable {H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (K i)} (hH : PolyMat Γ H)
include hH

private theorem gram_of : PolyMat Γ fun i => of fun Q Q' => QL.wordVal (ν i).len (Weyl.gam (ν i) (K i) Q) ⬝ᵥ
    wordMat (ν i).len (H i) *ᵥ QL.wordVal (ν i).len (Weyl.gam (ν i) (K i) Q') := by
  have prod : PolyMat (Γ.all fun i => SST (ν i) × SST (ν i)) fun p =>
      (Weyl.gam (ν p.1) (K p.1) p.2.1.1)ᵀ * H p.1 * Weyl.gam (ν p.1) (K p.1) p.2.1.2 :=
    ((h.weaken.gam hH.unit.weaken var₁).transpose.mul hH.weaken).mul (h.weaken.gam hH.unit.weaken var₂)
  obtain ⟨_, hm, ht⟩ := hH.height
  have bits := (((h.bd_rank_digits.add (h.bd_rank.mul hm)).add h.bd_rank_sq).add h.bd_rank_digits).add h.bd_rank_sq
  have few i : Fintype.card (Fin (δ i)) ≤ 2 ^ δ i := (Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le
  refine (h.toFlags.table (x := fun i Q Q' => (Weyl.gam (ν i) (K i) Q)ᵀ * H i * Weyl.gam (ν i) (K i) Q')
    (A := fun i _ => QL.top (ν i)) hH.unit h.sst h.sst (bits.of_le fun _ => by simp only [mul_add, le_refl])
    (fun i => ((Flags.htOn_gam i).dot (ht i) (few i)).dot (Flags.htOn_gam i) (few i))
    (fun _ Q Q' a b => ⟨_, _, fun c => ⟨_, _, fun e => ⟨Q, e, a, rfl⟩, fun e => ⟨e, c, rfl⟩, rfl⟩,
      fun c => ⟨Q', c, b, rfl⟩, rfl⟩) prod.poly h.top.val.weaken).congr fun p => Matrix.ext fun Q Q' => ?_
  simp only [of_apply, form_eq_prod, factor_eq_det]
  refine prod_congr rfl fun i _ => ?_
  change wedge _ (head _) = _
  rw [wedge_apply, increasingList_head]
  exact det_transpose _

/-- Proof of C.8 (a), fourth paragraph, and of D.1, Step 4: the values `∏_i (∧^(c_i) H)(γ_k e_[c_i], γ_k' e_[c_i])` are
products of `l` determinants. -/
theorem gram : PolyMat Γ fun i => of fun Q Q' => QL.wordVal (ν i).len (Weyl.gam (ν i) (K i) Q) ⬝ᵥ
    wordMat (ν i).len (H i) *ᵥ QL.wordVal (ν i).len (Weyl.gam (ν i) (K i) Q') :=
  { h.gram_of hH with poly := hH.poly.share fun kept => (h.weaken.gram_of { hH.weaken with poly := kept }).poly }

private theorem moved_of : PolyMat Γ fun i => of fun Q k => ssVal (ν i) (H i * Weyl.gam (ν i) (K i) k) Q := by
  have prod : PolyMat (Γ.all fun i => SST (ν i) × SST (ν i)) fun p => H p.1 * Weyl.gam (ν p.1) (K p.1) p.2.1.2 :=
    hH.weaken.mul (h.weaken.gam hH.unit.weaken var₂)
  obtain ⟨_, hm, ht⟩ := hH.height
  have bits := ((h.bd_rank.mul hm).add h.bd_rank_digits).add h.bd_rank_sq
  have few i : Fintype.card (Fin (δ i)) ≤ 2 ^ δ i := (Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le
  exact h.toFlags.table (x := fun i _ Q => H i * Weyl.gam (ν i) (K i) Q) (A := fun _ => Subtype.val) hH.unit h.sst
    h.sst (bits.of_le fun _ => by simp only [mul_add, le_refl]) (fun i => HtOn.dot (ht i) (Flags.htOn_gam i) (few i))
    (fun _ _ Q a b => ⟨_, _, fun c => ⟨a, c, rfl⟩, fun c => ⟨Q, c, b, rfl⟩, rfl⟩) prod.poly var₁.val

/-- The coordinates `x_Q` of the vectors `γ w_k = (γ γ_k) 𝗉_ν`, for `γ = H`. -/
theorem moved : PolyMat Γ fun i => of fun Q k => ssVal (ν i) (H i * Weyl.gam (ν i) (K i) k) Q :=
  { h.moved_of hH with poly := hH.poly.share fun kept => (h.weaken.moved_of { hH.weaken with poly := kept }).poly }

end Flagged

namespace Flags

variable (h : Flags Γ ν) {H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (K i)}
include h

/-- The matrix `H_ν` with its height, which bounds the value of `restrictText`. -/
theorem ssForm_of_height (hH : PolyMat Γ H) : PolyMat Γ fun i => QL.ssForm (ν i) (H i) :=
  h.flagged.form ((h.flagged.gram hH).congr fun _ => by
    simp only [QL.ssForm, ← yM_mulVec_ssVal, ← mulVec_mulVec, dotProduct_mulVec _ (yM _ _)ᵀ, vecMul_transpose])

/-- Proof of D.1, before Step 1: the matrix of `γ = H` on `V_ν` is computed from the vectors `γ w_k`. -/
theorem ssMat (hH : PolyMat Γ H) : PolyMat Γ fun i => ssMat (ν i) (H i) :=
  h.flagged.matrix
    ((h.flagged.moved hH).congr fun _ => Matrix.ext fun _ _ => (congrFun (ssMat_mulVec_ssVal ..) _).symm)

/-- The matrix `H_ν` for any form `H` that is computed. -/
theorem ssForm (h1 : Poly Γ fun i => (1 : K i)) (hH : Poly Γ H) : PolyMat Γ fun i => ssForm (ν i) (H i) :=
  h.ssForm_of_height (.self h1 h.fin h.fin hH)

/-- The Gram matrix of the `y_Q` for the standard inner product. -/
theorem ssForm_one : PolyMat Γ fun i => QL.ssForm (ν i) (1 : Matrix _ _ ℚ) :=
  h.ssForm_of_height (K := fun _ => ℚ) (.one (const 1) h.fin)

/-- The ideals `𝔞^σ(Q)`, from the partial products. -/
theorem ideals {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i) (hU : Poly Γ U)
    (products : Poly (Γ.all fun i => SST (ν i)) fun p => Weyl.partials (U p.1).ideal p.2.1.1.wt) :
    Poly Γ fun i => ((U i).weyl (ν i)).ideal := Poly.lam h.enum
  (poly_idealPow hk.weaken h.fin.weaken hU.weaken h.bd_cols.weaken (fun _ => wt_le _) products)

/-- The ideals `𝔞^σ(Q)` and the Gram matrix of `T` in the basis `(y_Q)`, for bounds on the value of `latText`. -/
theorem weyl {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i) (hU : Poly Γ U) :
    Poly Γ fun i => (U i).weyl (ν i) :=
  have products := poly_partials hk.weaken h.fin.weaken hU.weaken h.bd_cols.weaken (fun _ => wt_le _)
    (word_wt h.rank.weaken var.val)
  (h.ideals hk hU products).mk (h.ssForm (en_one hk) hU.tl).poly

end Flags

/-- The Gram matrix of the `w_k`. -/
theorem Flagged.vecGram (h : Flagged Γ ν) : Poly Γ fun i => of fun j j' => Weyl.vec (ν i) j ⬝ᵥ Weyl.vec (ν i) j' :=
  (h.gram (K := fun _ => ℚ) (.one (const 1) h.fin)).poly.congr fun _ => by
    simp only [wordMat_one, one_mulVec]
    rfl

/-! ## The inputs of Lemma C.8, for all `N`, `δ`, shapes and lattices

The lattice is given as in Definition C.2; shapes and tableaux are given besides, and are small against `δ` and
`work ν`. The program is `AppC.exists_weylLattices`. -/

section Given

variable (hδ : PBd Γ δ) (hw : PBd Γ fun i => work (ν i))
include hδ

theorem Small.shape_of_bd (hl : PBd Γ l) : Small Γ (fun i => Shape (δ i)) fun i μ => μ.cols ≤ l i := by
  have small : Small Γ (fun i => Fin (δ i) → ℕ) fun i f => ∀ a, f a ≤ l i := by size
  exact small.of_leafCount_le fun _ μ h => ⟨μ, fun a => (μ.le_cols a).trans h, le_rfl⟩

theorem PBd.leafCount_shape (hl : PBd Γ fun i => (ν i).cols) : PBd Γ fun i => leafCount (ν i) :=
  have ⟨_, hm, le⟩ := Small.shape_of_bd hδ hl
  hm.of_le fun i => le i _ le_rfl

include hw in
theorem PBd.leafCount_sst : PBd Γ fun i => leafCount (Enumeration.list : List (SST (ν i))) := by
  obtain ⟨_, hm, le⟩ := Small.tableau (hδ.mul hδ) (hw.of_le fun _ => cols_le_work _)
  have card i : Enumeration.card (SST (ν i)) ≤ work (ν i) :=
    ((Enumeration.card_eq _).trans (dimV_eq_card _).symm).trans_le
    ((Nat.le_self_pow two_ne_zero _).trans (dimV_sq_le_work _))
  exact (((hw.of_le card).mul hm).add (.const 1)).of_le fun i => leafCount_le_mul fun Q _ => le i Q.1 trivial

end Given

/-- A lattice `U` over some `𝓞_N`, given as in Definition C.2. -/
structure GivenLat : Type where
  /-- `N = 2 ^ k` -/
  k : ℕ
  /-- the rank -/
  δ : ℕ
  /-- the lattice -/
  U : LatData (EN k) (Fin δ)

/-- A lattice and a shape with `l ≥ 1` columns. -/
structure GivenShape : Type extends GivenLat where
  /-- the shape -/
  ν : Shape δ
  ne : ν ≠ 0

end QL
