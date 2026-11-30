/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.GINX16
import QL.Algo.Lattice.Rat.Reduce
public import QL.Data.Real.Radical
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import QL.LinAlg.Positive.Factor
import QL.Data.Sizes.Rules
import QL.Data.Number.Root
import QL.Poly.Tactic.Reuse.Keep
public import QL.Lattice.Reduce.LLL.Size
import QL.Analysis.Operator.Form

/-! # [GINX16], Section 4.2: unbalanced reduction (Algorithm 2, Theorem 4.1)

The comparisons in lines 2 and 3 are those of paper 3, Remark 18.7. -/

public section

namespace QL.GINX16

open Matrix Finset
open LLL (Data Valid)

variable {r : ℕ}

/-- `‖b_j^*‖` for the basis with the Gram matrix `G`. -/
noncomputable abbrev len (G : Matrix (Fin r) (Fin r) ℚ) : Fin r → ℝ := norms (gsSq G)

section
variable {G : Matrix (Fin r) (Fin r) ℚ} {U : Matrix (Fin r) (Fin r) ℤ} {D D' : Data r ℚ} {B : Fin r → ℚ} {σ : ℝ}
  {i j k : Fin r} {y : Fin r → ℝ}

theorem norms_nonneg (B : Fin r → ℚ) (j) : 0 ≤ norms B j := Real.sqrt_nonneg _

theorem norms_sq (h : 0 < B j) : norms B j ^ 2 = B j := Real.sq_sqrt (mod_cast h.le)

@[sign] theorem norms_pos (h : 0 < B j) : 0 < norms B j := Real.sqrt_pos.2 (mod_cast h)

theorem len_sq (h : G.PosDef) (j) : len G j ^ 2 = (gsSq G j : ℚ) := norms_sq (gsSq_pos h j)

theorem len_pos (h : G.PosDef) (j) : 0 < len G j := norms_pos (gsSq_pos h j)

@[sign] theorem one_le_defect (y : Fin r → ℝ) (s σ) : 1 ≤ defect y s σ := one_le_prod₀ fun _ _ => le_max_left ..

theorem defect_eq (y : Fin r → ℝ) (i : Fin r) (σ) : defect y i σ = max 1 (y i / σ) * defect y (i + 1) σ := by
  have block : ({j : Fin r | i.1 ≤ j.1} : Finset _) = insert i ({j : Fin r | i.1 + 1 ≤ j.1} : Finset _) := by
    ext
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [defect, block, prod_insert (by simp), defect]

theorem defect_eq_one {s : ℕ} (pos : 0 < σ) : defect y s σ ≤ 1 ↔ ∀ j : Fin r, s ≤ j → y j ≤ σ := by
  constructor
  · intro h j hj
    have factor_le : max 1 (y j / σ) ≤ defect y s σ := by
      rw [defect, ← mul_prod_erase _ _ (mem_filter.2 ⟨mem_univ j, hj⟩)]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun _ _ => le_max_left ..)
    exact (div_le_one pos).1 ((le_max_right ..).trans (factor_le.trans h))
  · intro h
    exact (prod_eq_one fun j hj => max_eq_left ((div_le_one pos).2 (h j (mem_filter.1 hj).2))).le

/-! ## One round -/

/-- After line 9, `μ` and the `‖c_l^*‖²` are those of the new basis. -/
private theorem valid_update (h : Valid G D) (e : (j : ℕ) = i + 1) (α : ℤ) : Valid G (update D i j α) :=
  (h.addRow (by omega) α).exchange e

/-- The Gram-Schmidt norms before and after line 9. -/
private structure Exchanged (D D' : Data r ℚ) (i j : Fin r) (α : ℤ) : Prop where
  first : norms D'.B i ^ 2 = norms D.B j ^ 2 + (D.μ j i + α) ^ 2 * norms D.B i ^ 2
  volume : norms D'.B i * norms D'.B j = norms D.B i * norms D.B j
  other : ∀ l, l ≠ i → l ≠ j → norms D'.B l = norms D.B l

private theorem exchanged (h : Valid G D) (e : (j : ℕ) = i + 1) (α : ℤ) : Exchanged D (update D i j α) i j α := by
  have ne : j ≠ i := Fin.ne_of_val_ne (by omega)
  have pos := (valid_update h e α).pos
  have first : (update D i j α).B i = D.B j + (D.μ j i + α) ^ 2 * D.B i := by simp [update, Data.exchange, h.diag]
  have second : (update D i j α).B j = D.B i * D.B j / (update D i j α).B i := by simp [update, Data.exchange, ne]
  refine ⟨?_, ?_, fun l hl hl' => by simp [norms, update, Data.exchange, hl, hl']⟩
  · rw [norms_sq (pos i), norms_sq (h.pos i), norms_sq (h.pos j), first]
    norm_cast
  · have squares : (update D i j α).B i * (update D i j α).B j = D.B i * D.B j := by
      rw [second, mul_div_cancel₀ _ (pos i).ne']
    rw [norms, norms, norms, norms, ← Real.sqrt_mul (mod_cast (pos i).le), ← Real.sqrt_mul (mod_cast (h.pos i).le)]
    exact congrArg Real.sqrt (mod_cast squares)

private theorem aim_nonneg : 0 ≤ aim (norms B) σ i j := by
  unfold aim norms
  positivity

/-- For `|μ + α| = aim` the new `‖b_i^*‖` would be `max(1, ‖b_i^*‖/σ) ‖b_j^*‖`. -/
private theorem aim_sq (hi : 0 < y i) (pos : 0 < σ) :
    y j ^ 2 + aim y σ i j ^ 2 * y i ^ 2 = (max 1 (y i / σ) * y j) ^ 2 := by
  unfold aim
  obtain short | long := le_total (y i / σ) 1
  · have radicand : (y i / σ) ^ 2 - 1 ≤ 0 := sub_nonpos.2 (pow_le_one₀ (by positivity) short)
    simp [Real.sqrt_eq_zero_of_nonpos radicand, short]
  · rw [max_eq_right long, mul_pow, Real.sq_sqrt (sub_nonneg.2 (one_le_pow₀ long))]
    field

private theorem aim_le (hi : 0 < y i) (hj : 0 < y j) (pos : 0 < σ) : aim y σ i j ≤ y j / σ := by
  have root_le : √((y i / σ) ^ 2 - 1) ≤ y i / σ := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  calc aim y σ i j ≤ y j / y i * (y i / σ) := by unfold aim; gcongr
    _ = y j / σ := div_mul_div_cancel₀ hi.ne'

/-- The rounding in lines 5 and 7. -/
private theorem abs_add_alpha_mem (pos : 0 < σ) :
    |(D.μ j i : ℝ) + alpha D σ i j| ∈ Set.Icc (aim (norms D.B) σ i j) (aim (norms D.B) σ i j + 1) := by
  unfold alpha
  split_ifs with short
  · have ratio_le : norms D.B i / σ ≤ 1 := (div_le_one pos).2 short
    have radicand : (norms D.B i / σ) ^ 2 - 1 ≤ 0 :=
      sub_nonpos.2 (pow_le_one₀ (div_nonneg (norms_nonneg ..) pos.le) ratio_le)
    have aim_eq : aim (norms D.B) σ i j = 0 := by rw [aim, Real.sqrt_eq_zero_of_nonpos radicand, mul_zero]
    have near : |D.μ j i + round (-D.μ j i)| ≤ 1 := by
      rw [← abs_neg, neg_add']
      exact (abs_sub_round _).trans (by norm_num)
    rw [aim_eq, zero_add]
    exact ⟨abs_nonneg _, mod_cast near⟩
  · have low := Int.le_ceil (-(D.μ j i : ℝ) + aim (norms D.B) σ i j)
    have up := Int.ceil_lt_add_one (-(D.μ j i : ℝ) + aim (norms D.B) σ i j)
    rw [abs_of_nonneg (by linarith [aim_nonneg (B := D.B) (σ := σ) (i := i) (j := j)])]
    constructor <;> linarith

/-- The invariant (13) for one round, with `a_i = max(1, ‖b_i^*‖/σ)`. -/
private theorem Exchanged.first_mem (H : Exchanged D D' i j (alpha D σ i j)) (h : Valid G D) (pos : 0 < σ) {a : ℝ}
    (ha : a = max 1 (norms D.B i / σ)) : norms D'.B i ∈ Set.Icc (a * norms D.B j) (a * norms D.B j + σ * a) := by
  obtain ⟨low, up⟩ := abs_add_alpha_mem (D := D) (i := i) (j := j) pos
  have first := H.first
  have hi := norms_pos (h.pos i)
  have hj := norms_pos (h.pos j)
  have aimed : norms D.B j ^ 2 + aim (norms D.B) σ i j ^ 2 * norms D.B i ^ 2 = (a * norms D.B j) ^ 2 :=
    ha ▸ aim_sq hi pos
  have ht : 0 ≤ aim (norms D.B) σ i j := aim_nonneg
  have a_pos : 0 < a := ha ▸ lt_max_of_lt_left one_pos
  have len_le : norms D.B i ≤ σ * a := (div_le_iff₀' pos).1 (ha ▸ le_max_right ..)
  rw [← sq_abs (_ + _)] at first
  generalize aim (norms D.B) σ i j = t, norms D.B j = x, norms D.B i = y, |(D.μ j i : ℝ) + alpha D σ i j| = u at *
  have mul_le : t * y ≤ a * x := le_of_sq_le_sq (by nlinarith [sq_nonneg x]) (by positivity)
  refine ⟨le_of_sq_le_sq ?_ (norms_nonneg ..), le_of_sq_le_sq ?_ (by positivity)⟩
  · calc (a * x) ^ 2 = x ^ 2 + t ^ 2 * y ^ 2 := aimed.symm
      _ ≤ x ^ 2 + u ^ 2 * y ^ 2 := by gcongr
      _ = norms D'.B i ^ 2 := first.symm
  · have hu : 0 ≤ u := ht.trans low
    calc norms D'.B i ^ 2 = x ^ 2 + u ^ 2 * y ^ 2 := first
      _ ≤ x ^ 2 + (t + 1) ^ 2 * y ^ 2 := by gcongr
      _ = (a * x) ^ 2 + 2 * (t * y) * y + y ^ 2 := by rw [← aimed]; ring
      _ ≤ (a * x) ^ 2 + 2 * (a * x) * (σ * a) + (σ * a) ^ 2 := by gcongr
      _ = (a * x + σ * a) ^ 2 := by ring

/-! ## The loop -/

/-- The data after the round `i`, for `i + 1 = j`. -/
private noncomputable def unbalRound (σ : ℝ) (i j : Fin r) (D : Data r ℚ) : Data r ℚ := update D i j (alpha D σ i j)

private theorem unbalRound_b (σ : ℝ) (ne : i ≠ j) (l) :
    (unbalRound σ i j D).b l = if l = i then D.b j + alpha D σ i j • D.b i else if l = j then D.b i else D.b l := by
  funext c
  simp only [unbalRound, update, Data.exchange, submatrix_apply, id, Equiv.swap_apply_def, updateRow_apply]
  grind

/-- The input of the loop of line 3: `k` is the last index with `‖b_k^*‖ ≥ σ`. -/
@[sign] private structure IsLast (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℝ) (k : Fin r) : Prop where
  posDef : G.PosDef
  pos : 0 < σ
  long : σ ≤ len G k
  short : ∀ l, k < l → len G l ≤ σ

private theorem lastLong_spec {s : ℕ} (hG : G.PosDef) (pos : 0 < σ) (h : lastLong (gsSq G) σ s = some k) :
    s ≤ k ∧ IsLast G σ k := by
  obtain ⟨le, long⟩ : s ≤ k ∧ σ ≤ len G k := by simpa using List.mem_of_getLast? h
  refine ⟨le, hG, pos, long, fun l hl => le_of_not_ge fun l_long => hl.not_ge ?_⟩
  obtain ⟨u, e⟩ := List.getLast?_eq_some_iff.1 h
  have mem : l ∈ u ++ [k] := by
    rw [← e]
    simpa [l_long] using le.trans hl.le
  have sorted : (u ++ [k]).Pairwise (· < ·) := e ▸ (List.pairwise_lt_finRange r).filter _
  obtain mem | mem := List.mem_append.1 mem
  · exact ((List.pairwise_append.1 sorted).2.2 l mem k (by simp)).le
  · exact (List.mem_singleton.1 mem).le

private theorem lastLong_eq_none {s : ℕ} : lastLong (gsSq G) σ s = none ↔ ∀ j : Fin r, s ≤ j → len G j < σ := by
  simp [lastLong]

/-- The invariants (13), expanded, and (15) at the end of round `i`. -/
private structure Inv (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℝ) (k i : Fin r) (D : Data r ℚ) : Prop where
  valid : Valid G D
  row : ∀ l < i, D.b l = (1 : Matrix (Fin r) (Fin r) ℤ) l
  before : ∀ l < i, norms D.B l = len G l
  low : σ ≤ norms D.B i
  up : norms D.B i ≤ (k + 1 - i) * σ * defect (len G) i σ
  after : ∀ l, i < l → norms D.B l ≤ σ
  le_defect : ∀ ν, 0 < ν → ν ≤ σ → defect (len G) i ν ≤ defect (norms D.B) i ν
  defect_le : ∀ ν, 0 < ν → ν ≤ σ → defect (norms D.B) (i + 1) ν * (σ * defect (len G) i σ) ≤ ν * defect (len G) i ν

private theorem IsLast.inv_start (h : IsLast G σ k) : Inv G σ k k (LLL.start G) := by
  have rest : defect (len G) (k + 1) σ = 1 := ((defect_eq_one h.pos).2 h.short).antisymm (one_le_defect ..)
  have mul_defect : σ * defect (len G) k σ = len G k := by
    rw [defect_eq, rest, mul_one, max_eq_right ((one_le_div h.pos).2 h.long), mul_div_cancel₀ _ h.pos.ne']
  refine ⟨LLL.valid_start h.posDef, fun _ _ => rfl, fun _ _ => rfl, h.long, ?_, h.short,
    fun _ _ _ => le_rfl, fun ν pos le => ?_⟩
  · rw [add_sub_cancel_left, one_mul, mul_defect]
    rfl
  · rw [mul_defect, defect_eq, max_eq_right ((one_le_div pos).2 (le.trans h.long))]
    exact le_of_eq (by rw [LLL.start]; field_simp)

/-- The left side of (16): the volume stays, and the first norm grows from `x` to `x'`. -/
private theorem max_mul_max_le {x x' y y' ν : ℝ} (hν : 0 < ν) (long : ν ≤ x) (grows : x ≤ x')
    (volume : x' * y' = y * x) : max 1 (y / ν) * max 1 (x / ν) ≤ max 1 (x' / ν) * max 1 (y' / ν) := by
  have x_pos : 0 < x := hν.trans_le long
  have x'_pos : 0 < x' := x_pos.trans_le grows
  rw [max_eq_right ((one_le_div hν).2 long), max_eq_right ((one_le_div hν).2 (long.trans grows)),
    max_mul_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity), one_mul, mul_one,
    div_mul_div_comm, div_mul_div_comm, volume]
  gcongr

private theorem Inv.step (h : IsLast G σ k) (e : (j : ℕ) = i + 1) (H : Inv G σ k j D) :
    Inv G σ k i (unbalRound σ i j D) := by
  have pos : 0 < σ := h.pos
  have lt : i < j := by omega
  have valid : Valid G (unbalRound σ i j D) := valid_update H.valid e _
  have E : Exchanged D (unbalRound σ i j D) i j _ := exchanged H.valid e _
  obtain ⟨a, ha⟩ : ∃ a, a = max 1 (len G i / σ) := ⟨_, rfl⟩
  have one_le : 1 ≤ a := ha ▸ le_max_left ..
  obtain ⟨low, up⟩ := E.first_mem H.valid pos (a := a) (by rw [H.before i lt, ha])
  have defect_i : defect (len G) i σ = a * defect (len G) j σ := by rw [defect_eq, ← ha, e]
  have old_pos : 0 < norms D.B j := norms_pos (H.valid.pos j)
  have second_mul_le : norms (unbalRound σ i j D).B j * a ≤ len G i := by
    refine le_of_mul_le_mul_right ?_ old_pos
    rw [← H.before i lt, ← E.volume, mul_assoc, mul_comm]
    gcongr
  have grows : norms D.B j ≤ norms (unbalRound σ i j D).B i := (le_mul_of_one_le_left old_pos.le one_le).trans low
  have rest (ν) : defect (norms (unbalRound σ i j D).B) (j + 1) ν = defect (norms D.B) (j + 1) ν :=
    prod_congr rfl fun l hl => by rw [E.other l (by grind) (by grind)]
  refine ⟨valid, fun l hl => ?_, fun l hl => ?_, H.low.trans grows, up.trans ?_, fun l hl => ?_, fun ν hν le => ?_,
    fun ν hν le => ?_⟩
  · rw [unbalRound_b σ lt.ne, ite_eq_right hl.ne, ite_eq_right (hl.trans lt).ne, H.row l (hl.trans lt)]
  · rw [E.other l hl.ne (hl.trans lt).ne, H.before l (hl.trans lt)]
  · have one_le_defect : 1 ≤ defect (len G) j σ := one_le_defect ..
    calc a * norms D.B j + σ * a
        ≤ a * ((k + 1 - j) * σ * defect (len G) j σ) + σ * (a * defect (len G) j σ) := by
          gcongr
          exacts [H.up, le_mul_of_one_le_right (by positivity) one_le_defect]
      _ = (k + 1 - i) * σ * defect (len G) i σ := by
        rw [defect_i, e]
        push_cast
        ring
  · obtain rfl | ne := eq_or_ne l j
    · have len_le : len G i ≤ σ * a := (div_le_iff₀' pos).1 (ha ▸ le_max_right ..)
      exact le_of_mul_le_mul_right (second_mul_le.trans len_le) (by positivity)
    · exact (E.other l hl.ne' ne).trans_le (H.after l (by omega))
  · have pair_le := max_mul_max_le hν (le.trans H.low) grows (E.volume.trans (by rw [H.before i lt]))
    rw [defect_eq _ i ν, defect_eq _ i ν, ← e, defect_eq (norms (unbalRound σ i j D).B) j ν, rest]
    calc _ ≤ max 1 (len G i / ν) * defect (norms D.B) j ν := by gcongr; exact H.le_defect ν hν le
      _ = max 1 (len G i / ν) * max 1 (norms D.B j / ν) * defect (norms D.B) (j + 1) ν := by rw [defect_eq, mul_assoc]
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  · have factor_le : max 1 (norms (unbalRound σ i j D).B j / ν) * max 1 (len G i / σ) ≤ max 1 (len G i / ν) := by
      have len_pos := len_pos h.posDef i
      rw [max_mul_of_nonneg _ _ (by positivity), one_mul, div_mul_eq_mul_div]
      exact max_le (by gcongr) (le_max_of_le_right (by rw [← ha]; gcongr))
    rw [defect_i, defect_eq _ i ν, ← e, defect_eq _ j ν, rest, ha]
    calc _ = max 1 (norms (unbalRound σ i j D).B j / ν) * max 1 (len G i / σ) *
          (defect (norms D.B) (j + 1) ν * (σ * defect (len G) j σ)) := by ring
      _ ≤ max 1 (len G i / ν) * (ν * defect (len G) j ν) :=
        mul_le_mul factor_le (H.defect_le ν hν le) (by unfold defect; positivity) (by positivity)
      _ = _ := by ring

/-! ## The size of the entries of `U` -/

/-- A bound for the sum of the absolute values of the entries of `G`, for the `1 / ‖b_l^*‖²`, and for their roots. -/
private def mass (G : Matrix (Fin r) (Fin r) ℚ) : ℚ := 1 + (∑ a, ∑ b, |G a b| + ∑ l, |(gsSq G l)⁻¹|)

/-- A round multiplies the bound for the entries of `U` by at most this number, if `1 / σ ≤ w`. -/
private def growth (G : Matrix (Fin r) (Fin r) ℚ) (w : ℕ) : ℚ := 2 + mass G * (mass G + w)

private theorem le_mass_sq {x : ℚ} (h : x ≤ ∑ a, ∑ b, |G a b| + ∑ l, |(gsSq G l)⁻¹|) : x ≤ mass G ^ 2 :=
  (h.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) two_ne_zero)

private theorem one_le_growth (w) : 1 ≤ growth G w :=
  one_le_two.trans (le_add_of_nonneg_right (by unfold mass; positivity))

private theorem abs_one_apply_le (a b : Fin r) : |((1 : Matrix (Fin r) (Fin r) ℤ) a b : ℚ)| ≤ 1 := by
  rw [one_apply]
  split <;> simp

private theorem diag_rowsGram_le {E : ℚ} (hU : ∀ a b, |(U a b : ℚ)| ≤ E) (j) : rowsGram G U j j ≤ (E * mass G) ^ 2 := by
  have term_le (a b) : U j a * (G a b * U j b) ≤ E ^ 2 * |G a b| :=
    calc U j a * (G a b * U j b) ≤ |(U j a : ℚ)| * (|G a b| * |(U j b : ℚ)|) := by
          rw [← abs_mul, ← abs_mul]
          exact le_abs_self _
      _ ≤ E * (|G a b| * E) := by
          have E_nonneg : 0 ≤ E := (abs_nonneg _).trans (hU j a)
          gcongr <;> apply hU
      _ = E ^ 2 * |G a b| := by ring
  calc rowsGram G U j j = ∑ a, ∑ b, U j a * (G a b * U j b) := by
        simp only [rowsGram_eq, conj_apply, bilin_apply, dotProduct, mulVec, mul_sum, map_apply,
          eq_intCast]
    _ ≤ ∑ a, ∑ b, E ^ 2 * |G a b| := sum_le_sum fun a _ => sum_le_sum fun b _ => term_le a b
    _ = E ^ 2 * ∑ a, ∑ b, |G a b| := by simp only [mul_sum]
    _ ≤ E ^ 2 * mass G ^ 2 := by
        gcongr
        exact le_mass_sq (le_add_of_nonneg_right (by positivity))
    _ = (E * mass G) ^ 2 := by ring

private theorem Inv.abs_alpha_le {E : ℚ} {w : ℕ} (hU : ∀ a b, |(D.b a b : ℚ)| ≤ E) (h : IsLast G σ k) (lt : i < j)
    (H : Inv G σ k j D) (hw : σ⁻¹ ≤ w) : |(alpha D σ i j : ℚ)| ≤ E * mass G * (mass G + w) + 1 := by
  have valid := H.valid
  have mass_nonneg : 0 ≤ mass G := by unfold mass; positivity
  have bound_nonneg : 0 ≤ E * mass G := mul_nonneg ((abs_nonneg _).trans (hU i i)) mass_nonneg
  have old : D.B i = gsSq G i := by
    have squares := congrArg (· ^ 2) (H.before i lt)
    simp only [norms_sq (valid.pos i), len_sq h.posDef] at squares
    exact_mod_cast squares
  have mu_le : |D.μ j i| ≤ E * mass G * mass G := by
    have component := (gsMu_sq_mul_gsSq_le valid.posDef lt).trans (diag_rowsGram_le hU j)
    rw [valid.gsMu_eq lt, valid.gsSq_eq, old, ← le_mul_inv_iff₀ (gsSq_pos h.posDef i)] at component
    refine abs_le_of_sq_le_sq (component.trans ?_) (by positivity)
    rw [mul_pow (E * mass G)]
    gcongr
    refine le_mass_sq ((le_abs_self _).trans (le_add_of_nonneg_of_le (by positivity) ?_))
    exact single_le_sum (f := fun l => |(gsSq G l)⁻¹|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have sq_le : D.B j ≤ (E * mass G) ^ 2 :=
    valid.gsSq_eq j ▸ (gsSq_le_diag valid.posDef j).trans (diag_rowsGram_le hU j)
  have len_le : norms D.B j ≤ E * mass G := Real.sqrt_le_iff.2 ⟨mod_cast bound_nonneg, mod_cast sq_le⟩
  have aim_le : aim (norms D.B) σ i j ≤ E * mass G * w :=
    (aim_le (norms_pos (valid.pos i)) (norms_pos (valid.pos j)) h.pos).trans
      (mul_le_mul len_le hw (inv_pos.2 h.pos).le (mod_cast bound_nonneg))
  have rounded := (abs_add_alpha_mem (D := D) (i := i) (j := j) h.pos).2
  have mu_le' : |(D.μ j i : ℝ)| ≤ E * mass G * mass G := mod_cast mu_le
  have real : |(alpha D σ i j : ℝ)| ≤ E * mass G * (mass G + w) + 1 := by
    have triangle := abs_add_le ((D.μ j i : ℝ) + alpha D σ i j) (-D.μ j i)
    rw [add_neg_cancel_comm, abs_neg] at triangle
    linarith
  exact_mod_cast real

private theorem Inv.abs_unbalRound_le {E : ℚ} {w : ℕ} (hU : ∀ a b, |(D.b a b : ℚ)| ≤ E) (h : IsLast G σ k) (lt : i < j)
    (H : Inv G σ k j D) (hw : σ⁻¹ ≤ w)
    (one_le : 1 ≤ E) (a b) : |((unbalRound σ i j D).b a b : ℚ)| ≤ E * growth G w := by
  have old (a) : |(D.b a b : ℚ)| ≤ E * growth G w :=
    (hU a b).trans (le_mul_of_one_le_right (zero_le_one.trans one_le) (one_le_growth w))
  rw [unbalRound_b σ lt.ne]
  split_ifs
  · have unit : |(D.b i b : ℚ)| ≤ 1 := H.row i lt ▸ abs_one_apply_le i b
    calc |((D.b j + alpha D σ i j • D.b i) b : ℚ)| = |(D.b j b : ℚ) + alpha D σ i j * D.b i b| := by simp
      _ ≤ |(D.b j b : ℚ)| + |(alpha D σ i j : ℚ)| * |(D.b i b : ℚ)| := by
          rw [← abs_mul]
          exact abs_add_le ..
      _ ≤ E + |(alpha D σ i j : ℚ)| * 1 := by gcongr; exact hU j b
      _ ≤ E + (E * mass G * (mass G + w) + 1) := by simpa using H.abs_alpha_le hU h lt hw
      _ ≤ E * growth G w := by rw [growth]; linarith
  · exact old _
  · exact old _

/-- The state of the loop of line 3 after the rounds `u`. -/
private def Passed (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℝ) (k : Fin r) (u : List (Fin r)) (D : Data r ℚ) : Prop :=
  ∃ i : Fin r, i + u.length = k ∧ Inv G σ k i D ∧ ∀ a b, |(D.b a b : ℚ)| ≤ growth G ⌈σ⁻¹⌉₊ ^ u.length

private theorem IsLast.passed_nil (h : IsLast G σ k) : Passed G σ k [] (LLL.start G) :=
  ⟨k, rfl, h.inv_start, by simpa [LLL.start] using abs_one_apply_le⟩

/-- The rounds go down from `j = k`. -/
private theorem Passed.next {s : ℕ} {u v} (H : Passed G σ k u D) (h : IsLast G σ k)
    (e : (((List.finRange r).take (k + 1)).drop (s + 1)).reverse = u ++ j :: v) :
    Passed G σ k (u ++ [j]) (unbalRound σ (pred j) j D) := by
  obtain ⟨i, hi, inv, bounded⟩ := H
  have length := congrArg List.length e
  have entry := congrArg (·[u.length]?) e
  simp only [List.length_reverse, List.length_drop, List.length_take, List.length_finRange, List.length_append,
    List.length_cons] at length
  have position : (j : ℕ) + u.length = k := by
    rw [List.getElem?_reverse (by simp; omega)] at entry
    simp [List.getElem?_take, List.getElem?_eq_some_iff, Fin.ext_iff] at entry
    omega
  obtain rfl : j = i := Fin.ext (by omega)
  have succ : (j : ℕ) = pred j + 1 := by simp only [pred]; omega
  refine ⟨pred j, by rw [List.length_append, List.length_singleton]; omega, inv.step h succ, fun a b => ?_⟩
  rw [List.length_append, List.length_singleton, pow_succ]
  exact inv.abs_unbalRound_le bounded h (by omega) (Nat.le_ceil _) (one_le_pow₀ (one_le_growth _)) a b

private theorem Passed.abs_le {u} (H : Passed G σ k u D) (a b) : |(D.b a b : ℚ)| ≤ growth G ⌈σ⁻¹⌉₊ ^ r :=
  have ⟨_, _, _, bounded⟩ := H
  (bounded a b).trans (pow_le_pow_right₀ (one_le_growth _) (by omega))

/-! ## Theorem 4.1: the output -/

/-- The conclusion of [GINX16] Theorem 4.1 for the block from `s` on. -/
structure Unbalanced (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℝ) (s : Fin r) (U : Matrix (Fin r) (Fin r) ℤ) : Prop where
  det : IsUnit U.det
  row : ∀ j < s, U j = (1 : Matrix (Fin r) (Fin r) ℤ) j
  before : ∀ j < s, len (rowsGram G U) j = len G j
  up : len (rowsGram G U) s ≤ (r - s) * σ * defect (len G) s σ
  after : ∀ j, s < j → len (rowsGram G U) j ≤ σ
  /-- If line 2 does not return, then `‖c_1‖ ≥ σ`. -/
  low : (∃ j, s ≤ j ∧ σ ≤ len G j) → σ ≤ len (rowsGram G U) s
  /-- (1), in the case that line 2 does not return. -/
  defect_mem : (∃ j, s ≤ j ∧ σ ≤ len G j) → ∀ ν, 0 < ν → ν ≤ σ → defect (len (rowsGram G U)) s ν ∈
    Set.Icc (defect (len G) s ν) (len (rowsGram G U) s / (σ * defect (len G) s σ) * defect (len G) s ν)

/-- The return in line 2. -/
private theorem unbalanced_one (pos : 0 < σ) {s : Fin r} (short : ∀ j, s ≤ j → len G j < σ) : Unbalanced G σ s 1 := by
  have absurd : ¬∃ j, s ≤ j ∧ σ ≤ len G j := fun ⟨j, le, long⟩ => (short j le).not_ge long
  have rank : (1 : ℝ) ≤ r - s := by
    rw [le_sub_iff_add_le']
    exact_mod_cast s.2
  refine ⟨by simp, fun _ _ => rfl, by simp [rowsGram_one], ?_, fun j lt => ?_, (absurd ·|>.elim), (absurd ·|>.elim)⟩
  · calc len (rowsGram G 1) s ≤ 1 * σ * 1 := by simpa [rowsGram_one] using (short s le_rfl).le
      _ ≤ (r - s) * σ * defect (len G) s σ := by gcongr; exact one_le_defect ..
  · simpa [rowsGram_one] using (short j lt.le).le

/-- The return in line 11. -/
private theorem Inv.unbalanced {s : Fin r} (H : Inv G σ k s D) (pos : 0 < σ) : Unbalanced G σ s D.b := by
  have kept : norms D.B = len (rowsGram G D.b) := congrArg norms (funext H.valid.gsSq_eq).symm
  refine ⟨H.valid.unit, H.row, kept ▸ H.before, (kept ▸ H.up).trans ?up, kept ▸ H.after,
    fun _ => kept ▸ H.low, fun _ ν hν le => ⟨kept ▸ H.le_defect ν hν le, ?right⟩⟩
  case up =>
    gcongr
    exact_mod_cast k.2
  case right =>
    have first_nonneg := norms_nonneg D.B s
    rw [← kept, div_mul_eq_mul_div, le_div_iff₀ (by positivity), defect_eq,
      max_eq_right ((one_le_div hν).2 (le.trans H.low))]
    calc _ = norms D.B s / ν * (defect (norms D.B) (s + 1) ν * (σ * defect (len G) s σ)) := mul_assoc ..
      _ ≤ norms D.B s / ν * (ν * defect (len G) s ν) :=
          mul_le_mul_of_nonneg_left (H.defect_le ν hν le) (by positivity)
      _ = _ := by field_simp

variable {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}

private theorem IsLast.meets_rounds (last : IsLast G σ k) {s : ℕ} : (rounds (LLL.start G) σ s k).Meets ans ok 0 (r + 1)
    (Passed G σ k (((List.finRange r).take (k + 1)).drop (s + 1)).reverse) :=
  .le (.forEach (c := 0) (e := 0) (Passed G σ k) last.passed_nil fun _ _ _ _ e H => .step_bind (.step (H.next last e)))
    (by simp) (by simp; omega)

/-- [GINX16] Theorem 4.1; the running time is `feas_unbal`. -/
theorem meets_unbal (hG : G.PosDef) (pos : 0 < σ) (s : Fin r) :
    (unbal G σ s).Meets ans ok 0 (r + 1) (Unbalanced G σ s) := by
  refine .step_bind (.step_bind ?_)
  cases found : lastLong (gsSq G) σ s with
  | none => exact .pure (unbalanced_one pos (lastLong_eq_none.1 found))
  | some k =>
    obtain ⟨s_le, last⟩ := lastLong_spec hG pos found
    refine last.meets_rounds.map ?_
    rintro D ⟨i, hi, H, -⟩
    obtain rfl : i = s := Fin.ext (by simp at hi; omega)
    exact H.unbalanced pos

end

/-! ## Theorem 4.1: the running time -/

variable {Γ : Ctx} {r s : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
  {D : ∀ i, Data (r i) ℚ} {B : ∀ i, Fin (r i) → ℚ} {σ : Γ.ι → ℝ} {j k : ∀ i, Fin (r i)}

attribute [poly_side] gsSq_ne_zero

/-- The rounding in line 7, by binary search: `t = √(z² - A)` for a radical `z` and a rational number `A`. -/
private theorem poly_ceil {q A : Γ.ι → ℚ} {t z : Γ.ι → ℝ} (hq : Poly Γ q) (hA : Poly Γ A) (hz : PolyRad Γ z)
    (nonneg : ∀ i, 0 ≤ t i) (le : ∀ i, t i ≤ z i) (e : ∀ i, t i ^ 2 + A i = z i * z i) :
    Poly Γ fun i => ⌈(q i : ℝ) + t i⌉ := by
  have floor_le (i) : ⌊q i⌋ ≤ ⌈(q i : ℝ) + t i⌉ := by
    have : ((⌊q i⌋ : ℤ) : ℝ) ≤ q i := mod_cast Int.floor_le (q i)
    exact_mod_cast this.trans ((le_add_of_nonneg_right (nonneg i)).trans (Int.le_ceil _))
  have excess_le (i) : (⌈(q i : ℝ) + t i⌉ - ⌊q i⌋).toNat ≤ ⌈z i⌉₊ + 1 := by
    have : (q i : ℝ) < (⌊q i⌋ : ℤ) + 1 := mod_cast Int.lt_floor_add_one (q i)
    rw [Int.toNat_le, sub_le_iff_le_add, Int.ceil_le]
    push_cast
    linarith [Nat.le_ceil (z i), le i]
  have lt_iff (i) (x : ℝ) : x < t i ↔ x < 0 ∨ x * x + A i < z i * z i := by
    rw [← e, add_lt_add_iff_right, ← sq]
    obtain neg | pos := lt_or_ge x 0
    · exact iff_of_true (neg.trans_le (nonneg i)) (.inl neg)
    · simp [pos.not_gt, sq_lt_sq₀ pos (nonneg i)]
  have test (i) (m : ℕ) : (m + ⌊q i⌋ - 1 - q i < 0 ∨
      (((m + ⌊q i⌋ - 1 - q i) * (m + ⌊q i⌋ - 1 - q i) + A i : ℚ) : ℝ) < z i * z i) ↔
      m ≤ (⌈(q i : ℝ) + t i⌉ - ⌊q i⌋).toNat := by
    rw [Int.le_toNat (sub_nonneg.2 (floor_le i)), le_sub_iff_add_le, Int.le_ceil_iff, ← sub_lt_iff_lt_add', lt_iff]
    norm_cast
  have excess : Poly Γ fun i => (⌈(q i : ℝ) + t i⌉ - ⌊q i⌋).toNat :=
    .binarySearch (by poly) excess_le (.congr_iff (by poly) fun p => test p.1 p.2.1)
  refine .congr (a := fun i => (⌈(q i : ℝ) + t i⌉ - ⌊q i⌋).toNat + ⌊q i⌋) (by poly) fun i => ?_
  have := floor_le i
  omega

derive_poly norms as PolyRad

private theorem poly_alpha (hD : Poly Γ D) (hσ : PolyRad Γ σ) (hj : Poly Γ j) (hk : Poly Γ k)
    (B_pos : ∀ i l, 0 < (D i).B l) (pos : ∀ i, 0 < σ i) : Poly Γ fun i => alpha (D i) (σ i) (j i) (k i) := by
  have norm_pos i l := norms_pos (B_pos i l)
  have radicand (i) (long : ¬norms (D i).B (j i) ≤ σ i) : aim (norms (D i).B) (σ i) (j i) (k i) ^ 2 +
      ((D i).B (k i) / (D i).B (j i) : ℚ) = norms (D i).B (k i) / σ i * (norms (D i).B (k i) / σ i) := by
    have aimed := aim_sq (j := k i) (norm_pos i (j i)) (pos i)
    have len_ne := (norm_pos i (j i)).ne'
    have σ_ne := (pos i).ne'
    rw [max_eq_right ((one_le_div (pos i)).2 (not_le.1 long).le)] at aimed
    rw [Rat.cast_div, ← norms_sq (B_pos i _), ← norms_sq (B_pos i _)]
    field_simp at aimed ⊢
    linarith
  simp only [alpha, ← Rat.cast_neg]
  exact .ite (by poly) (by poly) (poly_ceil (by poly) (by poly) (by poly) (fun _ => aim_nonneg)
    (fun _ => aim_le (norm_pos ..) (norm_pos ..) (pos _)) fun p => radicand p.1 p.2)

private derive_poly pred

private theorem poly_update {α : Γ.ι → ℤ} (hD : Poly Γ D) (hj : Poly Γ j) (hk : Poly Γ k) (hα : Poly Γ α) :
    Poly Γ fun i => update (D i) (j i) (k i) (α i) := by
  have indices := (Data.poly_b hD).enum_of_matrix
  refine Data.poly_of (.matrix_ext indices indices ?_) (.matrix_ext indices indices ?_) (.lam indices ?_) <;>
    simp only [update, Data.exchange, submatrix_apply, of_apply, id, updateRow_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> poly

/-- Line 1. -/
private theorem poly_start (hG : Poly Γ G) (pd : ∀ i, (G i).PosDef) : Poly Γ fun i => LLL.start (G i) := by
  have coefficients := hG.gsMu_fun fun i => gsSq_ne_zero (pd i)
  unfold LLL.start
  poly

private derive_poly lastLong given (hσ : PolyRad Γ σ)

/-- The data that belong to the basis `U`. -/
private def dataOf {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (U : Matrix (Fin r) (Fin r) ℤ) : Data r ℚ :=
  { LLL.start (rowsGram G U) with b := U }

private theorem poly_dataOf {U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hG : Poly Γ G) (hU : Poly Γ U)
    (pd : ∀ i, (rowsGram (G i) (U i)).PosDef) : Poly Γ fun i => dataOf (G i) (U i) :=
  have first := poly_start (by poly) pd
  Data.poly_of hU (Data.poly_μ first :) (Data.poly_B first :)

/-- The data are small if the entries of `U` are. -/
private theorem small_data {b : Γ.ι → ℚ} (hG : Poly Γ G) (pd : ∀ i, (G i).PosDef) (hb : Poly Γ b) :
    Small Γ _ fun i (D : Data (r i) ℚ) => Valid (G i) D ∧ ∀ a c, |(D.b a c : ℚ)| ≤ b i := by
  have bases : Small Γ _ fun i (U : Matrix (Fin (r i)) (Fin (r i)) ℤ) => IsUnit U.det ∧ ∀ a c, |(U a c : ℚ)| ≤ b i :=
    (Small.like hG (.int_abs_le_rat hb)).mono fun _ _ h => h.2
  refine (bases.image (f := fun i => dataOf (G i)) (poly_dataOf hG.weaken .var ?_)).mono ?_
  · exact fun ⟨i, _, unit, _⟩ => posDef_rowsGram (pd i) unit.ne_zero
  · rintro i ⟨U, μ, B⟩ ⟨valid, le⟩
    refine ⟨U, ⟨valid.unit, le⟩, ?_⟩
    unfold dataOf
    congr
    · ext a c
      rcases lt_trichotomy a c with lt | rfl | lt
      · simpa [LLL.start, lt.ne, gsMu_eq_zero _ lt.le] using valid.upper a c lt
      · simpa [LLL.start, gsMu_eq_zero _ le_rfl] using valid.diag a
      · simpa [LLL.start, lt.ne'] using (valid.gsMu_eq lt).symm
    · exact (funext valid.gsSq_eq).symm

variable {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

/-- Lines 4 to 9 read the data that are kept. -/
private theorem feas_round (hD : Poly Γ D) (hσ : PolyRad Γ σ) (hj : Poly Γ j) (B_pos : ∀ i l, 0 < (D i).B l)
    (pos : ∀ i, 0 < σ i) : Feas Γ ans fun i =>
    (Alg.step [2016, 2, 8] (alpha (D i) (σ i) (pred (j i)) (j i))).bind fun α =>
      .step [2016, 2, 9] (update (D i) (pred (j i)) (j i) α) :=
  .bind (.step _ (poly_alpha hD hσ (by poly) hj B_pos pos)) (.step _ (poly_update hD.weaken (by poly) hj.weaken .var))

/-- The Gram matrix `G` serves only to bound the sizes. -/
private theorem feas_rounds (hG : Poly Γ G) (hD : Poly Γ D) (first : ∀ i, D i = LLL.start (G i)) (hσ : PolyRad Γ σ)
    (hs : Poly Γ s) (hk : Poly Γ k) (last : ∀ i, IsLast (G i) (σ i) (k i)) :
    Feas Γ ans fun i => (rounds (D i) (σ i) (s i) (k i)).bind fun E => .pure E.b := by
  have pd i := (last i).posDef
  have bound : Poly Γ fun i => growth (G i) ⌈(σ i)⁻¹⌉₊ ^ r i := by poly [growth, mass]
  have indices := (Data.poly_b hD).enum_of_matrix
  have passed i := first i ▸ ((last i).meets_rounds (ans := ans i) (ok := ⊤) (s := s i)).sure
  refine .bind ?_ (.pure (.resize_small (Data.poly_b .var) (Small.like hG (.int_abs_le_rat bound)).weaken fun p =>
    (passed p.1 _ p.2.2).abs_le))
  refine .forEach (fun i => Passed (G i) (σ i) (k i)) (fun i => first i ▸ (last i).passed_nil)
    (fun i u j v U e H => .bind (.step rfl) fun _ e' => e' ▸ .step (H.next (last i) e))
    ((small_data hG pd bound).mono ?_) (by poly) hD ?_
  · rintro i D ⟨u, v, -, H⟩
    exact ⟨H.choose_spec.2.1.valid, H.abs_le⟩
  · refine feas_round Poly.var.snd hσ.weaken Poly.var.fst ?_ fun _ => (last _).pos
    exact fun ⟨_, _, _, _, _, _, _, inv, _⟩ => inv.valid.pos

/-- The running time in [GINX16] Theorem 4.1, for a target that is a root of a rational number. -/
@[poly] theorem feas_unbal (hG : Poly Γ G) (hσ : PolyRad Γ σ) (hs : Poly Γ s) (pd : ∀ i, (G i).PosDef)
    (pos : ∀ i, 0 < σ i) : Feas Γ ans fun i => unbal (G i) (σ i) (s i) := by
  refine .step_let (poly_start hG pd) (.step_option (lastLong.poly (Data.poly_B .var) hs.weaken hσ.weaken) (by poly)
    (feas_rounds hG.weaken⁺ Poly.var.weaken (·.1.2.2) hσ.weaken⁺ hs.weaken⁺ .var ?_))
  rintro ⟨⟨i, _, rfl⟩, _, found⟩
  exact (lastLong_spec (pd i) (pos i) found).2

end QL.GINX16
