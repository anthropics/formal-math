/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.MM11
public import QL.Prob.Uniform.Matrix
public import QL.Poly.Tactic.Derive
import QL.Data.Matrix.Basic
import QL.Data.Ring.ZMod
import QL.Prob.Tail.Chebyshev
import QL.Comb.List.Count
public import QL.Algebra.AddChar.Fourier

/-! # A method for [MM11] Theorem 2.6: heavy Fourier coefficients on `ℤ_q^m`, `q` prime

The values of `h r - α ⬝ r` are counted at pairwise independent points, for each guess of `α` on a few points. A shift
of the points by `e_i` shifts the counts by `α_i`. By Parseval's identity there are at most `1/τ` heavy coefficients. -/

public section

open Finset Matrix

namespace QL.MM11

open Common PMF

/-! ## Pairwise independent points -/

/-- Different coefficient vectors with a common entry `1` give independent combinations of the rows. -/
theorem uniformLaw_map_vecMul_pair {K ι κ : Type} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {u u' : ι → K} {i : ι} (hu : u i = 1) (hu' : u' i = 1) (ne : u ≠ u') :
    ((uniformLaw (Matrix ι κ K)).map fun R => (u ᵥ* R, u' ᵥ* R)) = uniformLaw _ := by
  obtain ⟨j, differ⟩ := Function.ne_iff.1 ne
  rw [← uniformLaw_matrix_map_mulVec_pair hu hu' (sub_ne_zero.2 differ).isUnit, ← uniformLaw_map_transpose (ι := ι),
    map_comp]
  simp [Function.comp_def, mulVec_transpose]

variable {m q k N : ℕ} {τ : ℚ}

/-- The digits of `q^k + t` in base `q`; for `t < q^k` the leading one is `1`. -/
@[expose] def coef (q k t : ℕ) : Fin (k + 1) → ZMod q := fun j => ((q ^ k + t) / q ^ j.val : ℕ)

theorem coef_last (hq : 0 < q) {t : ℕ} (ht : t < q ^ k) : coef q k t (.last k) = 1 := by
  simp [coef, add_comm (q ^ k), Nat.add_div_right _ (Nat.pow_pos hq), Nat.div_eq_of_lt ht]

theorem coef_injOn (hq : 2 ≤ q) : Set.InjOn (coef q k) (Set.Iio (q ^ k)) := by
  intro t ht t' ht' same
  have lt {t : ℕ} (ht : t < q ^ k) : q ^ k + t < q ^ (k + 1) := by rw [pow_succ]; nlinarith
  have digits : finFunctionFinEquiv.symm ⟨_, lt ht⟩ = finFunctionFinEquiv.symm ⟨_, lt ht'⟩ :=
    funext fun j => Fin.ext ((ZMod.natCast_eq_natCast_iff' ..).1 (congrFun same j))
  simpa using digits

/-! ## The method -/

/-- The number `N` of points. -/
@[expose] def checks (m q : ℕ) (τ : ℚ) : ℕ := ⌈16 * (m + 1) * q ^ 5 / τ ^ 2⌉₊

/-- The vector `e_(i - 1)`, and zero for `i = 0`. -/
@[expose] def shift (m q : ℕ) (i : Fin (m + 1)) : Fin m → ZMod q := fun j => if j.succ = i then 1 else 0

/-- The point number `t`, shifted by `e_(i - 1)`. -/
@[expose] def point (R : Matrix (Fin (k + 1)) (Fin m) (ZMod q)) (i : Fin (m + 1)) (t : ℕ) : Fin m → ZMod q :=
  coef q k t ᵥ* R + shift m q i

/-- The queries: `N` points for each shift. -/
@[expose] def points (N : ℕ) (R : Matrix (Fin (k + 1)) (Fin m) (ZMod q)) : List (Fin m → ZMod q) :=
  List.ofFn fun x : Fin ((m + 1) * N) => point R x.divNat x.modNat

/-- How often the answer for the shift `i`, minus the guessed value, is `j`; `σ` is the guess on the drawn members. -/
@[expose] def tally (N : ℕ) (a : List (ZMod q)) (σ : Fin (k + 1) → ZMod q) (i : ℕ) (j : ZMod q) : ℕ :=
  (List.range N).countP fun t => a.getD (t + N * i) 0 - coef q k t ⬝ᵥ σ = j

/-- The counts for the shift `i` are those without shift, moved by `c`, up to `N √τ / (2 q²)`. -/
@[expose] def Moved (τ : ℚ) (N : ℕ) (a : List (ZMod q)) (σ : Fin (k + 1) → ZMod q) (i : ℕ) (c : ZMod q) : Prop :=
  ∀ j ∈ (List.range q : List ℕ), 4 * q ^ 4 * ((tally N a σ i (j + c) : ℚ) - tally N a σ 0 j) ^ 2 ≤ N ^ 2 * τ

instance (a : List (ZMod q)) (σ : Fin (k + 1) → ZMod q) (i c) : Decidable (Moved τ N a σ i c) := by
  unfold Moved; infer_instance

/-- The candidate for the guess `σ`. -/
@[expose] def candidate (m : ℕ) (τ : ℚ) (N : ℕ) (a : List (ZMod q)) (σ : Fin (k + 1) → ZMod q) : Fin m → ZMod q :=
  fun i => (((List.range q).find? fun c : ℕ => Moved τ N a σ (i + 1) c).getD 0 : ℕ)

/-- The candidates for all guesses. -/
@[expose] def candidates (m k : ℕ) (τ : ℚ) (N : ℕ) (a : List (ZMod q)) : List (Fin m → ZMod q) :=
  (List.range (q ^ (k + 1))).map fun s => candidate m τ N a fun j : Fin (k + 1) => ((s / q ^ j.val : ℕ) : ZMod q)

/-! ## The length of the list -/

theorem checks_le (hτ : 0 ≤ τ) : checks m q τ ≤ 16 * (m + 1) * q ^ 5 * ⌈1 / τ⌉₊ ^ 2 := by
  refine Nat.ceil_le.2 ?_
  calc (16 * (m + 1) * q ^ 5 / τ ^ 2 : ℚ) = 16 * (m + 1) * q ^ 5 * (1 / τ) ^ 2 := by ring
    _ ≤ 16 * (m + 1) * q ^ 5 * ⌈1 / τ⌉₊ ^ 2 := by gcongr; exact Nat.le_ceil _
    _ = _ := by push_cast; rfl

theorem pow_clog_le (hq : q.Prime) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (q : ℚ) ^ (Nat.clog q (checks m q τ) + 1) ≤ 17 * (m + 1) * q ^ 7 / τ ^ 2 := by
  have one_le : (1 : ℚ) ≤ (m + 1) * q ^ 5 / τ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hτ.le hτ').trans (mod_cast Nat.mul_pos m.succ_pos (pow_pos hq.pos 5))
  have pos : 0 < checks m q τ := Nat.ceil_pos.2 (by rw [mul_assoc, mul_div_assoc]; linarith)
  have le : (checks m q τ : ℚ) ≤ 17 * (m + 1) * q ^ 5 / τ ^ 2 :=
    calc (checks m q τ : ℚ) ≤ 16 * (m + 1) * q ^ 5 / τ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 16 * (m + 1) * q ^ 5 / τ ^ 2 + (m + 1) * q ^ 5 / τ ^ 2 := by gcongr
      _ = _ := by ring
  calc (q : ℚ) ^ (Nat.clog q (checks m q τ) + 1) ≤ q * checks m q τ * q := by
        rw [pow_succ]
        gcongr
        exact_mod_cast (Nat.pow_clog_lt_mul hq.one_lt pos).le
    _ ≤ q * (17 * (m + 1) * q ^ 5 / τ ^ 2) * q := by gcongr
    _ = _ := by ring

/-! ## Heavy coefficients are found -/

variable [NeZero q] (h : (Fin m → ZMod q) → ZMod q) (α : Fin m → ZMod q)

/-- The share of the points `r` with `h r - α ⬝ r = j`. -/
@[expose] noncomputable def share (j : ZMod q) : ℝ := (uniformLaw (Fin m → ZMod q)).prob {r | h r - α ⬝ᵥ r = j}

theorem coeff_eq_sum : coeff h α = ∑ j, share h α j * ZMod.stdAddChar j := by
  have fibers := sum_fiberwise univ (fun r => h r - α ⬝ᵥ r) fun r => (ZMod.stdAddChar (h r - α ⬝ᵥ r) : ℂ)
  rw [coeff, expect_eq_sum_div_card, ← fibers, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2], sum_const, share, pr_uniform]
  simp [div_mul_eq_mul_div]

/-- Parseval's identity. -/
theorem sum_norm_coeff_sq : ∑ α, ‖coeff h α‖ ^ 2 = 1 := by
  have transform (α) : coeff h α = Fourier.ft (fun r => ZMod.stdAddChar (h r)) α := by
    simp only [coeff, Fourier.ft, Fourier.ch_eq, ← AddChar.map_add_eq_mul, dotProduct_neg, sub_eq_add_neg]
  simp [transform, Fourier.sum_norm_ft_sq]

/-- There are at most `1/τ` heavy coefficients. -/
theorem card_heavy_le (hτ : 0 < τ) : #{α | τ ≤ ‖coeff h α‖ ^ 2} ≤ (1 / τ : ℝ) := by
  rw [le_div_iff₀ (mod_cast hτ), ← sum_norm_coeff_sq h, ← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun α hα => (mem_filter.1 hα).2).trans
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

private theorem candidate_mem (a : List (ZMod q)) (σ : Fin (k + 1) → ZMod q) :
    candidate m τ N a σ ∈ candidates m k τ N a := by
  let s := finFunctionFinEquiv fun j => (⟨(σ j).val, (σ j).val_lt⟩ : Fin q)
  refine List.mem_map.2 ⟨s, List.mem_range.2 s.2, congrArg _ (funext fun j => ?_)⟩
  have digit := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply _ : finFunctionFinEquiv.symm s = _) j)
  rw [← ZMod.natCast_mod, ← finFunctionFinEquiv_symm_apply_val, digit, ZMod.natCast_zmod_val]

variable [Fact q.Prime] {h α}

/-- If a shift by `d ≠ 0` changes the shares by at most `η`, the coefficient is at most `q² η`. -/
theorem norm_coeff_le {d : ZMod q} (hd : d ≠ 0) {η : ℝ} (near : ∀ j, |share h α (j + d) - share h α j| ≤ η) :
    ‖coeff h α‖ ≤ q ^ 2 * η := by
  have η_nonneg : 0 ≤ η := (abs_nonneg _).trans (near 0)
  have multiples (t : ℕ) : |share h α (t * d) - share h α 0| ≤ t * η := by
    induction t with
    | zero => simp
    | succ t ih =>
      have step := near (t * d)
      push_cast
      rw [add_one_mul, add_one_mul]
      exact (abs_sub_le _ (share h α (t * d)) _).trans (by linarith)
  have all (j : ZMod q) : |share h α j - share h α 0| ≤ q * η := by
    have le := multiples (j / d).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at le
    exact le.trans (by gcongr; exact (ZMod.val_lt _).le)
  have centered : coeff h α = ∑ j, (share h α j - share h α 0 : ℝ) * (ZMod.stdAddChar j : ℂ) := by
    simp only [coeff_eq_sum, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, ZMod.sum_stdAddChar, mul_zero,
      sub_zero]
  calc ‖coeff h α‖ ≤ ∑ _ : ZMod q, q * η := by
        refine centered ▸ norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real]
        exact all j
    _ = _ := by simp [sq, mul_assoc]

omit [NeZero q] in
/-- The counts with the right guess. -/
private theorem tally_eq (R : Matrix (Fin (k + 1)) (Fin m) (ZMod q)) (i : Fin (m + 1)) (j : ZMod q) :
    tally N ((points N R).map h) (R *ᵥ α) i (j + α ⬝ᵥ shift m q i) =
      #{t : Fin N | h (point R i t) - α ⬝ᵥ point R i t = j} := by
  have answer (t : Fin N) : ((points N R).map h).getD (t + N * i) 0 = h (point R i t) := by
    have lt : t + N * i < (m + 1) * N := (finProdFinEquiv (i, t)).2
    have quot : (t + N * i) / N = i := by rw [Nat.add_mul_div_left _ _ t.pos, Nat.div_eq_of_lt t.2, zero_add]
    simp [points, lt, Fin.divNat, Fin.modNat, quot, Nat.mod_eq_of_lt t.2]
  have guess (t : ℕ) : α ⬝ᵥ point R i t = coef q k t ⬝ᵥ R *ᵥ α + α ⬝ᵥ shift m q i := by
    rw [point, dotProduct_add, dotProduct_comm, dotProduct_mulVec]
  have range : List.range N = List.ofFn fun t : Fin N => t.val := List.ext_getElem (by simp) (by simp)
  rw [tally, range, List.countP_ofFn]
  simp only [answer, guess, decide_eq_true_eq, ← sub_sub, sub_eq_iff_eq_add]

private theorem pr_tally_dev_le (hN : N ≤ q ^ k) (i : Fin (m + 1)) (j : ZMod q) {ε : ℝ} (hε : 0 < ε) :
    (uniformLaw (Matrix (Fin (k + 1)) (Fin m) (ZMod q))).prob
      {R | ε ≤ |#{t : Fin N | h (point R i t) - α ⬝ᵥ point R i t = j} - N * share h α j|} ≤ N / (4 * ε ^ 2) := by
  have two_le : 2 ≤ q := (Fact.out : q.Prime).two_le
  have lt (t : Fin N) : t.val < q ^ k := t.2.trans_le hN
  have leading (t : Fin N) : coef q k t (.last k) = 1 := coef_last (by omega) (lt t)
  have one (t : Fin N) : (uniformLaw _).map (point (k := k) · i t) = uniformLaw (Fin m → ZMod q) := by
    rw [← PMF.map_add_right_uniform (shift m q i), ← uniformLaw_matrix_map_vecMul (leading t ▸ isUnit_one), PMF.map_map]
    rfl
  have two (t t' : Fin N) (ne : t ≠ t') :
      ((uniformLaw _).map fun R => (point (k := k) R i t, point R i t')) = uniformLaw ((Fin m → ZMod q) × _) := by
    have differ : coef q k t ≠ coef q k t' := fun same => ne (Fin.ext (coef_injOn two_le (lt t) (lt t') same))
    rw [← PMF.map_add_right_uniform (shift m q i, shift m q i),
      ← uniformLaw_map_vecMul_pair (leading t) (leading t') differ, PMF.map_map]
    rfl
  let hit : Set (Fin m → ZMod q) := {r | h r - α ⬝ᵥ r = j}
  have single (t : Fin N) : (uniformLaw _).prob {R | point (k := k) R i t ∈ hit} = share h α j := by
    rw [share, ← one t, pr_map]
    rfl
  have pair (t t' : Fin N) (ne : t ≠ t') :
      (uniformLaw _).prob {R | point (k := k) R i t ∈ hit ∧ point R i t' ∈ hit} = share h α j ^ 2 :=
    calc _ = (uniformLaw ((Fin m → ZMod q) × _)).prob (hit ×ˢ hit) := by rw [← two t t' ne, pr_map]; rfl
      _ = (uniformLaw _).expectation (hit.indicator fun _ => share h α j) := by
          rw [PMF.uniform_prod, pr_bind]
          refine ex_congr fun r _ => ?_
          by_cases mem : r ∈ hit <;> simp [mem, share, hit, Set.preimage]
      _ = _ := by rw [ex_indicator_const, sq, share]
  simpa [hit] using pr_card_dev_le (S := univ) (E := fun (t : Fin N) R => h (point R i t) - α ⬝ᵥ point R i t = j) _
    (fun t _ => single t) (fun t _ t' _ => pair t t') hε

/-- If all counts are near their means, the right guess gives `α`. -/
private theorem candidate_eq {θ : ℝ} (gap : q ^ 2 * θ ≤ ‖coeff h α‖) (sq : (q ^ 2 * θ) ^ 2 = τ) (θ_pos : 0 < θ)
    {R : Matrix (Fin (k + 1)) (Fin m) (ZMod q)} (near : ∀ i j,
      |#{t : Fin N | h (point R i t) - α ⬝ᵥ point R i t = j} - N * share h α j| < N * θ / 4) :
    candidate m τ N ((points N R).map h) (R *ᵥ α) = α := by
  funext i
  set a := (points N R).map h
  have shifted (j) : |tally N a (R *ᵥ α) (i + 1) j - N * share h α (j - α i)| < N * θ / 4 := by
    have value : α ⬝ᵥ shift m q i.succ = α i := by simp [shift, dotProduct]
    have count := tally_eq (N := N) (h := h) (α := α) R i.succ (j - α i)
    rw [value, sub_add_cancel] at count
    exact count ▸ near i.succ (j - α i)
  have plain (j) : |tally N a (R *ᵥ α) 0 j - N * share h α j| < N * θ / 4 := by
    have value : α ⬝ᵥ shift m q 0 = 0 := by simp [shift, dotProduct]
    have count := tally_eq (N := N) (h := h) (α := α) R 0 j
    rw [value, add_zero] at count
    exact count ▸ near 0 j
  have N_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith [(abs_nonneg _).trans_lt (plain 0)]) θ_pos.le
  have moved (c) : Moved τ N a (R *ᵥ α) (i + 1) c ↔
      ∀ j : ZMod q, |(tally N a (R *ᵥ α) (i + 1) (j + c) : ℝ) - tally N a (R *ᵥ α) 0 j| ≤ N * θ / 2 := by
    have test (x y : ℕ) : 4 * q ^ 4 * ((x : ℚ) - y) ^ 2 ≤ N ^ 2 * τ ↔ |(x : ℝ) - y| ≤ N * θ / 2 := by
      rw [← sq_le_sq₀ (abs_nonneg (x - y : ℝ)) (by positivity), sq_abs, ← Rat.cast_le (K := ℝ)]
      push_cast
      rw [← sq, show (N : ℝ) ^ 2 * (q ^ 2 * θ) ^ 2 = 4 * q ^ 4 * (N * θ / 2) ^ 2 by ring,
        mul_le_mul_iff_right₀ (by positivity)]
    simp only [Moved, test, List.mem_range]
    exact ⟨fun H j => by simpa using H j.val j.val_lt, fun H j _ => H j⟩
  have right : Moved τ N a (R *ᵥ α) (i + 1) (α i) := (moved _).2 fun j => by
    have := shifted (j + α i)
    rw [add_sub_cancel_right] at this
    exact (abs_sub_le _ (N * share h α j) _).trans (by linarith [(abs_sub_comm ..).trans_lt (plain j)])
  have wrong (c) (hc : Moved τ N a (R *ᵥ α) (i + 1) c) : c = α i := by
    by_contra ne
    have close (j) : |share h α (j + (c - α i)) - share h α j| < θ := by
      have first := abs_lt.1 (shifted (j + c))
      have second := abs_lt.1 (plain j)
      have third := abs_le.1 ((moved c).1 hc j)
      rw [add_sub_assoc] at first
      rw [← mul_lt_mul_iff_right₀ N_pos, ← abs_of_pos N_pos, ← abs_mul, abs_of_pos N_pos, mul_sub, abs_lt]
      constructor <;> linarith
    obtain ⟨j, -, largest⟩ := exists_max_image univ (fun j => |share h α (j + (c - α i)) - share h α j|) univ_nonempty
    have small := norm_coeff_le (sub_ne_zero.2 ne) fun j' => largest j' (mem_univ _)
    exact (gap.trans small).not_gt (by gcongr; exact close j)
  have found : ((List.range q).find? fun c : ℕ => Moved τ N a (R *ᵥ α) (i + 1) c).isSome :=
    List.find?_isSome.2 ⟨(α i).val, List.mem_range.2 (α i).val_lt, by simpa using right⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 found
  rw [candidate, hc]
  exact wrong c (by simpa using List.find?_some hc)

/-- One heavy coefficient is missed with probability at most `τ / 4`. -/
private theorem pr_notMem_candidates_le (hτ : 0 < τ) (heavy : τ ≤ ‖coeff h α‖ ^ 2) (hN : N ≤ q ^ k)
    (many : 16 * (m + 1) * q ^ 5 / τ ^ 2 ≤ N) : (uniformLaw (Matrix (Fin (k + 1)) (Fin m) (ZMod q))).prob
      {R | α ∉ candidates m k τ N ((points N R).map h)} ≤ τ / 4 := by
  have τ_pos : (0 : ℝ) < τ := mod_cast hτ
  have many' : (16 * (m + 1) * q ^ 5 / τ ^ 2 : ℝ) ≤ N := mod_cast many
  have N_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) many'
  let θ : ℝ := √τ / q ^ 2
  have root : q ^ 2 * θ = √τ := mul_div_cancel₀ _ (by positivity)
  let far (x : Fin (m + 1) × ZMod q) (R : Matrix (Fin (k + 1)) (Fin m) (ZMod q)) : Prop :=
    N * θ / 4 ≤ |#{t : Fin N | h (point R x.1 t) - α ⬝ᵥ point R x.1 t = x.2} - N * share h α x.2|
  have missed (R) (notMem : α ∉ candidates m k τ N ((points N R).map h)) : ∃ x ∈ univ, far x R := by
    by_contra near
    have found := candidate_eq (root ▸ Real.sqrt_le_iff.2 ⟨norm_nonneg _, heavy⟩) (root ▸ Real.sq_sqrt τ_pos.le)
      (by positivity) fun i j => not_le.1 fun le => near ⟨(i, j), mem_univ _, le⟩
    exact notMem (found ▸ candidate_mem ..)
  calc _ ≤ (uniformLaw _).prob {R | ∃ x ∈ univ, far x R} := pr_mono _ missed
    _ ≤ #(univ : Finset (Fin (m + 1) × ZMod q)) * (N / (4 * (N * θ / 4) ^ 2) : ℝ) :=
        pr_exists_le _ _ fun x _ => pr_tally_dev_le hN x.1 x.2 (by positivity)
    _ = τ * (16 * (m + 1) * q ^ 5 / τ ^ 2) / (4 * N) := by
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, θ, div_pow, mul_pow,
          Real.sq_sqrt τ_pos.le]
        push_cast
        field_simp
        ring
    _ ≤ τ * N / (4 * N) := by gcongr
    _ = τ / 4 := by field_simp

variable (h) in
/-- All heavy coefficients are found with probability `3/4`. -/
theorem le_pr_candidates (hτ : 0 < τ) (hN : N ≤ q ^ k) (many : 16 * (m + 1) * q ^ 5 / τ ^ 2 ≤ N) :
    3 / 4 ≤ (uniformLaw (Matrix (Fin (k + 1)) (Fin m) (ZMod q))).prob
      {R | ∀ α, τ ≤ ‖coeff h α‖ ^ 2 → α ∈ candidates m k τ N ((points N R).map h)} := by
  let heavy : Finset (Fin m → ZMod q) := {α | τ ≤ ‖coeff h α‖ ^ 2}
  let missed : Set (Matrix (Fin (k + 1)) (Fin m) (ZMod q)) :=
    {R | ∃ α ∈ heavy, α ∉ candidates m k τ N ((points N R).map h)}
  have fail : (uniformLaw _).prob missed ≤ 1 / 4 :=
    calc _ ≤ #heavy * (τ / 4 : ℝ) :=
          pr_exists_le _ _ fun α hα => pr_notMem_candidates_le hτ (mem_filter.1 hα).2 hN many
      _ ≤ 1 / τ * (τ / 4) := by gcongr; exact card_heavy_le h hτ
      _ = 1 / 4 := by field_simp
  calc (3 / 4 : ℝ) ≤ (uniformLaw _).prob missedᶜ := by rw [pr_compl]; linarith
    _ = _ := by simp [missed, heavy, Set.compl_ofPred]

/-- The method. -/
instance sft : SFT where
  draws m q τ := Nat.clog q (checks m q τ) + 1
  queries {m q} τ := points (checks m q τ)
  list m {q} τ := candidates m (Nat.clog q (checks m q τ)) τ (checks m q τ)
  short _ hq hτ hτ' := by simpa [candidates] using pow_clog_le hq hτ hτ'
  finds h hq hτ :=
    have : Fact _ := ⟨hq⟩
    le_trans (by norm_num) (le_pr_candidates h hτ (Nat.le_pow_clog hq.one_lt _) (Nat.le_ceil _))

end QL.MM11

/-! ## Its time -/

namespace QL.MM11

variable {Γ : Ctx} {m q k N : Γ.ι → ℕ}

private derive_poly coef
derive_poly points [point, shift, Fin.divNat, Fin.modNat]
private derive_poly tally given q, unary k, unary N
derive_poly candidates [candidate, Moved] given unary m, unary q, unary k, unary (q ^ (k + 1)), unary N

end QL.MM11
