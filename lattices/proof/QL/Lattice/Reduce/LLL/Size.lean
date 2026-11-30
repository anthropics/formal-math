/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Reduce.LLL.Run
public import QL.LinAlg.Gram.Elimination
import QL.Analysis.Operator.Form

/-! # The numbers that appear in a run [LLL82, Proposition (1.26)] -/

public section

namespace QL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] [IsStrictOrderedRing K] [StarRing K]
  [TrivialStar K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K} {p k l : Fin d} {C : K} {x y : Data d K × ℕ}

/-- The bound `n B^(n-1)` in (1.34), which also bounds the `n B^j` of (1.33); both are stated for the squares. -/
@[expose] def coefBound (d : ℕ) (C : K) : K := d * C ^ (d - 1)

/-- (1.30) and (1.34). -/
structure Sized (Γ : Matrix (Fin d) (Fin d) K) (C : K) (x : Data d K × ℕ) : Prop where
  rows : ∀ i : Fin d, (i : ℕ) ≠ x.2 → rowsGram Γ x.1.b i i ≤ d * C
  coef : ∀ i j : Fin d, (i : ℕ) = x.2 → j < i → x.1.μ i j ^ 2 ≤ 4 ^ (d - 1 - x.2) * coefBound d C

/-- The hypotheses of (1.26), in the form of (1.38): the Gram matrix is integral, and `‖b_i‖² ≤ C`. -/
@[sign] structure Integral (Γ : Matrix (Fin d) (Fin d) K) (C : K) : Prop where
  posDef : Γ.PosDef
  int : ∃ G : Matrix (Fin d) (Fin d) ℤ, Γ = G.map (↑)
  diag : ∀ i, Γ i i ≤ C
  one_le : 1 ≤ C

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

theorem valid (h : Occurs Γ s) : Valid Γ s := h.valid hΓ.posDef

theorem B_le (h : Occurs Γ s) (i) : s.B i ≤ C :=
  h.B_le hΓ.posDef (fun i => (gsSq_le_diag hΓ.posDef i).trans (hΓ.diag i)) i

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
theorem exists_gram (b) : ∃ M : Matrix (Fin d) (Fin d) ℤ, rowsGram Γ b = M.map (↑) :=
  have ⟨G, e⟩ := hΓ.int
  ⟨_, e ▸ rowsGram_intCast G b⟩

omit [FloorRing K] in
/-- `d_i ≥ 1` -/
theorem one_le_minor (h : Valid Γ s) {m} (hm : m ≤ d) : 1 ≤ (lead (rowsGram Γ s.b) hm).det := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  exact e ▸ one_le_det_lead (e ▸ h.posDef) hm

omit [FloorRing K] in
/-- `D ≥ 1` -/
theorem one_le_pot (h : Valid Γ s) : 1 ≤ pot (rowsGram Γ s.b) := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  exact e ▸ QL.one_le_pot (e ▸ h.posDef)

/-- `d_i ≤ B^i` -/
theorem minor_le (h : Occurs Γ s) {m} (hm : m ≤ d) : (lead (rowsGram Γ s.b) hm).det ≤ C ^ m := by
  have valid := hΓ.valid h
  rw [det_lead fun i => (valid.gsSq_pos i).ne']
  calc _ ≤ ∏ _i : Fin m, C := prod_le_prod₀ (fun i _ => (valid.gsSq_pos _).le) fun i _ => valid.gsSq_eq _ ▸ hΓ.B_le h _
    _ = C ^ m := by simp

/-- (1.35) -/
theorem μ_sq_le (h : Occurs Γ s) {i j : Fin d} (lt : j < i) : s.μ i j ^ 2 ≤ C ^ (j : ℕ) * rowsGram Γ s.b i i := by
  have valid := hΓ.valid h
  have quotient := det_lead_succ (fun i => (valid.gsSq_pos i).ne') j.2
  have component := gsMu_sq_mul_gsSq_le valid.posDef lt
  rw [valid.gsMu_eq lt] at component
  calc s.μ i j ^ 2 ≤ s.μ i j ^ 2 * (lead (rowsGram Γ s.b) j.2).det :=
        le_mul_of_one_le_right (sq_nonneg _) (hΓ.one_le_minor valid _)
    _ = (lead (rowsGram Γ s.b) j.2.le).det * (s.μ i j ^ 2 * gsSq (rowsGram Γ s.b) j) := by rw [quotient]; ring
    _ ≤ C ^ (j : ℕ) * rowsGram Γ s.b i i := by
      gcongr
      exact hΓ.minor_le h _

/-- (1.33), with `n B^(n-1)` for `n B^j`, follows from (1.30). -/
theorem μ_sq_le_coefBound (h : Occurs Γ s) {i j : Fin d} (lt : j < i) (row : rowsGram Γ s.b i i ≤ d * C) :
    s.μ i j ^ 2 ≤ coefBound d C := by
  have := hΓ.one_le
  calc s.μ i j ^ 2 ≤ C ^ (j : ℕ) * (d * C) := (hΓ.μ_sq_le h lt).trans (by gcongr)
    _ = d * C ^ (j + 1 : ℕ) := by ring
    _ ≤ d * C ^ (d - 1) := by gcongr; omega

/-- A bound for the `μ_ij` gives a bound for `‖b_i‖²`; so (1.30) for `i < k` follows from (1.32), and (1.31) from
(1.34). -/
theorem row_le (h : Occurs Γ s) {i : Fin d} {A : K} (one : 1 ≤ A) (hA : ∀ j < i, s.μ i j ^ 2 ≤ A) :
    rowsGram Γ s.b i i ≤ d * (A * C) := by
  have valid := hΓ.valid h
  have coef (j) : s.μ i j ^ 2 ≤ A := by
    rcases lt_trichotomy j i with lt | rfl | lt
    exacts [hA j lt, by simpa [valid.diag], by simpa [valid.upper _ _ lt] using zero_le_one.trans one]
  calc rowsGram Γ s.b i i = ∑ j, s.μ i j ^ 2 * s.B j := by simp only [valid.gram_apply, sq, mul_right_comm]
    _ ≤ ∑ _j : Fin d, A * C := sum_le_sum fun j _ =>
      mul_le_mul (coef j) (hΓ.B_le h j) (valid.pos j).le (zero_le_one.trans one)
    _ = d * (A * C) := by simp

end Integral

omit [StarRing K] [TrivialStar K] in
/-- (1.36): step (*) at most doubles the maximum of the `|μ_kj|`. -/
theorem Valid.reduce_sq_le (h : Valid Γ s) (size : ∀ j < l, |s.μ l j| ≤ 1 / 2) (lt : l < k) {A : K} (one : 1 ≤ A)
    (hA : ∀ j < k, s.μ k j ^ 2 ≤ A) (j) (hj : j < k) : (s.reduce k l).μ k j ^ 2 ≤ 4 * A := by
  have old := hA j hj
  rcases lt_trichotomy j l with c | rfl | c
  · unfold Data.reduce
    split_ifs with large
    swap
    · linarith
    have round_le : |(round (s.μ k l) : K)| ≤ 2 * |s.μ k l| := by
      have := abs_sub_abs_le_abs_sub (round (s.μ k l) : K) (s.μ k l)
      linarith [abs_sub_round (s.μ k l), abs_sub_comm (s.μ k l) (round (s.μ k l))]
    have new_le : |s.μ k j - round (s.μ k l) * s.μ l j| ≤ |s.μ k j| + |s.μ k l| :=
      calc _ ≤ |s.μ k j| + |(round (s.μ k l) : K)| * |s.μ l j| := abs_mul (_ : K) _ ▸ abs_sub ..
        _ ≤ |s.μ k j| + 2 * |s.μ k l| * (1 / 2) := by gcongr; exact size j c
        _ = |s.μ k j| + |s.μ k l| := by ring
    calc _ = |s.μ k j - round (s.μ k l) * s.μ l j| ^ 2 := by simp
      _ ≤ (|s.μ k j| + |s.μ k l|) ^ 2 := by gcongr
      _ ≤ 2 * (|s.μ k j| ^ 2 + |s.μ k l| ^ 2) := add_sq_le
      _ ≤ 4 * A := by rw [sq_abs, sq_abs]; linarith [hA l lt]
  · have := abs_le.1 (h.abs_reduce_le (k := k) (l := j))
    linarith [sq_le_sq' this.1 this.2]
  · rw [h.reduce_μ_of_lt c]
    linarith

omit [StarRing K] [TrivialStar K] in
theorem Valid.sweep_sq_le (h : Valid Γ s) (situation : Situation s k) {v} (hv : ∀ l ∈ v, l < k) {A : K} (one : 1 ≤ A)
    (hA : ∀ j < k, s.μ k j ^ 2 ≤ A) (j) (hj : j < k) : (s.sweep k v).μ k j ^ 2 ≤ 4 ^ v.length * A := by
  induction v generalizing s A with
  | nil => simpa using hA j hj
  | cons l v ih =>
    have lt := hv l (.head _)
    have := ih (h.reduce lt) (situation.reduce le_rfl) (fun _ m => hv _ (.tail _ m)) (A := 4 * A) (by linarith)
      (h.reduce_sq_le (fun j jl => situation.size l j jl lt) lt one hA)
    rwa [List.length_cons, pow_succ _ v.length, mul_assoc]

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

omit [FloorRing K] [TrivialStar K] in
theorem one_le_coefBound (i : Fin d) : 1 ≤ coefBound d C :=
  one_le_mul_of_one_le_of_one_le (mod_cast i.pos) (one_le_pow₀ hΓ.one_le)

theorem sized_start : Sized Γ C (start Γ, 1) := by
  have rows (i : Fin d) : rowsGram Γ (start Γ).b i i ≤ d * C :=
    calc _ = Γ i i := by simp [start, rowsGram_eq]
      _ ≤ d * C := (hΓ.diag i).trans (le_mul_of_one_le_left (zero_le_one.trans hΓ.one_le) (mod_cast i.pos))
  exact ⟨fun i _ => rows i, fun i j _ lt => (hΓ.μ_sq_le_coefBound .start lt (rows i)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))⟩

/-- (1.30), for `i < k`, is trivial from (1.32). -/
theorem row_le_of_situation (h : Occurs Γ s) {m} (situation : Situation s m) {i : Fin d} (hi : (i : ℕ) < m) :
    rowsGram Γ s.b i i ≤ d * C := by
  refine (hΓ.row_le h le_rfl fun j lt => ?_).trans_eq (by rw [one_mul])
  have := abs_le.1 (situation.size i j lt hi)
  linarith [sq_le_sq' this.1 this.2]

omit [LinearOrder K] [FloorRing K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] hΓ in
private theorem rowsGram_self_congr {B B' : Matrix (Fin d) (Fin d) ℤ} {i} (h : B i = B' i) :
    rowsGram Γ B i i = rowsGram Γ B' i i := congrArg (fun x => quad Γ (castVec (Int.castRingHom K) x)) h

/-- At the end of case 2, the new values for `μ_kj` are the old values of `μ_(k+1)j`. -/
private theorem sized_succ {t} {m} (h : Sized Γ C (s, m)) (ht : Occurs Γ t) (situation : Situation t (m + 1))
    (same : ∀ i : Fin d, m < (i : ℕ) → t.b i = s.b i) : Sized Γ C (t, m + 1) := by
  have later (i : Fin d) (hi : m < (i : ℕ)) : rowsGram Γ t.b i i ≤ d * C := by
    rw [rowsGram_self_congr (same i hi)]
    exact h.rows i hi.ne'
  refine ⟨fun i hi => ?_, fun i j hi lt => (hΓ.μ_sq_le_coefBound ht lt (later i (by simp at hi; omega))).trans
    (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))⟩
  rcases lt_or_ge m i with c | c
  exacts [later i c, hΓ.row_le_of_situation ht situation (by omega)]

/-- After (1.18) is achieved. -/
private theorem reduce_sq_le (h : Occurs Γ s) (situation : Situation s k) (sized : Sized Γ C (s, k))
    (next : (k : ℕ) = p + 1) (j) (hj : j < k) : (s.reduce k p).μ k j ^ 2 ≤ 4 ^ (d - 1 - p) * coefBound d C := by
  have lt : p < k := Fin.lt_def.2 (by omega)
  have := (hΓ.valid h).reduce_sq_le (fun j jl => situation.size p j jl lt) lt
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hΓ.one_le_coefBound k)) (sized.coef k · rfl) j hj
  rwa [← mul_assoc, ← pow_succ', show d - 1 - k + 1 = d - 1 - p by omega] at this

/-- Every time we arrive at the situation described by (1.16) and (1.17), (1.30) and (1.34) are satisfied. -/
theorem sized (pass : Pass x y) (h : Occurs Γ x.1) (situation : Situation x.1 x.2) (sized : Sized Γ C x) :
    Sized Γ C y := by
  have occurs := pass.occurs h
  have situation' := pass.situation (hΓ.valid h) situation
  cases pass with
  | first => exact hΓ.sized_succ sized occurs situation' fun _ _ => rfl
  | two next =>
    exact hΓ.sized_succ sized occurs situation' fun i hi => by
      rw [(Data.sweep_of_ne (Fin.ne_of_gt hi) _).1, Data.reduce_b_of_ne (Fin.ne_of_gt hi)]
  | @one s p k next =>
    refine ⟨fun i hi => ?_, fun i j hi lt => ?_⟩
    · have ne : Equiv.swap p k i ≠ k := fun e => hi (congrArg _ ((Equiv.swap p k).injective (by simpa using e)))
      have := sized.rows _ (Fin.val_ne_iff.2 ne)
      rwa [rowsGram_exchange, submatrix_apply, rowsGram_self_congr (Data.reduce_b_of_ne ne)]
    · obtain rfl : i = p := Fin.ext hi
      have jk : j < k := Fin.lt_def.2 (by omega)
      simpa [Data.exchange, lt.ne, jk.ne] using hΓ.reduce_sq_le h situation sized next j jk

end Integral

/-- The bound for the `μ_ij` that holds throughout the course of the algorithm. -/
@[expose] def Tame (C : K) (s : Data d K) : Prop := ∀ i j : Fin d, j < i → s.μ i j ^ 2 ≤ 4 ^ (d - 1) * coefBound d C

namespace Integral

variable (hΓ : Integral Γ C)
include hΓ

/-- The rows other than `k`, by (1.32) and (1.33). -/
private theorem tame {t : Data d K} {m} (h : Occurs Γ s) (sized : Sized Γ C (s, m))
    (same : ∀ i : Fin d, (i : ℕ) ≠ m → t.μ i = s.μ i)
    (row : ∀ i j : Fin d, (i : ℕ) = m → j < i → t.μ i j ^ 2 ≤ 4 ^ (d - 1) * coefBound d C) :
    Tame C t := fun i j lt => by
  rcases eq_or_ne (i : ℕ) m with e | ne
  · exact row i j e lt
  · exact same i ne ▸ (hΓ.μ_sq_le_coefBound h lt (sized.rows i ne)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (hΓ.one_le_coefBound i)) (one_le_pow₀ (by norm_num)))

theorem tame_of_sized (h : Occurs Γ x.1) (sized : Sized Γ C x) : Tame C x.1 :=
  hΓ.tame h sized (fun _ _ => rfl) fun i j e lt => (sized.coef i j e lt).trans (by
    have := hΓ.one_le_coefBound i
    gcongr ?_ * _
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))

/-- The maximum of the `|μ_kj|` is at most doubled when (1.18) is achieved, and for at most `k - 2` values of `l`. -/
theorem tame_sweep (h : Occurs Γ s) (situation : Situation s k) (sized : Sized Γ C (s, k)) (next : (k : ℕ) = p + 1)
    {v : List (Fin d)} (hv : ∀ l ∈ v, l < k) (length : v.length ≤ p) : Tame C ((s.reduce k p).sweep k v) := by
  refine hΓ.tame h sized (fun i ne => ?_) fun i j e lt => ?_
  · rw [(Data.sweep_of_ne (Fin.val_ne_iff.1 ne) _).2, Data.reduce_μ_of_ne (Fin.val_ne_iff.1 ne)]
  obtain rfl : i = k := Fin.ext e
  have one := hΓ.one_le_coefBound i
  calc _ ≤ 4 ^ v.length * (4 ^ (d - 1 - p) * coefBound d C) :=
        ((hΓ.valid h).reduce (Fin.lt_def.2 (by omega))).sweep_sq_le (situation.reduce le_rfl) hv
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) one) (hΓ.reduce_sq_le h situation sized next) j lt
    _ = 4 ^ (v.length + (d - 1 - p)) * coefBound d C := by ring
    _ ≤ 4 ^ (d - 1) * coefBound d C := by gcongr; exacts [by norm_num, by omega]

/-- `‖b_i‖² ≤ n² (4B)^n` -/
theorem row_le_of_tame (h : Occurs Γ s) (tame : Tame C s) (i) : rowsGram Γ s.b i i ≤ d ^ 2 * (4 * C) ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  calc _ ≤ (n + 1 : ℕ) * (4 ^ n * coefBound (n + 1) C * C) :=
        hΓ.row_le h (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hΓ.one_le_coefBound i)) (tame i)
    _ = (n + 1 : ℕ) ^ 2 * (4 ^ n * C ^ (n + 1)) := by rw [coefBound, Nat.add_sub_cancel]; ring
    _ ≤ (n + 1 : ℕ) ^ 2 * (4 ^ (n + 1) * C ^ (n + 1)) := by gcongr; exacts [by norm_num, by omega]
    _ = _ := by rw [mul_pow]

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- By (1.27), `d_(i-1) ‖b_i^*‖²` is an integer. -/
theorem exists_minor_mul_B (h : Valid Γ s) (i : Fin d) : ∃ z : ℤ, (lead (rowsGram Γ s.b) i.2.le).det * s.B i = z := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  rw [← h.gsSq_eq, ← det_lead_succ (fun i => (h.gsSq_pos i).ne') i.2, e]
  exact ⟨(lead M i.2).det, (Int.cast_det _).symm⟩

omit [FloorRing K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- (1.29): `d_j μ_ij` is an integer. -/
theorem exists_minor_mul_μ (h : Valid Γ s) {i j : Fin d} (lt : j < i) :
    ∃ z : ℤ, (lead (rowsGram Γ s.b) j.2).det * s.μ i j = z := by
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  rw [← h.gsMu_eq lt, mul_comm, gsMu_mul_det (fun i => (h.gsSq_pos i).ne') lt, e]
  exact ⟨(M.submatrix (rowSel j.2 i) (rowSel j.2 j)).det, by rw [bordered_col, Int.cast_det]; rfl⟩

/-- In the beginning `d_i ≤ B^i`; so the number of passes is `O(n² log B)`. -/
theorem passesLeft_start {β : ℕ} (hβ : C ≤ 2 ^ β) : passesLeft Γ 1 (start Γ, 1) ≤ 2 * (3 * (β * d * d) + 1) + d := by
  have valid := hΓ.valid .start
  have one := hΓ.one_le
  have first : pot (rowsGram Γ (start Γ).b) < 1 * (4 / 3) ^ (3 * (β * d * d) + 1) :=
    calc _ ≤ ∏ _k : Fin d, C ^ d := prod_le_prod₀ (fun k _ => (det_lead_pos valid.posDef _).le) fun k _ =>
          (hΓ.minor_le .start _).trans (pow_le_pow_right₀ one k.2)
      _ = (C ^ d) ^ d := by simp
      _ ≤ ((((4 / 3) ^ 3) ^ β) ^ d) ^ d := by gcongr; exact hβ.trans (by gcongr; norm_num)
      _ = (4 / 3) ^ (3 * (β * d * d)) := by simp only [← pow_mul, mul_assoc]
      _ < 1 * (4 / 3) ^ (3 * (β * d * d) + 1) := by
        rw [one_mul]
        gcongr
        exacts [by norm_num, by omega]
  exact add_le_add (Nat.mul_le_mul_left 2 (Nat.sInf_le first)) (Nat.sub_le ..)

end Integral

end QL.LLL
