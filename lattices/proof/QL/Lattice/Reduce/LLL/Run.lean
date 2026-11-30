/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Reduce.LLL.Step
public import QL.Lattice.Reduce.LLL.Gram

/-! # The runs of the algorithm: the data that occur, the two cases, the number of passes [LLL82, (1.23)] -/

public section

namespace QL.LLL

open Matrix Finset

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] {Γ : Matrix (Fin d) (Fin d) K} {s : Data d K}
  {p k l : Fin d} {C : K}

/-! ## The data that occur in a run -/

/-- The data at any point of the algorithm. -/
inductive Occurs (Γ : Matrix (Fin d) (Fin d) K) : Data d K → Prop
  | start : Occurs Γ (start Γ)
  | reduce {s : Data d K} {k l : Fin d} : Occurs Γ s → l < k → Occurs Γ (s.reduce k l)
  | exchange {s : Data d K} {p k : Fin d} : Occurs Γ s → (k : ℕ) = p + 1 → s.Short p k → Occurs Γ (s.exchange p k)

theorem Occurs.sweep (h : Occurs Γ s) {v} (hv : ∀ l ∈ v, l < k) : Occurs Γ (s.sweep k v) := by
  induction v generalizing s with
  | nil => exact h
  | cons l v ih => exact ih (h.reduce (hv _ (.head _))) fun _ m => hv _ (.tail _ m)

variable [IsStrictOrderedRing K]

section
variable [StarRing K] [TrivialStar K]

theorem Occurs.valid (hΓ : Γ.PosDef) (h : Occurs Γ s) : Valid Γ s := by
  induction h with
  | start => exact valid_start hΓ
  | reduce _ lt ih => exact ih.reduce lt
  | exchange _ next _ ih => exact ih.exchange next

private theorem exists_neighbors {n : ℕ} {p k : Fin (n + 1)} (next : (k : ℕ) = p + 1) :
    ∃ i : Fin n, p = i.castSucc ∧ k = i.succ := ⟨⟨p, by omega⟩, rfl, Fin.ext next⟩

/-- A property of the Gram matrix that is kept by integral lower unitriangular changes of the basis, and by exchanges
where Lovász's condition fails, holds throughout. -/
theorem Occurs.induction {n : ℕ} {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {s} (hΓ : Γ.PosDef)
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) K → Prop} (start : P Γ)
    (size : ∀ Δ N, Δ.PosDef → (∀ i j, i < j → N i j = 0) → (∀ i, N i i = 1) → P Δ → P (rowsGram Δ N))
    (swap : ∀ Δ i, Δ.PosDef → ViolatesLovasz Δ i → P Δ → P (Δ.submatrix (nbSwap i) (nbSwap i))) (h : Occurs Γ s) :
    P (rowsGram Γ s.b) := by
  induction h with
  | start => simpa [LLL.start, rowsGram_eq] using start
  | @reduce s k l h lt ih =>
    obtain ⟨r, e⟩ := s.reduce_eq k l
    rw [e, rowsGram_mul]
    refine size _ _ (h.valid hΓ).posDef (fun i j ij => ?_) (fun i => ?_) ih
    · have : ¬(k = i ∧ l = j) := fun ⟨a, b⟩ => (lt.trans (a ▸ b ▸ ij)).false
      simp [transvection, ij.ne, this]
    · have : ¬(k = i ∧ l = i) := fun ⟨a, b⟩ => lt.ne (b.trans a.symm)
      simp [transvection, this]
  | @exchange s p k h next short ih =>
    obtain ⟨i, rfl, rfl⟩ := exists_neighbors next
    rw [rowsGram_exchange]
    exact swap _ i (h.valid hΓ).posDef ((h.valid hΓ).short_iff.1 short) ih

/-- `max ‖b_i^*‖²` is nonincreasing. -/
theorem Occurs.B_le (hΓ : Γ.PosDef) (h : Occurs Γ s) (hC : ∀ i, gsSq Γ i ≤ C) (i) :
    s.B i ≤ C := by
  induction h generalizing i with
  | start => exact hC i
  | reduce _ _ ih => simpa using ih i
  | @exchange s p k h _ short ih =>
    have valid := h.valid hΓ
    have component : 0 ≤ s.μ k p ^ 2 * s.B p := by positivity
    simp only [Data.exchange]
    split_ifs
    · linarith [show s.B k < _ from short, ih p, valid.pos p]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [ih p, valid.pos p, valid.pos k]
    · exact ih i

end

/-! ## Cases 1 and 2 -/

/-- (1.16) and (1.17); the subscript `k` is counted from zero. -/
structure Situation (s : Data d K) (k : ℕ) : Prop where
  size : ∀ i j : Fin d, j < i → (i : ℕ) < k → |s.μ i j| ≤ 1 / 2
  long : ∀ i j : Fin d, (j : ℕ) = i + 1 → (j : ℕ) < k → ¬s.Short i j

theorem Valid.abs_reduce_le (h : Valid Γ s) : |(s.reduce k l).μ k l| ≤ 1 / 2 := by
  unfold Data.reduce
  split_ifs with c
  · simpa [h.diag] using abs_sub_round (s.μ k l)
  · exact not_lt.1 c

/-- Step (*) for `l = m - 1, …, 0` achieves `|μ_kj| ≤ 1/2` for `j < m` and leaves the other `μ_kj` unchanged. -/
theorem Valid.sweep_below {m : ℕ} (hm : m ≤ k) (h : Valid Γ s) (j : Fin d) :
    ((j : ℕ) < m → |(s.sweep k (below d m)).μ k j| ≤ 1 / 2) ∧ (m ≤ j → (s.sweep k (below d m)).μ k j = s.μ k j) := by
  induction m generalizing s with
  | zero => simp [below]
  | succ m ih =>
    have lt : (⟨m, by omega⟩ : Fin d) < k := hm
    obtain ⟨small, same⟩ := ih (by omega) (h.reduce lt)
    rw [below_succ (by omega), Data.sweep, List.foldl_cons]
    refine ⟨fun hj => ?_, fun hj => (same (by omega)).trans (h.reduce_μ_of_lt hj)⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | c
    · exact same le_rfl ▸ h.abs_reduce_le
    · exact small c

omit [IsStrictOrderedRing K] in
theorem Situation.reduce {m} (h : Situation s m) (hk : m ≤ k) : Situation (s.reduce k l) m := by
  have row {i : Fin d} (lt : (i : ℕ) < m) : (s.reduce k l).μ i = s.μ i := Data.reduce_μ_of_ne fun e => by omega
  exact ⟨fun i j ji lt => row lt ▸ h.size i j ji lt, fun i j e lt => by
    simpa [Data.Short, row lt] using h.long i j e lt⟩

omit [FloorRing K] [IsStrictOrderedRing K] in
/-- Case 1. -/
theorem Situation.exchange (h : Situation s k) (next : (k : ℕ) = p + 1) : Situation (s.exchange p k) p := by
  have fixed {i : Fin d} (lt : (i : ℕ) < p) : i ≠ p ∧ i ≠ k := ⟨fun e => by omega, fun e => by omega⟩
  have entry {i j : Fin d} (hi : (i : ℕ) < p) (hj : (j : ℕ) < p) : (s.exchange p k).μ i j = s.μ i j := by
    simp [Data.exchange, fixed hj, Equiv.swap_apply_of_ne_of_ne (fixed hi).1 (fixed hi).2]
  have norm {i : Fin d} (hi : (i : ℕ) < p) : (s.exchange p k).B i = s.B i := by simp [Data.exchange, fixed hi]
  refine ⟨fun i j ji lt => entry lt (lt_trans ji lt) ▸ h.size i j ji (by omega), fun i j e lt => ?_⟩
  rw [Data.Short, entry lt (by omega), norm lt, norm (by omega)]
  exact h.long i j e (by omega)

/-- Case 2. -/
theorem Situation.sweep (h : Situation s k) (valid : Valid Γ s) (next : (k : ℕ) = p + 1) (size : |s.μ k p| ≤ 1 / 2)
    (long : ¬s.Short p k) : Situation (s.sweep k (below d p)) (k + 1) := by
  have last := valid.sweep_below (m := p) (k := k) (by omega)
  have same := (last p).2 le_rfl
  refine ⟨fun i j ji lt => ?_, fun i j e lt => ?_⟩
  · rcases eq_or_ne i k with rfl | ne
    · rcases eq_or_ne j p with rfl | ne
      · exact same ▸ size
      · exact (last j).1 (by omega)
    · rw [(Data.sweep_of_ne ne _).2]
      exact h.size i j ji (by omega)
  · rw [Data.Short, Data.sweep_B]
    rcases eq_or_ne j k with rfl | ne
    · obtain rfl : i = p := Fin.ext (by omega)
      exact same ▸ long
    · rw [(Data.sweep_of_ne ne _).2]
      exact h.long i j e (by omega)

omit [FloorRing K] in
/-- If `k = n + 1`, then the basis is reduced. -/
theorem Situation.isLLL {m} (h : Situation s m) (valid : Valid Γ s) (hm : d ≤ m) : IsLLL (rowsGram Γ s.b) := by
  refine ⟨fun i j => ?_, fun i j e => ?_⟩
  · rcases lt_or_ge j i with lt | le
    · exact valid.gsMu_eq lt ▸ h.size i j lt (by omega)
    · simp [gsMu_eq_zero _ le]
  · rw [valid.gsSq_eq, valid.gsSq_eq, valid.gsMu_eq (Fin.lt_def.2 (by omega))]
    exact not_lt.1 (h.long i j e (by omega))

/-- From one situation to the next. -/
inductive Pass : Data d K × ℕ → Data d K × ℕ → Prop
  | first {s : Data d K} : 0 < d → Pass (s, 0) (s, 1)
  | one {s : Data d K} {p k : Fin d} : (k : ℕ) = p + 1 → (s.reduce k p).Short p k →
      Pass (s, k) ((s.reduce k p).exchange p k, p)
  | two {s : Data d K} {p k : Fin d} : (k : ℕ) = p + 1 → ¬(s.reduce k p).Short p k →
      Pass (s, k) ((s.reduce k p).sweep k (below d p), k + 1)

variable {x y : Data d K × ℕ}

omit [IsStrictOrderedRing K] in
theorem Pass.occurs (h : Pass x y) (hx : Occurs Γ x.1) : Occurs Γ y.1 := by
  cases h with
  | first => exact hx
  | one next short => exact (hx.reduce (Fin.lt_def.2 (by omega))).exchange next short
  | two next => exact (hx.reduce (Fin.lt_def.2 (by omega))).sweep fun l hl => by have := lt_of_mem_below hl; omega

theorem Pass.situation (h : Pass x y) (valid : Valid Γ x.1) (hx : Situation x.1 x.2) : Situation y.1 y.2 := by
  cases h with
  | first => exact ⟨fun i j ji lt => by omega, fun i j e lt => by omega⟩
  | one next => exact (hx.reduce le_rfl).exchange next
  | two next long =>
    exact (hx.reduce le_rfl).sweep (valid.reduce (Fin.lt_def.2 (by omega))) next valid.abs_reduce_le long

/-! ## (1.23): the number of passes -/

/-- A bound for the number of times that case 1 can still occur, if `m` is a lower bound for `D`. -/
@[expose] noncomputable def swapsLeft (Γ : Matrix (Fin d) (Fin d) K) (m : K) (s : Data d K) : ℕ :=
  sInf {c | pot (rowsGram Γ s.b) < m * (4 / 3) ^ c}

/-- A bound for the number of passes that remain: case 2 occurs at most `d - k` times more than case 1. -/
@[expose] noncomputable def passesLeft (Γ : Matrix (Fin d) (Fin d) K) (m : K) (x : Data d K × ℕ) : ℕ :=
  2 * swapsLeft Γ m x.1 + (d - x.2)

variable [StarRing K] [TrivialStar K]

omit [FloorRing K] in
/-- In case 1, `D` is reduced by a factor `< 3/4`. -/
theorem Valid.pot_exchange (h : Valid Γ s) (next : (k : ℕ) = p + 1) (short : s.Short p k) :
    pot (rowsGram Γ (s.exchange p k).b) < 3 / 4 * pot (rowsGram Γ s.b) := by
  obtain _ | n := d
  · exact k.elim0
  obtain ⟨i, rfl, rfl⟩ := exists_neighbors next
  rw [rowsGram_exchange]
  exact pot_nbSwap_lt h.posDef (h.short_iff.1 short)

theorem Pass.passesLeft_lt (h : Pass x y) (valid : Valid Γ x.1) {m : K} (hm : 0 < m)
    (low : m ≤ pot (rowsGram Γ x.1.b)) : passesLeft Γ m y < passesLeft Γ m x := by
  cases h with
  | first => simp only [passesLeft]; omega
  | @one s p k next short =>
    have reduced := valid.reduce (k := k) (l := p) (Fin.lt_def.2 (by omega))
    have drop := reduced.pot_exchange next short
    rw [valid.pot_congr reduced Data.reduce_B] at drop
    obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (pot (rowsGram Γ s.b) / m) (show (1 : K) < 4 / 3 by norm_num)
    have bound : pot (rowsGram Γ s.b) < m * (4 / 3) ^ swapsLeft Γ m s :=
      Nat.sInf_mem (s := {c | pot (rowsGram Γ s.b) < m * (4 / 3) ^ c}) ⟨c, (div_lt_iff₀' hm).1 hc⟩
    obtain ⟨c, e⟩ : ∃ c, swapsLeft Γ m s = c + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun e => low.not_gt (by simpa [e] using bound)
    have fewer : swapsLeft Γ m ((s.reduce k p).exchange p k) ≤ c :=
      Nat.sInf_le (drop.trans (by rw [e, pow_succ] at bound; linarith))
    simp only [passesLeft]
    omega
  | @two s p k next =>
    have swept := (valid.reduce (k := k) (l := p) (Fin.lt_def.2 (by omega))).sweep (k := k) (v := below d p)
      fun l hl => by have := lt_of_mem_below hl; omega
    simp only [passesLeft, swapsLeft, valid.pot_congr swept (by simp [Data.sweep_B])]
    omega

/-- What holds in each situation of a run. -/
structure Reached (Γ : Matrix (Fin d) (Fin d) K) (x : Data d K × ℕ) : Prop where
  occurs : Occurs Γ x.1
  situation : Situation x.1 x.2

omit [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] in
theorem reached_start : Reached Γ (start Γ, 1) := ⟨.start, fun i j ji lt => by omega, fun i j e lt => by omega⟩

theorem Reached.pass (h : Reached Γ x) (hΓ : Γ.PosDef) (pass : Pass x y) : Reached Γ y :=
  ⟨pass.occurs h.occurs, pass.situation (h.occurs.valid hΓ) h.situation⟩

theorem Reached.run (h : Reached Γ x) (hΓ : Γ.PosDef) (run : Relation.ReflTransGen Pass x y) :
    Reached Γ y := by
  induction run with
  | refl => exact h
  | tail _ pass ih => exact ih.pass hΓ pass

/-- (1.23): the passes come to an end if there is a positive lower bound for `D`. -/
theorem Reached.ends (h : Reached Γ x) (hΓ : Γ.PosDef) {m : K} (hm : 0 < m)
    (low : ∀ s, Valid Γ s → m ≤ pot (rowsGram Γ s.b)) : ∃ z, Relation.ReflTransGen Pass x z ∧ d ≤ z.2 := by
  induction e : passesLeft Γ m x using Nat.strong_induction_on generalizing x with | _ t ih =>
  have valid := h.occurs.valid hΓ
  obtain ⟨s, k⟩ := x
  rcases le_or_gt d k with le | lt
  · exact ⟨_, .refl, le⟩
  obtain ⟨y, pass⟩ : ∃ y, Pass (s, k) y := by
    obtain _ | k := k
    · exact ⟨_, .first lt⟩
    by_cases short : (s.reduce ⟨_, lt⟩ ⟨k, by omega⟩).Short ⟨k, by omega⟩ ⟨_, lt⟩
    exacts [⟨_, .one rfl short⟩, ⟨_, .two rfl short⟩]
  obtain ⟨z, run, le⟩ := ih _ (e ▸ pass.passesLeft_lt valid hm (low _ valid)) (h.pass hΓ pass) rfl
  exact ⟨z, run.head pass, le⟩

/-- Every real positive definite Gram matrix has an LLL-reduced basis with no larger Gram-Schmidt norms. -/
theorem _root_.QL.exists_isLLL {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) {C : ℝ} (hC : ∀ i, gsSq Γ i ≤ C) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ IsLLL (rowsGram Γ U) ∧ ∀ i, gsSq (rowsGram Γ U) i ≤ C := by
  obtain ⟨m, hm, low⟩ := exists_le_pot hΓ
  obtain ⟨z, run, le⟩ := reached_start.ends hΓ hm fun s h => low _ h.unit.ne_zero
  have reached := reached_start.run hΓ run
  have valid := reached.occurs.valid hΓ
  exact ⟨z.1.b, valid.unit, reached.situation.isLLL valid le, fun i =>
    (valid.gsSq_eq i).trans_le (reached.occurs.B_le hΓ hC i)⟩

end QL.LLL
