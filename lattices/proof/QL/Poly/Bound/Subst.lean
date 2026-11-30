/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! # Sizes are replaced by bounds -/

public section

namespace QL.Tier

open Power Monomial

variable {P : Tier} {a : Monomial} {v w : List ℕ} {s : Power} {m x : ℕ}

/-- The sizes that occur in a monomial, each by its number of digits. -/
@[expose] def parts : Monomial → List Monomial
  | [] => []
  | [t] => if t.deg = 0 then [] else [[digits]]
  | a :: b :: r => (if a.deg = 0 then [] else [[digits, 0]]) ++ (parts (b :: r)).map (0 :: ·)

/-- Monomials that bound the power `e` of a monomial, up to a constant. The numbers of digits are multiplied if this
does not raise the degree above that of the power `e.deg`. -/
@[expose] def powers (e : Power) (a : Monomial) : List Monomial :=
  if e.lin = 0 then (parts a).map (·.map (·.times e.log)) else
    [a.map fun x => if x.deg = 0 then 0 else x.times e.lin + ⟨0, e.log⟩]

/-- The power `e` of a number below the bound. -/
@[expose] def power (P : Tier) (e : Power) : Tier :=
  ⟨P.factor ^ e.lin * Factor.above (P.bits + Max.max P.deg 1) 0 ^ e.log, maximal (P.monos.flatMap (powers e))⟩

private theorem val_le_two_pow (h : s.deg ≠ 0 → x.size + 1 ≤ m + 1) : s.val x ≤ 2 ^ (s.deg * m) := by
  refine val_le_pow.trans ?_
  obtain zero | pos := eq_or_ne s.deg 0
  · simp [zero]
  · rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.size_le.1 (Nat.le_of_succ_le_succ (h pos))) _

private theorem eval_le_two_pow (h : ∀ c ∈ parts a, eval c v ≤ m + 1) : eval a v ≤ 2 ^ (a.sum.deg * m) := by
  fun_induction eval a v with
  | case1 => exact Nat.one_le_two_pow
  | case2 t v => simpa using val_le_two_pow fun ht => by simpa [eval] using h [digits] (by simp [parts, ht])
  | case3 a b r v ih =>
    rw [List.sum_cons, deg_add, add_mul, pow_add]
    refine Nat.mul_le_mul (val_le_two_pow fun ha => ?_) (ih fun c hc => eval_zero_tail.ge.trans (h _ ?_))
    · simpa [eval] using h [digits, 0] (by simp [parts, ha])
    · exact List.mem_append_right _ (List.mem_map_of_mem hc)

private theorem le_powers : eval a v ^ s.lin * evalMax (parts a) v ^ s.log ≤ evalMax (powers s a) v := by
  unfold powers
  split_ifs with zero
  · obtain ⟨b, hb, largest⟩ := exists_evalMax (parts a) v
    rw [zero, pow_zero, one_mul, largest, eval_pow]
    exact (List.mem_cons.1 hb).elim (· ▸ evalMax_pos) fun hb => le_evalMax (List.mem_map_of_mem hb)
  refine le_trans ?_ (le_max_left ..)
  have entry (e : Power) (x) : e.val x ^ s.lin * (if e.deg = 0 then 1 else x.size + 1) ^ s.log ≤
      (if e.deg = 0 then 0 else e.times s.lin + ⟨0, s.log⟩).val x := by
    split_ifs with absent
    · simpa using Nat.pow_le_one_iff zero |>.2 (val_le_one absent)
    · rw [val_add, val_times]
      simp [Power.val]
  fun_induction eval a v with
  | case1 => simp [parts, evalMax, eval]
  | case2 t v => refine le_trans (le_of_eq ?_) (entry t v.sum); split_ifs <;> simp [parts, evalMax, eval, *]
  | case3 a b r v ih =>
    have split : evalMax (parts (a :: b :: r)) v ≤
        (if a.deg = 0 then 1 else (v.headD 0).size + 1) * evalMax (parts (b :: r)) v.tail := by
      have pos : 0 < if a.deg = 0 then 1 else (v.headD 0).size + 1 := by split <;> simp
      refine evalMax_le.2 ⟨Nat.mul_pos pos evalMax_pos, fun c hc => ?_⟩
      obtain hc | ⟨c, later, rfl⟩ := (List.mem_append.1 hc).imp_right List.mem_map.1
      · split_ifs at hc ⊢ <;> simp_all [eval, Nat.le_mul_of_pos_right _ evalMax_pos]
      · exact eval_zero_tail.trans_le ((le_evalMax later).trans (Nat.le_mul_of_pos_left _ pos))
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left split _)).trans ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm]
    exact Nat.mul_le_mul (entry ..) ih

theorem le_power (h : x < P.val v) : s.val x ≤ (P.power s).val v := by
  obtain ⟨a, ha, largest⟩ := exists_evalMax P.monos v
  obtain ⟨m, digits⟩ := Nat.exists_eq_add_one_of_ne_zero (evalMax_pos (A := parts a) (v := v)).ne'
  have deg : a.sum.deg ≤ P.deg := (List.mem_cons.1 ha).elim (· ▸ Nat.zero_le _) le_deg_of_mem
  have bits : x < 2 ^ (P.bits + P.deg * m) := by
    refine h.trans_le ?_
    rw [val, largest, pow_add]
    exact Nat.mul_le_mul Factor.le_bits ((eval_le_two_pow fun _ hc => (le_evalMax hc).trans_eq digits).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right m deg)))
  have size : x.size + 1 ≤ (Factor.above (P.bits + Max.max P.deg 1) 0).val * evalMax (parts a) v := by
    have := Nat.mul_le_mul_right m (le_max_left P.deg 1)
    calc _ ≤ P.bits + P.deg * m + 1 := Nat.succ_le_succ (Nat.size_le.2 bits)
      _ ≤ (P.bits + Max.max P.deg 1) * (m + 1) := by simp only [add_mul, mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul ((mul_one _).ge.trans (Factor.le_above (e := 0))) digits.ge
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left size _)).trans ?_
  rw [val, largest, mul_pow, mul_pow, mul_mul_mul_comm]
  refine Nat.mul_le_mul ((Nat.mul_le_mul Factor.le_pow Factor.le_pow).trans Factor.le_mul)
    (le_powers.trans (le_trans (evalMax_mono fun b hb => ?_) evalMax_le_maximal))
  obtain rfl | ha := List.mem_cons.1 ha
  · exact (by unfold powers at hb; split at hb <;> simp_all [parts, eval] : _ ≤ 1).trans evalMax_pos
  · exact le_evalMax (List.mem_flatMap.2 ⟨a, ha, hb⟩)

end QL.Tier

namespace QL.Pol

open Power Monomial

variable {P : Pol} {t : Tier} {v w : List ℕ} {s : Power} {x : ℕ}

/-- The power `e` of a number below the bound. -/
@[expose] def power (P : Pol) (e : Power) : Pol := if e.log = 0 then P.pow e.lin else sum (P.alone.map (·.power e))

/-- A bound for the number of digits. -/
@[expose] def lg (P : Pol) : Pol := P.power digits

theorem le_power (h : x < P.val v) : s.val x ≤ (P.power s).val v := by
  unfold power
  split_ifs with zero
  · exact le_trans (by rw [Power.val, zero, pow_zero, mul_one]; exact Nat.pow_le_pow_left h _) le_pow
  · obtain ⟨t, ht, le⟩ := exists_alone P v
    exact (Tier.le_power (h.trans_le le)).trans ((le_total (List.mem_map_of_mem (f := (·.power s)) ht)).trans le_sum)

theorem size_lt_lg (h : x < P.val v) : x.size < P.lg.val v := val_digits.ge.trans (le_power h)

/-- A monomial in the sizes from `j` on; `σ j` bounds size `j` and the sum of the sizes from `j` on. -/
@[expose] def substMon (σ : ℕ → Pol × Pol) : ℕ → Monomial → Pol
  | _, [] => one 1 []
  | j, [t] => if t.deg = 0 then one 1 [] else (σ j).2.power t
  | j, a :: b :: r =>
    if a.deg = 0 then substMon σ (j + 1) (b :: r) else ((σ j).1.power a).mul (substMon σ (j + 1) (b :: r))

/-- The first `n` values of `σ`; each is computed when it is first asked for, and only once. -/
@[expose] def table (n : ℕ) (σ : ℕ → Pol × Pol) : Array (Thunk (Pol × Pol)) := .ofFn (n := n) fun j => .mk fun _ => σ j

/-- A value is taken from the table if it is there. -/
@[expose] def recall (t : Array (Thunk (Pol × Pol))) (σ : ℕ → Pol × Pol) (j : ℕ) : Pol × Pol :=
  match t[j]? with
  | some x => x.get
  | none => σ j

/-- The largest of some bounds; monomials with small constants, as a renaming of sizes gives them, form one tier. -/
@[expose] def largest (l : List Pol) : Pol :=
  if l.all fun P => P.rest.isEmpty && P.first.bits ≤ 6 then ⟨(l.map (·.first)).foldr Tier.max ⟨1, []⟩, []⟩
  else l.foldr max (one 1 [])

/-- The bound with the sizes replaced by their bounds. -/
@[expose] def subst (P : Pol) (σ : ℕ → Pol × Pol) : Pol :=
  let known := table (P.top List.length) σ
  sum (P.tiers.flatMap fun t => (mul (one t.factor []) (largest (t.monos.map (substMon (recall known σ) 0)))).tiers)

/-- `σ` bounds the sizes `v` in terms of the sizes `w`. -/
@[expose] def Bounds (σ : ℕ → Pol × Pol) (v w : List ℕ) : Prop :=
  ∀ j, (v.drop j).headD 0 < (σ j).1.val w ∧ (v.drop j).sum < (σ j).2.val w

variable {σ : ℕ → Pol × Pol}

theorem le_substMon (h : Bounds σ v w) (j a) : eval a (v.drop j) ≤ (substMon σ j a).val w := by
  fun_induction substMon σ j a with
  | case1 => exact val_pos
  | case2 j t zero => exact (val_le_one zero).trans val_pos
  | case3 j => exact le_power (h j).2
  | case4 j a b r zero ih =>
    rw [eval, List.tail_drop]
    exact (Nat.mul_le_mul (val_le_one zero) ih).trans_eq (one_mul _)
  | case5 j a b r _ ih =>
    rw [eval, List.tail_drop]
    exact (Nat.mul_le_mul (le_power (h j).1) ih).trans le_mul

theorem recall_table (n) : recall (table n σ) σ = σ := funext fun j => by
  by_cases j < n <;> simp [recall, table, Thunk.get, *]

theorem Bounds.recall (h : Bounds σ v w) (n) : Bounds (recall (table n σ) σ) v w := by rwa [recall_table]

private theorem le_largest {l : List Pol} (h : P ∈ l) : P.val v ≤ (largest l).val v := by
  unfold largest
  split
  next single =>
    have alone : P.rest = [] := by have := List.all_eq_true.1 single P h; simp_all
    simp only [val, tiers, alone, total_cons, total_nil, Nat.add_le_add_iff_right]
    clear single
    induction h
    exacts [Tier.le_max.1, le_trans ‹_› Tier.le_max.2]
  next =>
    clear ‹¬_›
    induction h
    exacts [le_max.1, le_trans ‹_› le_max.2]

theorem le_subst (h : Bounds σ v w) : P.val v ≤ (P.subst σ).val w := by
  refine le_trans ?_ le_sum
  rw [recall_table, val]
  induction P.tiers with
  | nil => exact le_rfl
  | cons t l ih =>
    refine (Nat.add_le_add (le_trans (Nat.mul_le_mul (by simp [evalMax]) (evalMax_le.2 ⟨val_pos, fun a ha => ?_⟩))
      le_mul) ih).trans_eq total_append.symm
    exact (le_substMon h 0 a).trans (le_largest (List.mem_map_of_mem ha))

/-- Each size is bounded by itself. -/
@[expose] def self (j : ℕ) : Pol × Pol := (one 1 [.replicate j 0 ++ [1, 0]], one 1 [.replicate j 0 ++ [1]])

theorem Bounds.self : Bounds self v v := fun j => by
  simp [Pol.self, evalMax, eval_replicate, eval]

theorem Bounds.shift (h : Bounds σ v w) : Bounds (fun j => ((σ j).1.shift, (σ j).2.shift)) v (x :: w) :=
  fun j => ⟨(h j).1.trans_le le_shift, (h j).2.trans_le le_shift⟩

theorem Bounds.of_sum (h : v.sum < P.val w) : Bounds (fun _ => (P, P)) v w := fun j =>
  have : (v.drop j).sum ≤ v.sum := (List.drop_sublist j v).sum_le_sum (by simp)
  ⟨lt_of_le_of_lt (by cases e : v.drop j <;> simp_all; omega) h, this.trans_lt h⟩

/-- Each size is at most the size at the same place. -/
theorem Bounds.of_forall₂ (h : List.Forall₂ (· ≤ ·) v w) : Bounds Pol.self v w := fun j =>
  have rest := List.forall₂_drop j h
  have head {v w : List ℕ} (le : List.Forall₂ (· ≤ ·) v w) : v.headD 0 ≤ w.headD 0 := by cases le <;> simp [*]
  ⟨(head rest).trans_lt (Bounds.self j).1, rest.sum_le_sum.trans_lt (Bounds.self j).2⟩

theorem Bounds.trans {τ u} (h : Bounds σ v w) (h' : Bounds τ w u) :
    Bounds (fun j => ((σ j).1.subst τ, (σ j).2.subst τ)) v u :=
  fun j => ⟨(h j).1.trans_le (le_subst h'), (h j).2.trans_le (le_subst h')⟩

/-- A further size in front, bounded by `P`; `S` bounds the sum of all sizes. -/
@[expose] def consWith (P : Pol) (S : Thunk Pol) (σ : ℕ → Pol × Pol) : ℕ → Pol × Pol
  | 0 => (P, S.get)
  | j + 1 => σ j

/-- A further size in front, bounded by `P`. The bound for the sum of all sizes is computed once. -/
@[expose, macro_inline]
def cons (P : Pol) (σ : ℕ → Pol × Pol) : ℕ → Pol × Pol := consWith P (.mk fun _ => P.add (σ 0).2) σ

theorem Bounds.cons (h : Bounds σ v w) (hx : x < P.val w) : Bounds (P.cons σ) (x :: v) w
  | 0 => ⟨hx, (Nat.add_lt_add hx (h 0).2).trans_le le_add⟩
  | j + 1 => h j

end QL.Pol
