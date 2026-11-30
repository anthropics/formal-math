/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MV13.Correct
import QL.Text.Alg.Value.Always
import QL.Num.Bits.Basic
import Mathlib.Data.List.ReduceOption
import QL.Text.Alg.Semantics.Walk

/-! # Faster computation of relevant vectors [MV13, Section 5.1: Lemmas 5.2, 5.3]: correctness -/

public section

namespace QL.MV13

open Voronoi Pointwise
open Alg (Sure)

variable {S : Interface} {ans : AllowedAnswers S} {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {k : ℕ}
  {L : Submodule ℤ (Fin n → ℤ)} {V ys : List (Fin n → ℤ)} {a t u v x y : Fin n → ℤ} {A : Table n}
  {s : Table n × Finset (Fin n → ℤ)} {r R : ℚ}

/-! ## Arrays -/

/-- The output of `improveBody`. -/
@[expose] def improve (Q : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (T : Table n) (t : Fin n → ℤ) : Table n :=
  if shorter Q t (T.at k t) then T.set (slot k t) (some t) else T

variable (Q k u) in
/-- The output of `relaxBody`. -/
@[expose] def relax (s : Table n × Finset (Fin n → ℤ)) (y : Fin n → ℤ) : Table n × Finset (Fin n → ℤ) :=
  if quadZ Q u ≤ quadZ Q y ∧ shorter Q y (s.1.at k y) then
    (s.1.set (slot k y) (some y), insert y (s.2 \ (s.1.at k y).toFinset))
  else s

private theorem sure_improve : Sure ans (Alg.forEach ys A (improveBody Q k)) (· = ys.foldl (improve Q k) A) :=
  (Alg.Always.forEach (f := improveBody Q k) fun _ _ => .step_bind .pure).sure ans

private theorem sure_relax : Sure ans (Alg.forEach ys s (relaxBody Q k u)) (· = ys.foldl (relax Q k u) s) :=
  (Alg.Always.forEach (f := relaxBody Q k u) fun _ _ => .step_bind (.congr .pure (by simp [relax]))).sure ans

theorem slot_lt : slot k y < 2 ^ k := Nat.ofBits_lt_two_pow _

private theorem slot_congr (h : parity x = parity y) : slot k x = slot k y := by
  refine congrArg Nat.ofBits (funext fun i => dite_congr rfl (fun lt => ?_) fun _ => rfl)
  have same := congrFun h ⟨i, lt⟩
  simp only [parity, decide_eq_decide] at same ⊢
  omega

/-- In a coset of `Λ_k`, the index tells the coset of `2Λ_k`. -/
private theorem slot_eq_iff (h : x ≡ y [SMOD unitFlag n k]) :
    slot k x = slot k y ↔ x ≡ y [SMOD (2 : ℤ) • unitFlag n k] := by
  refine ⟨fun same => twoSaturated_unitFlag.modEq_two h (funext fun i => ?_),
    fun h => slot_congr (parity_eq_of_modEq h)⟩
  rcases lt_or_ge i.1 k with lt | le
  · have bit := congrArg (·.testBit i) same
    simp only [slot, Nat.testBit_ofBits_lt _ _ lt, i.2, dite_true, decide_eq_decide, Fin.eta] at bit
    simp only [parity, decide_eq_decide]
    omega
  · rw [parity, parity, sub_eq_zero.1 (mem_unitFlag.1 (SModEq.sub_mem.1 h) i le)]

private theorem slot_digits {c : ℕ} (hk : k ≤ n) (hc : c < 2 ^ k) : slot k (digits n c) = c := by
  refine Nat.eq_of_testBit_eq_of_lt slot_lt hc fun i lt => ?_
  simp only [slot, Nat.testBit_ofBits_lt _ _ lt, lt.trans_le hk, dite_true, digits]
  split <;> simp_all

/-- Each entry of the array is empty, or a vector of `t + Λ_k` from the coset that indexes it. -/
structure Filed (k : ℕ) (t : Fin n → ℤ) (A : Table n) : Prop where
  length : A.length = 2 ^ k
  entry : ∀ j a, A.getD j none = some a → slot k a = j ∧ a ≡ t [SMOD unitFlag n k]

variable (Q k) in
/-- The entry for the coset of `x` has squared norm at most `r`. -/
def Holds (A : Table n) (x : Fin n → ℤ) (r : ℚ) : Prop := ∃ a, A.at k x = some a ∧ quadZ Q a ≤ r

theorem filed_empty : Filed k t (List.replicate (2 ^ k) none) :=
  ⟨List.length_replicate, fun j a h => by grind⟩

private theorem getD_set (h : Filed k t A) (j : ℕ) :
    (A.set (slot k y) (some y)).getD j none = if slot k y = j then some y else A.getD j none := by
  have := slot_lt (k := k) (y := y)
  grind [h.length]

theorem Filed.set (h : Filed k t A) (hy : y ≡ t [SMOD unitFlag n k]) : Filed k t (A.set (slot k y) (some y)) :=
  ⟨List.length_set.trans h.length, fun j a => by grind [getD_set h, h.entry]⟩

theorem Filed.mem_iff (h : Filed k t A) : a ∈ A.reduceOption ↔ A.at k a = some a := by
  rw [List.reduceOption_mem_iff, Table.at, List.mem_iff_getElem?]
  exact ⟨fun ⟨j, e⟩ => by grind [h.entry j a], fun e => ⟨slot k a, by grind⟩⟩

theorem Filed.coset (h : Filed k t A) (ha : a ∈ A.reduceOption) : a ≡ t [SMOD unitFlag n k] :=
  (h.entry _ a (h.mem_iff.1 ha)).2

private theorem Filed.of_at (h : Filed k t A) (hx : x ≡ t [SMOD unitFlag n k]) (ha : A.at k x = some a) :
    a ∈ A.reduceOption ∧ a ≡ x [SMOD (2 : ℤ) • unitFlag n k] := by
  obtain ⟨same, coset⟩ := h.entry _ a ha
  exact ⟨h.mem_iff.2 (by rwa [Table.at, same]), (slot_eq_iff (coset.trans hx.symm)).1 same⟩

theorem Filed.length_le (h : Filed k t A) : A.reduceOption.length ≤ 2 ^ k :=
  (List.reduceOption_length_le _).trans_eq h.length

private theorem Holds.congr (h : Holds Q k A x r) (same : parity x = parity y) : Holds Q k A y r := by
  rwa [Holds, Table.at, ← slot_congr same]

private theorem shorter_iff : shorter Q y (A.at k y) ↔ ¬Holds Q k A y (quadZ Q y) := by
  cases e : A.at k y <;> simp [shorter, Holds, e]

open Classical in
private theorem Filed.at_improve (h : Filed k t A) : (improve Q k A y).at k x =
    if ¬Holds Q k A y (quadZ Q y) ∧ slot k y = slot k x then some y else A.at k x := by
  grind [improve, shorter_iff, Table.at, getD_set h]

private theorem Filed.improve (h : Filed k t A) (hy : y ≡ t [SMOD unitFlag n k]) : Filed k t (improve Q k A y) := by
  unfold MV13.improve
  split
  exacts [h.set hy, h]

/-- Entries are overwritten only to be replaced by shorter vectors. -/
private theorem Holds.improve (H : Holds Q k A x r) (h : Filed k t A) : Holds Q k (improve Q k A y) x r := by
  obtain ⟨a, ha, le⟩ := H
  unfold Holds
  rw [h.at_improve]
  split_ifs with replaced
  · refine ⟨y, rfl, le_trans (not_lt.1 fun lt => replaced.1 ⟨a, ?_, lt.le⟩) le⟩
    rwa [Table.at, replaced.2]
  · exact ⟨a, ha, le⟩

variable (Q k t) in
/-- What the updates by the vectors `ys` make of the array `A`. -/
structure Improved (A : Table n) (ys : List (Fin n → ℤ)) (A' : Table n) : Prop where
  filed : Filed k t A'
  holds : ∀ x r, Holds Q k A x r → Holds Q k A' x r
  offered : ∀ y ∈ ys, Holds Q k A' y (quadZ Q y)
  origin : ∀ a ∈ A'.reduceOption, a ∈ A.reduceOption ∨ a ∈ ys
  kept : ∀ a ∈ A.reduceOption, (∀ y ∈ ys, quadZ Q a ≤ quadZ Q y) → a ∈ A'.reduceOption

theorem Filed.improved (h : Filed k t A) (hy : ∀ y ∈ ys, y ≡ t [SMOD unitFlag n k]) :
    Improved Q k t A ys (ys.foldl (MV13.improve Q k) A) := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨h, fun _ _ => id, nofun, fun _ => .inl, fun _ ha _ => ha⟩
  | append_singleton ys y ih =>
    rw [List.forall_mem_append, List.forall_mem_singleton] at hy
    have H := ih hy.1
    have filed := H.filed.improve (Q := Q) hy.2
    rw [List.foldl_concat]
    refine ⟨filed, fun x r hx => (H.holds x r hx).improve H.filed, fun x hx => ?_, fun a ha => ?_, fun a ha le => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact (H.offered x hx).improve H.filed
      · obtain rfl := List.mem_singleton.1 hx
        by_cases old : Holds Q k (ys.foldl (MV13.improve Q k) A) x (quadZ Q x)
        exacts [old.improve H.filed, ⟨x, by simp [H.filed.at_improve, old], le_rfl⟩]
    · rw [filed.mem_iff, H.filed.at_improve] at ha
      grind [H.origin, H.filed.mem_iff]
    · have stored := H.filed.mem_iff.1 (H.kept a ha fun x hx => le x (List.mem_append_left _ hx))
      rw [filed.mem_iff, H.filed.at_improve, ite_eq_right, stored]
      exact fun ⟨new, same⟩ => new ⟨a, by rwa [Table.at, same], le y (by simp)⟩

/-! ## The queue -/

theorem fst_foldl_relax :
    (ys.foldl (relax Q k u) s).1 = (ys.filter (quadZ Q u ≤ quadZ Q ·)).foldl (improve Q k) s.1 := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => grind [relax, improve]

/-- The queue is updated with the array: it gains the new entries and loses those that are overwritten. -/
theorem mem_snd_foldl_relax (h : Filed k t s.1) (queued : ∀ a ∈ s.2, a ∈ s.1.reduceOption)
    (hy : ∀ y ∈ ys, y ≡ t [SMOD unitFlag n k]) : a ∈ (ys.foldl (relax Q k u) s).2 ↔
      a ∈ (ys.foldl (relax Q k u) s).1.reduceOption ∧ (a ∈ s.2 ∨ a ∉ s.1.reduceOption) := by
  induction ys using List.reverseRecOn generalizing a with
  | nil => grind
  | append_singleton ys y ih =>
    rw [List.forall_mem_append, List.forall_mem_singleton] at hy
    have H := h.improved (Q := Q) (ys := ys.filter (quadZ Q u ≤ quadZ Q ·)) fun y mem =>
      hy.1 y (List.mem_of_mem_filter mem)
    rw [← fst_foldl_relax] at H
    replace ih (a) := ih (a := a) hy.1
    rw [List.foldl_concat]
    generalize ys.foldl (relax Q k u) s = s' at H ih
    unfold relax
    split_ifs with fires
    · have new : y ∉ s.1.reduceOption := fun old =>
        shorter_iff.1 fires.2 (H.holds _ _ ⟨y, h.mem_iff.1 old, le_rfl⟩)
      have entry := H.filed.entry (slot k y)
      simp only [(H.filed.set hy.2).mem_iff, Finset.mem_insert, Finset.mem_sdiff, Option.mem_toFinset, ih,
        H.filed.mem_iff, Table.at, getD_set H.filed, Option.mem_def]
      grind
    · exact ih a

variable (Q k t r) in
/-- What holds between two updates: the members of the queue stand in the array, whose entries have squared norm at most
`r`. -/
structure Queued (s : Table n × Finset (Fin n → ℤ)) : Prop where
  filed : Filed k t s.1
  queued : ∀ a ∈ s.2, a ∈ s.1.reduceOption
  size : ∀ a ∈ s.1.reduceOption, quadZ Q a ≤ r

theorem mem_or_eq_of_mem_set {j : ℕ} (h : a ∈ (A.set j (some y)).reduceOption) : a ∈ A.reduceOption ∨ a = y := by
  simpa only [List.reduceOption_mem_iff, Option.some.injEq] using
    List.mem_or_eq_of_mem_set (List.reduceOption_mem_iff.1 h)

theorem Queued.relax (h : Queued Q k t r s) (hy : y ≡ t [SMOD unitFlag n k]) (short : quadZ Q y ≤ r) :
    Queued Q k t r (relax Q k u s y) := by
  have queue {a} := mem_snd_foldl_relax (Q := Q) (u := u) (a := a) (ys := [y]) h.filed h.queued (by simpa using hy)
  refine ⟨?_, fun a ha => (queue.1 ha).1, fun a ha => ?_⟩ <;> unfold MV13.relax at * <;> split_ifs at *
  exacts [h.filed.set hy, h.filed, (mem_or_eq_of_mem_set ha).elim (h.size a) (· ▸ short), h.size a ha]

/-- The set `A \ Q` of the vectors that have left the queue. -/
@[expose] def settled (s : Table n × Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) := s.1.reduceOption.toFinset \ s.2

private theorem mem_settled : a ∈ settled s ↔ a ∈ s.1.reduceOption ∧ a ∉ s.2 := by simp [settled]

variable (Q k V t R) in
/-- What holds at the beginning of a round of VEnum that has started from `y₀`; `R` bounds the squared norms of `y₀`
and of the members of `V`. -/
structure Enumerating (y₀ : Fin n → ℤ) (s : Table n × Finset (Fin n → ℤ)) : Prop where
  filed : Filed k t s.1
  queued : ∀ a ∈ s.2, a ∈ s.1.reduceOption
  start : Holds Q k s.1 y₀ (quadZ Q y₀)
  order : ∀ a ∈ settled s, ∀ b ∈ s.2, quadZ Q a ≤ quadZ Q b
  closed : ∀ u ∈ settled s, ∀ v ∈ V, quadZ Q u ≤ quadZ Q (u + v) → Holds Q k s.1 (u + v) (quadZ Q (u + v))
  size : ∀ a ∈ s.1.reduceOption, quadZ Q a ≤ ((settled s).card + 1) ^ 2 * R

theorem Enumerating.card_le {y₀} (h : Enumerating Q k V t R y₀ s) : (settled s).card ≤ 2 ^ k :=
  (Finset.card_le_card Finset.sdiff_subset).trans ((List.toFinset_card_le _).trans h.filed.length_le)

theorem enumerating_start {y₀} (coset : y₀ ≡ t [SMOD unitFlag n k]) (le : quadZ Q y₀ ≤ R) :
    Enumerating Q k V t R y₀ ((List.replicate (2 ^ k) none).set (slot k y₀) (some y₀), {y₀}) := by
  have filed := filed_empty.set coset
  have only {a} : a ∈ ((List.replicate (2 ^ k) none).set (slot k y₀) (some y₀)).reduceOption ↔ a = y₀ := by
    rw [filed.mem_iff, Table.at, getD_set (t := t) filed_empty]
    grind
  have none : settled ((List.replicate (2 ^ k) none).set (slot k y₀) (some y₀), {y₀}) = ∅ := by
    ext
    simp [mem_settled, only]
  exact ⟨filed, by simp [only], ⟨y₀, filed.mem_iff.1 (only.2 rfl), le_rfl⟩, by simp [none], by simp [none],
    by simp [none, only, le]⟩

variable (hQ : Q.PosDef)
include hQ

private theorem quadZ_add_le_sq {c : ℚ} (hc : 0 ≤ c) (hu : quadZ Q u ≤ c ^ 2 * R) (hv : quadZ Q v ≤ R) :
    quadZ Q (u + v) ≤ (c + 1) ^ 2 * R := by
  have R_nonneg : 0 ≤ R := (quadZ_nonneg hQ v).trans hv
  have inner : Q.bilin (ratV u) (ratV v) ≤ c * R := by
    refine le_of_sq_le_sq ((bilin_sq_le hQ.posSemidef _ _).trans ?_) (by positivity)
    calc quadZ Q u * quadZ Q v ≤ c ^ 2 * R * R := mul_le_mul hu hv (quadZ_nonneg hQ v) (by positivity)
      _ = (c * R) ^ 2 := by ring
  rw [quadZ_add hQ.isSymm]
  linarith

/-- A round moves the shortest vector `u` of the queue to `A \ Q`. -/
theorem Enumerating.round {y₀} (h : Enumerating Q k V t R y₀ s) (hV : ∀ v ∈ V, v ∈ unitFlag n k ∧ quadZ Q v ≤ R)
    (first : dequeue Q s = some u) {s'} (e : s' = (V.map (u + ·)).foldl (relax Q k u) (s.1, s.2.erase u)) :
    Enumerating Q k V t R y₀ s' ∧ (settled s').card = (settled s).card + 1 := by
  obtain ⟨stored, waiting⟩ : u ∈ s.1.reduceOption ∧ u ∈ s.2 := by simpa using List.argmin_mem first
  have least (b) (hb : b ∈ s.2) : quadZ Q u ≤ quadZ Q b := List.le_of_mem_argmin (by simp [h.queued b hb, hb]) first
  have coset (y) (hy : y ∈ V.map (u + ·)) : y ≡ t [SMOD unitFlag n k] := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    exact (add_modEq u (hV v hv).1).trans (h.filed.coset stored)
  have H := h.filed.improved (Q := Q) (ys := (V.map (u + ·)).filter (quadZ Q u ≤ quadZ Q ·)) fun y mem =>
    coset y (List.mem_of_mem_filter mem)
  have queue {a} := mem_snd_foldl_relax (Q := Q) (u := u) (s := (s.1, s.2.erase u)) (a := a) h.filed
    (fun a ha => h.queued a (Finset.mem_of_mem_erase ha)) coset
  rw [← fst_foldl_relax (s := (s.1, s.2.erase u)), ← e] at H
  rw [← e] at queue
  have early (a) (ha : a ∈ insert u (settled s)) : a ∈ s.1.reduceOption ∧ quadZ Q a ≤ quadZ Q u := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [⟨stored, le_rfl⟩, ⟨(mem_settled.1 ha).1, h.order a ha u waiting⟩]
  have grows : settled s' = insert u (settled s) := by
    ext a
    have kept (ha : a ∈ insert u (settled s)) : a ∈ s'.1.reduceOption :=
      H.kept a (early a ha).1 fun y hy => (early a ha).2.trans (by simpa using (List.mem_filter.1 hy).2)
    have leaves : a ∈ s'.2 ↔ a ∈ s'.1.reduceOption ∧ (a ∈ s.2.erase u ∨ a ∉ s.1.reduceOption) := queue
    grind [mem_settled]
  have card : (settled s').card = (settled s).card + 1 :=
    grows ▸ Finset.card_insert_of_notMem fun mem => (mem_settled.1 mem).2 waiting
  refine ⟨⟨H.filed, fun a ha => (queue.1 ha).1, H.holds _ _ h.start, fun a ha b hb => ?_, fun w hw v hv le => ?_,
    fun a ha => ?_⟩, card⟩
  · refine (early a (grows ▸ ha)).2.trans ?_
    obtain ⟨mem, old | new⟩ := queue.1 hb
    · exact least b (Finset.mem_of_mem_erase old)
    · simpa using (List.mem_filter.1 ((H.origin b mem).resolve_left new)).2
  · rcases Finset.mem_insert.1 (grows ▸ hw) with rfl | hw
    · exact H.offered _ (List.mem_filter.2 ⟨List.mem_map_of_mem hv, decide_eq_true le⟩)
    · exact H.holds _ _ (h.closed w hw v hv le)
  · rw [card, Nat.cast_succ]
    rcases H.origin a ha with old | new
    · have R_nonneg : 0 ≤ R := nonneg_of_mul_nonneg_right ((quadZ_nonneg hQ a).trans (h.size a old)) (by positivity)
      exact (h.size a old).trans (by gcongr; linarith)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter new)
      exact quadZ_add_le_sq hQ (by positivity) (h.size u stored) (hV v hv).2

theorem Enumerating.toQueued {y₀} (h : Enumerating Q k V t (quadZ Q t + Q.trace) y₀ s) :
    Queued Q k t ((2 ^ k + 1) ^ 2 * (quadZ Q t + Q.trace)) s := by
  have radius := add_nonneg (quadZ_nonneg hQ t) hQ.posSemidef.trace_nonneg
  refine ⟨h.filed, h.queued, fun a ha => (h.size a ha).trans ?_⟩
  gcongr
  exact_mod_cast h.card_le

/-- The vectors `y ∈ u + V` lie in `t + Λ_k` and are short; the loop over them starts from the state without `u`. -/
theorem Enumerating.offers {y₀} (h : Enumerating Q k V t R y₀ s) (hV : ∀ v ∈ V, v ∈ unitFlag n k ∧ quadZ Q v ≤ R)
    (first : dequeue Q s = some u) : Queued Q k t ((2 ^ k + 2) ^ 2 * R) (s.1, s.2.erase u) ∧
      ∀ y ∈ V.map (u + ·), y ≡ t [SMOD unitFlag n k] ∧ quadZ Q y ≤ (2 ^ k + 2) ^ 2 * R := by
  have stored : u ∈ s.1.reduceOption := List.mem_of_mem_filter (List.argmin_mem first)
  have R_nonneg : 0 ≤ R := nonneg_of_mul_nonneg_right ((quadZ_nonneg hQ u).trans (h.size u stored)) (by positivity)
  have card : ((settled s).card : ℚ) ≤ 2 ^ k := mod_cast h.card_le
  refine ⟨⟨h.filed, fun a ha => h.queued a (Finset.mem_of_mem_erase ha), fun a ha => (h.size a ha).trans ?_⟩, ?_⟩
  · gcongr
    norm_num
  · refine List.forall_mem_map.2 fun v hv => ⟨(add_modEq u (hV v hv).1).trans (h.filed.coset stored), ?_⟩
    refine (quadZ_add_le_sq hQ (by positivity) (h.size u stored) (hV v hv).2).trans ?_
    gcongr ?_ ^ 2 * _
    linarith

/-! ## Correctness of VEnum -/

/-- A shortest vector of `t + L` is the only shortest vector of its class modulo `2L`. -/
private theorem eq_of_two (h : ShortestIn (quadZ Q) L t y) {u} (hu : ShortestIn (quadZ Q) ((2 : ℤ) • L) y u) :
    u = y := by
  obtain ⟨z, hz, rfl⟩ := modEq_two_iff.1 hu.modEq
  have half_way : quadZ Q y ≤ quadZ Q (y + z) := h.le_add hz
  have short : quadZ Q (y + 2 • z) ≤ quadZ Q y := hu.le y .rfl
  rw [quadZ_add hQ.isSymm] at half_way
  rw [quadZ_add_two_smul hQ.isSymm] at short
  have zero : z = 0 := by_contra fun ne => by linarith [quadZ_pos hQ ne]
  simp [zero]

/-- The step of the induction in the proof of Lemma 5.2: from the coset of `y - v` back to the coset of `y`. -/
private theorem descend (hV : Covers Q L V) (h : ShortestIn (quadZ Q) ((2 : ℤ) • L) y y)
    (outside : ¬ShortestIn (quadZ Q) L y y) :
    ∃ v ∈ V, quadZ Q (y - v) < quadZ Q y ∧
      ∀ u, ShortestIn (quadZ Q) ((2 : ℤ) • L) (y - v) u → ShortestIn (quadZ Q) ((2 : ℤ) • L) y (u + v) := by
  have double {x} : InCell Q ((2 : ℤ) • L) 1 x ↔ InCell Q L 2 x := by simp [inCell_smul (c := 2) two_pos]
  have one_lt : 1 < maxRatio Q V (ratV y) := lt_of_not_ge fun le =>
    outside ((shortestIn_iff hQ).2 ⟨.rfl, hV.inCell hQ zero_le_one le⟩)
  have pos : 0 < maxRatio Q V (ratV y) := one_pos.trans one_lt
  have cell : InCell Q L 2 (ratV y) := double.1 ((shortestIn_iff hQ).1 h).2
  have mem := hV.best_mem (ratV y)
  have le_two : maxRatio Q V (ratV y) ≤ 2 := cell.ratio_le hQ zero_le_two mem
  have on_plane := ratio_mul_quadZ hQ (s := ratV y) (best_ne_zero pos)
  obtain ⟨shorter, next⟩ := hV.sub_best hQ one_lt
  refine ⟨_, best_mem pos, shorter, fun u hu => ?_⟩
  unfold maxRatio at le_two next
  generalize best Q V (ratV y) = v at *
  obtain ⟨z, hz, rfl⟩ := modEq_two_iff.1 hu.modEq
  obtain rfl | ne := eq_or_ne z 0
  · simpa using h
  have boundary : ratio Q (ratV y) v = 2 := by
    have short : quadZ Q (y - v + 2 • z) ≤ quadZ Q (y - v) := hu.le _ .rfl
    have side := next _ (L.neg_mem hz)
    rw [quadZ_add_two_smul hQ.isSymm] at short
    rw [map_neg, map_neg, quadZ_neg] at side
    exact le_two.antisymm (le_of_mul_le_mul_right (by linarith) (quadZ_pos hQ ne))
  have opposite : InCell Q L 2 (ratV y - (2 : ℚ) • ratV v) := cell.sub_smul hQ mem (boundary ▸ on_plane.symm)
  have back := opposite.add_sub hQ cell (double.1 ((shortestIn_iff hQ).1 hu).2) (δ := 1 / 2) (z := ratV (y - v))
    (by norm_num) (by norm_num) (by rw [map_sub]; module) (L.neg_mem hz)
    (by rw [map_add, map_nsmul, map_neg]; module)
  refine (shortestIn_iff hQ).2 ⟨modEq_two_iff.2 ⟨z, hz, by abel⟩, double.2 ?_⟩
  convert back using 1
  rw [map_add ratV _ v, map_sub ratV y]
  abel

variable (Q k t) in
/-- The array contains a shortest vector from each coset of `2Λ_k` in `t + Λ_k`. -/
structure Enumerated (A : Table n) : Prop where
  filed : Filed k t A
  all : ∀ y, y ≡ t [SMOD unitFlag n k] → Holds Q k A y (quadZ Q y)

section
variable {y₀ : Fin n → ℤ} (hV : Covers Q (unitFlag n k) V) (start : ShortestIn (quadZ Q) (unitFlag n k) t y₀)
  (h : Enumerating Q k V t R y₀ s) (empty : s.2 = ∅)
include hV start h empty

/-- The first part of the proof of Lemma 5.2: all vectors of `G = V̄ ∩ (t + Λ)` are stored. -/
private theorem Enumerating.mem_of_shortestIn (hy : ShortestIn (quadZ Q) (unitFlag n k) t y) :
    y ∈ s.1.reduceOption := by
  have stored {x} (hx : ShortestIn (quadZ Q) (unitFlag n k) t x) (H : Holds Q k s.1 x (quadZ Q x)) :
      x ∈ s.1.reduceOption := by
    obtain ⟨a, ha, le⟩ := H
    obtain ⟨mem, same⟩ := h.filed.of_at hx.modEq ha
    exact eq_of_two hQ hx (((hx.congr hx.modEq.symm).smul 2).of_le same le) ▸ mem
  refine ShortestIn.connected hQ (p := (· ∈ s.1.reduceOption)) (fun u v hu hv next mem => stored next ?_) start hy
    (stored start h.start)
  exact h.closed u (mem_settled.2 ⟨mem, by simp [empty]⟩) v (hV.rel v hv) (hu.le _ next.modEq)

/-- The second part: induction on the least norm in the coset. -/
private theorem Enumerating.enumerated : Enumerated Q k t s.1 := by
  refine ⟨h.filed, fun y hy => by_contra fun missing => ?_⟩
  obtain ⟨x, ⟨hx, missing⟩, min⟩ := exists_min_quadZ hQ
    (p := fun x => x ≡ t [SMOD unitFlag n k] ∧ ¬Holds Q k s.1 x (quadZ Q x)) ⟨hy, missing⟩
  have below {w} (hw : w ≡ t [SMOD unitFlag n k]) (lt : quadZ Q w < quadZ Q x) : Holds Q k s.1 w (quadZ Q w) :=
    by_contra fun no => lt.not_ge (min w ⟨hw, no⟩)
  have shortest : ShortestIn (quadZ Q) ((2 : ℤ) • unitFlag n k) x x := ⟨.rfl, fun w hw => not_lt.1 fun lt => by
    obtain ⟨a, ha, le⟩ := (below ((modEq_of_smul hw).trans hx) lt).congr (parity_eq_of_modEq hw)
    exact missing ⟨a, ha, le.trans lt.le⟩⟩
  by_cases inside : ShortestIn (quadZ Q) (unitFlag n k) x x
  · exact missing ⟨x, h.filed.mem_iff.1 (h.mem_of_shortestIn hQ hV start empty (inside.congr hx)), le_rfl⟩
  obtain ⟨v, hv, shorter, back⟩ := descend hQ hV shortest inside
  have coset : x - v ≡ t [SMOD unitFlag n k] := (sub_modEq x (hV.mem v hv)).trans hx
  obtain ⟨w, hw, least⟩ := exists_min_quadZ hQ (p := (· ≡ x - v [SMOD (2 : ℤ) • unitFlag n k])) .rfl
  have lt : quadZ Q w < quadZ Q x := (least _ .rfl).trans_lt shorter
  obtain ⟨u, hu, le⟩ := below ((modEq_of_smul hw).trans coset) lt
  obtain ⟨mem, same⟩ := h.filed.of_at ((modEq_of_smul hw).trans coset) hu
  have next := back u ⟨same.trans hw, fun z hz => le.trans (least z hz)⟩
  obtain ⟨a, ha, short⟩ := (h.closed u (mem_settled.2 ⟨mem, by simp [empty]⟩) v hv
    ((le.trans lt.le).trans (shortest.le _ next.modEq))).congr (parity_eq_of_modEq next.modEq)
  exact missing ⟨a, ha, short.trans (next.le x .rfl)⟩

end

theorem enumerating_of_shortestIn {y₀} (start : ShortestIn (quadZ Q) (unitFlag n k) t y₀) :
    Enumerating Q k V t (quadZ Q t + Q.trace)
    y₀ ((List.replicate (2 ^ k) none).set (slot k y₀) (some y₀), {y₀}) :=
  enumerating_start start.modEq ((start.le t .rfl).trans (le_add_of_nonneg_right hQ.posSemidef.trace_nonneg))

/-- The entries have squared norm at most `2‖t‖² + 2 tr Q`. -/
theorem Enumerated.quadZ_le (h : Enumerated Q k t A) (ha : a ∈ A.reduceOption) :
    quadZ Q a ≤ 2 * quadZ Q t + 2 * Q.trace := by
  have coset := h.filed.coset ha
  obtain ⟨w, hw, min⟩ := exists_min_quadZ hQ (p := (· ≡ a - t [SMOD (2 : ℤ) • unitFlag n k])) .rfl
  have radius := (ShortestIn.quadZ_le_sum_gsSq hQ ⟨hw, min⟩ (SModEq.sub_mem.1 coset)).trans (sum_gsSq_le_trace hQ)
  have same : t + w ≡ a [SMOD (2 : ℤ) • unitFlag n k] := by simpa using (SModEq.refl t).add hw
  obtain ⟨b, hb, le⟩ := (h.all _ ((modEq_of_smul same).trans coset)).congr (parity_eq_of_modEq same)
  obtain rfl : a = b := Option.some.inj ((h.filed.mem_iff.1 ha).symm.trans hb)
  calc quadZ Q a ≤ quadZ Q (t + w) := le
    _ ≤ 2 * quadZ Q t + 2 * quadZ Q w := quadZ_add_le hQ t w
    _ ≤ 2 * quadZ Q t + 2 * Q.trace := by gcongr

variable (hV : Cell Q (unitFlag n k) V)
include hV

theorem Cell.mem_short (t) : ∀ v ∈ V, v ∈ unitFlag n k ∧ quadZ Q v ≤ quadZ Q t + Q.trace := fun v hv =>
  have rel := (hV.mem_iff v).1 hv
  ⟨rel.mem, (rel.quadZ_le_trace hQ).trans (le_add_of_nonneg_left (quadZ_nonneg hQ t))⟩

/-- The size of `A \ Q` increases by one at each iteration, until the queue is empty. -/
theorem enumBody_sure {y₀} (start : ShortestIn (quadZ Q) (unitFlag n k) t y₀)
    (h : Enumerating Q k V t (quadZ Q t + Q.trace) y₀ s) :
    Sure ans (enumBody Q k V s) (Sum.elim (fun s' => Enumerating Q k V t (quadZ Q t + Q.trace) y₀ s' ∧
      (settled s').card = (settled s).card + 1) fun A => A = s.1 ∧ Enumerated Q k t A) := by
  refine .bind' (.step ?_)
  cases first : dequeue Q s with
  | none =>
    refine .pure ⟨rfl, h.enumerated hQ hV.covers start (Finset.eq_empty_of_forall_notMem fun a ha => ?_)⟩
    simpa [ha] using List.filter_eq_nil_iff.1 (List.argmin_eq_none.1 first) a (h.queued a ha)
  | some u => exact sure_relax.bind fun _ e => .pure (h.round hQ (hV.mem_short hQ t) first e)

/-- [MV13, Lemma 5.2] for the multiple `2`, the output. -/
theorem vEnum_sure (t : Fin n → ℤ) : Sure ans (vEnum Q k V t) (Enumerated Q k t) :=
  (cvpp_sure hQ hV.covers t).bind fun _ start => .step_bind (.loop _ (enumerating_of_shortestIn hQ start) fun _ h =>
    (enumBody_sure hQ hV start h).mono <| Sum.rec (fun _ h => h.1) fun _ h => h.2)

end QL.MV13

/-! ## The relevant vectors, layer by layer -/

namespace QL.MV13

open Voronoi Pointwise
open Alg (Sure)

variable {S : Interface} {ans : AllowedAnswers S} {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {h : ℕ} {k : Fin n}
  {V : List (Fin n → ℤ)} {w : Fin n → ℤ} {s : ℕ × Table n}

variable (Q h) in
/-- What Lemma 5.3 uses of `μ(2Λ_(k+1)) ≤ h ‖b_k*‖`: the shortest vectors of the classes of `Λ_(k+1)` modulo `2Λ_(k+1)`
have norm at most `h ‖b_k*‖`, for all `k`. -/
@[expose] def Thin : Prop := ∀ (k : Fin n) x, x ∈ unitFlag n (k + 1) →
  ShortestIn (quadZ Q) ((2 : ℤ) • unitFlag n (k + 1)) x x →
  quadZ Q x ≤ h ^ 2 * gsSq Q k

/-- What holds at the beginning of the round `i` of VRelevant. -/
structure Layers (Q : Matrix (Fin n) (Fin n) ℚ) (k : Fin n) (s : ℕ × Table n) : Prop where
  filed : Filed (k + 1) 0 s.2
  seen : ∀ w ∈ unitFlag n (k + 1), |w k| < s.1 → Holds Q (k + 1) s.2 w (quadZ Q w)

theorem layers_start : Layers Q k (0, List.replicate (2 ^ (k.1 + 1)) none) :=
  ⟨filed_empty, fun _ _ lt => absurd lt (by simp)⟩

/-- The layer `i b_k + Λ_k` is entered into the array; the cosets of `2Λ` are symmetric. -/
private theorem Layers.next (H : Layers Q k s) {A} (hA : Enumerated Q k ((s.1 : ℤ) • unitVec n k) A) :
    Layers Q k (s.1 + 1, A.reduceOption.foldl (improve Q (k + 1)) s.2) := by
  have I := H.filed.improved (Q := Q) (ys := A.reduceOption) fun a ha => SModEq.zero.2 <|
    mem_of_modEq ((hA.filed.coset ha).mono (flag_mono _ (Nat.le_succ _))) (Submodule.smul_mem _ _ unitVec_mem_unitFlag)
  have found {w} (hw : w ∈ unitFlag n (k + 1)) (layer : w k = s.1) :
      Holds Q (k + 1) (A.reduceOption.foldl (improve Q (k + 1)) s.2) w (quadZ Q w) := by
    obtain ⟨a, ha, short⟩ := hA.all w (layer ▸ modEq_layer hw)
    obtain ⟨mem, same⟩ := hA.filed.of_at (layer ▸ modEq_layer hw) ha
    obtain ⟨b, hb, le⟩ := (I.offered a mem).congr (parity_eq_of_modEq same)
    exact ⟨b, hb, le.trans short⟩
  refine ⟨I.filed, fun w hw lt => ?_⟩
  obtain old | pos | neg : |w k| < s.1 ∨ w k = s.1 ∨ -w k = s.1 := by
    simp only [Nat.cast_add, Nat.cast_one, abs_lt] at lt ⊢
    omega
  · exact I.holds _ _ (H.seen w hw old)
  · exact found hw pos
  · refine quadZ_neg (Q := Q) w ▸ (found (neg_mem hw) neg).congr (funext fun i => ?_)
    simp only [parity, Pi.neg_apply, decide_eq_decide]
    omega

variable (hQ : Q.PosDef)
include hQ

/-- All points of `i b_k + Λ_k` have norm at least `i ‖b_k*‖`. -/
private theorem sq_mul_gsSq_le (hw : w ∈ unitFlag n (k + 1)) : (w k : ℚ) ^ 2 * gsSq Q k ≤ quadZ Q w := by
  rw [quadZ_eq_sum_gsCoord hQ, ← gsCoord_of_mem_unitFlag (Q := Q) hw, mul_comm]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (gsSq_pos hQ i).le (sq_nonneg _)) (Finset.mem_univ k)

/-- If each coset has a vector of norm at most `i ‖b_k*‖`, the remaining layers are not needed. -/
private theorem Layers.classes (H : Layers Q k s) (stop : ∀ o ∈ s.2, ∃ a ∈ o, quadZ Q a ≤ s.1 ^ 2 * gsSq Q k) :
    Classes Q (unitFlag n (k + 1)) s.2.reduceOption := by
  have mem {a} (ha : a ∈ s.2.reduceOption) : a ∈ unitFlag n (k + 1) := SModEq.zero.1 (H.filed.coset ha)
  refine ⟨H.filed.length_le.trans (Nat.pow_le_pow_right two_pos k.2), fun a ha => ⟨mem ha, .rfl, fun w hw => ?_⟩,
    fun v hv => ?_⟩
  · have w_mem := mem_of_modEq (modEq_of_smul hw) (mem ha)
    rcases lt_or_ge |w k| s.1 with lt | le
    · obtain ⟨b, hb, le⟩ := (H.seen w w_mem lt).congr (parity_eq_of_modEq hw)
      exact Option.some.inj ((H.filed.mem_iff.1 ha).symm.trans hb) ▸ le
    · obtain ⟨_, ⟨⟩, short⟩ := stop _ (List.reduceOption_mem_iff.1 ha)
      refine short.trans (le_trans ?_ (sq_mul_gsSq_le hQ w_mem))
      gcongr ?_ * _
      exact sq_le_sq.2 (by exact_mod_cast le)
  · have index : slot (k + 1) v < s.2.length := H.filed.length ▸ slot_lt
    obtain ⟨a, ha, -⟩ := stop _ (List.getElem_mem index)
    exact ⟨a, H.filed.of_at (SModEq.zero.2 hv) (by simpa [Table.at, index] using ha)⟩

/-- The algorithm terminates when it enters the iteration `h + 1`. -/
theorem Layers.le (H : Layers Q k s) (thin : Thin Q h) {o} (ho : o ∈ s.2)
    (long : ∀ a ∈ o, s.1 ^ 2 * gsSq Q k < quadZ Q a) : s.1 ≤ h := by
  by_contra! late
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have lt : j < 2 ^ (k.1 + 1) := H.filed.length ▸ hj
  obtain ⟨w, hw, min⟩ := exists_min_quadZ hQ (p := (· ≡ digits n j [SMOD (2 : ℤ) • unitFlag n (k + 1)])) .rfl
  have mem := mem_of_modEq (modEq_of_smul hw) (digits_mem_unitFlag lt)
  have short := thin k w mem ⟨.rfl, fun x hx => min x (hx.trans hw)⟩
  have pos := gsSq_pos hQ k
  have inside : |w k| ≤ h := by
    exact_mod_cast abs_le_of_sq_le_sq (le_of_mul_le_mul_right ((sq_mul_gsSq_le hQ mem).trans short) pos) h.cast_nonneg
  obtain ⟨a, ha, le⟩ := (H.seen w mem (inside.trans_lt (mod_cast late))).congr (parity_eq_of_modEq hw)
  rw [Table.at, slot_digits k.2 lt] at ha
  refine (long a (by simpa [hj] using ha)).not_ge (le.trans (short.trans ?_))
  gcongr

variable (thin : Thin Q h) (hV : Cell Q (unitFlag n k) V)
include thin hV

theorem layerBody_sure (H : Layers Q k s) : Sure ans (layerBody Q k (gsSq Q k) V s) (Sum.elim
    (fun s' => Layers Q k s' ∧ s'.1 = s.1 + 1 ∧ s.1 ≤ h)
    fun U => U = s.2.reduceOption ∧ Classes Q (unitFlag n (k + 1)) U) := by
  refine .bind' (.step (.bind' (.step (.ite (fun running => ?_) fun stop => ?_))))
  · obtain ⟨o, ho, long⟩ := List.any_eq_true.1 running
    have le := H.le hQ thin ho (by simpa [Option.all_eq_true] using long)
    exact (vEnum_sure hQ hV _).bind fun A hA => sure_improve.bind fun _ e => .pure ⟨e ▸ H.next hA, rfl, le⟩
  · refine .pure ⟨rfl, H.classes hQ fun o ho => ?_⟩
    cases o with
    | none => exact absurd (List.any_eq_true.2 ⟨none, ho, rfl⟩) stop
    | some a => exact ⟨a, rfl, not_lt.1 fun long => stop (List.any_eq_true.2 ⟨some a, ho, by simpa using long⟩)⟩

/-- [MV13, Lemma 5.3], the output. -/
theorem vRelevantFast_sure : Sure ans (vRelevantFast Q (ortho Q) k V) (Classes Q (unitFlag n (k + 1))) :=
  .loop _ layers_start fun _ H =>
    (layerBody_sure hQ thin hV H).mono <| Sum.rec (fun _ h => h.1) fun _ h => h.2

end QL.MV13
