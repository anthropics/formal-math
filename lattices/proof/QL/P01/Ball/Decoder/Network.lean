/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Lists
public import QL.Quantum.Staged.Long.RowTrial
import QL.Quantum.Stages.Rules.Forms

/-! # The sorting network in Step 2 of the proof of Proposition 27.1

Pratt's network, with the increments `2^p 3^q`, sorts; so the circuit `sorting` yields the sorted list without
repetitions, one entry to a place. -/

public section

namespace QL.Network

variable {α : Type} [LinearOrder α] {n h : ℕ} {a : ℕ → α}

/-- The comparison of the places `p.1` and `p.2` puts the smaller value at `p.1`. -/
@[expose] def compare (a : ℕ → α) (p : ℕ × ℕ) : ℕ → α :=
  Function.update (Function.update a p.1 (min (a p.1) (a p.2))) p.2 (max (a p.1) (a p.2))

/-- A network is a list of comparisons that does not depend on the values. -/
@[expose] def run (N : List (ℕ × ℕ)) (a : ℕ → α) : ℕ → α := N.foldl compare a

/-- The first `n` values are in order at the distance `k`. -/
@[expose] def Ordered (n k : ℕ) (a : ℕ → α) : Prop := ∀ i, i + k < n → a i ≤ a (i + k)

private theorem Ordered.le {k i j : ℕ} (h : Ordered n k a) (e : i + k = j) (hj : j < n) : a i ≤ a j :=
  e ▸ h i (e ▸ hj)

private theorem run_append (N N' : List (ℕ × ℕ)) : run (N ++ N') a = run N' (run N a) := List.foldl_append

/-- The values after a pass, if they were in order at the distance `2 h`. -/
private theorem run_pass (h0 : 0 < h) (h2 : Ordered n (2 * h) a) {t : ℕ} (ht : t ≤ n - h) (i : ℕ) : run (pass h t) a i =
    if h ≤ i ∧ i < t + h then max (a (i - h)) (if i < t then min (a i) (a (i + h)) else a i)
    else if i < t then min (a i) (a (i + h)) else a i := by
  induction t generalizing i with
  | zero => rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  | succ t ih =>
    have e : h ≤ t → a (t - h) ≤ a (t + h) := fun e => h2.le (by omega) (by omega)
    have far : run (pass h t) a (t + h) = a (t + h) := by
      rw [ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have near : run (pass h t) a t = if h ≤ t then max (a (t - h)) (a t) else a t := by
      rw [ih (by omega), ite_eq_right (lt_irrefl t)]
      exact if_congr (by omega) rfl rfl
    rw [pass, List.range_succ, List.map_append, run_append, ← pass]
    change compare (run (pass h t) a) (t, t + h) i = _
    simp only [compare, far, near]
    by_cases e1 : i = t + h
    · subst e1
      rw [Function.update_self, Nat.add_sub_cancel, ite_eq_left (c := _ ∧ _) (by omega),
        ite_eq_right (c := _ < _) (by omega)]
      split_ifs with late
      · rw [max_right_comm, max_eq_right (e late), max_comm]
      · rfl
    rw [Function.update_of_ne e1]
    by_cases e2 : i = t
    · subst e2
      rw [Function.update_self, ite_eq_left i.lt_succ_self]
      by_cases late : h ≤ i
      · rw [ite_eq_left late, ite_eq_left (by omega), min_max_distrib_right, min_eq_left (e late)]
      · rw [ite_eq_right late, ite_eq_right (by omega)]
    · rw [Function.update_of_ne e2, ih (by omega)]
      simp only [show i < t + 1 ↔ i < t by omega, show i < t + 1 + h ↔ i < t + h by omega]

/-- On values in order at the distances `2 h` and `3 h`, a pass keeps the order at every distance `k` and creates it at
the distance `h`. -/
private theorem ordered_pass (h0 : 0 < h) (h2 : Ordered n (2 * h) a) (h3 : Ordered n (3 * h) a) :
    Ordered n h (run (pass h (n - h)) a) ∧ ∀ k, Ordered n k a → Ordered n k (run (pass h (n - h)) a) := by
  refine ⟨fun i hi => ?_, fun k hk i hi => ?_⟩
  · have e2 : h ≤ i → a (i - h) ≤ a (i + h) := fun e => h2.le (by omega) (by omega)
    have e3 : h ≤ i → i + h + h < n → a (i - h) ≤ a (i + h + h) := fun e _ => h3.le (by omega) (by omega)
    simp only [run_pass h0 h2 le_rfl, Nat.add_sub_cancel]
    split_ifs <;> first
      | omega | order | (have := e2 (by omega); order)
      | (have := e2 (by omega); have := e3 (by omega) (by omega); order)
  · have e0 := hk i hi
    have e1 : h ≤ i → a (i - h) ≤ a (i + k - h) := fun e => hk.le (by omega) (by omega)
    have e2 : i + k + h < n → a (i + h) ≤ a (i + k + h) := fun e => hk.le (by omega) (by omega)
    simp only [run_pass h0 h2 le_rfl]
    split_ifs <;> first
      | omega | order | (have := e1 (by omega); order) | (have := e2 (by omega); order)
      | (have := e1 (by omega); have := e2 (by omega); order)

private theorem run_rev {f : ℕ → List (ℕ × ℕ)} {P : ℕ → (ℕ → α) → Prop} (step : ∀ i a, P (i + 1) a → P i (run (f i) a))
    {l : ℕ} (h : P l a) : P 0 (run ((List.range l).reverse.flatMap f) a) := by
  induction l generalizing a with
  | zero => exact h
  | succ l ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons,
      run_append]
    exact ih (step l a h)

/-- The network sorts. -/
theorem monotoneOn_pratt (n : ℕ) (a : ℕ → α) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    run (pratt n) a i ≤ run (pratt n) a j := by
  have big {p q} (a : ℕ → α) (h : Nat.log 2 n + 1 ≤ p ∨ Nat.log 2 n + 1 ≤ q) : Ordered n (2 ^ p * 3 ^ q) a :=
    fun i hi => by
    have h1 := Nat.lt_pow_succ_log_self one_lt_two n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (p + q) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 2 ^ (p + q) ≤ 2 ^ p * 3 ^ q := pow_add 2 p q ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) q)
    omega
  have key : Ordered n 1 (run (pratt n) a) := by
    refine run_rev (P := fun q a => ∀ p, Ordered n (2 ^ p * 3 ^ q) a) (fun q a h p => ?_)
      (fun p => big a (.inr le_rfl)) 0
    refine (run_rev (P := fun p a => (∀ p', Ordered n (2 ^ p' * 3 ^ (q + 1)) a) ∧
      ∀ p' ≥ p, Ordered n (2 ^ p' * 3 ^ q) a)
      (fun p a ⟨h1, h2⟩ => ?_) ⟨h, fun p' hp => big a (.inl hp)⟩).2 p p.zero_le
    obtain ⟨h3, h4⟩ := ordered_pass (h := 2 ^ p * 3 ^ q) (Nat.mul_pos (Nat.pow_pos two_pos) (Nat.pow_pos three_pos))
      (by convert h2 (p + 1) le_rfl using 1; ring) (by convert h1 p using 1; ring)
    exact ⟨fun p' => h4 _ (h1 p'), fun p' hp => hp.eq_or_lt.elim (· ▸ h3) fun hp => h4 _ (h2 p' hp)⟩
  induction hij with
  | refl => rfl
  | step _ ih => exact (ih (by omega)).trans (key _ hj)

theorem lt_of_mem_pratt {p : ℕ × ℕ} (hp : p ∈ pratt n) : p.1 < p.2 ∧ p.2 < n := by
  simp only [pratt, pass, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨q, -, r, -, i, hi, rfl⟩ := hp
  have := Nat.mul_pos (Nat.pow_pos (n := r) two_pos) (Nat.pow_pos (n := q) three_pos)
  omega

/-! ## Places with entries -/

section
variable {β : Type} [Enc β] {N : List (ℕ × ℕ)} {x : ℕ → List β}

private theorem cellKey_foldl : (fun k => cellKey (N.foldl exchange x k)) = run N fun k => cellKey (x k) := by
  induction N generalizing x with
  | nil => rfl
  | cons p N ih =>
    refine ih.trans (congrArg (run N) (funext fun k => ?_))
    simp only [exchange, compare, Function.update_apply, min_def, max_def]
    split_ifs <;> simp_all [Equiv.swap_apply_of_ne_of_ne]

/-- The network permutes the contents of its places. -/
theorem exists_perm_pratt (n : ℕ) (x : ℕ → List β) :
    ∃ σ : Equiv.Perm ℕ, (∀ k, σ k < n ↔ k < n) ∧ (pratt n).foldl exchange x = x ∘ σ := by
  have hN p (hp : p ∈ pratt n) : p.1 < n ∧ p.2 < n := have ⟨lt, inside⟩ := lt_of_mem_pratt hp; ⟨lt.trans inside, inside⟩
  generalize pratt n = N at hN
  induction N generalizing x with
  | nil => exact ⟨1, fun _ => .rfl, rfl⟩
  | cons p N ih =>
    obtain ⟨σ, inside, e⟩ := ih (exchange x p) fun q hq => hN q (.tail _ hq)
    obtain ⟨first, second⟩ := hN p (.head _)
    rw [List.foldl_cons, e, exchange]
    split_ifs
    · exact ⟨σ, inside, rfl⟩
    · refine ⟨.swap p.1 p.2 * σ, fun k => ?_, rfl⟩
      rw [← inside k, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs with atFirst atSecond
      exacts [by simp [atFirst, first, second], by simp [atSecond, first, second], .rfl]

theorem mem_flatMap_pratt {y} :
    y ∈ (List.range n).flatMap ((pratt n).foldl exchange x) ↔ y ∈ (List.range n).flatMap x := by
  obtain ⟨σ, inside, e⟩ := exists_perm_pratt n x
  simp only [e, List.mem_flatMap, List.mem_range]
  exact σ.exists_congr fun k => and_congr_left' (inside k).symm

end

variable {β : Type} {x : ℕ → List β} {l : List β} {y : β}

/-- Each of `n` places has at most one entry; there is nothing beyond them. -/
structure IsRow (n : ℕ) (x : ℕ → List β) : Prop where
  one : ∀ k, (x k).length ≤ 1
  beyond : ∀ k, n ≤ k → x k = []

theorem IsRow.length_le (h : IsRow n x) : ((List.range n).flatMap x).length ≤ n := by
  rw [List.length_flatMap]
  simpa using List.sum_le_length_nsmul ((List.range n).map fun k => (x k).length) 1
    (List.forall_mem_map.2 fun k _ => h.one k)

private theorem IsRow.eq_singleton (h : IsRow n x) {k} (hy : y ∈ x k) : x k = [y] := by
  match x k, hy, h.one k with
  | [_], hy, _ => simpa [eq_comm] using hy

private theorem inRow_eq (k : ℕ) :
    inRow n l k = if k < n - l.length then [] else (l.take n)[k - (n - l.length)]?.toList := by
  rw [inRow, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split_ifs with empty
  · simp [empty]
  · rw [List.getElem?_map]
    cases (l.take n)[k - (n - l.length)]? <;> rfl

theorem mem_of_inRow {k} (h : y ∈ inRow n l k) : y ∈ l := by
  rw [inRow_eq] at h
  split_ifs at h
  · exact nomatch h
  · exact List.mem_of_mem_take (List.mem_of_getElem? (Option.mem_toList.1 h))

theorem isRow_inRow : IsRow n (inRow n l) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩ <;> rw [inRow_eq] <;> split_ifs
  exacts [Nat.zero_le _, Option.length_toList_le .., rfl, by rw [List.getElem?_eq_none (by grind)]; rfl]

theorem map_inRow (short : l.length ≤ n) :
    (List.range n).map (inRow n l) = List.replicate (n - l.length) [] ++ l.map ([·]) :=
  List.ext_getElem (by simp [short]) fun _ _ inside => by
    simp [inRow, List.take_of_length_le short, List.getElem?_eq_getElem inside]

/-- The list is read off its places. -/
theorem flatMap_inRow (short : l.length ≤ n) : (List.range n).flatMap (inRow n l) = l := by
  rw [List.flatMap_def, map_inRow short]
  simp [← List.flatMap_def]

private theorem eq_replicate_append : ∀ {L : List (List β)}, (∀ a ∈ L, a.length ≤ 1) →
    L.Pairwise (fun a b => b = [] → a = []) →
    L.flatten.length ≤ L.length ∧ L = List.replicate (L.length - L.flatten.length) [] ++ L.flatten.map ([·])
  | [], _, _ => ⟨le_rfl, rfl⟩
  | a :: L, one, order => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 one
    obtain ⟨ahead, order⟩ := List.pairwise_cons.1 order
    obtain ⟨le, eq⟩ := eq_replicate_append rest order
    match a, first with
    | [], _ => exact ⟨le.trans (Nat.le_succ _), by rw [List.length_cons, List.flatten_cons, List.nil_append,
        Nat.succ_sub le, List.replicate_succ, List.cons_append, ← eq]⟩
    | [y], _ =>
      have full : L.length - L.flatten.length = 0 := by_contra fun ne =>
        nomatch ahead [] (eq ▸ List.mem_append_left _ (List.mem_replicate.2 ⟨ne, rfl⟩)) rfl
      rw [full] at eq
      exact ⟨Nat.succ_le_succ le, (congrArg _ eq).trans (by rw [List.flatten_cons, List.length_cons,
        List.singleton_append, List.length_cons, Nat.succ_sub_succ, full]; rfl)⟩

/-- A row whose empty places come first is determined by its entries. -/
private theorem IsRow.inRow_flatMap (h : IsRow n x) (order : ∀ k k', k ≤ k' → k' < n → x k' = [] → x k = []) :
    inRow n ((List.range n).flatMap x) = x := by
  have eq := (eq_replicate_append (L := (List.range n).map x) (List.forall_mem_map.2 fun k _ => h.one k)
    (List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun _ hk' lt =>
      order _ _ lt.le (List.mem_range.1 hk')))).2
  funext k
  rw [List.length_map, List.length_range, ← List.flatMap_def] at eq
  rw [inRow, List.take_of_length_le h.length_le, ← eq]
  rcases lt_or_ge k n with inside | outside
  · simp [inside]
  · simp [outside, h.beyond k outside]

section
variable {c w : ℕ} {v : Fin c → List β}

theorem mem_of_places {k} (h : y ∈ places w v k) : ∃ inside : k / w < c, y ∈ v ⟨_, inside⟩ := by
  have member := mem_of_inRow h
  rcases lt_or_ge (k / w) c with inside | outside
  · exact ⟨inside, by simpa [inside] using member⟩
  · simp [outside] at member

theorem isRow_places : IsRow (c * w) (places w v) := by
  refine ⟨fun k => isRow_inRow.one _, fun k hk => List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_⟩
  rcases w.eq_zero_or_pos with rfl | pos
  · simp [places, isRow_inRow.beyond] at hy
  · exact hk.not_gt ((Nat.div_lt_iff_lt_mul pos).1 (mem_of_places hy).1)

theorem exists_places (short : ∀ l, (v l).length ≤ w) {i} (h : y ∈ v i) :
    ∃ k < c * w, k / w = i ∧ y ∈ places w v k := by
  obtain ⟨r, hr, member⟩ := List.mem_flatMap.1 ((flatMap_inRow (short i)).symm ▸ h)
  have lt := List.mem_range.1 hr
  have block : (w * i + r) / w = i := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, add_zero]
  exact ⟨w * i + r, by nlinarith [i.2], block, by simpa [places, block, Nat.mod_eq_of_lt lt] using member⟩

end

theorem IsRow.visit {γ : Type} (h : IsRow n x) {f : ℕ → List β → List γ} (short : ∀ k l, (f k l).length ≤ l.length) :
    IsRow n fun k => if k < n then f k (x k) else [] := by
  refine ⟨fun k => ?_, fun k hk => ite_eq_right hk.not_gt⟩
  split_ifs
  exacts [(short ..).trans (h.one k), Nat.zero_le _]

variable [Enc β]

theorem IsRow.pratt (h : IsRow n x) : IsRow n ((pratt n).foldl exchange x) :=
  have ⟨_, inside, e⟩ := exists_perm_pratt n x
  e ▸ ⟨fun _ => h.one _, fun k hk => h.beyond _ (not_lt.1 (mt (inside k).1 hk.not_gt))⟩

private theorem cellKey_pratt_le {k k' : ℕ} (le : k ≤ k') (lt : k' < n) :
    cellKey ((pratt n).foldl exchange x k) ≤ cellKey ((pratt n).foldl exchange x k') := by
  simpa only [← cellKey_foldl] using monotoneOn_pratt n (fun k => cellKey (x k)) le lt

private theorem cellKey_ne_nil (y : β) : cellKey [y] ≠ [] := by
  cases e : enc y <;> simp [cellKey, bitsOf, e, BinaryTree.prefixCode]

/-! ## Removal of repetitions -/

/-- The places after the comparisons of neighbors. -/
theorem foldl_clear (t k : ℕ) :
    (pass 1 t).foldl clear x k = if k < t ∧ cellKey (x k) = cellKey (x (k + 1)) then [] else x k := by
  induction t generalizing k with
  | zero => simp [pass]
  | succ t ih =>
    rw [pass, List.range_succ, List.map_append, List.foldl_append, ← pass]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, clear, ih, lt_irrefl, false_and, ite_false,
      show ¬t + 1 < t by omega]
    split_ifs <;> simp only [Function.update_apply, ih] <;> grind

theorem IsRow.clear (h : IsRow n x) (t : ℕ) : IsRow n ((pass 1 t).foldl clear x) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩ <;> rw [foldl_clear] <;> split_ifs
  exacts [Nat.zero_le _, h.one k, rfl, h.beyond k hk]

/-- The row after the two networks and the comparisons of neighbors between them. -/
abbrev tidied (n : ℕ) (x : ℕ → List β) : ℕ → List β :=
  (pratt n).foldl exchange ((pass 1 (n - 1)).foldl clear ((pratt n).foldl exchange x))

theorem IsRow.tidied (h : IsRow n x) : IsRow n (tidied n x) := (h.pratt.clear _).pratt

/-- The empty places come first. -/
theorem IsRow.inRow_tidied (h : IsRow n x) :
    inRow n ((List.range n).flatMap (Network.tidied n x)) = Network.tidied n x := by
  refine h.tidied.inRow_flatMap fun k k' le lt empty => List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
  have order : cellKey (Network.tidied n x k) ≤ cellKey (Network.tidied n x k') := cellKey_pratt_le le lt
  rw [empty, h.tidied.eq_singleton hy] at order
  exact cellKey_ne_nil y (List.le_nil.1 (not_lt.2 order))

/-- In a sorted row the other places with this entry are emptied. -/
private theorem eq_of_mem_clear (h : IsRow n x) (order : ∀ k k', k ≤ k' → k' < n → cellKey (x k) ≤ cellKey (x k'))
    {k k'} (hy : y ∈ (pass 1 (n - 1)).foldl clear x k)
    (hy' : y ∈ (pass 1 (n - 1)).foldl clear x k') : k = k' := by
  wlog le : k ≤ k' generalizing k k'
  · exact (this hy' hy (not_le.1 le).le).symm
  rw [foldl_clear] at hy hy'
  have kept : ¬(k < n - 1 ∧ cellKey (x k) = cellKey (x (k + 1))) := fun same => by simp [same] at hy
  replace hy : y ∈ x k := by grind
  replace hy' : y ∈ x k' := by grind
  have inside : k' < n := not_le.1 fun beyond => nomatch h.beyond k' beyond ▸ hy'
  refine le.eq_or_lt.resolve_right fun lt => kept ⟨by omega, le_antisymm (order _ _ k.le_succ (by omega)) ?_⟩
  exact (order _ _ lt inside).trans_eq (by rw [h.eq_singleton hy, h.eq_singleton hy'])

variable [Enc.Injective β]

private theorem IsRow.eq_of_cellKey (h : IsRow n x) {k k'} (hy : y ∈ x k) (same : cellKey (x k) = cellKey (x k')) :
    y ∈ x k' := by
  rw [h.eq_singleton hy] at same
  match x k', h.one k', same with
  | [], _, same => exact absurd same (cellKey_ne_nil y)
  | [y'], _, same =>
    simpa [cellKey, bitsOf, BinaryTree.injective_prefixCode.eq_iff, Enc.Injective.inj.eq_iff] using same

/-- The last place with an entry keeps it. -/
private theorem mem_flatMap_clear (h : IsRow n x) :
    y ∈ (List.range n).flatMap ((pass 1 (n - 1)).foldl clear x) ↔ y ∈ (List.range n).flatMap x := by
  simp only [List.mem_flatMap, List.mem_range, foldl_clear]
  refine ⟨fun ⟨k, hk, member⟩ => ⟨k, hk, by grind⟩, fun ⟨k, hk, member⟩ => ?_⟩
  induction d : n - k generalizing k with
  | zero => omega
  | succ d ih =>
    by_cases same : k < n - 1 ∧ cellKey (x k) = cellKey (x (k + 1))
    exacts [ih (k + 1) (by omega) (h.eq_of_cellKey member same.2) (by omega), ⟨k, hk, by rwa [ite_eq_right same]⟩]

/-- Step 2 of Proposition 27.1: the network and the removal of repetitions yield the sorted list. -/
theorem IsRow.flatMap_tidied [DecidableEq β] (h : IsRow n x) :
    (List.range n).flatMap (Network.tidied n x) = Ball.tidy ((List.range n).flatMap x) := by
  have row := h.tidied
  have single k : (Network.tidied n x k).Pairwise fun _ _ => False := by
    match Network.tidied n x k, row.one k with
    | [], _ | [_], _ => simp
  obtain ⟨σ, -, e⟩ := exists_perm_pratt n ((pass 1 (n - 1)).foldl Network.clear ((Network.pratt n).foldl exchange x))
  refine Ball.Sorted.eq_of_mem_iff ⟨List.pairwise_flatMap.2 ⟨fun k _ => (single k).imp nofun, ?_⟩,
    List.pairwise_flatMap.2 ⟨fun k _ => (single k).imp nofun, ?_⟩⟩ (Ball.sorted_tidy _) fun y => ?_
  · refine List.pairwise_lt_range.imp fun lt y hy _ hy' same => lt.ne (σ.injective ?_)
    rw [Network.tidied, e] at hy hy'
    exact eq_of_mem_clear h.pratt (fun _ _ => cellKey_pratt_le) hy (same ▸ hy')
  · refine List.pairwise_lt_range.imp_of_mem fun _ hk' lt y hy y' hy' => ?_
    have order : cellKey (Network.tidied n x _) ≤ cellKey (Network.tidied n x _) :=
      cellKey_pratt_le lt.le (List.mem_range.1 hk')
    rw [row.eq_singleton hy, row.eq_singleton hy'] at order
    simpa [cellKey, bitsOf] using order
  · rw [Ball.mem_tidy, mem_flatMap_pratt, mem_flatMap_clear h.pratt, mem_flatMap_pratt]

omit [Enc.Injective β]

/-! ## The circuits -/

variable {T : Type} {D : Work T β}

omit [Enc β] in
private theorem foldl_work {ι : Type} {step : Work T β → ι → Work T β} {f : (ℕ → List β) → ι → ℕ → List β} (N : List ι)
    (h : ∀ D p, (step D p).circuit.mat = D.circuit.mat ∧ (step D p).row = fun t => f (D.row t) p) :
    (N.foldl step D).circuit.mat = D.circuit.mat ∧ (N.foldl step D).row = fun t => N.foldl f (D.row t) := by
  induction N generalizing D with
  | nil => exact ⟨rfl, rfl⟩
  | cons p N ih => exact ⟨ih.1.trans (h ..).1, ih.2.trans (by rw [(h ..).2]; rfl)⟩

private theorem sweep_spec {f N} :
    (sweep f N D).circuit.mat = D.circuit.mat ∧ (sweep f N D).row = fun t => N.foldl f (D.row t) :=
  foldl_work N fun _ _ => ⟨by simp only [Staged.mat_seq_holds], rfl⟩

theorem row_sweep {f N} : (sweep f N D).row = fun t => N.foldl f (D.row t) := sweep_spec.2

theorem mat_visit {γ : Type} {D : Work T γ} {f : ℕ → List γ → List β} :
    (visit f n D).circuit.mat = D.circuit.mat := by
  rw [visit]
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, List.foldl_append, List.foldl, Staged.mat_seq_holds, ih]

theorem row_sorting : (sorting n D).row = fun t => tidied n (D.row t) := by simp only [sorting, row_sweep]

theorem mat_sorting : (sorting n D).circuit.mat = D.circuit.mat := by simp only [sorting, sweep_spec.1]

section
variable {γ : Type} [Enc γ] {R : Trial (ℕ → List γ)} {work : Work R.T γ → Work R.T β}
  {f : (ℕ → List γ) → ℕ → List β} (same : (work ⟨.map id, R.out⟩).circuit.mat = (Staged.map id).mat)
  (row : (work ⟨.map id, R.out⟩).row = fun t => tidied n (f (R.out t))) (fits : ∀ x, R.Occurs x → IsRow n (f x))
include same row

/-- The operations change nothing but the output. -/
private theorem listing_eq : (listing n R work).amp = R.amp ∧
    (listing n R work).out = fun t => (List.range n).flatMap (tidied n (f (R.out t))) :=
  ⟨funext fun t => congrFun₂ (Staged.mat_seq_undone _ same) t (),
    funext fun t => congrArg (List.range n).flatMap (congrFun row t)⟩

include fits

theorem hasLaw_listing [Enc.Injective β] [DecidableEq β] {μ} (h : R.HasLaw μ) :
    (listing n R work).HasLaw (μ.map fun x => Ball.tidy ((List.range n).flatMap (f x))) := by
  rw [← PMF.map_congr_support fun x hx => (fits x (h.mem_support.1 hx)).flatMap_tidied]
  intro y
  rw [(listing_eq same row).1, (listing_eq same row).2]
  exact h.map _ y

theorem length_of_listing (h : (listing n R work).Occurs l) : l.length ≤ n := by
  obtain ⟨t, occurs, rfl⟩ := h
  rw [(listing_eq same row).1] at occurs
  rw [(listing_eq same row).2]
  exact (fits _ ⟨t, occurs, rfl⟩).tidied.length_le

end

omit [Enc β] in
theorem isRow_of_places {c w : ℕ} {R : Trial (Fin c → List β)} (h : (R.map (places w)).Occurs x) : IsRow (c * w) x :=
  have ⟨_, _, e⟩ := Trial.occurs_map.1 h
  e ▸ isRow_places

end QL.Network
