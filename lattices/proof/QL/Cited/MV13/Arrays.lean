/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MV13.Fast
public import QL.Text.Alg.Memory.Keeper.Sim
public import QL.Text.Alg.Memory.Array.Queue
import Mathlib.Data.List.ReduceOption
public import QL.Text.Alg.Memory.Array.Passes
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Comb.List.Basic
public import QL.Run.Memory.Stored.Array
public import QL.Text.Alg.Loops.Counter
import QL.Poly.Tactic.Reuse.Keep
import QL.Comb.List.Split

/-! # Algorithm 4 of Micciancio and Voulgaris on arrays and a priority queue

The array `T` of VRelevant lies in the cells below `2ⁿ`, the array `A` of VEnum in the cells from `2ⁿ` on. The queue
holds the indices of its vectors, with their norms as keys. A claim is a read whose answer is not
used. -/

public section

namespace QL.MV13

open Voronoi Matrix Keeper Pointwise
open Alg (step op each collect forEach)

/-- Accesses to the cells, operations on the queue, claims. -/
abbrev Ops (n : ℕ) : Interface := (arrSig (Option (Fin n → ℤ)) ⊞ queueSig ℚ) ⊞ checkSig

/-- The cells and the queue. -/
abbrev Memory (n : ℕ) : Type := (Arr (Option (Fin n → ℤ)) × Finset (ℚ ×ₗ ℕ)) × Unit

/-! ## The texts -/

section

variable {S : Interface} {n : ℕ}

/-- The entry in the cell `j`. -/
@[expose] def cell (j : ℕ) : Alg (S ⊞ Ops n) (Option (Fin n → ℤ)) :=
  (op (D := Ops n) (.inl (.inl (.get j)))).bind fun o => .pure o.join

/-- The cell `j` gets the entry `a`. -/
@[expose] def put (j : ℕ) (a : Option (Fin n → ℤ)) : Alg (S ⊞ Ops n) Unit := op (D := Ops n) (.inl (.inl (.set j a)))

/-- The claim that `p` holds. -/
@[expose] def claim (p : Prop) : Alg (S ⊞ Ops n) Unit := op (D := Ops n) (.inr p)

/-- The `m` cells from `base` on get the entry `∞`. -/
@[expose] def clear (base m : ℕ) : Alg (S ⊞ Ops n) Unit := each m fun j => put (base + j) none

/-- The entries of the `m` cells from `base` on. -/
@[expose] def readTable (base m : ℕ) : Alg (S ⊞ Ops n) (Table n) := collect m fun j => cell (base + j)

variable (ok : (Fin n → ℤ) → Prop) (okK : ℚ → Prop) (Q : Matrix (Fin n) (Fin n) ℚ)

/-- `Q ← Q \ {A[y mod 2Λ]} ∪ {y}; A[y mod 2Λ] ← y` -/
@[expose] def enter (k : ℕ) (y : Fin n → ℤ) : Alg (S ⊞ Ops n) Unit := do
  claim (ok y ∧ okK (quadZ Q y))
  op (D := Ops n) (.inl (.inr (.push (slot k y) (quadZ Q y))))
  put (2 ^ n + slot k y) (some y)

/-- `relaxBody` -/
@[expose] def relaxAt (k : ℕ) (u y : Fin n → ℤ) : Alg (S ⊞ Ops n) Unit := do
  let a ← cell (2 ^ n + slot k y)
  let test ← step [1313, 4, 1, 8] ((y, a), decide (quadZ Q u ≤ quadZ Q y ∧ shorter Q y a))
  if test.2 then enter ok okK Q k y else pure ()

/-- The vector that leaves the queue. -/
@[expose] def popAt : Alg (S ⊞ Ops n) (Option (Fin n → ℤ)) :=
  (op (D := Ops n) (.inl (.inr .pop))).bind fun j : Option ℕ => j.elim (.pure none) fun j => cell (2 ^ n + j)

/-- `enumBody`; the number `c = |A \ Q|` of the proof of Lemma 5.2 is hidden from the program. -/
@[expose] def enumAt (k : ℕ) (V : List (Fin n → ℤ)) (c : Hid ℕ) : Alg (S ⊞ Ops n) (Hid ℕ ⊕ Unit) := do
  let first ← step [1313, 4, 1, 6] (← popAt)
  first.elim (pure (.inr ())) fun u => do
    claim (c.val < 2 ^ k)
    forEach (V.map (u + ·)) () fun y _ => relaxAt ok okK Q k u y
    pure (.inl ⟨c.val + 1⟩)

/-- `vEnum` -/
@[expose] def vEnumAt (k : ℕ) (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg (S ⊞ Ops n) (Table n) := do
  clear (2 ^ n) (2 ^ k)
  let y₀ ← step [1313, 4, 1, 3] (← (cvpp Q V t).inl)
  enter ok okK Q k y₀
  Alg.loop (enumAt ok okK Q k V) ⟨0⟩
  readTable (2 ^ n) (2 ^ k)

/-- `improveBody` -/
@[expose] def improveAt (k : ℕ) (t : Fin n → ℤ) : Alg (S ⊞ Ops n) Unit := do
  let a ← cell (slot k t)
  let test ← step [1313, 4, 3, 6] ((t, a), shorter Q t a)
  if test.2 then put (slot k t) (some t) else pure ()

/-- `layerBody`, for at most `h + 1` layers. -/
@[expose] def layerAt (h : ℕ) (k : Fin n) (β : ℚ) (V : List (Fin n → ℤ)) (i : ℕ) :
    Alg (S ⊞ Ops n) (ℕ ⊕ List (Fin n → ℤ)) := do
  let i ← step [1313, 4, 3, 3] i
  let T ← readTable 0 (2 ^ (k.1 + 1))
  if ← step [1313, 4, 3, 4] (T.any fun a => a.all fun a => i ^ 2 * β < quadZ Q a) then
    claim (i ≤ h)
    let A ← vEnumAt ok okK Q k V ((i : ℤ) • unitVec n k)
    forEach A.reduceOption () fun t _ => improveAt Q (k + 1) t
    pure (.inl (i + 1))
  else pure (.inr T.reduceOption)

/-- `vRelevantFast` -/
@[expose]
def vRelevantAt (h : ℕ) (g : Ortho n) (k : Fin n) (V : List (Fin n → ℤ)) : Alg (S ⊞ Ops n) (List (Fin n → ℤ)) := do
  clear 0 (2 ^ (k.1 + 1))
  let U ← Alg.loop (layerAt ok okK Q h k (g.2 k) V) 0
  claim (Classes Q (unitFlag n (k + 1)) U)
  pure U

/-- The structure. -/
abbrev keeper (n : ℕ) : Keeper (Ops n) (Memory n) := (array.add queue).add checker

/-- The conditions on the operations. -/
abbrev allowed : (Ops n).Query → Memory n → Prop :=
  both (both (within (∀ a ∈ ·, ok a) (2 ^ (n + 1))) fun q _ => Queue.Allowed okK n q) passed

/-- The answers, whatever the cells hold. -/
abbrev answers : AllowedAnswers (Ops n) := ((arrAns (∀ a ∈ ·, ok a)).add (Queue.answers n)).add checkAns

/-- The operations that are carried out keep to their bounds. -/
abbrev Inside : (S ⊞ Ops n).Query → Prop :=
  Sum.elim ⊤ (Sum.elim (Sum.elim (·.Within (∀ a ∈ ·, ok a) (2 ^ (n + 1))) (Queue.Allowed okK n)) ⊤)

/-- The vectors that VEnum meets in the layers `i ≤ h` may be stored. -/
@[expose] def Storable (h : ℕ) (k : Fin n) : Prop := ∀ i ≤ h, ∀ y,
  quadZ Q y ≤ (2 ^ k.1 + 2) ^ 2 * (quadZ Q ((i : ℤ) • unitVec n k) + Q.trace) → ok y ∧ okK (quadZ Q y)

end

variable {S : Interface} {ans : AllowedAnswers S} {n h : ℕ} {ok : (Fin n → ℤ) → Prop} {okK : ℚ → Prop}
  {Q : Matrix (Fin n) (Fin n) ℚ} {k : Fin n} {V : List (Fin n → ℤ)} {x : Memory n}

/-! ## They do what the texts on lists do -/

section Memory

variable {j base m c : ℕ} {a : Option (Fin n → ℤ)} {A T : Table n} {s : Table n × Finset (Fin n → ℤ)}
  {t u y : Fin n → ℤ} {r : ℚ}

local notation "Runs" => Keeper.Runs (S := S) (keeper n) (allowed ok okK)
local notation "Sim" => Keeper.Sim (S := S) (keeper n) (allowed ok okK) ans

private theorem has_set {α : Type} {M : Arr α} {l : List α} {a : α} (has : M.Has base l) (lt : j < l.length) :
    Arr.Has (Function.update M (base + j) (some a)) base (l.set j a) := by
  rw [← has.put_eq, Arr.update_put lt]
  exact Arr.has_put

private theorem has_update {α : Type} {M : Arr α} {l : List α} {o : Option α} (has : M.Has base l)
    (apart : base + l.length ≤ j) : Arr.Has (Function.update M j o) base l :=
  fun i hi => (Function.update_of_ne (a := base + i) (by omega) ..).trans (has i hi)

private theorem runs_cell (has : x.1.1.Has base A) (lt : j < A.length) (room : base + A.length ≤ 2 ^ (n + 1)) :
    Runs (cell (base + j)) x (A.getD j none) x 1 := by
  have value : (x.1.1 (base + j)).join = A.getD j none := by simp [has j lt, lt]
  exact value ▸ (Keeper.Runs.ask (δ := keeper n) (q := .inl (.inl (.get _))) (n := 0) (by change _ < _; omega)).map

private theorem runs_put (lt : j < 2 ^ (n + 1)) (ha : ∀ y ∈ a, ok y) :
    Runs (put j a) x () ((Function.update x.1.1 j (some a), x.1.2), ()) 1 :=
  .ask (δ := keeper n) (q := .inl (.inl (.set j a))) (n := 0) ⟨lt, ha⟩

private theorem runs_clear (room : base + m ≤ 2 ^ (n + 1)) :
    Runs (clear base m) x () ((x.1.1.put base (.replicate m none), x.1.2), ()) (m * 2 + 1) := by
  have run := Keeper.Runs.each (S := S) (δ := keeper n) (pre := allowed ok okK) (n := m) (k := 1)
    (f := fun j => put (base + j) none) (fun j => ((x.1.1.put base (.replicate j none), x.1.2), ())) fun j lt => by
      simpa [List.replicate_succ', Arr.put_concat] using runs_put (by omega) nofun
  simpa [clear] using run

private theorem runs_readTable (has : x.1.1.Has base A) (room : base + A.length ≤ 2 ^ (n + 1)) :
    Runs (readTable base A.length) x A x (A.length * 2 + 1) := by
  simpa only [List.map_getD_range_length, readTable] using
    Keeper.Runs.collect fun j lt => runs_cell (S := S) (ok := ok) (okK := okK) has lt room

private theorem runs_pop {o : Option ℕ} {rest} (e : queue .pop x.1.2 = (o, rest)) :
    Runs (op (D := Ops n) (.inl (.inr .pop))) x o ((x.1.1, rest), ()) 1 := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  exact .ask (δ := keeper n) (q := .inl (.inr .pop)) (n := 0) trivial

private theorem sim_claim {p : Prop} {α β : Type} {t : Alg (S ⊞ Ops n) α} {u : Alg S β} {P} (holds : p)
    (h : Sim t x u P) : Sim ((claim p).bind fun _ => t) x u P := .op (δ := keeper n) (q := .inr p) holds h

private theorem unmarked_cell : (cell j : Alg (S ⊞ Ops n) _).Unmarked := ⟨trivial, fun _ => trivial⟩

private theorem unmarked_clear : (clear base m : Alg (S ⊞ Ops n) _).Unmarked := by
  rintro ⟨_ | _, _⟩
  exacts [trivial, ⟨trivial, fun _ => trivial⟩]

private theorem unmarked_readTable : (readTable base m : Alg (S ⊞ Ops n) _).Unmarked := fun p => by
  beta_reduce
  split
  exacts [⟨unmarked_cell, fun _ => trivial⟩, trivial]

private theorem unmarked_enter {k : ℕ} : (enter ok okK Q k y : Alg (S ⊞ Ops n) _).Unmarked :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩

private theorem unmarked_popAt : (popAt : Alg (S ⊞ Ops n) _).Unmarked :=
  ⟨trivial, fun | none => trivial | some _ => unmarked_cell⟩

/-- The norm and the index, under which a vector stands in the queue. -/
private def key (Q : Matrix (Fin n) (Fin n) ℚ) (k : Fin n) (y : Fin n → ℤ) : ℚ ×ₗ ℕ := toLex (quadZ Q y, slot k y)

variable (Q k) in
/-- The memory holds the array `T` of VRelevant, and the array and the queue `s` of VEnum. -/
private structure Shows (T : Table n) (s : Table n × Finset (Fin n → ℤ)) (x : Memory n) : Prop where
  outer : x.1.1.Has 0 T
  inner : x.1.1.Has (2 ^ n) s.1
  queue : x.1.2 = s.2.image (key Q k)

/-- Between two calls of VEnum the memory holds the array `T` and the empty queue. -/
private structure Idle (T : Table n) (x : Memory n) : Prop where
  outer : x.1.1.Has 0 T
  empty : x.1.2 = ∅

private theorem two_pow_le : 2 ^ k.1 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos k.2.le

private theorem room_inner (filed : A.length = 2 ^ k.1) : 2 ^ n + A.length ≤ 2 ^ (n + 1) := by
  have := two_pow_le (k := k)
  omega

/-- The members of the queue with another index than `j`. -/
private theorem filter_image_key (H : Queued Q k t r s) :
    (s.2.image (key Q k)).filter (fun e => (ofLex e).2 ≠ j) = (s.2 \ (s.1.getD j none).toFinset).image (key Q k) := by
  rw [Finset.filter_image]
  congr 1
  ext b
  rw [Finset.mem_filter, Finset.mem_sdiff, Option.mem_toFinset]
  refine and_congr_right fun hb => not_congr ⟨?_, fun e => (H.filed.entry j b e).1⟩
  rintro rfl
  exact H.filed.mem_iff.1 (H.queued b hb)

private theorem runs_enter (H : Queued Q k t r s) (shows : Shows Q k T s x) (short : T.length ≤ 2 ^ n)
    (fits : ok y ∧ okK (quadZ Q y)) : ∃ x', Runs (enter ok okK Q k y) x () x' 3 ∧
      Shows Q k T (s.1.set (slot k y) (some y), insert y (s.2 \ (s.1.at k y).toFinset)) x' := by
  have index : slot k y < 2 ^ n := slot_lt.trans_le two_pow_le
  refine ⟨_, .bind (n := 1) (m := 1 + 1) (.ask (δ := keeper n) (q := .inr _) (n := 0) fits)
    (.bind (.ask (δ := keeper n) (q := .inl (.inr (.push ..))) (n := 0) ⟨index, fits.2⟩)
      (runs_put (by omega) (by rintro _ ⟨⟩; exact fits.1))),
    has_update shows.outer (by omega), has_set shows.inner (H.filed.length ▸ slot_lt), ?_⟩
  change insert _ (Finset.filter _ x.1.2) = _
  rw [shows.queue, filter_image_key H, Finset.image_insert]
  rfl

private theorem sim_relaxAt (H : Queued Q k t r s) (shows : Shows Q k T s x) (short : T.length ≤ 2 ^ n)
    (fits : ok y ∧ okK (quadZ Q y)) : Sim (relaxAt ok okK Q k u y) x (relaxBody Q k u y s)
      fun _ x' s' => s' = relax Q k u s y ∧ Shows Q k T s' x' := by
  refine .run (runs_cell shows.inner (H.filed.length ▸ slot_lt) (room_inner H.filed.length)) unmarked_cell (.step ?_)
  simp only [decide_eq_true_eq, relax, Table.at]
  split_ifs with fires <;> simp only [fires]
  · obtain ⟨_, run, next⟩ := runs_enter (S := S) H shows short fits
    exact .of_runs run unmarked_enter ⟨rfl, next⟩
  · exact .pure ⟨rfl, shows⟩

/-- In a list sorted by `g`, the first member that makes `f` least makes `(f, g)` least. -/
private theorem toLex_le_of_argmin {α : Type} {f : α → ℚ} {g : α → ℕ} {l : List α} {u : α}
    (sorted : l.Pairwise (g · < g ·)) (first : l.argmin f = some u) : ∀ b ∈ l, toLex (f u, g u) ≤ toLex (f b, g b) := by
  induction l generalizing u with
  | nil => nofun
  | cons z l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.1 sorted
    simp only [Prod.Lex.toLex_le_toLex] at ih ⊢
    rw [List.argmin_cons] at first
    cases least : l.argmin f with
    | none => simp_all
    | some w =>
      have := ih tail least
      simp only [least] at first
      grind

private theorem Filed.sorted {k : ℕ} (filed : Filed k t A) : A.reduceOption.Pairwise (slot k · < slot k ·) := by
  refine List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj lt a ha b hb => ?_)
  rwa [(filed.entry i a (by simpa [hi] using ha)).1, (filed.entry j b (by simpa [hj] using hb)).1]

private theorem runs_popAt (H : Queued Q k t r s) (shows : Shows Q k T s x) :
    ∃ x', Runs popAt x (dequeue Q s) x' 2 ∧
      (dequeue Q s).elim (Idle T x' ∧ x'.1.1.Has (2 ^ n) s.1) fun u => Shows Q k T (s.1, s.2.erase u) x' := by
  have waiting {b} (hb : b ∈ s.2) : b ∈ s.1.reduceOption.filter (· ∈ s.2) := by simp [H.queued b hb, hb]
  cases first : dequeue Q s with
  | none =>
    have empty : x.1.2 = ∅ := by
      rw [shows.queue, Finset.image_eq_empty]
      exact Finset.eq_empty_of_forall_notMem fun b hb => by simpa [List.argmin_eq_none.1 first] using waiting hb
    exact ⟨_, (runs_pop (o := none) (rest := ∅) (by simp [queue, empty])).bind (m := 1) .pure, ⟨shows.outer, rfl⟩,
      shows.inner⟩
  | some u =>
    obtain ⟨stored, mem⟩ : u ∈ s.1.reduceOption ∧ u ∈ s.2 := by simpa using List.argmin_mem first
    have entry : s.1.getD (slot k u) none = some u := H.filed.mem_iff.1 stored
    have some : x.1.2.Nonempty := shows.queue ▸ ⟨_, Finset.mem_image_of_mem _ mem⟩
    have least : x.1.2.min' some = key Q k u := by
      refine le_antisymm (Finset.min'_le _ _ (shows.queue ▸ Finset.mem_image_of_mem _ mem)) (Finset.le_min' _ _ _ ?_)
      rw [shows.queue]
      exact Finset.forall_mem_image.2 fun b hb => toLex_le_of_argmin (H.filed.sorted.filter _) first b (waiting hb)
    have pop : queue .pop x.1.2 = (.some (slot k u), x.1.2.filter fun e => (ofLex e).2 ≠ slot k u) := by
      simp only [queue, some, least, dite_true, key, ofLex_toLex]
    refine ⟨((x.1.1, x.1.2.filter fun e => (ofLex e).2 ≠ slot k u), ()), (runs_pop pop).bind (m := 1) ?_, shows.outer,
      shows.inner, ?_⟩
    · exact entry ▸ runs_cell (x := ((x.1.1, _), ())) shows.inner (H.filed.length ▸ slot_lt) (room_inner H.filed.length)
    change Finset.filter _ x.1.2 = _
    rw [shows.queue, filter_image_key H, entry, Option.toFinset_some, Finset.sdiff_singleton_eq_erase]

section
variable (hQ : Q.PosDef) (hV : Cell Q (unitFlag n k) V) (short : T.length ≤ 2 ^ n)
  (fits : ∀ y, quadZ Q y ≤ (2 ^ k.1 + 2) ^ 2 * (quadZ Q t + Q.trace) → ok y ∧ okK (quadZ Q y))
include hQ hV short fits

private theorem sim_enumAt {y₀} (H : Enumerating Q k V t (quadZ Q t + Q.trace) y₀ s) (shows : Shows Q k T s x) :
    Sim (enumAt ok okK Q k V ⟨(settled s).card⟩) x (enumBody Q k V s) fun r x' r' => Sum.LiftRel
      (fun c s' => c = ⟨(settled s).card + 1⟩ ∧ Shows Q k T s' x') (fun _ A => Idle T x' ∧ x'.1.1.Has (2 ^ n) A) r
        r' := by
  obtain ⟨x', run, next⟩ := runs_popAt (S := S) (ok := ok) (okK := okK) (H.toQueued hQ) shows
  refine .run run unmarked_popAt (.step ?_)
  cases first : dequeue Q s with
  | none => exact .pure (.inr (by simpa only [first, Option.elim] using next))
  | some u =>
    obtain ⟨start, offers⟩ := H.offers hQ (hV.mem_short hQ t) first
    obtain ⟨later, more⟩ := H.round hQ (hV.mem_short hQ t) first rfl
    refine sim_claim (Nat.lt_of_succ_le (more.ge.trans later.card_le)) (.map (.forEach
      (fun _ _ x s' => Queued Q k t _ s' ∧ Shows Q k T s' x) ?_ ⟨start, by simpa only [first, Option.elim] using next⟩)
      fun _ _ _ _ last => .inl ⟨rfl, last.2⟩)
    rintro done y rest _ x s' e ⟨queued, shows'⟩
    obtain ⟨coset, small⟩ := offers y (by simp [e])
    refine (sim_relaxAt queued shows' short (fits y small)).mono ?_
    rintro _ _ _ - ⟨rfl, shows''⟩
    exact ⟨queued.relax coset small, shows''⟩

private theorem sim_vEnumAt (idle : Idle T x) :
    Sim (vEnumAt ok okK Q k V t) x (vEnum Q k V t) fun A x' A' => A = A' ∧ Idle T x' := by
  refine .run (runs_clear (by simpa using room_inner (A := .replicate _ none) List.length_replicate)) unmarked_clear
    (.inl_bind fun y₀ o => .step ?_)
  have start := cvpp_sure hQ hV.covers t y₀ o
  have radius := add_nonneg (quadZ_nonneg hQ t) hQ.posSemidef.trace_nonneg
  have small : quadZ Q y₀ ≤ (2 ^ k.1 + 2) ^ 2 * (quadZ Q t + Q.trace) :=
    ((start.le t .rfl).trans (le_add_of_nonneg_right hQ.posSemidef.trace_nonneg)).trans
      (le_mul_of_one_le_left radius (one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)))
  obtain ⟨x', run, shows⟩ := runs_enter (S := S) (s := (.replicate (2 ^ k.1) none, ∅)) (t := t) (r := 0)
    (x := ((x.1.1.put (2 ^ n) (.replicate (2 ^ k.1) none), x.1.2), ())) ⟨filed_empty, by simp, by simp⟩
    ⟨idle.outer.put (.inl (by omega)), Arr.has_put, idle.empty⟩ short (fits y₀ small)
  have fresh : (settled ((List.replicate (2 ^ k.1) none).set (slot k y₀) (some y₀), {y₀})).card = 0 :=
    Finset.card_eq_zero.2 (Finset.sdiff_eq_empty_iff_subset.2 fun a ha => by
      simpa using mem_or_eq_of_mem_set (List.mem_toFinset.1 ha))
  refine .run run unmarked_enter (.after (P := fun _ x A => A.length = 2 ^ k.1 ∧ Idle T x ∧ x.1.1.Has (2 ^ n) A)
    (.loop (fun c x s => Enumerating Q k V t (quadZ Q t + Q.trace) y₀ s ∧ c = ⟨(settled s).card⟩ ∧ Shows Q k T s x) ?_
      ⟨enumerating_of_shortestIn hQ start, congrArg _ fresh.symm, by simpa using shows⟩) ?_)
  · rintro _ x s ⟨H, rfl, shows⟩
    refine (sim_enumAt hQ hV short fits H shows).mono ?_
    rintro _ _ _ o (⟨rfl, next⟩ | last)
    · obtain ⟨H', more⟩ := enumBody_sure hQ hV start H _ o
      exact .inl ⟨H', congrArg _ more.symm, next⟩
    · exact .inr ⟨(enumBody_sure hQ hV start H _ o).2.filed.length, last⟩
  · rintro _ x A - ⟨length, idle, has⟩
    exact length ▸ .of_runs (runs_readTable has (room_inner length)) unmarked_readTable ⟨rfl, idle⟩

end

private theorem sim_improveAt {k : ℕ} (hk : k ≤ n) (length : T.length = 2 ^ k) (idle : Idle T x) (fits : ok t) :
    Sim (improveAt Q k t) x (improveBody Q k t T) fun _ x' T' => T'.length = 2 ^ k ∧ Idle T' x' := by
  have fewer : 2 ^ k ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have index : slot k t < T.length := length ▸ slot_lt
  refine .run (Nat.zero_add (slot k t) ▸ runs_cell idle.outer index (by omega)) unmarked_cell (.step ?_)
  change Sim (if shorter Q t (T.at k t) then _ else _) x (.pure (if shorter Q t (T.at k t) then _ else _)) _
  split_ifs
  · exact .of_runs (runs_put (by omega) (by rintro _ ⟨⟩; exact fits)) trivial
      ⟨List.length_set.trans length, by simpa using has_set idle.outer index, idle.empty⟩
  · exact .pure ⟨length, idle⟩

private theorem sim_layerAt (hQ : Q.PosDef) (thin : Thin Q h) (hV : Cell Q (unitFlag n k) V) (fits : Storable ok okK
  Q h k)
    {i : ℕ} (H : Layers Q k (i, T)) (idle : Idle T x) :
    Sim (layerAt ok okK Q h k (gsSq Q k) V i) x (layerBody Q k (gsSq Q k) V (i, T)) fun r x' r' =>
      Sum.LiftRel (fun j s => j = s.1 ∧ Idle s.2 x') (fun U U' => U = U' ∧ x'.1.2 = ∅) r r' := by
  have length : T.length = 2 ^ (k.1 + 1) := H.filed.length
  have short : T.length ≤ 2 ^ n := length.trans_le (Nat.pow_le_pow_right two_pos k.2)
  refine .step (.run (length ▸ runs_readTable idle.outer (by omega)) unmarked_readTable (.step ?_))
  split_ifs with running
  · obtain ⟨o, ho, long⟩ := List.any_eq_true.1 running
    have early : i ≤ h := H.le hQ thin ho (by simpa [Option.all_eq_true] using long)
    refine sim_claim early ((sim_vEnumAt hQ hV short (fits i early) idle).bind ?_)
    rintro _ x A o ⟨rfl, idle⟩
    refine .map (.forEach (fun _ _ x T => T.length = 2 ^ (k.1 + 1) ∧ Idle T x) ?_ ⟨length, idle⟩)
      fun _ _ _ _ last => .inl ⟨rfl, last.2⟩
    rintro done t rest _ x T e ⟨length, idle⟩
    refine sim_improveAt k.2 length idle (fits i early t ?_).1
    refine ((vEnum_sure hQ hV _ _ o).quadZ_le hQ (by simp [e])).trans ?_
    have radius := add_nonneg (quadZ_nonneg hQ ((i : ℤ) • unitVec n k)) hQ.posSemidef.trace_nonneg
    rw [← mul_add]
    gcongr
    nlinarith [pow_pos (two_pos (α := ℚ)) k.1]
  · exact .pure (.inr ⟨rfl, idle.empty⟩)

end Memory

theorem sim_vRelevantAt (hQ : Q.PosDef) (thin : Thin Q h) (hV : Cell Q (unitFlag n k) V) (fits : Storable ok okK Q h k)
    (empty : x.1.2 = ∅) : (keeper n).Sim (allowed ok okK) ans (vRelevantAt ok okK Q h (ortho Q) k V) x
      (vRelevantFast Q (ortho Q) k V) fun U x' U' => U = U' ∧ x'.1.2 = ∅ := by
  refine .run (runs_clear ((Nat.zero_add _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))) unmarked_clear
    (.after (P := fun U x U' => U = U' ∧ x.1.2 = ∅)
      (.loop (fun i x s => Layers Q k s ∧ i = s.1 ∧ Idle s.2 x) ?_ ⟨layers_start, rfl, Arr.has_put, empty⟩) ?_)
  · rintro _ x ⟨i, T⟩ ⟨H, rfl, idle⟩
    refine (sim_layerAt hQ thin hV fits H idle).mono ?_
    rintro _ _ _ o (next | last)
    exacts [.inl ⟨(layerBody_sure hQ thin hV H _ o).1, next⟩, .inr last]
  · rintro _ x U o ⟨rfl, empty⟩
    exact sim_claim (vRelevantFast_sure hQ thin hV _ o) (.pure ⟨rfl, empty⟩)

private theorem inl_vFilter {D : Interface} {U : List (Fin n → ℤ)} :
    (vFilter Q U).inl = (vFilter Q U : Alg (S ⊞ D) _) :=
  Alg.subst_forEach ..

theorem sim_voronoiCell {pre : Alg S (Matrix (Fin n) (Fin n) ℤ)} (hQ : Q.PosDef)
    (basis : pre.Sure ans fun B => IsUnit B.det ∧ Thin (rowsGram Q B) h ∧ ∀ k, Storable ok okK (rowsGram Q B) h k)
    (empty : x.1.2 = ∅) : (keeper n).Sim (allowed ok okK) ans
      (voronoiCell Q pre.inl fun G => vRelevantAt ok okK G h) x (voronoiCell Q pre vRelevantFast)
      fun U _ U' => U = U' := by
  refine .inl_bind fun B o => ?_
  obtain ⟨unit, thin, fits⟩ := basis B o
  have pos := posDef_rowsGram hQ unit.ne_zero
  refine .step (.step (.map (.forEach (fun done V x V' => V = V' ∧ CellAfter (rowsGram Q B) done V ∧ x.1.2 = ∅) ?_
    ⟨rfl, cell_start pos, empty⟩) fun _ _ _ _ last => last.1 ▸ rfl))
  rintro done k rest V x _ e ⟨rfl, cell, empty⟩
  refine .step ((sim_vRelevantAt pos thin (cell.cell e) (fits k) empty).bind ?_)
  rintro _ x U o ⟨rfl, empty⟩
  refine inl_vFilter ▸ Keeper.Simulates.inl.mono ?_
  rintro _ _ W o' ⟨rfl, rfl⟩
  exact ⟨rfl, (vFilter_sure pos (vRelevantFast_sure pos thin (cell.cell e) _ o).covers _ o').after e, empty⟩

/-! ## Whatever the cells hold -/

theorem sure_cell {j : ℕ} : (cell j).Sure (ans.add (answers ok)) fun o => ∀ a ∈ o, ok a := by
  rintro _ ⟨_ | _, allowed, rfl⟩
  exacts [nofun, allowed _ rfl]

theorem sure_readTable {base m : ℕ} : (readTable base m).Sure (ans.add (answers ok)) fun A =>
    A.length = m ∧ ∀ a ∈ A.reduceOption, ok a := fun A o =>
  have ⟨length, entries⟩ := Alg.Sure.collect (P := fun _ o => ∀ a ∈ o, ok a) (fun _ _ => sure_cell) A o
  ⟨length, fun a ha => have ⟨j, lt, e⟩ := List.getElem_of_mem (List.reduceOption_mem_iff.1 ha); entries j lt a e⟩

section
variable {j base m : ℕ} {t u y : Fin n → ℤ}

local notation "Keeps" t => Alg.Asks (ans.add (answers ok)) t (Inside (S := S) ok okK)

private theorem asks_cell (lt : j < 2 ^ (n + 1)) : Keeps cell j := (Alg.Asks.ask lt).bind fun _ _ => .pure

private theorem asks_put {a} (lt : j < 2 ^ (n + 1)) (fits : ∀ y ∈ a, ok y) : Keeps put j a := .ask ⟨lt, fits⟩

private theorem asks_clear (room : base + m ≤ 2 ^ (n + 1)) : Keeps clear base m :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ e _ =>
    asks_put (by have := (List.range_eq_append_cons e).2; omega) nofun

private theorem asks_readTable (room : base + m ≤ 2 ^ (n + 1)) : Keeps readTable base m :=
  .collect fun _ _ => asks_cell (by omega)

private theorem asks_enter : Keeps enter ok okK Q k y :=
  have index : slot k y < 2 ^ n := slot_lt.trans_le two_pow_le
  (Alg.Asks.ask trivial).bind fun _ fits => (Alg.Asks.ask ⟨index, And.right fits⟩).bind fun _ _ =>
    asks_put (by omega) (by rintro _ ⟨⟩; exact And.left fits)

private theorem asks_inl {α : Type} {text : Alg S α} : Keeps text.inl := .inl fun _ _ => trivial

private theorem asks_vEnumAt : Keeps vEnumAt ok okK Q k V t := by
  have room : 2 ^ n + 2 ^ k.1 ≤ 2 ^ (n + 1) := (Nat.add_le_add_left two_pow_le _).trans_eq (by ring)
  have entry (y : Fin n → ℤ) : Keeps cell (2 ^ n + slot k y) := asks_cell (by have := slot_lt (k := k) (y := y); omega)
  walk [vEnumAt, enumAt, popAt, relaxAt, claim, op, asks_inl, asks_clear room, asks_readTable room, entry, asks_enter]
  exact asks_cell (by have := hj _ rfl; omega)

private theorem asks_vRelevantAt {g} : Keeps vRelevantAt ok okK Q h g k V := by
  have room : 0 + 2 ^ (k.1 + 1) ≤ 2 ^ (n + 1) := (Nat.zero_add _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have index (t : Fin n → ℤ) : slot (k + 1) t < 2 ^ (n + 1) := (slot_lt.trans_eq (Nat.zero_add _).symm).trans_le room
  have improve {A : Table n} (fits : ∀ a ∈ A.reduceOption, ok a) :
      Keeps forEach A.reduceOption () fun t _ => improveAt Q (k + 1) t := by
    refine .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ t _ _ e _ => ?_
    walk [improveAt, asks_cell (index t), asks_put (index t) (by rintro _ ⟨⟩; exact fits t (by simp [e]))]
  walk [vRelevantAt, layerAt, claim, op, asks_clear room, asks_readTable room, asks_vEnumAt, improve]
  obtain ⟨_, -, _, -, _, -, _, -, _, -, out⟩ := hA
  exact (sure_readTable A out).2 _ ‹_›

end

theorem asks_voronoiCell {pre : Alg S (Matrix (Fin n) (Fin n) ℤ)} :
    (voronoiCell Q pre.inl fun G => vRelevantAt ok okK G h).Asks (ans.add (answers ok)) (Inside ok okK) := by
  walk [voronoiCell, cellBody, vFilter, filterBody, asks_inl, asks_vRelevantAt]

end QL.MV13
