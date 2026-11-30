/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages
public import QL.Tree.Prefix
public import Mathlib.Data.Nat.Bitwise

/-! # Rows of wires: a value is read from wires that follow one another -/

public section

namespace QL

theorem BinaryTree.ReadOff.congr {v : BinaryTree} {β β' : ℕ → Bool} {way} (h : v.ReadOff β way)
    (same : ∀ i, β' i = β i) :
    v.ReadOff β' way := funext same ▸ h

/-- A sequence of bits that ends in zeros begins with the code of a tree. -/
theorem BinaryTree.exists_prefixCode (n : ℕ) {β : ℕ → Bool} (h : ∀ i, n ≤ i → β i = false) :
    ∃ t : BinaryTree, ∀ i < t.prefixCode.length, β i = t.prefixCode.getD i false := by
  induction n generalizing β with
  | zero => exact ⟨.nil, fun i _ => (h i i.zero_le).trans (by cases i <;> rfl)⟩
  | succ n ih =>
    cases first : β 0
    · exact ⟨.nil, fun i hi => by obtain rfl : i = 0 := (by simpa [BinaryTree.prefixCode] using hi); exact first⟩
    obtain ⟨a, ha⟩ := ih (β := fun i => β (i + 1)) fun i le => h _ (by omega)
    obtain ⟨b, hb⟩ := ih (β := fun i => β (i + a.prefixCode.length + 1)) fun i le => h _ (by omega)
    refine ⟨.cons a b, ?_⟩
    rintro (_ | i) hi
    · exact first
    obtain lt | le := lt_or_ge i a.prefixCode.length
    · simpa [BinaryTree.prefixCode, List.getElem?_append_left lt] using ha i lt
    · simpa [BinaryTree.prefixCode, List.getElem?_append_right le, le] using
        hb (i - a.prefixCode.length) (by simp [BinaryTree.prefixCode] at hi; omega)

theorem BinaryTree.eq_of_prefixCode {β : ℕ → Bool} {t t' : BinaryTree}
    (h : ∀ i < t.prefixCode.length, β i = t.prefixCode.getD i false)
    (h' : ∀ i < t'.prefixCode.length, β i = t'.prefixCode.getD i false) : t = t' := by
  have pre {t : BinaryTree} {n} (h : ∀ i < t.prefixCode.length, β i = t.prefixCode.getD i false)
      (le : t.prefixCode.length ≤ n) :
      t.prefixCode <+: (List.range n).map β := List.prefix_iff_getElem.2 ⟨by simpa, fun i hi => by simp [h i hi, hi]⟩
  exact BinaryTree.eq_of_prefixCode_prefix (pre h (le_max_left ..)) (pre h' (le_max_right ..))

theorem BinaryTree.ReadOff.unique {β : ℕ → Bool} {v v' : BinaryTree} :
    ∀ {way}, v.ReadOff β way → v'.ReadOff β way → v = v'
  | none, h, h' => eq_of_prefixCode h h'
  | some _, h, h' => h.trans h'.symm

namespace BinaryTree

/-- The subtree at the end of a path, if there is one. -/
@[expose] def part? : List Bool → BinaryTree → Option BinaryTree
  | [], t => some t
  | right :: path, cons a b => part? path (bif right then b else a)
  | _ :: _, nil => none

/-- The bits of `v` stand in those of `t`, continued by zeros, from the place `k` on. -/
@[expose] def At (t : BinaryTree) (k : ℕ) (v : BinaryTree) : Prop :=
  ∀ i < v.prefixCode.length, t.prefixCode.getD (k + i) false = v.prefixCode.getD i false

variable {t v : BinaryTree} {path : List Bool}

theorem At.refl : t.At 0 t := fun _ _ => by rw [Nat.zero_add]

/-- Each step to the left passes one bit. -/
theorem At.of_part? (h : t.part? path = some v) (left : ∀ b ∈ path, b = false := by decide) : t.At path.length v := by
  have start : v.prefixCode <+: t.prefixCode.drop path.length := by
    fun_induction part? path t with
    | case1 => cases h; exact List.prefix_rfl
    | case2 _ _ _ _ ih =>
      obtain ⟨rfl, further⟩ := List.forall_mem_cons.1 left
      exact (ih h further).trans (by simp [prefixCode, List.drop_append])
    | case3 => cases h
  intro i lt
  simp [← List.getElem?_drop, List.prefix_iff_getElem?.1 start i lt, lt]

theorem At.of_hd (h : t.hd.part? path = some v) (left : ∀ b ∈ path, b = false) : t.At (path.length + 1) v := by
  obtain _ | ⟨a, b⟩ := t
  · obtain _ | _ := path <;> cases h
    rintro (_ | _) _ <;> rfl
  · exact of_part? (path := false :: path) h (List.forall_mem_cons.2 ⟨rfl, left⟩)

end BinaryTree

/-- `next d i j`: the wire `j` lies `d` places after the wire `i`. -/
class Lined (ι : Type) where
  next : ℕ → ι → ι → Prop

namespace Lined

variable {ι κ : Type}

instance : Lined ℕ := ⟨fun d i j => j = i + d⟩
instance {n : ℕ} : Lined (Fin n) := ⟨fun d i j => j.1 = i.1 + d⟩
instance [Lined κ] : Lined (ι × κ) := ⟨fun d p q => q.1 = p.1 ∧ next d p.2 q.2⟩
instance [Lined ι] {P : ι → Prop} : Lined (Subtype P) := ⟨fun d i j => next d i.1 j.1⟩

variable [Lined ι] [Lined κ]

instance : Lined (ι ⊕ κ) := ⟨fun d => Sum.LiftRel (next d) (next d)⟩

/-- Each wire of the row lies `d` places after the one before; after its end the row has no wires. -/
@[expose] def Steps (d : ℕ) (r : ℕ → Option ι) : Prop := ∀ n j, r (n + 1) = some j → ∃ i, r n = some i ∧ next d i j

/-- The wires of the row are evenly spaced. -/
@[expose] def Straight (r : ℕ → Option ι) : Prop := ∃ d, 0 < d ∧ Steps d r

/-- The map multiplies distances by `c`. -/
@[expose] def Keeps (e : ι → κ) (c : ℕ := 1) : Prop := 0 < c ∧ ∀ d i j, next d i j → next (d * c) (e i) (e j)

/-- A wire before a wire in the range is in the range; the inverse map multiplies distances by `c`. -/
@[expose]
def Closed (e : ι → κ) (c : ℕ := 1) : Prop := 0 < c ∧ ∀ d w j, next d w (e j) → ∃ i, e i = w ∧ next (d * c) i j

variable {r : ℕ → Option ι} {e : ι → κ} {c d : ℕ}

theorem Keeps.of (h : ∀ d i j, next d i j → next d (e i) (e j)) : Keeps e := ⟨Nat.one_pos, by simpa using h⟩

theorem Closed.of (h : ∀ d w j, next d w (e j) → ∃ i, e i = w ∧ next d i j) : Closed e :=
  ⟨Nat.one_pos, by simpa using h⟩

theorem Straight.map (h : Straight r) (he : Keeps e c) : Straight fun n => (r n).map e := by
  obtain ⟨d, pos, h⟩ := h
  refine ⟨d * c, Nat.mul_pos pos he.1, fun n _ hj => ?_⟩
  obtain ⟨j, at_j, rfl⟩ := Option.map_eq_some_iff.1 hj
  obtain ⟨i, hi, step⟩ := h n j at_j
  exact ⟨e i, by simp [hi], he.2 d i j step⟩

theorem Straight.comap {r : ℕ → Option κ} (h : Straight r) (inj : e.Injective) (he : Closed e c) :
    Straight fun n => (r n).bind (Function.partialInv e) := by
  obtain ⟨d, pos, h⟩ := h
  refine ⟨d * c, Nat.mul_pos pos he.1, fun n j hj => ?_⟩
  simp only [Option.bind_eq_some_iff, inj.isPartialInv _ _, exists_eq_right'] at hj ⊢
  obtain ⟨w, hw, step⟩ := h n _ hj
  obtain ⟨i, rfl, back⟩ := he.2 d w j step
  exact ⟨i, hw, back⟩

/-- A wire before a member of the list stands at the same distance before it in the list. -/
@[expose] def Filled (l : List ι) : Prop := ∀ d w j u, l[j]? = some u → next d w u → d ≤ j ∧ l[j - d]? = some w

theorem Filled.append {l l' : List ι} (h : Filled l) (h' : Filled l') : Filled (l ++ l') := fun d w j u hu step => by
  by_cases lt : j < l.length
  · rw [List.getElem?_append_left lt] at hu
    rw [List.getElem?_append_left ((Nat.sub_le ..).trans_lt lt)]
    exact h d w j u hu step
  · rw [List.getElem?_append_right (not_lt.1 lt)] at hu
    obtain ⟨le, hw⟩ := h' d w _ u hu step
    rw [List.getElem?_append_right (by omega), Nat.sub_right_comm]
    exact ⟨by omega, hw⟩

theorem Filled.flatMap {α : Type} {f : α → List ι} (h : ∀ a, Filled (f a)) : ∀ l : List α, Filled (l.flatMap f)
  | [] => nofun
  | a :: l => (h a).append (flatMap h l)

theorem Filled.closed {l : List ι} (h : Filled l) : Closed l.get := .of fun d w j step => by
  obtain ⟨le, hw⟩ := h d w j _ (List.getElem?_eq_getElem j.2) step
  obtain ⟨lt, hw⟩ := List.getElem?_eq_some_iff.1 hw
  exact ⟨⟨j - d, lt⟩, hw, (Nat.sub_add_cancel le).symm⟩

/-- The first positions of a tape or of a cell. -/
theorem straight_of {f : ℕ → ι} (h : ∀ n, next 1 (f n) (f (n + 1))) : Straight fun n => some (f n) :=
  ⟨1, Nat.one_pos, by rintro n _ ⟨⟩; exact ⟨_, rfl, h n⟩⟩

/-- On numbered wires a finite row is an arithmetic progression. -/
theorem Steps.progression {n : ℕ} {r : ℕ → Option (Fin n)} (h : Steps d r) (pos : 0 < d) :
    ∃ a len, ∀ k, (r k).map Fin.val = if k < len then some (a + d * k) else none := by
  have place k : ∀ j ∈ r k, j.1 = (r 0).elim 0 Fin.val + d * k := by
    induction k with
    | zero => rintro j (e : r 0 = _); simp [e]
    | succ k ih =>
      intro j e
      obtain ⟨i, hi, step⟩ := h k j e
      rw [show j.1 = i.1 + d from step, ih i hi, Nat.mul_succ, Nat.add_assoc]
  have finite : ∃ k, r k = none := ⟨n, Option.eq_none_iff_forall_not_mem.2 fun j e => by
    have := place n j e
    have := Nat.le_mul_of_pos_left n pos
    omega⟩
  have after k : r (Nat.find finite + k) = none := by
    induction k with
    | zero => exact Nat.find_spec finite
    | succ k ih => exact Option.eq_none_iff_forall_not_mem.2 fun j e => by simpa [ih] using h _ j e
  refine ⟨(r 0).elim 0 Fin.val, Nat.find finite, fun k => ?_⟩
  split_ifs with lt
  · obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.1 (Nat.find_min finite lt)
    rw [e, Option.map_some, place k j e]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lt)
    rw [after, Option.map_none]

/-- What such a row reads, in the words of the trusted hardware. -/
theorem Straight.reads {n : ℕ} {r : ℕ → Option (Fin n)} (h : Straight r) : ∃ a d len, 0 < d ∧
    (∀ k < len, ∃ j ∈ r k, j.1 = a + d * k) ∧
    ∀ (y : BitVec n) k, ((r k).elim false fun i => y[i]) = (decide (k < len) && y.getLsbD (a + d * k)) := by
  obtain ⟨d, pos, h⟩ := h
  obtain ⟨a, len, shape⟩ := h.progression pos
  refine ⟨a, d, len, pos, fun k lt => Option.map_eq_some_iff.1 ((shape k).trans (ite_eq_left lt)), fun y k => ?_⟩
  have place := shape k
  cases e : r k <;> rw [e] at place <;> split_ifs at place with lt
  · cases place
  · simp [lt]
  · simp [lt, ← Option.some.inj place]
  · cases place

/-- A value that is read along a row is held. -/
theorem Straight.holding {n : ℕ} {r : ℕ → Option (Fin n)} (h : Straight r) {A : Type} {v : A → BinaryTree}
    {lay : A → Option (BitVec n)} {way : Option ℕ}
    (read : ∀ x, ∀ s ∈ lay x, (v x).ReadOff (fun i => (r i).elim false fun k => s[k]) way)
    {spared : ℕ → Prop} (row : ∀ i, ∀ j ∈ r i, spared j.1 := by exact fun _ _ _ => trivial) : Holding v lay spared :=
  have ⟨a, d, len, pos, wires, reads⟩ := h.reads
  ⟨a, d, len, way, pos, fun i lt => have ⟨j, mem, e⟩ := wires i lt; e ▸ row i j mem,
    fun x s hs => (read x s hs).congr fun i => (reads s i).symm⟩

/-- The first `n` wires `e 0`, `e 1`, … -/
@[expose] def firstOf {n : ℕ} (e : Fin n → ι) (i : ℕ) : Option ι := if h : i < n then some (e ⟨i, h⟩) else none

theorem Keeps.straight_firstOf {n : ℕ} {e : Fin n → ι} (h : Keeps e c) : Straight (firstOf e) := by
  refine ⟨1 * c, by simpa using h.1, fun i _ next => ?_⟩
  obtain ⟨lt, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 next
  exact ⟨_, dite_eq_left (Nat.lt_of_succ_lt lt), h.2 1 _ _ rfl⟩

omit [Lined ι] in
theorem readOff_firstOf {n : ℕ} {e : Fin n → ι} {y : ι → Bool} {v : Fin n → Bool} (lies : ∀ k, y (e k) = v k) :
    (enc (List.ofFn v)).ReadOff (fun i => (firstOf e i).elim false y) (some n) :=
  congrArg enc (List.ext_getElem (by simp) fun i lt _ => by simp [firstOf, lies, show i < n by simpa using lt])

end Lined

end QL
