/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Numbers
public import CryptoConsistency.Simulation.Stacks.Binary

/-! # Tables on stacks

A table is the list of its entries other than zero, in any order (`Spells`, `table`). One scan takes an entry out
(`take`), one routine puts an entry in (`give`); reading and writing are both the one after the other. -/

namespace Crypto.Complexity.Stacks

open Function Commands

/-- The scratch stacks, empty between two actions on numbers. -/
public inductive Scratch : Type where
  | a | b | c | key | val | revKey | revVal | kept
deriving DecidableEq

/-- The stacks: one for each register, table and counter, and the scratch. -/
public inductive StackId (R T : Type) : Type where
  | num (r : R) | tab (t : T) | un (u : Fin 3) | tmp (i : Scratch)
deriving DecidableEq

/-- Entries as letters: each is `head`, the key, `mid`, the value, `mid`. -/
@[expose, simp] public def table : List (ℕ × ℕ) → List Letter
  | [] => []
  | e :: es => .head :: (binary e.1 ++ .mid :: (binary e.2 ++ .mid :: table es))

theorem table_append (es es' : List (ℕ × ℕ)) : table (es ++ es') = table es ++ table es' := by
  induction es <;> simp [*]

/-- The list holds exactly the entries of `f` other than zero, each once. -/
public structure Spells (es : List (ℕ × ℕ)) (f : ℕ → ℕ) : Prop where
  nodup : (es.map (·.1)).Nodup
  mem : ∀ k v, (k, v) ∈ es ↔ f k = v ∧ v ≠ 0

namespace Spells

variable {es : List (ℕ × ℕ)} {f : ℕ → ℕ} {Z k : ℕ}

theorem found (h : Spells es f) (k : ℕ) : (es.filter (·.1 = k)).reverse.flatMap (binary ·.2) = binary (f k) := by
  have one : (es.filter (·.1 = k)).Perm (if f k = 0 then [] else [(k, f k)]) :=
    (List.perm_ext_iff_of_nodup ((List.Nodup.of_map _ h.nodup).filter _) (by split <;> simp)).2 fun e => by
      have := h.mem e.1 e.2; grind
  split at one <;> first | simp [List.perm_nil.1 one, *] | simp [List.perm_singleton.1 one]

/-- Without the entry at `k`. -/
public theorem erase (h : Spells es f) (k : ℕ) : Spells (es.filter (·.1 ≠ k)).reverse (update f k 0) :=
  ⟨by rw [List.map_reverse, List.nodup_reverse]; exact h.nodup.sublist (List.filter_sublist.map _),
    fun k' v => by have := h.mem k' v; simp [update_apply]; grind⟩

/-- With the entry `v` at a key `k` that had none. -/
public theorem cons (h : Spells es (update f k 0)) (v : ℕ) :
    Spells (if v = 0 then es else (k, v) :: es) (update f k v) := by
  have mem := h.mem
  split
  · next zero => exact zero ▸ h
  · exact ⟨List.nodup_cons.2 ⟨by simp; grind, h.nodup⟩, fun k' v' => by have := mem k' v'; simp; grind⟩

/-- A small table has few entries, and short ones. -/
public theorem small (h : Spells es f) (hf : TabSizeLe Z f) :
    es.length ≤ Z ∧ ∀ e ∈ es, (binary e.1).length ≤ Z ∧ (binary e.2).length ≤ Z := by
  obtain ⟨keys, card, hf⟩ := hf
  have each e (he : e ∈ es) : e.1 ∈ keys ∧ e.1 < 2 ^ Z ∧ e.2 < 2 ^ Z := by have := (h.mem e.1 e.2).1 he; grind
  refine ⟨?_, fun e he => ⟨length_binary_le (each e he).2.1, length_binary_le (each e he).2.2⟩⟩
  rw [← es.length_map (·.1), ← List.toFinset_card_of_nodup h.nodup]
  exact (Finset.card_le_card (by simpa [Finset.subset_iff] using fun a b hab => (each _ hab).1)).trans card

end Spells

/-- An entry takes at most `2 Z + 3` letters. -/
public theorem length_table_le {Z : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, (binary e.1).length ≤ Z ∧ (binary e.2).length ≤ Z) :
    (table es).length ≤ es.length * (2 * Z + 3) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := h e (.head _); have := ih fun e he => h e (.tail _ he)
    rw [List.length_cons, Nat.succ_mul]; simp; omega

variable {R T τ : Type} [DecidableEq R] [DecidableEq T]
variable {s : StackState (StackId R T) Letter (Work Letter τ)}

/-- Push a mark. -/
public abbrev mark (k : StackId R T) (g : Letter) : StackCmd (StackId R T) Letter τ := .act (.push k fun _ => g)

/-- Put the entry whose key and value lie reversed on the scratch on top of `k`. -/
@[expose] public def store (k : StackId R T) : StackCmd (StackId R T) Letter τ :=
  mark k .mid ;; move (.tmp .revVal) k ;; mark k .mid ;; move (.tmp .revKey) k ;; mark k .head

theorem run_store {k : StackId R T} {a v : List Letter} (hk : ∀ i, i = .revKey ∨ i = .revVal → .tmp i ≠ k)
    (ha : s.stk (.tmp .revKey) = a.reverse) (hv : s.stk (.tmp .revVal) = v.reverse) : Run pushPop (store k) s { s with
      v := { s.v with t := none }
      stk := update (update (update s.stk (.tmp .revKey) []) (.tmp .revVal) []) k
        (.head :: (a ++ .mid :: (v ++ .mid :: s.stk k))) } (a.length + v.length) := by
  have := hk _ (.inl rfl); have := hk _ (.inr rfl)
  exact (Exec.line rfl ((run_move ‹_› _).seq (.line rfl ((run_move ‹_› _).seq (.loopFree rfl _))))).as
    (by stacks_ext) (by simp [Cmd.eval, *]; omega)

/-- One entry, its head popped: to `val` if its key is the one reversed on `key`, else to `kept`. -/
@[expose] public def sift (t : T) : StackCmd (StackId R T) Letter τ :=
  pour (· ≠ .mid) (.tab t) (.tmp .revKey) ;; pour (· ≠ .mid) (.tab t) (.tmp .revVal) ;;
    copy (.tmp .revKey) (.tmp .a) (.tmp .c) ;; copy (.tmp .key) (.tmp .b) (.tmp .c) ;; same (.tmp .a) (.tmp .b) ;;
    .ite (·.bit) (drop (.tmp .revKey) ;; move (.tmp .revVal) (.tmp .val)) (store (.tmp .kept))

theorem run_sift {t : T} {k Z : ℕ} {e : ℕ × ℕ} {rest : List Letter}
    (ht : s.stk (.tab t) = binary e.1 ++ .mid :: (binary e.2 ++ .mid :: rest))
    (hk : s.stk (.tmp .key) = (binary k).reverse)
    (free : ∀ i, i ≠ .key → i ≠ .val → i ≠ .kept → s.stk (.tmp i) = [])
    (short : (binary e.1).length ≤ Z ∧ (binary e.2).length ≤ Z ∧ (binary k).length ≤ Z) :
    Run pushPop (sift t) s { s with
      v := { s.v with t := none, bit := decide (e.1 = k) }
      stk := if e.1 = k then update (update s.stk (.tab t) rest) (.tmp .val) (binary e.2 ++ s.stk (.tmp .val))
        else update (update s.stk (.tab t) rest) (.tmp .kept) (table [e] ++ s.stk (.tmp .kept)) } (12 * Z) := by
  have digits n : ∀ g ∈ binary n, decide (g ≠ .mid) = true := by grind [binary]
  have ⟨a, b, c, rk, rv⟩ : s.stk (.tmp .a) = [] ∧ s.stk (.tmp .b) = [] ∧ s.stk (.tmp .c) = [] ∧
    s.stk (.tmp .revKey) = [] ∧ s.stk (.tmp .revVal) = [] := by simp [free]
  refine .as (.seq (run_pour (by simp) ht (digits _) (by simp)) <|
    .seq (run_pour (l := binary e.2) (rest := .mid :: rest) (by simp) (by simp) (digits _) (by simp)) <|
    .seq (run_copy (by simp) (by simp) (by simp) (by simpa)) <|
    .seq (run_copy (by simp) (by simp) (by simp) (by simpa)) <| .seq (run_same (by simp) _) <|
    .ite ((run_drop ..).seq (run_move (by simp) _))
      (run_store (a := binary e.1) (v := binary e.2) (by simp) (by simp [rk]) (by simp [rv]))) ?_ (by simp [*]; omega)
  by_cases h : e.1 = k <;> simp [*, funext_iff, update_apply] <;> grind

/-- Take the entry at the key on `r` out of `t`: the value to `val`, the key reversed to `key`. -/
@[expose] public def take (t : T) (r : R) : StackCmd (StackId R T) Letter τ :=
  copy (.num r) (.tmp .a) (.tmp .c) ;; move (.tmp .a) (.tmp .key) ;; each (.tab t) (fun _ => true) (sift t) ;;
    move (.tmp .kept) (.tmp .a) ;; move (.tmp .a) (.tab t)

/-- The scan: entries at the key `k` go to `val`, the others to `kept`. -/
theorem run_scan {t : T} {k Z : ℕ} {es : List (ℕ × ℕ)} (ht : s.stk (.tab t) = table es)
    (hk : s.stk (.tmp .key) = (binary k).reverse) (free : ∀ i, i ≠ .key → i ≠ .val → i ≠ .kept → s.stk (.tmp i) = [])
    (small : ∀ e ∈ es, (binary e.1).length ≤ Z ∧ (binary e.2).length ≤ Z) (short : (binary k).length ≤ Z) :
    ∃ β, Run pushPop (each (.tab t) (fun _ => true) (sift t)) s { s with
      v := { s.v with t := none, bit := β }
      stk := update (update (update s.stk (.tab t) [])
        (.tmp .val) ((es.filter (·.1 = k)).reverse.flatMap (binary ·.2) ++ s.stk (.tmp .val)))
        (.tmp .kept) (table (es.filter (·.1 ≠ k)).reverse ++ s.stk (.tmp .kept)) } (es.length * (12 * Z + 1)) := by
  suffices ∃ β, Run pushPop (.loop _ _) ((popT (.tab t)).eval pushPop s) _ _ from this.imp fun _ => .line rfl
  induction es generalizing s with
  | nil => exact ⟨s.v.bit, .as (.done (by simp [Cmd.eval, ht])) (by simp only [table] at ht; simp; stacks_ext) le_rfl⟩
  | cons e es ih =>
    have first := run_sift (s := (popT (.tab t)).eval pushPop s) (t := t) (k := k) (e := e) (rest := table es) (Z := Z)
      (by simp [Cmd.eval, ht]) (by simp [Cmd.eval, hk]) (by simpa [Cmd.eval]) (by simp [small, short])
    refine (ih ?_ ?_ ?_ fun e he => small e (.tail _ he)).imp fun β rest =>
      .as (.again (by simp [Cmd.eval, ht]) (first.seq (.loopFree rfl _)) rest) ?_ ?_
    · split <;> simp
    · split <;> simp [Cmd.eval, hk]
    · split <;> simp +contextual [Cmd.eval, free]
    · by_cases h : e.1 = k <;> simp [Cmd.eval, h, table_append, funext_iff, update_apply] <;> grind
    · rw [List.length_cons, Nat.add_one_mul es.length]; omega

/-- `take` finds the value `f k` and leaves the other entries. -/
public theorem run_take {t : T} {r : R} {k Z : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → ℕ} (h : Spells es f) (hf : TabSizeLe Z f)
    (ht : s.stk (.tab t) = table es) (hk : s.stk (.num r) = binary k) (short : k < 2 ^ Z)
    (free : ∀ i, s.stk (.tmp i) = []) : ∃ β, Run pushPop (take t r) s { s with
      v := { s.v with t := none, bit := β }
      stk := update (update (update s.stk (.tab t) (table (es.filter (·.1 ≠ k)).reverse)) (.tmp .key)
        (binary k).reverse)
        (.tmp .val) (binary (f k)) } (20 * (Z + 1) ^ 2) := by
  have ⟨few, small⟩ := h.small hf
  have := length_binary_le short
  obtain ⟨β, scan⟩ := run_scan (t := t) (k := k)
    (s := { s with v := { s.v with t := none }, stk := update s.stk (.tmp .key) (binary k).reverse })
    (by simp [ht]) (by simp) (by simp +contextual [free]) small this
  have kept := length_table_le (es := (es.filter (·.1 ≠ k)).reverse) fun e he => small e (by grind)
  have : (es.filter (·.1 ≠ k)).reverse.length ≤ Z := by grind
  refine ⟨β, .as (.seq (run_copy (by simp) (by simp) (by simp) (free _)) <| .seq (run_move (by simp) _) <|
    .seq (by convert scan using 1; simp [hk, free, funext_iff, update_apply]; grind) <| .seq (run_move (by simp) _)
      (run_move (by simp) _)) ?_ ?_⟩
  · simp [h.found, free, funext_iff, update_apply]; grind
  · have := Nat.mul_le_mul_right (12 * Z + 1) few
    have := kept.trans (Nat.mul_le_mul_right _ ‹_›)
    simp only [hk, free, update_apply, reduceCtorEq, StackId.tmp.injEq, ite_true, ite_false,
      List.length_reverse, List.append_nil]
    nlinarith

/-- Put the entry left on `key` (reversed) and `val` into `t`, unless the value is zero. -/
@[expose] public def give (t : T) : StackCmd (StackId R T) Letter τ :=
  move (.tmp .val) (.tmp .revVal) ;; popT (.tmp .revVal) ;; .ite (·.t.isSome)
    (pushT (.tmp .revVal) ;; copy (.tmp .key) (.tmp .revKey) (.tmp .c) ;; store (.tab t)) .skip ;; drop (.tmp .key)

/-- `give` adds the entry. -/
public theorem run_give {t : T} {k v Z : ℕ} {es : List (ℕ × ℕ)} (ht : s.stk (.tab t) = table es)
    (hk : s.stk (.tmp .key) = (binary k).reverse) (hv : s.stk (.tmp .val) = binary v) (short : k < 2 ^ Z ∧ v < 2 ^ Z)
    (free : ∀ i, i ≠ .key → i ≠ .val → s.stk (.tmp i) = []) : Run pushPop (give t) s { s with
      v := { s.v with t := none }
      stk := update (update (update s.stk (.tab t) (table (if v = 0 then es else (k, v) :: es))) (.tmp .key) [])
        (.tmp .val) [] } (6 * Z) := by
  have := length_binary_le short.1; have := length_binary_le short.2
  have ⟨c, rk, rv⟩ : s.stk (.tmp .c) = [] ∧ s.stk (.tmp .revKey) = [] ∧ s.stk (.tmp .revVal) = [] := by simp [free]
  by_cases zero : v = 0
  · refine .as (.seq (run_move (by simp) _) <| .line rfl <| .seq (.no (by simp [Cmd.eval, *]) (.skip (m := 0)))
      (run_drop ..)) ?_ (by simp [Cmd.eval, *]; omega)
    simp [Cmd.eval, *, funext_iff, update_apply]; grind
  · obtain ⟨g, l, e⟩ := List.exists_cons_of_ne_nil (l := (binary v).reverse) (by simpa)
    refine .as (.seq (run_move (by simp) _) <| .line rfl <| .seq (.yes (by simp [Cmd.eval, *]) <| .line rfl <|
      .seq (run_copy (by simp) (by simp) (by simp) (by simpa [Cmd.eval])) (run_store (a := binary k) (v := binary v)
        (by simp) (by simp [Cmd.eval, *]) (by simp [Cmd.eval, *]))) (run_drop ..)) ?_ (by simp [Cmd.eval, *]; omega)
    simp [Cmd.eval, *, funext_iff, update_apply]; grind

end Crypto.Complexity.Stacks
