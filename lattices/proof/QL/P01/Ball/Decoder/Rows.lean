/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Network
import QL.Data.Sets.Build
import QL.Comb.List.Blocks
import QL.Comb.Digits

/-! # The operations on a row of places as steps that are computed from their number -/

public section

namespace QL.Network

open Staged

variable {Y : Type} {n : ℕ} {i o : ℕ → ℕ} {x : ℕ → List Y}

/-! ## Steps on two places -/

section
variable {G : List Y × List Y → List Y × List Y} {pair : ℕ → ℕ × ℕ}

variable (G pair n) in
/-- The operation `G` on the places `pair s`; it is left out if the second of them is not below `n`. -/
@[expose] def ifInside (s : ℕ) (d : List Y × List Y) : List Y × List Y := if (pair s).2 < n then G d else d

/-- The pairs with numbers below `s` that are not left out. -/
abbrev active (pair : ℕ → ℕ × ℕ) (n s : ℕ) : List (ℕ × ℕ) := ((List.range s).map pair).filter (·.2 < n)

/-- What holds of the contents of all places and is kept by `G` holds after the steps. -/
theorem evolve_ifInside {P : List Y → Prop} (keeps : ∀ d, P d.1 → P d.2 → P (G d).1 ∧ P (G d).2) (h : ∀ k, P (x k))
    (s k : ℕ) : P (evolve (ifInside n G pair) i o x s k) := by
  induction s generalizing k with
  | zero => exact h k
  | succ s ih =>
    simp only [evolve, replaced, ifInside, Function.update_apply]
    split_ifs
    exacts [(keeps _ (ih _) (ih _)).2, ih _, (keeps _ (ih _) (ih _)).1, ih _, ih _]

variable (places : ∀ s, (pair s).2 < n → i s = (pair s).1 ∧ i s + o s + 1 = (pair s).2)
include places

private theorem evolve_succ (s : ℕ) : evolve (ifInside n G pair) i o x (s + 1) = if (pair s).2 < n then
    replaced G (pair s).1 (pair s).2 (evolve (ifInside n G pair) i o x s) else evolve (ifInside n G pair) i o x s := by
  split_ifs with inside
  · simp only [evolve, replaced, ifInside, inside, ite_true, (places s inside).2]
    rw [(places s inside).1]
  · simp [evolve, replaced, ifInside, inside]

/-- The steps carry out the operations on the pairs that are not left out. -/
theorem sweep_active [Enc Y] {f} (hf : ∀ x p, p.1 < p.2 → f x p = replaced G p.1 p.2 x) {T} (D : Work T Y) (s : ℕ) :
    sweep f (active pair n s) D = ⟨Row.seen (ifInside n G pair) i o D.row (fun s => (pair s).2 < n)
      (fun s => (pair s).2 < n) D.circuit s, fun t => evolve (ifInside n G pair) i o (D.row t) s⟩ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [sweep] at ih
    simp only [Row.seen, evolve_succ places, sweep, active, List.range_succ, List.map_append, List.filter_append]
    by_cases inside : (pair s).2 < n
    · obtain ⟨first, second⟩ := places s inside
      simp only [List.foldl_append, ih, second]
      simp [inside, first, holdingIf, hf _ _ (show (pair s).1 < (pair s).2 by omega)]
    · simpa [inside, holdingIf] using ih

end

/-! ## Cells that hold the codes of lists of different types -/

section
variable [Enc Y] [Enc.Injective Y]

/-- The list with this code. -/
@[expose] noncomputable def read (v : BinaryTree) : List Y := Function.invFun enc v

@[simp] theorem read_enc (l : List Y) : read (enc l) = l := Function.leftInverse_invFun Enc.Injective.inj l

/-- An operation on two lists, as an operation on their codes. -/
@[expose] noncomputable def onCodes (F : List Y × List Y → List Y × List Y) (d : BinaryTree × BinaryTree) :
    BinaryTree × BinaryTree :=
  (enc (F (read d.1, read d.2)).1, enc (F (read d.1, read d.2)).2)

theorem evolve_onCodes (F : ℕ → List Y × List Y → List Y × List Y) (s : ℕ) :
    evolve (fun s => onCodes (F s)) i o (fun k => enc (x k)) s = fun k => enc (evolve F i o x s k) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext k
    simp only [evolve, ih, replaced, onCodes, read_enc, Function.update_apply, apply_ite enc]

theorem seen_onCodes {T : Type} (F : ℕ → List Y × List Y → List Y × List Y) (x : T → ℕ → List Y) (a b C) (s : ℕ) :
    Row.seen (fun s => onCodes (F s)) i o (fun t k => enc (x t k)) a b C s = Row.seen F i o x a b C s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Row.seen, ih, evolve_onCodes]; rfl

variable {Z : Type} [Enc Z] (f : ℕ → List Y → List Z)

/-- The operation `f s` on the first of two places. -/
@[expose] noncomputable def onFirst (s : ℕ) (d : BinaryTree × BinaryTree) : BinaryTree × BinaryTree :=
  (enc (f s (read d.1)), d.2)

theorem evolve_onFirst (s k : ℕ) : evolve (onFirst f) id (fun _ => 0) (fun k => enc (x k)) s k =
    if k < s then enc (f k (x k)) else enc (x k) := by
  induction s generalizing k with
  | zero => rfl
  | succ s ih =>
    simp only [evolve, replaced, onFirst, Function.update_apply, ih, id, lt_irrefl, ite_false, read_enc]
    grind

/-- The steps carry out the visits. -/
theorem circuit_visit {T} (D : Work T Y) (s : ℕ) : (visit f s D).circuit = Row.seen (onFirst f) id (fun _ => 0)
    (fun t k => enc (D.row t k)) (fun _ => true) (fun _ => false) D.circuit s := by
  simp only [visit]
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Row.seen, holdingIf, cond,
      evolve_onFirst, id, s.lt_succ_self, ite_true]
    rfl

end

/-! ## The network -/

/-- The comparison with the number `s`; those whose second place is not below `n` are left out. -/
@[expose] def prattAt (n s : ℕ) : ℕ × ℕ :=
  (s % n, s % n + 2 ^ (Nat.log 2 n - s / n % (Nat.log 2 n + 1)) * 3 ^ (Nat.log 2 n - s / n / (Nat.log 2 n + 1)))

/-- The number of these comparisons. -/
@[expose] def prattCount (n : ℕ) : ℕ := (Nat.log 2 n + 1) * (Nat.log 2 n + 1) * n

private theorem filter_pass (h n : ℕ) : ((List.range n).map fun v => (v, v + h)).filter (·.2 < n) = pass h (n - h) := by
  rw [congrArg List.range (Nat.add_sub_cancel' (Nat.sub_le n h)).symm, List.range_add, List.map_append,
    List.filter_append, pass, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil] <;> grind

theorem neighbors_eq (n : ℕ) : active (fun s => (s, s + 1)) n n = pass 1 (n - 1) := filter_pass 1 n

theorem pratt_eq (n : ℕ) : active (prattAt n) n (prattCount n) = pratt n := by
  have down : (List.range (Nat.log 2 n + 1)).reverse = (List.range (Nat.log 2 n + 1)).map (Nat.log 2 n - ·) := by
    simpa [← List.range_eq_range'] using List.reverse_range' (s := 0) (n := Nat.log 2 n + 1)
  simp only [active, prattCount, List.range_mul, pratt, down, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.filter_flatMap, List.map_map]
  refine List.flatMap_congr fun u _ => List.flatMap_congr fun v hv => ?_
  rw [← filter_pass]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have ht := List.mem_range.1 ht
  have hv := List.mem_range.1 hv
  have quotient : ((u * (Nat.log 2 n + 1) + v) * n + t) / n = u * (Nat.log 2 n + 1) + v := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]
  have upper : (u * (Nat.log 2 n + 1) + v) / (Nat.log 2 n + 1) = u := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]
  simp [prattAt, quotient, upper, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hv]

/-- PAPER. Proof of Proposition 27.1, Step 2: the network has `n poly(log n)` comparisons. -/
theorem length_pratt_le (n : ℕ) : (pratt n).length ≤ (Nat.log 2 n + 1) ^ 2 * n := by
  rw [← pratt_eq, sq]
  exact (List.length_filter_le ..).trans_eq (by simp [prattCount])

/-- The first of the two places. -/
@[expose] def lower (n s : ℕ) : ℕ := s % n

/-- The number of places between them, cut down to `n - 1` if it is larger. -/
@[expose] def between (n s : ℕ) : ℕ := min ((prattAt n s).2 - (prattAt n s).1) n - 1

private theorem lt_prattAt (n s : ℕ) : (prattAt n s).1 < (prattAt n s).2 := Nat.lt_add_of_pos_right (by positivity)

theorem lower_lt {s : ℕ} (hs : s < prattCount n) : lower n s + between n s + 1 < 3 * n + 2 := by
  have := Nat.mod_lt s (Nat.pos_of_mul_pos_left (hs.trans_le' s.zero_le))
  unfold lower between
  omega

theorem lower_eq {s : ℕ} (h : (prattAt n s).2 < n) :
    lower n s = (prattAt n s).1 ∧ lower n s + between n s + 1 = (prattAt n s).2 := by
  have := lt_prattAt n s
  refine ⟨rfl, ?_⟩
  rw [between, show lower n s = (prattAt n s).1 from rfl]
  omega

variable [Enc Y]

/-- One comparison of the network. -/
@[expose] def inOrder (d : List Y × List Y) : List Y × List Y := if cellKey d.1 ≤ cellKey d.2 then d else (d.2, d.1)

theorem exchange_eq (x : ℕ → List Y) (p : ℕ × ℕ) : exchange x p = replaced inOrder p.1 p.2 x := by
  funext k
  simp only [exchange, replaced, inOrder, Function.update_apply]
  split_ifs <;> simp_all [Equiv.swap_apply_of_ne_of_ne]

/-- One comparison of neighbors. -/
@[expose] def dropFirst (d : List Y × List Y) : List Y × List Y := if cellKey d.1 = cellKey d.2 then ([], d.2) else d

theorem clear_eq (x : ℕ → List Y) (p : ℕ × ℕ) (lt : p.1 < p.2) : clear x p = replaced dropFirst p.1 p.2 x := by
  funext k
  simp only [clear, replaced, dropFirst]
  split_ifs <;> simp only [Function.update_apply] <;> grind

end QL.Network

/-! ## The time -/

namespace QL.Poly

variable {Γ : Ctx} {n s : Γ.ι → ℕ} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {d : ∀ i, List (Y i) × List (Y i)}

private theorem cellKey {l : ∀ i, List (Y i)} (hl : Poly Γ l) : Poly Γ fun i => Network.cellKey (l i) :=
  hl.list_flatMap var.enc.val_prefixCode

theorem inOrder (hd : Poly Γ d) : Poly Γ fun i => Network.inOrder (d i) := by poly [cellKey, bits_le, Network.inOrder]

theorem dropFirst (hd : Poly Γ d) : Poly Γ fun i => Network.dropFirst (d i) := by poly [cellKey, Network.dropFirst]

theorem inRow {l : ∀ i, List (Y i)} (hn : PolyU Γ n) (hl : Poly Γ l) (hs : Poly Γ s) :
    Poly Γ fun i => Network.inRow (n i) (l i) (s i) := by
  poly [Network.inRow]

variable (hn : Poly Γ n)
include hn

theorem prattCount : Poly Γ fun i => Network.prattCount (n i) := by poly [Network.prattCount]

/-- Proof of Proposition 27.1, Step 2: `n` places are sorted with `n poly(β)` comparisons. -/
theorem exists_prattCount_le : ∃ p, PBd Γ p ∧ ∀ i, Network.prattCount (n i) ≤ p i * n i :=
  have levels := ((const 2).un_log hn).un_succ.bd
  ⟨_, levels.mul levels, fun _ => le_rfl⟩

variable (hs : Poly Γ s)
include hs

theorem prattAt : Poly Γ fun i => Network.prattAt (n i) (s i) := by
  have levels := (const 2).un_log hn
  have first : PolyU Γ fun i => Nat.log 2 (n i) - s i / n i % (Nat.log 2 (n i) + 1) :=
    .of_le (by poly) levels fun _ => Nat.sub_le ..
  have second : PolyU Γ fun i => Nat.log 2 (n i) - s i / n i / (Nat.log 2 (n i) + 1) :=
    .of_le (by poly) levels fun _ => Nat.sub_le ..
  exact (hs.nat_mod hn).mk ((hs.nat_mod hn).nat_add (((const 2).nat_pow first).nat_mul ((const 3).nat_pow second)))

theorem lower : Poly Γ fun i => Network.lower (n i) (s i) := hs.nat_mod hn

theorem between : Poly Γ fun i => Network.between (n i) (s i) :=
  (prattAt hn hs).share fun pair => ((pair.snd.nat_sub pair.fst).nat_min hn.weaken).nat_sub (const 1)

end QL.Poly
