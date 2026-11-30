/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Laws
import QL.Quantum.Listing.Read.Kinds

/-! # Rounds for the calls, tests and exchanges of a template, and for long rows of gates

The steps are cut after each step that is not a gate and at the multiples of a number `M`. Three rounds write the steps
between two cuts, so that a gate does not cost a pass over the given circuit. -/

public section

namespace QL.Expand

open Crypto Common

section
variable {α : Type} (q : α → Bool) (M : ℕ) (l : List α) (k : ℕ)

/-- The largest number below `2 ^ k` with `P`, digit by digit, if `P` holds up to some number. -/
@[expose] def seek (P : ℕ → Bool) (k : ℕ) : ℕ :=
  (List.range k).foldr (fun b p => if P (p + 2 ^ b) then p + 2 ^ b else p) 0

private theorem seek_from {P : ℕ → Bool} (k s : ℕ) (start : P s) (stop : ¬P (s + 2 ^ k)) :
    let r := (List.range k).foldr (fun b p => if P (p + 2 ^ b) then p + 2 ^ b else p) s
    P r ∧ ¬P (r + 1) := by
  induction k generalizing s with
  | zero => exact ⟨start, stop⟩
  | succ k ih =>
    simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    by_cases half : P (s + 2 ^ k)
    · simpa only [half, ite_true] using ih _ half (by rwa [add_assoc, ← two_mul, ← pow_succ'])
    · simpa only [half, Bool.false_eq_true, ite_false] using ih _ start half

/-- The list is cut at the multiples of `M` and after the members with `q`; the number of cuts up to the place `p`. -/
@[expose] def cuts (p : ℕ) : ℕ := p / M + (l.take p).countP q

/-- The place of the cut number `j`. -/
@[expose] def cut (j : ℕ) : ℕ := if j = 0 then 0 else seek (cuts q M l · < j) k + 1

/-- The members between two cuts. -/
@[expose] def segment (j : ℕ) : List α := (l.drop (cut q M l k j)).take (cut q M l k (j + 1) - cut q M l k j)

variable {q M l k}

private theorem cuts_mono : Monotone (cuts q M l) := fun _ _ le =>
  add_le_add (Nat.div_le_div_right le) ((List.take_sublist_take_left le).countP_le)

private theorem lt_cut_iff (pos : 0 < M) {j : ℕ} (hj : j * M ≤ 2 ^ k) (p : ℕ) :
    p < cut q M l k j ↔ cuts q M l p < j := by
  unfold cut
  split
  · omega
  have far : j ≤ cuts q M l (0 + 2 ^ k) := le_add_right ((Nat.le_div_iff_mul_le pos).2 (by omega))
  obtain ⟨below, above⟩ := seek_from (P := (cuts q M l · < j)) k 0 (by simp [cuts]; omega) (by simpa using far)
  exact ⟨fun lt => (cuts_mono (Nat.le_of_lt_succ lt)).trans_lt (of_decide_eq_true below),
    fun lt => not_le.1 fun le => above (decide_eq_true ((cuts_mono le).trans_lt lt))⟩

variable (pos : 0 < M) {j : ℕ} (hj : (j + 1) * M ≤ 2 ^ k)
include pos hj

private theorem cut_le_succ : cut q M l k j ≤ cut q M l k (j + 1) := le_of_forall_lt fun p lt =>
  (lt_cut_iff pos hj p).2 (((lt_cut_iff pos (le_trans (by gcongr; omega) hj) p).1 lt).trans j.lt_succ_self)

/-- No cut lies inside a segment. -/
private theorem cuts_eq {p : ℕ} (le : cut q M l k j ≤ p) (lt : p < cut q M l k (j + 1)) : cuts q M l p = j :=
  (Nat.le_of_lt_succ ((lt_cut_iff pos hj p).1 lt)).antisymm
    (not_lt.1 (mt (lt_cut_iff pos (le_trans (by gcongr; omega) hj) p).2 (not_lt.2 le)))

private theorem cut_succ_sub_le : cut q M l k (j + 1) - cut q M l k j ≤ M := by
  by_contra! long
  have first := cuts_eq (q := q) (l := l) pos hj le_rfl (by omega)
  have later := cuts_eq (q := q) (l := l) (p := cut q M l k j + M) pos hj (by omega) (by omega)
  have := (List.take_sublist_take_left (l := l) (Nat.le_add_right (cut q M l k j) M)).countP_le (p := q)
  rw [cuts, Nat.add_div_right _ pos] at later
  rw [cuts] at first
  omega

/-- Only the last member of a segment may have `q`. -/
private theorem not_of_mem_dropLast : ∀ s ∈ (segment q M l k j).dropLast, q s = false := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  simp only [segment, List.length_dropLast, List.length_take, List.length_drop] at hi
  have here := cuts_eq (q := q) (l := l) (p := cut q M l k j + i) pos hj (by omega) (by omega)
  have next := cuts_eq (q := q) (l := l) (p := cut q M l k j + i + 1) pos hj (by omega) (by omega)
  have := Nat.div_le_div_right (c := M) (Nat.le_succ (cut q M l k j + i))
  rw [cuts, List.take_succ_eq_append_getElem (by omega), List.countP_append, List.countP_singleton] at next
  rw [cuts] at here
  simp only [segment, List.getElem_dropLast, List.getElem_take, List.getElem_drop]
  by_contra yes
  rw [ite_eq_left (by simpa using yes)] at next
  simp only [Nat.succ_eq_add_one] at this
  omega

omit hj in
private theorem flatMap_segment {R : ℕ} (hR : R * M ≤ 2 ^ k) :
    (List.range R).flatMap (segment q M l k) = l.take (cut q M l k R) := by
  induction R with
  | zero => simp [cut]
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, ih (le_trans (by gcongr; omega) hR), List.flatMap_singleton, segment,
      ← List.take_add, Nat.add_sub_cancel' (cut_le_succ pos hR)]

omit hj in
/-- After enough cuts the list has ended. -/
private theorem length_le_cut (hj : j * M ≤ 2 ^ k) (many : l.length / M + l.countP q < j) : l.length ≤ cut q M l k j :=
  ((lt_cut_iff pos hj _).2 (by simpa [cuts] using many)).le

end

section
variable {α : Type}

/-- The number of members with `q` among the first `p` of the list that the blocks unroll to. -/
private def countUpTo (q : α → Bool) (B : List (ℕ × List α)) (p : ℕ) : ℕ := ((List.range B.length).map fun j =>
  let b := B.getD j (0, [])
  let t := min (p - ((B.take j).map fun b => b.1 * b.2.length).sum) (b.1 * b.2.length)
  t / b.2.length * b.2.countP q + (b.2.take (t % b.2.length)).countP q).sum

private theorem countP_take_replicate (q : α → Bool) (l : List α) {k t : ℕ} (h : t ≤ k * l.length) :
    ((List.replicate k l).flatten.take t).countP q = t / l.length * l.countP q + (l.take (t % l.length)).countP q := by
  induction k generalizing t with
  | zero => simp [show t = 0 by omega]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.take_append, List.countP_append,
      ih (by rw [Nat.succ_mul] at h; omega)]
    rcases l.eq_nil_or_concat with rfl | ⟨u, a, e⟩
    · simp
    have pos : 0 < l.length := by simp [e]
    obtain lt | ge := lt_or_ge t l.length
    · simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.sub_eq_zero_of_le lt.le]
    · rw [List.take_of_length_le ge, Nat.div_eq_sub_div pos ge, Nat.mod_eq_sub_mod ge]
      ring

private theorem countUpTo_eq (q : α → Bool) (B : List (ℕ × List α)) (p : ℕ) :
    countUpTo q B p = ((B.flatMap fun b => (List.replicate b.1 b.2).flatten).take p).countP q := by
  induction B generalizing p with
  | nil => simp [countUpTo]
  | cons b B ih =>
    have len : (List.replicate b.1 b.2).flatten.length = b.1 * b.2.length := by simp
    rw [List.flatMap_cons, List.take_append, List.countP_append, List.take_eq_take_min, len, ← ih,
      countP_take_replicate q _ (min_le_right ..), countUpTo, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.map_map]
    simp [countUpTo, Function.comp_def, Nat.sub_sub]

private theorem countP_blocks (q : α → Bool) (B : List (ℕ × List α)) :
    (B.flatMap fun b => (List.replicate b.1 b.2).flatten).countP q = (B.map fun b => b.1 * b.2.countP q).sum := by
  simp [List.countP_flatMap, List.countP_flatten, Function.comp_def]

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {B : ∀ i, List (ℕ × List (α i))} {q : ∀ i, α i → Bool}
  {M k j : Γ.ι → ℕ}

private theorem poly_seek {P : Γ.ι → ℕ → Bool} (hk : PolyU Γ k) (hP : Poly (Γ.all fun _ => ℕ) fun p => P p.1 p.2.1) :
    Poly Γ fun i => seek (P i) (k i) := by
  have le {P : ℕ → Bool} {k : ℕ} (v : List ℕ) (hv : ∀ b ∈ v, b < k) :
      v.foldr (fun b p => if P (p + 2 ^ b) then p + 2 ^ b else p) 0 ≤ v.length * 2 ^ k := by
    induction v with
    | nil => simp
    | cons b v ih =>
      have := ih fun b hb => hv b (.tail _ hb)
      have : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (hv b (.head _)).le
      rw [List.foldr_cons, List.length_cons, Nat.succ_mul]
      generalize v.length * 2 ^ k = x, 2 ^ k = y at *
      split <;> omega
  refine .foldr hk.list_range (.const 0) ?_ ((Small.nat_le (hk.toPoly.nat_mul ((Poly.const 2).nat_pow hk))).mono ?_)
  · have digit : PolyU (Γ.ext (fun _ => ℕ × ℕ) fun i p => ∃ u v, List.range (k i) = u ++ p.1 :: v ∧
        p.2 = v.foldr (fun b p => if P i (p + 2 ^ b) then p + 2 ^ b else p) 0) fun p => p.2.1.1 :=
      .of_le Poly.var.fst hk.weaken fun ⟨_, _, _, _, e, _⟩ => (List.mem_range.1 (by simp [e])).le
    have next := Poly.var.snd.nat_add ((Poly.const 2).nat_pow digit)
    exact ((hP.feed (f := P) Ctx.Le.refl.ext next fun _ => trivial).eq (.const true)).ite' next Poly.var.snd
  · rintro i _ ⟨u, v, e, rfl⟩
    refine (le v fun b hb => List.mem_range.1 (e ▸ by simp [hb])).trans (Nat.mul_le_mul_right _ ?_)
    simpa using (congrArg List.length e).ge.trans' (by simp)

variable (hB : Poly Γ B) (hq : Poly (Γ.all α) fun p => q p.1 p.2.1) (hM : PolyU Γ M) (hk : PolyU Γ k)
include hB hq

private theorem poly_countP :
    Poly Γ fun i => ((B i).flatMap fun b => (List.replicate b.1 b.2).flatten).countP (q i) := by
  simp only [countP_blocks]
  exact Poly.nat_list_sum (hB.list_map (Poly.var.fst.nat_mul
    (Poly.var.snd.list_countP (hq.feed (f := q) Ctx.Le.refl.ext.ext .var fun _ => trivial))))

include hM hk

private theorem poly_cut (hj : Poly Γ j) :
    Poly Γ fun i => cut (q i) (M i) ((B i).flatMap fun b => (List.replicate b.1 b.2).flatten) (k i) (j i) := by
  simp only [cut, cuts, ← countUpTo_eq]
  have count {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {l : ∀ i, List (α (φ i))} (hl : Poly Δ l) :
      Poly Δ fun i => (l i).countP (q (φ i)) := hl.list_countP (hq.feed (f := q) le.ext .var fun _ => trivial)
  refine (hj.eq (.const 0)).ite' (.const 0) ((poly_seek hk ?_).nat_add (.const 1))
  refine (((Poly.var.nat_div hM.toPoly.weaken).nat_add (Poly.nat_list_sum (.list_map (by poly) ?_))).nat_lt
    hj.weaken).decide
  exact ((by poly : Poly _ _).nat_mul (count Ctx.Le.refl.ext⁺ (by poly))).nat_add (count Ctx.Le.refl.ext⁺ (by poly))

/-- A segment is found in the blocks. -/
private theorem poly_segment (hj : Poly Γ j) : Poly Γ fun i =>
    (segment (q i) (M i) ((B i).flatMap fun b => (List.replicate b.1 b.2).flatten) (k i) (j i)).take (M i) := by
  have next := poly_cut hB hq hM hk (hj.nat_add (.const 1))
  refine (((poly_cut hB hq hM hk hj).mk next).let_
    (f := fun i (c : ℕ × ℕ) => (List.range (min (M i) (c.2 - c.1))).filterMap fun n => pick (B i) (c.1 + n))
    ((hM.weaken.un_min_left (by poly)).list_range.list_filterMap (by poly [poly_pick]))).congr fun i => ?_
  simp only [pick_eq, List.filterMap_range_getElem?, segment, List.take_take]

end

/-! ## Templates -/

variable {G : Type} [Gates G] [Enc G] [Gates.Matrices G] [Letters G] {x : ℕ}

/-- The number of rounds, if a segment has at most `M` steps. -/
@[expose] def _root_.QL.Common.Template.rounds (T : Template G) (M : ℕ) : ℕ :=
  3 * (T.steps.length / M + T.others + 1) + 1

/-- The short list and the orders of a round, which is a part; a segment has at most as many steps as a row has bits. -/
abbrev Given.visit (g : Given (Template G) x) (i : ℕ) : List (List ℕ) × List (List ℕ) :=
  (g.frame.round (fun j => (segment isOther g.n g.y.steps (64 * g.ω + g.n) j).take g.n) i).map
    (mark 1 (g.y.rounds g.n) i ++ ·) (g.frame.orders g.ω)

variable (G x) in
theorem exists_writes_visit [Letters.Fast G] : ∃ᵈ (c₀ : BinaryTree) (c₁ : BinaryTree) (C : ℕ),
    Writes (I := Template G) (x := x) ⊤ Given.visit (·.qubits) ![c₀, c₁] C := by
  refine exists_writes (fun g i _ count => ?_) polyU_template_w
  have ω := reads_words g
  let Δ := (seeing g).all fun j => Template.Step (g j).y.qubits (g j).y.registerCount G
  have kind : Poly Δ fun p => (match p.2.1 with | .gate _ => 0 | .call .. => 1 | .zero .. => 2 | .swap .. => 3 : ℕ) :=
    Poly.var.enc.val_hd.of_enc fun p => by cases p.2.1 <;> rfl
  have other : Poly Δ fun p => isOther p.2.1 :=
    (kind.eq (.const 0)).decide.bool_not.congr fun p => by cases p.2.1 <;> rfl
  have steps := poly_segment (q := fun _ => isOther) (poly_blocks (reads_query g)) other (reads_length g)
    (((Poly.un_const 64).un_mul ω).un_add (reads_length g)) (j := fun j => (i j - 1) / 3) (by poly)
  have marked : Poly (seeing g) fun j => mark 1 ((g j).y.rounds (g j).n) (i j) := by
    have all := poly_countP (q := fun _ _ => true) (poly_blocks (reads_query g)) (.const true)
    have others := poly_countP (q := fun _ => isOther) (poly_blocks (reads_query g)) other
    simp only [List.countP_true] at all
    have rounds : Poly (seeing g) fun j => (g j).y.rounds (g j).n := ((Poly.const 3).nat_mul
      (((all.nat_div (reads_length g).toPoly).nat_add others).nat_add (.const 1))).nat_add (.const 1)
    poly [mark]
  have plain := poly_round (u := fun j k => (segment isOther (g j).n (g j).y.steps (64 * (g j).ω + (g j).n) k).take
    (g j).n) (reads_frame g) ω count steps
  exact (marked.list_append plain.fst).mk plain.snd

/-- The rounds write the lines of the template, one part each. -/
theorem Suits.expands_visit {D : Dims} {T : Template G} {V : Common.QuantumCircuit G} {c : Fin 2 → BinaryTree} {C : ℕ}
    (h : Suits D T V) (one : D.N = 1) (rounds : T.rounds D.n ≤ 2 ^ D.K) (spare : 64 * D.U ≤ 2 * D.P)
    (writes : Writes (I := Template G) (x := D.x) ⊤ Given.visit (·.qubits) c C) (steps : (D.n + 2) ^ C ≤ D.J) :
    Expands D c T V.lines (Expand.lines T V) T.qubits (T.rounds D.n) := by
  have facts := D.facts
  have wires := h.wires
  have row : 64 * D.U + D.P < D.n := Nat.lt_add_of_pos_right (by have := D.number_pos; positivity)
  have pos : 0 < D.n := by omega
  let R := T.steps.length / D.n + T.others + 1
  have thrice : T.rounds D.n * D.N = 3 * R + 1 := by rw [one, mul_one]; rfl
  have count : T.rounds D.n * D.N ≤ 2 ^ (64 * D.ω) := (Nat.mul_le_mul_right _ rounds).trans D.count.1
  have room {j} (hj : j ≤ R) : j * D.n ≤ 2 ^ (64 * D.ω + D.n) :=
    pow_add 2 .. ▸ Nat.mul_le_mul (by omega) D.n.lt_two_pow_self.le
  have whole {j} (hj : j < R) : (segment isOther D.n T.steps (64 * D.ω + D.n) j).take D.n = segment _ _ _ _ j :=
    List.take_of_length_le ((List.length_take_le ..).trans (cut_succ_sub_le pos (room hj)))
  refine h.expands_groups (u := fun j => (segment isOther D.n T.steps (64 * D.ω + D.n) j).take D.n) thrice rounds ?_
    (fun j hj => (whole hj).symm ▸ not_of_mem_dropLast pos (room hj))
    (fun j _ => (Nat.add_le_add_right (Nat.add_le_add_right (List.length_take_le ..) _) _).trans ?_) writes steps
    fun s i _ => by rw [Given.visit, h.frame_given, one]
  · rw [List.flatMap_congr fun j hj => whole (List.mem_range.1 hj), flatMap_segment pos (room le_rfl)]
    exact List.take_of_length_le (length_le_cut pos (room le_rfl) (Nat.lt_succ_self _))
  · unfold Dims.L
    omega

end QL.Expand
