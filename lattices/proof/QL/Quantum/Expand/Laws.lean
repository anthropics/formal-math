/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Rounds
public import QL.Quantum.Expand.Passed
import Batteries.Data.BitVec.Lemmas
public import Crypto.Lang.Program.Rounds
import QL.Comb.List.Blocks
import Crypto.Lang.Program.HostSound
public import QL.Comb.Digits

/-! # The host writes the lines that a query of the guest stands for; the case of templates -/

public section

namespace QL.Expand

open Crypto Crypto.Lang Crypto.Asm Common Machine

/-! ## The programs on the heap -/

/-- A row, one bit a word. -/
@[expose] def spread (n : ℕ) (l : List Bool) : Fin n → Word := fun i => bitW (padTo n l i)

/-- A row that is written behind the first `o` places is read behind them. -/
private theorem take_splice {J o n : ℕ} (fits : o + n ≤ J) (x : Fin J → Word) (l : List Bool) :
    (List.ofFn fun i => decide (splice o x (spread n l) i ≠ 0)).take (o + n) =
      (List.ofFn fun i => decide (x i ≠ 0)).take o ++ List.ofFn (padTo n l) := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_take, List.getElem_ofFn, List.getElem_append, List.length_append, List.length_take,
    List.length_ofFn, min_eq_left (le_of_add_le_left fits), splice] at h₂ ⊢
  split_ifs <;> first | rfl | exact decide_bitW_ne_zero _ | omega

theorem _root_.QL.Machine.Held.small {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M J n : ℕ} {codes top A B c}
    (h : Held (k := 2) (M := M) J codes top A B c) (fits) (k : Fin 2) (q l s m : List Bool) (y) :
    ⟦smallW (Θ := Θ) M J n fits⟧ (spread n q, spread n l, spread n s, spread n m, codes k, top, A, B, (), (), (), ())
      (y, ()) = .done (spread J (answer (c k) J (List.ofFn (padTo n q) ++ List.ofFn (padTo n l) ++
        List.ofFn (padTo n s) ++ List.ofFn (padTo n m))), ()) := by
  obtain ⟨g, hg, room, hc⟩ := h
  have run := den_univ (Θ := Θ) hg (hc k) room (fuel := J) (len := n * 4) le_rfl
  simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at run
  have ones : (fun _ => (1 : Word)) = fun j : Fin J => bitW (j.1 < J) := funext fun j => by simp [bitW]
  have len : splice 0 (fun _ => (0 : Word)) (fun _ : Fin (n * 4) => (1 : Word)) = fun j : Fin J => bitW (j.1 < n * 4) :=
    funext fun j => by by_cases h : j.1 < n * 4 <;> simp [splice, bitW, h]
  have input : (List.ofFn fun i : Fin J => decide (splice (n + n + n) (splice (n + n) (splice n
      (splice 0 (fun _ => (0 : Word)) (spread n q)) (spread n l)) (spread n s)) (spread n m) i ≠ 0)).take (n * 4) =
      List.ofFn (padTo n q) ++ List.ofFn (padTo n l) ++ List.ofFn (padTo n s) ++ List.ofFn (padTo n m) := by
    have first := take_splice (J := J) (o := 0) (n := n) (by omega) (fun _ => 0) q
    rw [Nat.zero_add, List.take_zero, List.nil_append] at first
    rw [show n * 4 = n + n + n + n by omega, take_splice (by omega), take_splice (by omega), take_splice (by omega),
      first]
  run_proc [smallW]
  rw [ones, len, run, input, ← List.append_assoc, ← List.append_assoc]
  rfl

variable {D : Dims} {codes : Fin 2 → Fin D.M → Word} {top : Fin D.M → Word} {A B : Fin D.M → Fin D.M → Word}
  {c : Fin 2 → BinaryTree}

/-! ## A round -/

variable {I : Type} [Enc I] {y : I} {l lines : List (List ℕ)} {w : ℕ}

/-- What the programs are given for the query `y`, the lines `l` of the given circuit and the string `s`. -/
abbrev Dims.given (D : Dims) (fits : (bitsOf y).length ≤ 64 * D.U) (l : List (List ℕ)) (s : List Bool) : Given I D.x :=
  ⟨D.n, D.ω, D.κ, y, l, s, D.number_pos, le_add_right (le_add_right fits), Nat.le_add_left ..⟩

/-- The line that begins a part which is continued, if `r` parts have `N` rounds each. -/
@[expose] def mark (N r i : ℕ) : List (List ℕ) := if i % N = 0 ∧ i + N < r * N then [[6]] else []

variable (D c y l lines w) in
/-- For the query `y` and the lines `l` of the given circuit, the rounds of `r` parts write `lines`, each a short list
and the long piece of its orders; the guest gets the first `w` outcomes. -/
structure Expands (r : ℕ) : Prop where
  query : (bitsOf y).length ≤ 64 * D.U
  outcomes : w ≤ 64 * D.U
  parts : 0 < r ∧ r ≤ 2 ^ D.K
  fit : Fit (5 + D.x) D.ω lines
  rounds : ∃ short orders long : ℕ → List (List ℕ),
    lines = (List.range (r * D.N)).flatMap (fun i => short i ++ long i) ∧ ∀ i < r * D.N,
      (mark D.N r i ++ short i).length ≤ D.L ∧ Orders D.x D.G D.sig D.number_pos l (orders i) (long i) ∧
        answer (c 0) D.J (D.given query l (lowBits (64 * D.ω) i)).rows =
          sheet (5 + D.x) D.ω D.L (mark D.N r i ++ short i, orders i)
  reply : ∀ s, s.length = 64 * D.U → answer (c 1) D.J (D.given query l s).rows = bitsOf (s.take w)

section
variable {ok : Given I D.x → Prop} {turn} {w : I → ℕ} {C r : ℕ} (h : Writes ok turn w c C)
  (steps : (D.n + 2) ^ C ≤ D.J) (query : (bitsOf y).length ≤ 64 * D.U) (outcomes : w y ≤ 64 * D.U)
include h steps outcomes

/-- The two programs give the rounds and the answer. -/
theorem Writes.expands_parts (parts : 0 < r ∧ r ≤ 2 ^ D.K) (fit : Fit (5 + D.x) D.ω lines)
    (good : ∀ s, ok (D.given query l s)) {short orders long : ℕ → List (List ℕ)}
    (all : lines = (List.range (r * D.N)).flatMap fun i => short i ++ long i)
    (each : ∀ i < r * D.N, (mark D.N r i ++ short i).length ≤ D.L ∧
      Orders D.x D.G D.sig D.number_pos l (orders i) (long i) ∧
      ∀ s, turn (D.given query l s) i = (mark D.N r i ++ short i, orders i)) : Expands D c y l lines (w y) r where
  rounds := ⟨short, orders, long, all, fun i hi => ⟨(each i hi).1, (each i hi).2.1,
    (h.round _ i _ (good _) (D.lt_count parts.2 hi) rfl steps).trans (congrArg _ ((each i hi).2.2 _))⟩⟩
  reply s len := h.reply (D.given query l s) _ (outcomes.trans len.ge) (le_add_right (le_add_right len.le)) steps
  query; outcomes; parts; fit

end

/-- The sizes, the given circuit and the programs as a value. -/
abbrev tools (l : List (List ℕ)) (codes : Fin 2 → Fin D.M → Word) (top : Fin D.M → Word)
    (A B : Fin D.M → Fin D.M → Word) : Tools.Val D := { given := rows _ _ l, codes, top, A, B }

private theorem den_smallAt (held : Held D.J codes top A B c) (fits : (bitsOf y).length ≤ 64 * D.U) (s k z) :
    ⟦smallAt D k⟧ (spread _ (bitsOf y), spread _ (spelt (5 + D.x) D.ω (D.κ + 1) l), spread _ s,
      spread _ (.replicate D.ω true), tools l codes top A B) (z, ()) =
      .done (spread _ (answer (c k) D.J (D.given fits l s).rows), ()) := by
  run_proc [smallAt, held.small, Given.rows]

private theorem splice_digits {n k : ℕ} (x : ℕ) : splice 0 (fun _ => (0 : Word))
    (fun i : Fin k => bitW (x.testBit i)) = spread n (lowBits k x) := by
  funext j; by_cases h : j.1 < k <;> simp [splice, spread, padTo, lowBits, h, bitW]

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {x ω L J : ℕ} (u v : List (List ℕ))

theorem den_packSpelt {n : ℕ} (l : List (List ℕ)) (fits z) : ⟦packRecords (Θ := Θ) (n := n) (x := x) (ω := ω)⟧
    ((), (), (), slice 0 _ fits (spread J (spelt (5 + x) ω n l)), ()) (z, ()) = .done (rows _ _ l, ()) :=
  den_packRecords _ (fun i s j => by
    simpa only [slice, spread, padTo, finProdFinEquiv_apply_val, Nat.zero_add] using
      congrArg bitW (getD_spelt l i.2 s.2 j.2)) z

private theorem den_unpackRecords {n : ℕ} (l : List (List ℕ)) (y) :
    ⟦unpackRecords (Θ := Θ) (n := n) (x := x) (ω := ω)⟧ { u := rows _ _ l } { y } =
      .done { y := spread _ (spelt (5 + x) ω n l) } := by
  have one (z : Cells (5 + x) ω) (b) : ⟦unpackRecords.one (Θ := Θ)⟧ { z } { b } = .done
      { b := (Shape.Iso.chunk (5 + x) (64 * ω) .one).inv fun s j => bitW ((natOfWords (z s)).testBit j) } := by
    run_proc [unpackRecords.one, den_unpackBits]
  run_proc [unpackRecords, one]
  refine congrArg (fun y => ITree.done (y, ())) (funext fun k => ?_)
  simp [spread, padTo, spelt, rows, cells, Fin.divNat, Fin.modNat]

private theorem slice_short (h) : slice 0 L h (rows (n := L + 7) (5 + x) ω (u.takeD L [] ++ v)) = rows _ _ u :=
  funext fun i => by simp [slice, rows, List.getD_append, List.getD_takeD, -List.getD_eq_getElem?_getD]

private theorem slice_orders (k h) :
    slice (L + k) 3 h (rows (n := L + 7) (5 + x) ω (u.takeD L [] ++ v)) = rows _ _ (v.drop k) :=
  funext fun i => by simp [slice, rows, List.getElem?_append_right, Nat.add_assoc]

private theorem rows_orders (h) :
    rows (n := L + 7) (5 + x) ω (u.takeD L [] ++ v) ⟨L, h⟩ = cells _ _ (v.getD 0 []) := by
  simp [rows, List.getElem?_append_right]

end

/-- The words that a round writes. -/
@[expose] def flatPart (p : (Fin D.L → Cells (5 + D.x) D.ω) × (Fin D.G → Fin 3 → Cells (5 + D.x) D.ω)) : List Word :=
  flats p.1 ++ flatLong p.2

theorem natOfWords_unit {ω : ℕ} (pos : 0 < ω) :
    natOfWords (Function.update (fun _ => (0 : Word)) (⟨0, pos⟩ : Fin ω) 1) = 1 := by
  have : Function.update (fun _ => (0 : Word)) (⟨0, pos⟩ : Fin ω) 1 = wordsOfNat ω 1 :=
    words_ext fun j i hi => by
      obtain ⟨_ | j, hj⟩ := j
      · rfl
      · simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (show 64 * (j + 1) + i ≠ 0 by omega))]
  rw [this, natOfWords_wordsOfNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

private theorem fit_mark {x ω N r i : ℕ} (pos : 0 < ω) : Fit (5 + x) ω (mark N r i) := by
  have six : 6 < 2 ^ (64 * ω) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos (show 3 ≤ _ by omega))
  unfold mark
  split <;> simp [Fit, six]
  omega

private theorem exists_finRange {n : ℕ} (pos : 0 < n) : ∃ u, List.finRange n = ⟨0, pos⟩ :: u ∧ ∀ i ∈ u, i.1 ≠ 0 := by
  obtain _ | n := n
  · cases pos
  exact ⟨_, List.finRange_succ, by simp⟩

private theorem head_flats {ρ ω n : ℕ} (hρ : 0 < ρ) (hω : 0 < ω) (hn : 0 < n) (u : List (List ℕ)) (ws : List Word) :
    (flats (n := n) (rows ρ ω ([[6]] ++ u)) ++ ws).head? = some 6 := by
  obtain _ | _ := ρ <;> obtain _ | _ := ω <;> obtain _ | _ := n <;>
    simp_all [flats, flat, rows, cells, List.finRange_succ, List.ofFn_succ, wordsOfNat]

/-- Words that begin with `6` begin with the record of the first line. -/
private theorem _root_.QL.Common.Lists.drop {ρ ω : ℕ} {ws v l} (h : Lists ρ ω ws (v :: l)) (pos : 0 < ω)
    (head : ws.head? = some 6) : Lists ρ ω (ws.drop (ρ * ω)) l := by
  cases h with
  | skip _ zero =>
    obtain ⟨_, rfl⟩ := zero
    obtain _ | _ := ω
    · cases pos
    · simp [numbers_eq, List.ofFn_succ, wordsOfNat, wordBits] at head
  | line len _ _ rest => exact List.drop_left' len ▸ rest

/-- The cells of a value in their order. -/
@[expose] def cellList (s : Lang.Shape) (x : s.Val Word) : List Word := List.ofFn (s.cell x)

theorem cellList_vec (n : ℕ) (s : Lang.Shape) (x) :
    cellList (.vec n s) x = (List.finRange n).flatMap fun i => cellList s (x i) := by
  rw [cellList, List.ofFn_mul, List.flatMap_def, ← List.ofFn_eq_map]
  refine congrArg _ (List.ofFn_inj.2 (funext fun i => List.ofFn_inj.2 (funext fun j => ?_)))
  have := finProdFinEquiv.symm_apply_apply (i, j)
  refine .trans ?_ (congrArg (fun p : Fin n × Fin s.size => s.cell (x p.1) p.2) this)
  exact congrArg (Lang.Shape.cell (.vec n s) x) (Fin.ext (by simp [Nat.mul_comm, Nat.add_comm]))

private theorem cellList_prod (s t : Lang.Shape) (x) : cellList (.prod s t) x = cellList s x.1 ++ cellList t x.2 := by
  refine List.ofFn_add.trans (congrArg₂ _ (congrArg _ (funext fun i => ?_)) (congrArg _ (funext fun i => ?_)))
  exacts [Fin.addCases_left i, Fin.addCases_right i]

theorem cellList_vec_one {n : ℕ} (x : Fin n → Word) : cellList (.vec n .one) x = List.ofFn x := by
  rw [cellList_vec, List.ofFn_eq_map, ← List.flatMap_singleton' (List.map ..), List.flatMap_map]; rfl

private theorem toWords_bitsOfWords {n : ℕ} (x : Fin n → Word) : toWords (bitsOfWords (64 * n) x) = List.ofFn x :=
  (ofFn_words _).symm.trans (congrArg _ (wordsOfBits_bitsOfWords x le_rfl))

section
variable {r : ℕ} (held : Held D.J codes top A B c) (h : Expands D c y l lines w r)
include h

private theorem den_rowsP {q : BitVec (64 * D.V)} (hq : IsQuery q y) :
    ⟦rowsP D⟧ (wordsOfBits D.V q, tools l codes top A B) (fun _ => 0, fun _ => 0, fun _ => 0, ()) =
      .done (spread _ (bitsOf y), spread _ (spelt (5 + D.x) D.ω (D.κ + 1) l), spread _ (.replicate D.ω true), ()) := by
  have first (h) : slice 0 (D.κ + 1) h (rows (n := D.G) (5 + D.x) D.ω l) = rows _ _ l :=
    funext fun i => by simp [slice, rows]
  run_proc [rowsP, den_unpackBits, first, den_unpackRecords]
  refine congrArg _ (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)))
  · have short := h.query
    have seen := D.seen.1
    by_cases hj : j.1 < 64 * D.U
    · simp [splice, spread, padTo, hj, hq.2, Common.word, testBit_natOfWords, Nat.mod_lt, Nat.div_add_mod,
        show j.1 / 64 < D.U by omega, show j.1 < 64 * D.V by omega]
    · simp [splice, spread, padTo, hj, bitW, show (bitsOf y).length ≤ j by omega]
  · by_cases hj : j.1 < (D.κ + 1) * ((5 + D.x) * (64 * D.ω)) <;> simp [splice, spread, padTo, hj, bitW, spelt]
  · by_cases hj : j.1 < D.ω <;> simp [splice, spread, padTo, hj, bitW]

include held

/-- The round `i` writes its short list and the long piece of its orders. -/
private theorem exists_piece {short orders long : ℕ → List (List ℕ)} {i : ℕ} {one : Fin D.ω → Word}
    (unit : natOfWords one = 1) (hi : i < r * D.N) (fit : Fit (5 + D.x) D.ω (short i))
    (few : (mark D.N r i ++ short i).length ≤ D.L) (ordered : Orders D.x D.G D.sig D.number_pos l (orders i) (long i))
    (written : answer (c 0) D.J (D.given h.query l (lowBits (64 * D.ω) i)).rows =
      sheet (5 + D.x) D.ω D.L (mark D.N r i ++ short i, orders i)) :
    ∃ out, ⟦roundP D (smallAt D)⟧ (spread _ (bitsOf y), spread _ (spelt (5 + D.x) D.ω (D.κ + 1) l),
        spread _ (.replicate D.ω true), one, tools l codes top A B)
        (wordsOfNat _ i, (fun _ _ _ => 0, fun _ _ _ _ => 0), ()) =
          .done (wordsOfNat _ (i + 1), (rows _ _ (mark D.N r i ++ short i), out), ()) ∧
      Lists (5 + D.x) D.ω (flatPart (rows _ _ (mark D.N r i ++ short i), out))
        (mark D.N r i ++ (short i ++ long i)) := by
  obtain ⟨p, out, piece, lists⟩ := ordered one unit
  have marked : Fit (5 + D.x) D.ω (mark D.N r i ++ short i) := List.forall_mem_append.2 ⟨fit_mark D.number_pos, fit⟩
  refine ⟨out, ?_, List.append_assoc .. ▸ (lists_rows (by omega) marked few).append lists⟩
  run_proc [roundP, den_unpackBits, natOfWords_wordsOfNat, Nat.mod_eq_of_lt (D.lt_count h.parts.2 hi), splice_digits,
    den_smallAt held h.query, written, den_packSpelt, slice_short, slice_orders, rows_orders, piece, unit]

/-- When the rounds have written `out`, it is sent, and the guest gets the first outcomes. -/
private theorem den_partP {q : BitVec (64 * D.V)} (hq : IsQuery q y) {i j : ℕ} {out}
    (write : ⟦writeP D (smallAt D)⟧ (spread _ (bitsOf y), spread _ (spelt (5 + D.x) D.ω (D.κ + 1) l),
      spread _ (.replicate D.ω true), tools l codes top A B) (wordsOfNat _ i,
        fun _ => (fun _ _ _ => 0, fun _ _ _ _ => 0), ()) = .done (wordsOfNat _ j, out, ())) (ans more) :
    let Q := bitsOfWords (64 * D.total) (D.parts.inv out)
    ⟦partP D (smallAt D)⟧ (wordsOfBits D.V q, tools l codes top A B) (ans, wordsOfNat _ i, more, ()) =
      .ask (.call (some (some none))) Q fun a => .done
        (wordsOfBits D.V (Common.word (64 * D.V) (bitsOf (List.ofFn fun i : Fin w => a.getLsbD i))),
          wordsOfNat _ j, bitW (continued Q), ()) := by
  have zero : D.parts.hom (fun _ => (0 : Word)) = fun _ => (fun _ _ _ => (0 : Word), fun _ _ _ _ => (0 : Word)) := rfl
  dsimp only
  run_proc [partP, den_rowsP h hq, zero, write]
  refine congrArg _ (funext fun a => ?_)
  let s : List Bool := List.ofFn fun i : Fin (64 * D.U) => a.getLsbD i
  have outcomes (fits) : splice 0 (fun _ => (0 : Word)) (fun i : Fin (64 * D.U) =>
      bitW ((natOfWords (slice 0 D.U fits (wordsOfBits D.total a))).testBit i)) = spread D.n s := by
    funext j
    by_cases hj : j.1 < 64 * D.U
    · simp [splice, spread, padTo, s, hj, testBit_natOfWords, show j.1 / 64 < D.U by omega, Nat.mod_lt,
        Nat.div_add_mod]
    · simp [splice, spread, padTo, s, hj, bitW]
  have taken : s.take w = List.ofFn fun i : Fin w => a.getLsbD i :=
    List.ext_getElem (by simpa [s] using h.outcomes) (by simp [s])
  run_proc [den_unpackBits, outcomes, den_smallAt held h.query, h.reply s List.length_ofFn, taken]
  have cut (l : List Bool) (fits) : slice 0 (64 * D.V) fits (spread D.J l) = fun i => bitW (padTo _ l i) :=
    funext fun i => by simp [slice, spread, padTo]
  have first (x : Fin D.total → Word) (pos) : continued (bitsOfWords (64 * D.total) x) = (x ⟨0, pos⟩ == 6) := by
    simp [continued, toWords_bitsOfWords, List.head?_eq_getElem?, pos]
  rw [cut, den_packBits, first]
  rfl

/-- The parts: the lines `part p` are listed by the query `Q p`, after a first record if it is continued. -/
private theorem exists_parts {q : BitVec (64 * D.V)} (hq : IsQuery q y) :
    ∃ (part : ℕ → List (List ℕ)) (Q : ℕ → BitVec (64 * D.total)), lines = (List.range r).flatMap part ∧ ∀ p < r,
      (if p + 1 < r then continued (Q p) ∧ Lists (5 + D.x) D.ω ((toWords (Q p)).drop ((5 + D.x) * D.ω)) (part p)
        else Lists (5 + D.x) D.ω (toWords (Q p)) (part p)) ∧ ∀ ans more,
      ⟦partP D (smallAt D)⟧ (wordsOfBits D.V q, tools l codes top A B) (ans, wordsOfNat _ (p * D.N), more, ()) =
        .ask (.call (some (some none))) (Q p) fun a => .done
          (wordsOfBits D.V (Common.word (64 * D.V) (bitsOf (List.ofFn fun i : Fin w => a.getLsbD i))),
            wordsOfNat _ ((p + 1) * D.N), bitW (continued (Q p)), ()) := by
  obtain ⟨short, orders, long, all, each⟩ := h.rounds
  let one : Fin D.ω → Word := Function.update (fun _ => 0) ⟨0, D.number_pos⟩ 1
  have fit i (hi : i < r * D.N) : Fit (5 + D.x) D.ω (short i) := fun v hv =>
    h.fit v (all ▸ List.mem_flatMap_of_mem (List.mem_range.2 hi) (List.mem_append_left _ hv))
  have round i (hi : i < r * D.N) := exists_piece held h (one := one) (natOfWords_unit D.number_pos) hi (fit i hi)
    (each i hi).1 (each i hi).2.1 (each i hi).2.2
  choose! piece round using round
  let out (p : ℕ) (i : Fin D.N) := (rows (n := D.L) (5 + D.x) D.ω (mark D.N r (p * D.N + i) ++ short (p * D.N + i)),
    piece (p * D.N + i))
  have cells p : toWords (bitsOfWords (64 * D.total) (D.parts.inv (out p))) =
      (List.finRange D.N).flatMap fun i => flatPart (out p i) := by
    rw [toWords_bitsOfWords]
    change cellList (.vec D.N D.part) (out p) = _
    simp only [cellList_vec _ (.prod ..), cellList_vec _ (.vec ..), cellList_prod, cellList_vec_one]
    rfl
  refine ⟨fun p => (List.range D.N).flatMap fun i => short (p * D.N + i) ++ long (p * D.N + i),
    fun p => bitsOfWords _ (D.parts.inv (out p)),
    all.trans (by simp [List.range_mul, List.flatMap_assoc, List.flatMap_map]), fun p hp => ?_⟩
  have inside (i : Fin D.N) : p * D.N + i < r * D.N := mul_add_lt hp i.2
  refine ⟨?_, den_partP held h hq ?_⟩
  · have lists := lists_flatMap (l := List.finRange D.N) fun i _ => (round _ (inside i)).2
    have marks (i : Fin D.N) : mark D.N r (p * D.N + i) = if i.1 = 0 ∧ p + 1 < r then [[6]] else [] :=
      if_congr (and_congr_left_iff.2 (fun _ => by simp [Nat.mod_eq_of_lt i.2]) |>.trans (and_congr_right fun zero => by
        rw [zero, add_zero, ← Nat.succ_mul, Nat.mul_lt_mul_right D.rounds_pos])) rfl rfl
    rw [continued, cells]
    simp only [out, marks, ← List.map_coe_finRange_eq_range, List.flatMap_map] at lists ⊢
    split
    · next more =>
      obtain ⟨u, first, later⟩ := exists_finRange D.rounds_pos
      have rest (z : Fin D.N → List (List ℕ)) : (u.flatMap fun i => (if i.1 = 0 then [[6]] else []) ++ z i) =
          u.flatMap z :=
        List.flatMap_congr fun i hi => congrArg (· ++ _) (ite_eq_right (later i hi))
      simp only [first, List.flatMap_cons, more, and_true, ite_true, rest] at lists ⊢
      have head := head_flats (ρ := 5 + D.x) (n := D.L) (by omega) D.number_pos (Nat.succ_pos _) (short (p * D.N + 0))
      simp only [flatPart, List.append_assoc] at lists ⊢
      exact ⟨beq_iff_eq.2 (head _), lists.drop D.number_pos (head _)⟩
    · next last => simpa only [last, and_false, ite_false, List.nil_append] using lists
  · run_proc [writeP]
    rw [forM_pass (x := fun _ => (fun _ _ _ => 0, fun _ _ _ _ => 0)) (y := out p)
      (fun z i => (one, wordsOfNat D.ω (p * D.N + i), z, ())) (by simp [one]) fun i z hz => ?_, Nat.succ_mul]
    · rfl
    run_proc [writeP.round, hz, (round _ (inside i)).1]

/-- On a query of the guest the host sends the parts, which list the lines, and passes on the outcomes. -/
theorem sends_answerP {q : BitVec (64 * D.V)} (hq : IsQuery q y) {Inv : State.Val D → Prop} {link}
    (last : ∀ (Q : BitVec (64 * D.total)) u, Lists (5 + D.x) D.ω (toWords Q) u → u ⊆ lines → ¬continued Q)
    (linked : ∀ (e : BitVec (64 * D.total) × _) (es : List (BitVec (64 * D.total) × _)), es.length + 1 = r →
      ¬continued e.1 → (∀ p ∈ es, continued p.1) → Lists (5 + D.x) D.ω
        (es.reverse.flatMap (fun p => (toWords p.1).drop ((5 + D.x) * D.ω)) ++ toWords e.1) lines →
      link (q, Common.word (64 * D.V) (bitsOf (List.ofFn fun i : Fin w => e.2.getLsbD i))) (e :: es))
    {inp gin gout qa} (asked : slice 0 D.V (by omega) qa = wordsOfBits D.V q)
    (kept : ∀ ans count sent more, Inv { gin, gout, qa, ans, count, sent, more, codes, top, A, B })
    (ans count sent more) : Sends Inv link q [] ((⟦answerP D (smallAt D)⟧ ({ inp, given := rows _ _ l } : Input.Val D)
      ({ gin, gout, qa, ans, count, sent, more, codes, top, A, B } : State.Val D)).map
        fun s : State.Val D => (bitsOfWords _ s.ans, s)) := by
  obtain ⟨part, Q, all, each⟩ := exists_parts held h hq
  let read : Input.Val D := { inp, given := rows _ _ l }
  suffices loop : ∀ fuel p (es : List (BitVec (64 * D.total) × _)) ans sent more, p < r → r ≤ p + fuel →
      es.length = p → (∀ e ∈ es, continued e.1) → Lists (5 + D.x) D.ω
        (es.reverse.flatMap fun e => (toWords e.1).drop ((5 + D.x) * D.ω)) ((List.range p).flatMap part) →
      Lang.natOfBits sent = p → more 0 ≠ 0 → Sends Inv link q es ((whileM ((going D).eval read)
        (⟦sendP D (smallAt D)⟧ read) fuel
        ({ gin, gout, qa, ans, count := wordsOfNat _ (p * D.N), sent, more, codes, top, A, B } : State.Val D)).map
          fun s : State.Val D => (bitsOfWords _ s.ans, s)) by
    have start :=
      loop (2 ^ D.K) 0 [] ans (fun _ => 0) ![1, 0] h.parts.1 (h.parts.2.trans_eq (zero_add _).symm) rfl nofun
      .nil (by simp [Lang.natOfBits]) (by decide)
    rw [answerP, Stmt.den_seq, den_openP, ITree.done_bind, Stmt.den_while]
    simpa using start
  intro fuel
  induction fuel with
  | zero => omega
  | succ fuel ih =>
    intro p es ans sent more lt fueled len marked lists counted on
    obtain ⟨listed, run⟩ := each p lt
    obtain ⟨sent', d, carried, step⟩ := den_sendP (P := smallAt D) read
      ({ gin, gout, qa, ans, count := wordsOfNat _ (p * D.N), sent, more, codes, top, A, B } : State.Val D)
    rw [whileM_succ (by exact (eval_going ..).2 on), step]
    dsimp only [State.Val.sent, State.Val.qa, State.Val.ans, State.Val.count, State.Val.more] at carried ⊢
    rw [asked, run]
    split at listed
    · next further =>
      obtain rfl : d = false := by
        have := h.parts.2
        cases d
        exacts [rfl, by simp at carried; omega]
      refine .more fun a => ih (p + 1) ((Q p, a) :: es) _ sent' _ further (by omega) (congrArg _ len)
        (List.forall_mem_cons.2 ⟨listed.1, marked⟩) ?_ (by simpa [counted] using carried) (by simp [listed.1, bitW])
      simpa [List.range_succ] using lists.append listed.2
    · obtain rfl : r = p + 1 := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at all
      have ends := last _ _ listed (all ▸ List.subset_append_right ..)
      have stop (s : State.Val D) (off : s.more 0 = 0) :
          whileM ((going D).eval read) (⟦sendP D (smallAt D)⟧ read) fuel s = .done s :=
        whileM_of_false (Bool.eq_false_iff.2 fun on => (eval_going ..).1 on off)
      simp only [ITree.map_ask, ITree.ask_bind, ITree.map_done, ITree.done_bind]
      conv in whileM .. => rw [stop _ (by cases d <;> simp [ends, bitW])]
      simp only [ITree.map_done, bitsOfWords_wordsOfBits _ (min_self (64 * D.V)).le,
        BitVec.setWidth_eq]
      exact .last fun a => ⟨linked (Q p, a) es (congrArg _ len) ends marked (all ▸ lists.append listed), kept ..⟩

end

/-! ## Templates -/

variable {G : Type} [Gates G] [Enc G] {T : Template G} {V : QuantumCircuit G} {C : ℕ}

private theorem copyLine_lines (inv : Bool) (f τ : ℕ → ℕ) :
    ((bif inv then V.lines.zipIdx.reverse else V.lines.zipIdx).flatMap fun p => copyLine inv f 0 0 (τ p.2) p.1) =
      (bif inv then V.gates.reverse else V.gates).map (gateLine inv fun q => f q) := by
  have one (s : Placed (V.inputQubits + V.outputQubits + V.otherQubits) G
      ⊕ Fin (V.inputQubits + V.outputQubits + V.otherQubits)) :
      copyLine inv f 0 0 0 (Sum.elim (gateLine false Fin.val) (fun i => [3, 0, i.1]) s) =
      s.getLeft?.toList.map (gateLine inv fun q => f q) := by
    cases s <;> cases inv <;> simp [copyLine, gateLine, List.map_ofFn, Function.comp_def]
  have head : copyLine inv f 0 0 0 [4, 0, V.inputQubits, V.outputQubits, V.otherQubits] = [] := rfl
  have target (p : List ℕ × ℕ) : copyLine inv f 0 0 (τ p.2) p.1 = copyLine inv f 0 0 0 p.1 := by simp [copyLine]
  have plain : (bif inv then V.lines.zipIdx.reverse else V.lines.zipIdx).map (·.1) =
      bif inv then V.lines.reverse else V.lines := by cases inv <;> simp [List.map_reverse]
  rw [funext target, ← List.flatMap_map (f := Prod.fst) (g := copyLine inv f 0 0 0), plain]
  generalize copyLine inv f 0 0 0 = line at one head
  cases inv <;> simp only [Bool.cond_false, Bool.cond_true, QuantumCircuit.gates, ← List.filterMap_reverse] <;>
    simp [QuantumCircuit.lines, List.flatMap_map, one, ← List.map_reverse, List.filterMap_eq_flatMap_toList,
      List.map_flatMap, head]

theorem _root_.QL.Common.Template.wires_le (T : Template G) : T.qubits ≤ (bitsOf T).length := by
  have : T.qubits < leafCount (unary T.qubits) := by
    simp
  have : leafCount (unary T.qubits) ≤ leafCount T := Nat.le_add_right ..
  have := leafCount_le_length_bitsOf T
  omega

variable [Gates.Matrices G] [Letters G]

/-- The sizes suffice for the template `T` and the circuit `V`. -/
structure Suits (D : Dims) (T : Template G) (V : QuantumCircuit G) : Prop where
  wf : T.WellFormed V.inputQubits V.outputQubits
  query : (bitsOf T).length ≤ 64 * D.U
  given : V.size + 1 ≤ D.G
  fit : Fit (5 + D.x) D.ω (Expand.lines T V)
  fitGiven : Fit (5 + D.x) D.ω V.lines

/-- The long piece is written as the orders say. -/
private theorem Suits.orders (h : Suits D T V) (l : Long) (fit : Fit (5 + D.x) D.ω ((frame T V).long V.gates l)) :
    Orders D.x D.G D.sig D.number_pos V.lines ((frame T V).orders D.ω l) ((frame T V).long V.gates l) := by
  have size := h.given
  have count := D.count.2
  rw [QuantumCircuit.size] at size
  cases l with
  | none => exact .none
  | chain back k =>
    refine .pattern back (fun _ => rfl) (fun j i s => ?_) fit (show V.otherQubits < _ by omega) count
    rcases i with _ | _ | _ | i <;> rcases s with _ | _ | _ | _ | _ | s <;> rfl
  | swap c k k' =>
    refine .pattern false (fun _ => rfl) (fun j i s => ?_) fit (show V.otherQubits < _ by omega) count
    rcases i with _ | _ | _ | i <;> rcases s with _ | _ | _ | _ | _ | s <;> rfl
  | copy inv k =>
    rw [Frame.long, ← copyLine_lines inv _ (0 + ·)] at fit ⊢
    refine .copy inv (by simp [QuantumCircuit.lines]; omega) h.fitGiven
      ?_ (show V.inputQubits + V.outputQubits < _ by omega) (fun q => ?_)
      (fun _ _ => rfl) fit
    · simp only [QuantumCircuit.lines, List.forall_mem_cons, List.forall_mem_map]
      exact ⟨by simp, by rintro (_ | _) - <;> simp [gateLine]⟩
    · simp only [Frame.place, frame, Frame.port, Frame.hidden]
      by_cases below : q < V.inputQubits + V.outputQubits <;> simp only [below, ite_true, ite_false]
      · simp [Nat.add_comm]
      · rw [← Nat.add_mod_left (2 ^ (64 * D.ω)) (_ + (q - _))]
        congr 1
        omega

theorem Suits.wires (h : Suits D T V) : T.qubits ≤ 64 * D.U := T.wires_le.trans h.query

private theorem Suits.length_third (h : Suits D T V) {s} (hs : s ∈ T.steps) (φ : ℕ) :
    ((frame T V).third s φ).1.length ≤ 3 * T.qubits + 1 := by
  have wf := h.wf s hs
  unfold Frame.third
  cases s with
  | call inv ins outs k =>
    have : ins.length + outs.length ≤ T.qubits := by simpa using wf.2.2.length_le_card
    split_ifs <;> simp [Frame.parts, Frame.plug, List.length_flatMap] <;> omega
  | _ => split_ifs <;> simp [Frame.parts]

theorem Suits.frame_given (h : Suits D T V) (s) : (D.given h.query V.lines s).frame = frame T V := by
  have small := (h.fitGiven _ List.mem_cons_self).2
  simp [Given.frame, Given.entry, frame, QuantumCircuit.lines, Nat.mod_eq_of_lt, small]

/-- The rounds write the lines of the template, if its steps are cut into short groups of gates and a last step. -/
theorem Suits.expands_groups (h : Suits D T V) {u : ℕ → List _} {R r : ℕ} {turn} (thrice : r * D.N = 3 * R + 1)
    (parts : r ≤ 2 ^ D.K) (whole : (List.range R).flatMap u = T.steps)
    (gates : ∀ j < R, ∀ s ∈ (u j).dropLast, isOther s = false) (short : ∀ j < R, (u j).length + 3 * T.qubits + 2 ≤ D.L)
    (writes : Writes (I := Template G) (x := D.x) ⊤ turn (·.qubits) c C) (steps : (D.n + 2) ^ C ≤ D.J)
    (turned : ∀ s, ∀ i < r * D.N, turn (D.given h.query V.lines s) i =
      ((frame T V).round u i).map (mark D.N r i ++ ·) ((frame T V).orders D.ω)) :
    Expands D c T V.lines (Expand.lines T V) T.qubits r := by
  have all : _ = Expand.lines T V := thrice ▸ whole ▸ (frame T V).flatMap_round V.gates gates
  refine writes.expands_parts steps h.query h.wires ⟨Nat.pos_of_mul_pos_right (by omega : 0 < r * D.N), parts⟩ h.fit
    (fun _ => trivial) all.symm fun i hi => ⟨?_, h.orders _ fun v hv => h.fit v ?_, (turned · i hi)⟩
  · have marked : (mark D.N r i).length ≤ 1 := by unfold mark; split <;> simp
    have := h.wires
    have := D.facts
    rw [List.length_append]
    refine (Nat.add_le_add_right marked _).trans ?_
    unfold Frame.round
    split
    · simp [Frame.head, frame, Dims.L]; omega
    have lt : (i - 1) / 3 < R := by omega
    have := length_thirds (φ := (i - 1) % 3) (gates _ lt) fun s hs =>
      h.length_third (whole ▸ List.mem_flatMap_of_mem (List.mem_range.2 lt) hs) _
    have := short _ lt
    omega
  · exact all ▸ List.mem_flatMap_of_mem (List.mem_range.2 hi) (List.mem_append_right _ hv)

/-- The case of one part, with three rounds for each step. -/
theorem Suits.expands (h : Suits D T V) {R : ℕ} (thrice : D.N = 3 * R + 1) (rounds : T.steps.length ≤ R)
    (writes : Writes (I := Template G) (x := D.x) ⊤ Given.turn (·.qubits) c C)
    (steps : (D.n + 2) ^ C ≤ D.J) : Expands D c T V.lines (Expand.lines T V) T.qubits 1 := by
  have := h.wires
  have := D.facts
  refine h.expands_groups ((one_mul _).trans thrice) Nat.one_le_two_pow (List.flatMap_range_getElem? rounds)
    (fun j _ => ?_) (fun j _ => ?_) writes steps fun s i _ => by simp [Given.turn, h.frame_given, mark, Function.id_def]
  all_goals cases T.steps[j]? <;> simp [Dims.L]
  all_goals omega

/-! ## The queries of the host pay for the answers -/

open Crypto.Comp
/-- The weight `b` for a query, none for a record or a coin. -/
@[expose] def forQuery (b : ℕ) : Prices (Adjoin (Adjoin (Adjoin Empty))) Empty
  | .inl (some (some none)) => b
  | _ => 0

/-- A path without the records comes from a path with the same queries. -/
theorem path_of_mute_queries {W : ℕ} {α : Type} {t : Comp (Rec (oracleAndCoin W)) α} {es a} (b : ℕ)
    (p : (mute t).Path es a) :
    ∃ es', t.Path es' a ∧ Trace.weight (Eff.charge (oracleAndCoin W).prices) es ≤
      Trace.weight (Eff.charge (recording (oracleAndCoin W)).prices) es' ∧
      Trace.weight (Eff.count (forQuery b)) es' = Trace.counts es (.inl (some none)) * b := by
  obtain ⟨es', _, p', same⟩ := path_of_mute_records p
  refine ⟨es', p', (Nat.le_add_right ..).trans (same _ _ fun e => by cases e <;> rfl).ge, ?_⟩
  rw [same (Eff.count fun x => forQuery b (x.map some id)) _ fun e => by cases e <;> rfl, ← Trace.sum_mul_counts,
    Finset.sum_eq_single (.inl (some none)) (by rintro ((_ | _ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩) <;> simp [forQuery]) (by simp)]
  simp [Eff.count, forQuery, Nat.mul_comm]

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Lang.Ctx} {Q : List Lang.Shape} {p : Crypto.Eff Ω Ξ → ℕ} {b : ℕ}

/-- A local variable does not change the events of a run. -/
private theorem le_weight_letW {k} {e : Exp R W k} {s : Stmt Θ R (k :: W) Q}
    (h : ∀ r w es a, (⟦s⟧ r w).Path es a → b ≤ Trace.weight p es) (r w es a) (path : (⟦s.letW e⟧ r w).Path es a) :
    b ≤ Trace.weight p es := by
  obtain ⟨_, inner, -⟩ := ITree.path_map.1 path
  exact h _ _ _ _ inner

/-- A local constant does not change the events of a run. -/
private theorem le_weight_letR {k} {e : Exp R W k} {s : Stmt Θ (k :: R) W Q}
    (h : ∀ r w es a, (⟦s⟧ r w).Path es a → b ≤ Trace.weight p es) (r w es a) (path : (⟦s.letR e⟧ r w).Path es a) :
    b ≤ Trace.weight p es := h _ _ _ _ path

/-- The events of either statement are among those of the sequence. -/
private theorem le_weight_seq {s t : Stmt Θ R W Q} (h : (∀ r w es a, (⟦s⟧ r w).Path es a → b ≤ Trace.weight p es) ∨
    ∀ r w es a, (⟦t⟧ r w).Path es a → b ≤ Trace.weight p es) (r w es a) (path : (⟦s.seq t⟧ r w).Path es a) :
    b ≤ Trace.weight p es := by
  obtain ⟨_, _, _, first, second, rfl⟩ := ITree.path_bind.1 path
  rw [Trace.weight_append]
  exact h.elim (fun h => le_add_right (h _ _ _ _ first)) fun h => le_add_left (h _ _ _ _ second)

end

variable {D : Dims} {P : SmallCode D}

/-- Whatever the guest asks, a part is sent. -/
private theorem asks_partP {r w es a} (b : ℕ) (path : (⟦partP D P⟧ r w).Path es a) :
    b ≤ Trace.weight (Eff.count (forQuery b)) es := by
  suffices ∀ r w es a, (⟦partP D P⟧ r w).Path es a → b ≤ Trace.weight _ es from this r w es a path
  unfold partP
  -- `partP` unfolds to four constants, six variables and its statements, of which the fourth is the `ask`.
  iterate 4 refine le_weight_letR ?_
  iterate 6 refine le_weight_letW ?_
  iterate 3 refine le_weight_seq (.inr ?_)
  refine le_weight_seq (.inl fun r w es a path => ?_)
  obtain ⟨_, _, rfl, -⟩ := ITree.path_ask.1 path
  exact Nat.le_add_right ..

/-- The parts that the host sends pay for the answer to a query, `b` each; records and coins cost their price. -/
theorem covers_serve {u t T₀ T b : ℕ} {E : Env} {A : Bounds} (hy : Suffice D.M u t) (ht : 64 * D.work u ≤ t)
    (hP : ∀ k, (P k).Fits t (2 * u)) (wires : E.Q = []) (within : A.Within T₀ 0 0)
    (hT : T₀ + t + 2 ^ 27 * D.work u ≤ T)
    (each : 2 ^ 22 * D.paid u * copyCost T + 3 * (u * opCost T) + 31 * (2 ^ 28 * D.work u) ≤ b) :
    let price := (serve D P).price E A 1
    (serve D P).Covers E A 1 (price - forQuery (price (.inl (some (some none))))) (forQuery b) := by
  intro price
  refine ⟨?_, nofun⟩
  rintro (_ | _ | _ | _ | _)
  iterate 2 exact (serve D P).coversCall_price le_rfl fun _ _ _ _ _ _ => le_rfl
  have := hy.facts
  have := D.facts
  have : D.M = 256 * D.J := rfl
  have work : u ≤ D.work u := le_of_add_le_left (Nat.le_mul_of_pos_right _ D.N.succ_pos)
  have paid : u ≤ D.paid u := le_of_add_le_left (Nat.le_mul_of_pos_right _ D.N.succ_pos)
  rw [show (price - forQuery (price (.inl (some (some none))))) (.inl (some (some none))) = 0 from Nat.sub_self _]
  refine .of_rounds (φ := State.Val.parts) (I := fun _ (s : State.Val D) => s.more 0 ≠ 0 → s.more 1 = 0) (v := u)
    (fun r (s : State.Val D) =>
      den_openP r s ▸ .done ⟨fun _ => rfl, ?_, (eval_going ..).2 (show (1 : Word) ≠ 0 by decide)⟩)
    (fun r (s : State.Val D) inv on => (all_sendP r s).of_path fun es s' path => ?_)
    (fits_openP hy) (fits_sendP hy ht hP) ?_ ?_ (congrArg _ wires) within ⟨by omega, hT⟩
    (le_trans (by gcongr <;> omega) each)
  · simp [State.Val.parts, Lang.natOfBits]
  · obtain ⟨counted, stop⟩ := (all_sendP r s).path path
    refine ⟨stop, counted.trans (by simp [State.Val.parts, inv ((eval_going r s).1 on)]), ?_⟩
    obtain ⟨_, _, -, run⟩ := den_sendP (P := P) r s
    obtain ⟨_, sent, -⟩ := ITree.path_map.1 (run ▸ path)
    exact asks_partP _ sent
  · simp only [going]
    side
  · simp only [Src.Points]
    side

end QL.Expand
