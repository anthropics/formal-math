/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Plans.Plan
import Crypto.Lang.Lib.Buffer
import CryptoConsistency.Strings.Functions
import CryptoConsistency.UniformFamilies
import Crypto.Lang.Program.Surface

/-! # The printer of a plan

A program that follows the plan and appends the description of each gate to a buffer. So a family whose gates are
those of a plan is uniform (`Plan.uniform`). -/

namespace Crypto.Complexity.Plans

open Lang Stmt Buffer
open QCirc (gateWords rawWords)
open scoped PolyBd

/-! ## Following the plan -/

/-- A part of the printer at size `n`: it reads the indices of the two innermost loops around it, below `T` and `R`, and
appends to a buffer of `B` words. -/
abbrev Part (n B T R : ℕ) : Type 1 := Stmt noOracle [.nat n, .nat B, .idx T, .idx R] [.vec B, .idx (B + 1)] []

attribute [local index_bound] Affine.eval

/-- Append a word. -/
proc word {n B T R : ℕ} (x : Word) (size n B) (in t : idx T) (in r : idx R) (var out : vec B)
    (var top : idx (B + 1)) using noOracle :=
  push x out top

/-- Append the value of a form in unary. -/
proc form {n B T R : ℕ} (a : Affine) (size n B) (in t : idx T) (in r : idx R) (var out : vec B)
    (var top : idx (B + 1)) using noOracle :=
  let v : idx (a.eval n T R + 1) := a.eval n t r
  pushUnary v out top

/-- A loop: its index becomes the innermost. -/
proc loop {n B T R : ℕ} (m : LenExpr) (body : Part n B R (m.eval n)) (size n B) (in t : idx T) (in r : idx R)
    (var out : vec B) (var top : idx (B + 1)) using noOracle :=
  for i in range (m.eval n) do body r i out top

/-! ## What can be written -/

/-- One polynomial part appends `f n t r` under the indices `t` and `r`, if it fits; it is polynomially long. -/
def Writes (f : ℕ → ℕ → ℕ → List Word) : Prop := ∃ s : ∀ n B T R, Part n B T R,
  (∀ n B T R u u' (t : Fin T) (r : Fin R) (μ : Fin B → Word) l, l.length + (f n t r).length ≤ B →
    ⟦s n B T R⟧ (u, u', t, r, ()) (cells μ l, height B l, ()) =
      .done (cells μ (l ++ f n t r), height B (l ++ f n t r), ())) ∧
  ∀ {T R : ℕ → ℕ}, PolyBd T → PolyBd R → (∀ {B : ℕ → ℕ}, PolyBd B → Poly fun n => s n (B n) (T n) (R n)) ∧
    ∃ b, PolyBd b ∧ ∀ n, ∀ t < T n, ∀ r < R n, (f n t r).length ≤ b n

variable {f g : ℕ → ℕ → ℕ → List Word}

theorem writes_word (x : Word) : Writes fun _ _ _ => [x] :=
  ⟨fun _ _ _ _ => word x, fun _ _ _ _ _ _ t r μ l room => by run_proc [word, den_push μ room],
    fun _ _ => ⟨fun _ => by poly_stmt, _, .const 1, fun _ _ _ _ _ => le_rfl⟩⟩

theorem writes_form (a : Affine) : Writes fun n t r => QCirc.unary (a.eval n t r) := by
  refine ⟨fun _ _ _ _ => form a, fun _ _ _ _ _ _ t r μ l room => ?_, fun {T R} _ _ => ?_⟩
  · run_proc [form]
    rw [den_pushUnary _ _ _ (by simpa using! room)]; rfl
  have : PolyBd fun n => a.eval n (T n) (R n) := by unfold Affine.eval; poly_bd
  exact ⟨fun _ => by poly_stmt, _, this.add (.const 1), fun n t _ r _ => by
    rw [QCirc.length_unary]; unfold Affine.eval; gcongr⟩

theorem Writes.seq : Writes f → Writes g → Writes fun n t r => f n t r ++ g n t r
  | ⟨s, den, poly⟩, ⟨s', den', poly'⟩ => ⟨fun n B T R => .seq (s n B T R) (s' n B T R),
    fun _ _ _ _ _ _ t r μ l room => by
      rw [Stmt.den_seq, den, ITree.done_bind, den', List.append_assoc] <;> grind,
    fun hT hR => have ⟨time, _, hb, le⟩ := poly hT hR; have ⟨time', _, hb', le'⟩ := poly' hT hR
      ⟨fun hB => (time hB).seq (time' hB), _, hb.add hb', fun n t ht r hr =>
        List.length_append ▸ Nat.add_le_add (le n t ht r hr) (le' n t ht r hr)⟩⟩

theorem Writes.flatMap {α : Type} {f : α → ℕ → ℕ → ℕ → List Word} (h : ∀ a, Writes (f a)) :
    ∀ l : List α, Writes fun n t r => l.flatMap (f · n t r)
  | [] => ⟨fun _ _ _ _ => .skip, by simp, fun _ _ => ⟨fun _ => .skip, _, .const 0, fun _ _ _ _ _ => le_rfl⟩⟩
  | a :: l => (h a).seq (flatMap h l)

theorem Writes.loop (m : LenExpr) : Writes f → Writes fun n _ r => (List.range (m.eval n)).flatMap (f n r)
  | ⟨s, den, poly⟩ => by
    refine ⟨fun n B _ R => Plans.loop m (s n B R _), fun n B _ _ _ _ t r μ l room => ?_, fun _ hR => ?_⟩
    · let upTo (i : ℕ) := l ++ (List.range i).flatMap (f n r)
      run_proc [Plans.loop]
      refine forM_eq (fun i => (cells μ (upTo i), height B (upTo i), ())) (by simp [upTo]) (fun i => ?_) rfl
      have := ((List.range_sublist.2 i.2).flatMap (f n r)).length_le
      run_proc [den n _ _ _ _ _ r i μ (upTo i) (by simp [upTo, List.range_succ] at *; omega)]
      simp [upTo, List.range_succ]
    · obtain ⟨time, b, hb, le⟩ := poly hR m.polyBd
      refine ⟨fun hB => by replace time := time hB; poly_stmt, _, m.polyBd.mul hb, fun n _ _ r hr => ?_⟩
      simpa [List.length_flatMap] using List.sum_le_length_nsmul _ (b n)
        (List.forall_mem_map.2 fun i (hi : i ∈ List.range _) => le n r hr i (List.mem_range.1 hi))

/-- The description of the circuit: its width, its gates, a zero. -/
theorem writes_description (P : Plan) :
    Writes fun n _ _ => QCirc.unary (P.width.eval n) ++ (rawWords (P.raw n) ++ [0]) := by
  have item (it : Item) : Writes fun n t r => rawWords [it.eval n t r] := by
    simpa [Item.eval, rawWords, gateWords, List.flatMap_map] using (writes_word _).seq (.flatMap writes_form it.2)
  have rows (L : Rows) : Writes fun n _ t => rawWords (L.unroll n t) := by
    simpa [rawWords, Loop.unroll, List.flatMap_assoc] using (Writes.flatMap item L.body).loop L.count
  have rounds (L : Loop Rows) : Writes fun n _ _ => rawWords (L.unroll n (Rows.unroll n)) := by
    simpa [rawWords, Loop.unroll, List.flatMap_assoc] using (Writes.flatMap rows L.body).loop L.count
  simpa [Plan.raw, rawWords, List.flatMap_assoc] using
    (writes_form (.cst P.width)).seq ((Writes.flatMap rounds P.loops).seq (writes_word 0))

/-! ## The program -/

/-- Start with an empty buffer, with both indices 0; end with the number of bits written. -/
proc start {n B : ℕ} (body : Part n B 1 1) (size n B) (var len : idx (64 * B + 1)) (var out : vec B) using noOracle :=
  var top : idx (B + 1) := 0
  let zero : idx 1 := 0
  body zero zero out top
  len := 64 * top

/-- The printer with a buffer of `poly c n` words. It does not read its input. -/
def printer (c : ℕ) {s : ∀ n, Part n ((LenExpr.poly c).eval n) 1 1} (h : Poly s) : StrAlg (LenExpr.poly c).eval where
  R n := [.nat n, .nat ((LenExpr.poly c).eval n)]
  W _ := []
  bound n := 64 * (LenExpr.poly c).eval n
  layout n := layout%
  body n := start (s n)
  poly := by have := (LenExpr.poly c).polyBd; poly_stmt
  polyBd_bound := by poly_static
  fits _ := le_rfl

/-- A family with the width and the gates of a plan is uniform. -/
public theorem Plan.uniform (P : Plan) {C : ℕ → QCirc} (width : ∀ n, P.width.eval n = (C n).width)
    (gates : ∀ n, P.raw n = (C n).gates.map Placed.raw) : TM2.Uniform C := by
  obtain ⟨s, den, bounds⟩ := writes_description P
  simp only [width, gates, ← QCirc.words_eq] at den bounds
  obtain ⟨time, b, hb, short⟩ := bounds (.const 1) (.const 1)
  obtain ⟨c, hc⟩ := hb.le_poly
  refine .of_length ((printer c (time (LenExpr.poly c).polyBd)).polyTimeStr (.const 1) fun x => ?_)
  have fits : (C x.length).words.length ≤ (LenExpr.poly c).eval x.length :=
    (short _ 0 one_pos 0 one_pos).trans (hc _)
  have printed μ : ⟦start (s x.length ((LenExpr.poly c).eval x.length) 1 1)⟧ {} { len := 0, out := μ } =
      .done { len := ⟨64 * (C x.length).words.length, by omega⟩, out := cells μ (C x.length).words } := by
    run_proc [start, show ⟦s ..⟧ (_, _, ⟨0, _⟩, ⟨0, _⟩, _) (μ, ⟨0, _⟩, _) = _ from
      den _ _ 1 1 () () 0 0 μ [] (by simpa)]
    simp [height, fits]
  refine ⟨_, congrArg (ITree.map _) (printed _), ?_⟩
  refine List.ext_getElem (by simp [QCirc.length_descBits]) fun i hi _ => ?_
  have lt : i / 64 < (C x.length).words.length := by simp at hi; omega
  rw [QCirc.descBits_getElem, List.getElem_map, List.getElem_range, testBit_natOfWords, dite_eq_left (lt.trans_le fits)]
  simp [cells, lt]

end Crypto.Complexity.Plans
