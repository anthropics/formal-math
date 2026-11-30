/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Heap
import Crypto.Circuit.Basic
import Mathlib.Algebra.Order.Star.Basic

/-! # An expression evaluated by a loop over its parts

`micro l` evaluates the expressions of the list `l` one after the other, each from parts that come earlier in `l`. Its
text has one place for each operation, which keeps the reversible circuit made from it short. -/

public section

namespace QL.Machine

open Crypto Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M K : ℕ}

/-- The number of the operation and the operands. -/
@[expose] def _root_.QL.TreeEx.args : TreeEx → ℕ × List TreeEx
  | .self => (0, [])
  | .nil => (1, [])
  | .hd e => (2, [e])
  | .tl e => (3, [e])
  | .cons a b => (4, [a, b])
  | .ifNil c a b => (5, [c, a, b])

/-- The operation and the positions of the operands in `l`, one byte each. -/
@[expose] def _root_.QL.TreeEx.word (l : List TreeEx) (e : TreeEx) : Word :=
  .ofNat _ (e.args.1 + 256 * (e.args.2.map l.idxOf).foldr (· + 256 * ·) 0)

/-- Byte `j` of a word. -/
@[expose] def byte (w : Word) (j : ℕ) : Word := (w >>> (8 * j)) &&& 255

/-- All bits set if the words are equal. -/
@[expose] def same (a b : Word) : Word := 0 - weq a b

/-- Adds entry `a` to `x`. -/
@[expose] proc pick (M K : ℕ) (size M) (in a : word) (in regs : vec K (vec M)) (var x : vec M) :=
  for j in range K, g in regs do xorIf (same ↑j a) g x

/-- Adds `x` to entry `a`. -/
@[expose] proc place (M K : ℕ) (size M) (in a : word) (in x : vec M) (var regs : vec K (vec M)) :=
  for j in range K, g in regs do xorIf (same ↑j a) x g

/-- Part number `i`, described by `w`, from the earlier parts in `regs`. -/
@[expose] proc part (M K : ℕ) (in w i : word) (size M) (in s : vec M) (var regs : vec K (vec M)) (var .. Mem M) :=
  var x : vec M
  var y : vec M
  var z : vec M
  var r : vec M
  var c : word := 0
  pick M K (byte w 1) regs x
  pick M K (byte w 2) regs y
  pick M K (byte w 3) regs z
  if byte w 0 = 0 then copy s r
  if byte w 0 = 2 then get A x r
  if byte w 0 = 3 then get B x r
  if byte w 0 = 4 then alloc M x y r
  if byte w 0 = 5 then
    test x c
    xorIf c z r
    xorIf (~~~c) y r
  place M K i r regs

/-- Entry `i - o` of a list of words. -/
@[expose] def lookup {R W : Ctx} (i : WExp R W) (o : ℕ) : List Word → WExp R W
  | [] => .lit 0
  | w :: l => .op .add (.op .mul (.op .eq i (.lit (.ofNat _ o))) (.lit w)) (lookup i (o + 1) l)

/-- Part number `i` of the list with the words `t`. -/
@[expose]
def partOf (M K : ℕ) (t : List Word) : Stmt Θ [.word, .nat M, .vec M] (.data (.vec K (.vec M .one)) :: Mem M) [] :=
  .letR (.word (lookup (.get (.r (.var .z))) 0 t)) (part M K)

/-- All parts, then the one numbered `o`. -/
@[expose] proc microOf (M K : ℕ) (t : List Word) (o : Fin K) (size M) (in s : vec M) (var out : vec M) (var .. Mem M) :=
  var regs : vec K (vec M)
  for i in range K do (partOf M K t) ↑i s regs
  copy regs[o] out

/-- The list has at most 256 entries and operands come before their use. -/
@[expose] def Sorted (l : List TreeEx) : Prop := l.length ≤ 256 ∧ ∀ j : Fin l.length, ∀ e ∈ l[j].args.2, l.idxOf e < j

instance (l : List TreeEx) : Decidable (Sorted l) := inferInstanceAs (Decidable (_ ∧ _))

/-- The procedure for entry `o` of `l`. -/
@[expose] def micro (M : ℕ) (l : List TreeEx) (o : Fin l.length) : Code Θ M :=
    microOf M l.length (l.map (TreeEx.word l)) o

/-! ## Words: table, masks, bytes -/

private theorem ofNat_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = .ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem eval_lookup {R W : Ctx} {i : WExp R W} {r w} {k : ℕ} (hi : i.eval r w = .ofNat _ k) (hk : k < 2 ^ 64)
    (t : List Word) (o : ℕ) (ho : o + t.length ≤ 2 ^ 64) :
    (lookup i o t).eval r w = if o ≤ k then t.getD (k - o) 0 else 0 := by
  induction t generalizing o with
  | nil => simp [lookup]
  | cons a t ih =>
    rw [List.length_cons] at ho
    simp only [lookup, WExp.eval, Op.eval, hi, Src.get, ih (o + 1) (by omega), ofNat_inj hk (show o < _ by omega)]
    rcases Nat.lt_trichotomy k o with h | rfl | h
    · simp [h.ne, h.not_ge, (Nat.lt_succ_of_lt h).not_ge]
    · simp
    · have place : k - o = k - (o + 1) + 1 := by omega
      simp [h.ne', h.le, Nat.succ_le_of_lt h, place]

private theorem same_ofNat {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    0 - bitW (BitVec.ofNat 64 a == .ofNat 64 b) = if a = b then BitVec.allOnes 64 else 0 := by
  by_cases h : a = b <;> simp [h, ofNat_inj ha hb, bitW]
  rfl

private theorem byte_ofNat {a b c d : ℕ} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    let w : Word := .ofNat _ (a + 256 * (b + 256 * (c + 256 * d)))
    byte w 0 = .ofNat _ a ∧ byte w 1 = .ofNat _ b ∧ byte w 2 = .ofNat _ c ∧ byte w 3 = .ofNat _ d := by
  have toNat_byte (w : Word) (j) : (byte w j).toNat = w.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
    rw [byte, ← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight]
    exact toNat_and_mask _ 8
  simp only [← BitVec.toNat_inj, toNat_byte, BitVec.toNat_ofNat, wordBits]
  omega

/-! ## One part -/

/-- Entry `a`, or zero. -/
private def entry (regs : Fin K → Fin M → Word) (a : ℕ) : Fin M → Word := if h : a < K then regs ⟨a, h⟩ else fun _ => 0

private theorem den_pick (hK : K ≤ 256) {a : ℕ} (ha : a < 256) (regs : Fin K → Fin M → Word) :
    ⟦pick (Θ := Θ) M K⟧ { a := .ofNat _ a, regs } { x := fun _ => 0 } = .done { x := entry regs a } := by
  run_proc [pick, fun j : Fin K => same_ofNat (show j.1 < 2 ^ 64 by omega) (show a < 2 ^ 64 by omega)]
  let picked (k : ℕ) : Fin M → Word := if a < k then entry regs a else fun _ => 0
  have picked_all : picked K = entry regs a := by grind [entry]
  congr 2
  refine (foldl_eq picked rfl fun j => funext fun l => ?_).trans picked_all
  by_cases h : j.1 = a
  · subst h
    simp [picked, entry]
  · simp [picked, h]
    grind

private theorem den_place (hK : K ≤ 256) (i : Fin K) {regs : Fin K → Fin M → Word} (hi : regs i = fun _ => 0) (x) :
    ⟦place (Θ := Θ) M K⟧ { a := .ofNat _ i, x } { regs } = .done { regs := Function.update regs i x } := by
  run_proc [place, fun j : Fin K => same_ofNat (show j.1 < 2 ^ 64 by omega) (show i.1 < 2 ^ 64 by omega)]
  congr 2
  funext j l
  obtain rfl | ne := eq_or_ne j i
  · simp [hi]
  · simp [ne, Fin.val_inj]

/-- The part with operation `o` and operands `a`, `b`, `c` puts the result `r` of the operation at place `i`. -/
private theorem den_part (hK : K ≤ 256) {w : Word} {o a b c : ℕ} (i : Fin K) (ho : o < 256) (ha : a < 256)
    (hb : b < 256) (hc : c < 256) (hw : w = .ofNat _ (o + 256 * (a + 256 * (b + 256 * c)))) (s)
    (regs : Fin K → Fin M → Word) (hi : regs i = fun _ => 0) (m m' : Mem.Val M) (r)
    (h : o = 0 ∧ r = s ∧ m' = m ∨ o = 1 ∧ r = (fun _ => 0) ∧ m' = m ∨
      o = 2 ∧ ⟦get (Θ := Θ)⟧ { col := m.A, p := entry regs a } { out := fun _ => 0 } = .done { out := r } ∧ m' = m ∨
      o = 3 ∧ ⟦get (Θ := Θ)⟧ { col := m.B, p := entry regs a } { out := fun _ => 0 } = .done { out := r } ∧ m' = m ∨
      o = 4 ∧ ⟦alloc (Θ := Θ) M⟧ { a := entry regs a, b := entry regs b } (fun _ => 0, m) = .done (r, m') ∨
      o = 5 ∧ m' = m ∧ ∃ p : Prop, ∃ _ : Decidable p, ⟦test (Θ := Θ)⟧ { p := entry regs a } { c := 0 } =
        .done { c := if p then 0 else BitVec.allOnes 64 } ∧ r = if p then entry regs b else entry regs c) :
    ⟦part (Θ := Θ) M K⟧ { w, i := .ofNat _ i, s } (regs, m) = .done (Function.update regs i r, m') := by
  obtain ⟨b₀, b₁, b₂, b₃⟩ := hw ▸ byte_ofNat ho ha hb hc
  unpack m
  simp only [byte, Mem.Val.A, Mem.Val.B] at b₀ b₁ b₂ b₃ h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, p, _, h, rfl⟩
  all_goals
    run_proc [part, b₀, b₁, b₂, b₃, den_pick hK ha, den_pick hK hb, den_pick hK hc]
    clear b₀ b₁ b₂ b₃ hw
    simp +decide only [den, ite_true, ite_false, den_place hK i hi, *]
  · rfl
  · split <;> simp

/-- Part number `i` of a list runs on the word of entry `i`. -/
private theorem den_partOf {l : List TreeEx} (hl : l.length ≤ 256) (i : Fin l.length) (s w) :
    ⟦partOf (Θ := Θ) M l.length (l.map (TreeEx.word l))⟧ (.ofNat _ i, (), s, ()) w =
      ⟦part (Θ := Θ) M l.length⟧ { w := TreeEx.word l l[i], i := .ofNat _ i, s } w := by
  have entry_eq : (l.map (TreeEx.word l)).getD i 0 = TreeEx.word l l[i] := by simp
  rw [partOf, Stmt.den_letR, Exp.eval, eval_lookup (k := i) rfl (by omega) _ _ (by simp; omega)]
  rw [ite_eq_left i.1.zero_le, Nat.sub_zero, entry_eq]

/-- If the earlier places point to the values of the earlier entries, part `i` fills place `i` with that of entry
`i`. -/
private theorem Good.partOf {l : List TreeEx} (hl : Sorted l) (i : Fin l.length) {regs : Fin l.length → Fin M → Word}
    {m : Mem.Val M} {g : Heap} {s : Fin M → Word} {v : BinaryTree} (hm : Good m g) (hs : g.Pts s v) (room : g.top ≤ M)
    (hi : regs i = fun _ => 0) (earlier : ∀ j < i, g.Pts (regs j) (l[j].eval v)) :
    ∃ r, ∃ m' : Mem.Val M, ∃ g', ⟦partOf (Θ := Θ) M l.length (l.map (TreeEx.word l))⟧ (.ofNat _ i, (), s, ())
      (regs, m) =
      .done (Function.update regs i r, m') ∧ Good m' g' ∧ g.Ext 1 g' ∧ g'.Pts r (l[i].eval v) := by
  have short : l.length ≤ 256 := hl.1
  have before (e) (he : e ∈ l[i].args.2) : l.idxOf e < l.length := (hl.2 i e he).trans i.2
  have small (e) (he : e ∈ l[i].args.2) : l.idxOf e < 256 := (before e he).trans_le short
  have known (e) (he : e ∈ l[i].args.2) : g.Pts (entry regs (l.idxOf e)) (e.eval v) := by
    simpa [entry, before e he] using earlier ⟨_, before e he⟩ (hl.2 i e he)
  rw [den_partOf short]
  clear before
  generalize l[i] = e at *
  have unused : 0 < 256 := by decide
  have runs {o a b c : ℕ} (ho : o < 256) (ha : a < 256) (hb : b < 256) (hc : c < 256) :=
    den_part (Θ := Θ) short i ho ha hb hc rfl s regs hi m
  cases e with
    simp only [TreeEx.args, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_eq, or_false] at small known
  | self => exact ⟨s, m, g, runs unused unused unused unused m s (by simp), hm, .refl _, hs⟩
  | nil => exact ⟨_, m, g, runs (o := 1) (by decide) unused unused unused m _ (by simp), hm, .refl _, g.pts_nil⟩
  | hd e =>
    obtain ⟨a, b, gets, ha, -⟩ := hm.get (Θ := Θ) known
    exact ⟨a, m, g, runs (o := 2) (by decide) small unused unused m a (by simp [gets]), hm, .refl _, ha⟩
  | tl e =>
    obtain ⟨a, b, gets, -, hb⟩ := hm.get (Θ := Θ) known
    exact ⟨b, m, g, runs (o := 3) (by decide) small unused unused m b (by simp [gets]), hm, .refl _, hb⟩
  | cons a b =>
    obtain ⟨r, m', g', allocs, rest⟩ := hm.alloc (Θ := Θ) known.1 known.2 room fun _ => 0
    refine ⟨r, m', g', runs (o := 4) (by decide) small.1 small.2 unused m' r ?_, rest⟩
    simp only [allocs]
    simp
  | ifNil c a b =>
    obtain ⟨small_c, small_a, small_b⟩ := small
    obtain ⟨hc, ha, hb⟩ := known
    refine ⟨_, m, g, runs (o := 5) (by decide) small_c small_a small_b m _
      (.inr <| .inr <| .inr <| .inr <| .inr ⟨rfl, rfl, _, _, hm.test hc 0, rfl⟩), hm, .refl _, ?_⟩
    rw [TreeEx.eval]
    split
    · exact ha
    · exact hb

/-! ## All parts -/

theorem does_micro {l : List TreeEx} (hl : Sorted l) (o : Fin l.length) :
    Does (micro (Θ := Θ) M l o) l.length (l[o].eval ·) := by
  intro s v out m g hm hs room
  let Regs : Type := Fin l.length → Fin M → Word
  let round (i : Fin l.length) (w : Regs × Mem.Val M) : Comp Θ (Regs × Mem.Val M) :=
    ⟦partOf M l.length (l.map (TreeEx.word l))⟧ (.ofNat _ i, (), s, ()) w
  let Filled (i : ℕ) (g : Heap) (regs : Regs) : Prop :=
    (∀ j : Fin l.length, j < i → g.Pts (regs j) (l[j].eval v)) ∧ ∀ j : Fin l.length, i ≤ j → regs j = fun _ => 0
  obtain ⟨regs, m', g', run, good, ext, filled, -⟩ := hm.loop (f := round) (s := fun _ _ => 0) (k := 1) (by omega)
    Filled ⟨nofun, fun _ _ => rfl⟩ fun i regs m g₁ good ext free ⟨filled, empty⟩ => by
      obtain ⟨r, m', g₂, run, good', ext', hr⟩ := good.partOf hl i (hs.mono ext) (by omega) (empty i le_rfl) filled
      refine ⟨_, m', g₂, run, good', ext', fun j hj => ?_, fun j hj => ?_⟩
      · obtain rfl | ne := eq_or_ne j i
        · simpa using hr
        · simpa [ne] using (filled j (by omega)).mono ext'
      · have ne : j ≠ i := by omega
        simpa [ne] using empty j (by omega)
  refine ⟨regs o, m', g', ?_, good, ext.mono (by omega), filled o o.2⟩
  unpack m
  simp only [micro, microOf, den]
  refine (congrArg _ (forM_map (g := round) (fun w => (w.1, out, w.2)) (fun _ _ => by rfl)
    (fun _ _ => 0, top, A, B, ()))).trans ?_
  exact congrArg (ITree.map _) (congrArg (ITree.map _) run)

theorem obl_microOf {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {ξ : Θ.Lift Θ'} (t : List Word) (o : Fin K) :
    (microOf (Θ := Θ) M K t o).Oblivious ξ (.cons false (.cons true .nil)) := by
  have static {R W : Ctx} (β : Modes R) (i : WExp R W) (h : i.Static β ∧ i.quantum β = false) (o) :
      (lookup i o t).Static β ∧ (lookup i o t).quantum β = false := by
    induction t generalizing o <;> simp [lookup, *]
  have static_word : _ ∧ _ := static (R := [.word, .nat M, .vec M]) (W := .data (.vec K (.vec M .one)) :: Mem M)
    (.cons false (.cons false (.cons true .nil))) (.get (.r (.var .z))) (by simp) 0
  simp [microOf, partOf, static_word, part, pick, place]

end QL.Machine
