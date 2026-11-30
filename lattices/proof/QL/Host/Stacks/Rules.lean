/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Basic
public import QL.Host.Machine
public import QL.Host.Device.Plain
import Crypto.Words.WriteAt
import Batteries.Data.BitVec.Lemmas
import QL.Host.Device.Carries
import QL.Run.Long.Stack.Contents

/-! # The rules for the commands of the host -/

public section

namespace QL.Tape

open Crypto Crypto.Asm Asm.Code
open Prog (Store)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The words `q` lie at the address zero, and `n` words are asked for. -/
structure Zone.Asked (Z : Zone) (C : Store) (q : List Word) (n : ℕ) : Prop where
  written : C.aregs 6 = q.length
  cnt : C.aregs 7 = n
  zero : C.aregs 11 = 0
  query : Lies C.mem 0 q
  lo : Z.lo = 0
  hi : q.length + n < Z.hi
  far : Z.hi ≤ Z.far

/-- The `n` words `ws` were written at `a`; the cells below and the registers that mean something are as before. -/
structure Wrote (C : Store) (a n : ℕ) (ws : List Word) (D : Store) : Prop where
  length : ws.length = n
  lies : Lies D.mem a ws
  regs : D.regs = C.regs
  aregs : ∀ r, r ≠ 0 ∧ r ≠ 9 ∧ r ≠ 10 → D.aregs r = C.aregs r
  below : ∀ v < a, D.mem v = C.mem v

/-- The code `c` finds the words `q` at the address zero and writes the `n` words that `t` returns after them. -/
@[expose] def Zone.Answers (Z : Zone) (c : Code Ω Ξ) (q : List Word) (n : ℕ) (t : Comp Θ (List Word)) (k : ℕ) :
    Prop := ∀ C, Z.Asked C q n → Z.Run c C t k (Wrote C q.length n)

/-- The part of the zone in which a query of `ℓ` words is answered by `n` words. -/
abbrev Zone.low (Z : Zone) (ℓ n : ℕ) : Zone := { Z with lo := 0, hi := ℓ + n + 1 }

/-- An answer that is written while the area is sunk lies after the query when the area is raised. -/
theorem Sunk.wrote {B ℓ n : ℕ} {C D E F : Store} {ws : List Word} (down : Sunk B (ℓ + n + 1) C D)
    (wrote : Wrote D ℓ n ws E) (above : ∀ v, ℓ + n + 1 ≤ v → E.mem v = D.mem v) (up : Sunk B (ℓ + n + 1) F E) :
    Lies F.mem (B + ℓ) ws ∧ (∀ v < B + ℓ, F.mem v = C.mem v) ∧ (∀ r < 2, F.regs r = C.regs r) ∧
      ∀ a, a ≠ 0 ∧ a ≠ 5 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 10 → F.aregs a = C.aregs a := by
  refine ⟨lies_iff.2 fun i hi => ?_, fun v hv => ?_,
    fun r hr => (up.regs r hr).symm.trans (wrote.regs ▸ down.regs r hr),
    fun a ha => (up.aregs a (by omega)).symm.trans ((wrote.aregs a (by omega)).trans (down.aregs a (by omega)))⟩
  · have short : i < n := wrote.length ▸ hi
    rw [← lies_iff.1 wrote.lies i hi, up.mem, Function.comp, sink_of_lt (by omega), Nat.add_assoc]
  · obtain ⟨u, rfl⟩ := (sink B (ℓ + n + 1)).surjective v
    have kept : E.mem u = D.mem u := by
      rcases Nat.lt_or_ge u (ℓ + n + 1) with low | high
      · exact wrote.below u (by rw [sink_of_lt low] at hv; omega)
      · exact above u high
    exact (congrFun up.mem u).symm.trans (kept.trans (congrFun down.mem u))

namespace Dims

variable (d : Dims) (g : Code Ω Ξ)

/-- The instructions for one command. -/
@[expose] def unit : ℕ := 10 * (d.w + 1)

/-- From the state `s` the command runs as `t` within the time of `k` commands. -/
@[expose] def Tr {α : Type} (c : Cmd) (s : State) (t : Comp Θ α) (k : ℕ) (Q : α → State → Prop) : Prop :=
  ∀ C, d.Rep s C → d.zone.Run (c.code d.w g) C t (k * d.unit) fun a D => ∃ s', d.Rep s' D ∧ Q a s'

/-- The same without effects. -/
abbrev Tp (Θ : QSig Ω Ξ) (c : Cmd) (s : State) (k : ℕ) (R : State → Prop) : Prop :=
  d.Tr (Θ := Θ) g c s (.done ()) k fun _ => R

/-- The stack `j` can take `m` symbols: in rows that are in use, or in new ones while the area is not in use. -/
@[expose] def Room (s : State) (j m : ℕ) : Prop :=
  (s.st j).length + m ≤ s.cap ∨ (s.st j).length + m ≤ d.Y ∧ s.out = [] ∧ (s.inp = [] ∨ s.low)

variable {d g} {α β : Type} {c c₁ c₂ : Cmd} {s : State} {t : Comp Θ α} {k k₁ j : ℕ} {P Q : α → State → Prop}
  {R : State → Prop} {C D : Store}

theorem ten_le : 10 ≤ d.unit := by unfold unit; omega

/-- The stacks are as before. -/
private theorem Rep.words (h : d.Rep s C) {x y out cnt inp low}
    (keep : ∀ a, a = 1 ∨ a = 2 ∨ a = 5 ∨ a = 8 ∨ a = 11 ∨ 20 ≤ a → D.aregs a = C.aregs a)
    (mem : ∀ a < d.row s.cap, D.mem a = C.mem a) (regs : D.regs 0 = x ∧ D.regs 1 = y)
    (hout : D.aregs 6 = out.length ∧ D.aregs 4 = d.row s.cap + out.length ∧ Lies D.mem (d.row s.cap) out)
    (short : out.length ≤ 2 * d.Y + 1) (hcnt : D.aregs 7 = cnt)
    (hinp : Lies D.mem (if low then D.aregs 3 else D.aregs 4) inp)
    (place : if low then D.aregs 3 + inp.length ≤ d.input.length else out.length + inp.length ≤ 2 * d.Y + 1) :
    d.Rep ⟨s.st, s.cap, x, y, out, cnt, inp, low⟩ D where
  first := (keep _ (by omega)).trans h.first
  second := (keep _ (by omega)).trans h.second
  zero := (keep _ (by omega)).trans h.zero
  level := (keep _ (by omega)).trans h.level
  input := (h.below mem).1
  x := regs.1
  y := regs.2
  cap := h.cap
  area := (keep _ (by omega)).trans h.area
  height := h.height
  head j hj := (keep _ (by omega)).trans (h.head j hj)
  column := (h.below mem).2
  written := hout.1
  write := hout.2.1
  out := hout.2.2
  short := short
  cnt := hcnt
  inp := hinp
  place := place

private theorem Rep.setX (h : d.Rep s C) (v : Word) : d.Rep { s with x := v } (C.setReg 0 v) := { h with x := rfl }

private theorem Rep.setY (h : d.Rep s C) (v : Word) : d.Rep { s with y := v } (C.setReg 1 v) := { h with y := rfl }

theorem Rep.setCount (h : d.Rep s C) (v : ℕ) : d.Rep { s with cnt := v } (C.setAddr 7 v) :=
  h.words (fun _ _ => Function.update_of_ne (by omega) ..) (fun _ _ => rfl) ⟨h.x, h.y⟩ ⟨h.written, h.write, h.out⟩
    h.short rfl h.inp h.place

/-- The registers for the result and for scratch mean nothing. -/
theorem Rep.same (h : d.Rep s C) (mem : D.mem = C.mem) (regs : ∀ r < 2, D.regs r = C.regs r)
    (keep : ∀ a, a ≠ 0 ∧ a ≠ 9 ∧ a ≠ 10 → D.aregs a = C.aregs a) : d.Rep s D :=
  have three := keep 3 (by omega)
  have four := keep 4 (by omega)
  h.words (fun a _ => keep a (by omega)) (fun _ _ => congrFun mem _)
    ⟨(regs 0 (by omega)).trans h.x, (regs 1 (by omega)).trans h.y⟩
    ⟨(keep 6 (by omega)).trans h.written, four.trans h.write, mem ▸ h.out⟩ h.short
    ((keep 7 (by omega)).trans h.cnt) (by rw [three, four, mem]; exact h.inp) (three ▸ h.place)

/-- The query and the place of the answer are sunk: what has been written to the area is a query. -/
theorem Rep.sinkCall (h : d.Rep s C) (room : s.out.length ≤ d.Y ∧ s.cnt ≤ d.Y) :
    d.zone.Exec Θ sinkCall C (10 * (s.out.length + s.cnt + 1)) fun D =>
      Sunk (d.row s.cap) (s.out.length + s.cnt + 1) C D ∧ (d.zone.low s.out.length s.cnt).Asked D s.out s.cnt := by
  have area := h.area_le
  refine (run_sinkCall h.level h.area h.written h.cnt h.zero rfl (show _ < d.top by omega) le_rfl).mono
    fun _ D sunk => ⟨sunk, (sunk.aregs 6 (by omega)).trans h.written, (sunk.aregs 7 (by omega)).trans h.cnt,
      (sunk.aregs 11 (by omega)).trans h.zero, lies_iff.2 fun i hi => ?_, rfl, Nat.lt_succ_self _,
      show _ ≤ d.top by dsimp only; omega⟩
  rw [sunk.mem, Function.comp, Nat.zero_add, sink_of_lt (by omega), lies_iff.1 h.out i hi]

/-- The cells go back to their places: the answer is there to be read. -/
theorem Rep.raise (h : d.Rep s C) {n} (room : s.out.length + n ≤ 2 * d.Y) {ws} {E : Store}
    (down : Sunk (d.row s.cap) (s.out.length + n + 1) C D) (wrote : Wrote D s.out.length n ws E)
    (above : ∀ v, s.out.length + n + 1 ≤ v → E.mem v = D.mem v) :
    d.zone.Exec Θ raiseC E (8 * (s.out.length + n + 1) + 1) (d.Rep { s with inp := ws, low := false }) := by
  have area := h.area_le
  refine (run_raiseC ((wrote.aregs 8 (by omega)).trans down.low) ((wrote.aregs 5 (by omega)).trans down.area)
    ((wrote.aregs 11 (by omega)).trans ((down.aregs 11 (by omega)).trans h.zero)) rfl
    (show _ ≤ d.top by omega)).mono fun _ F ⟨up, level, start⟩ => ?_
  obtain ⟨lies, below, regs, keep⟩ := down.wrote wrote above up
  have at₄ : F.aregs 4 = d.row s.cap + s.out.length := (keep 4 (by omega)).trans h.write
  refine h.words (fun a ha => ?_) (fun a _ => below a (by omega))
    ⟨(regs 0 (by omega)).trans h.x, (regs 1 (by omega)).trans h.y⟩
    ⟨(keep 6 (by omega)).trans h.written, at₄, h.out.frame fun i hi => below _ (by omega)⟩ h.short
    ((keep 7 (by omega)).trans h.cnt) (by simpa [at₄] using lies) (by simp [wrote.length]; omega)
  obtain rfl | ne := eq_or_ne a 5
  · exact start.trans h.area.symm
  obtain rfl | ne := eq_or_ne a 8
  exacts [level.trans h.level.symm, keep a (by omega)]

/-- What has been written is sunk, and register `0` points to it. -/
@[expose] def Ended (d : Dims) (s : State) (D : Store) : Prop :=
  ∃ C, d.Rep s C ∧ Sunk (d.row s.cap) s.out.length C D ∧ D.aregs 0 = 0

theorem Ended.lies (h : d.Ended s D) : Lies D.mem (D.aregs 0) s.out := by
  obtain ⟨C, r, down, zero⟩ := h
  refine lies_iff.2 fun i hi => ?_
  rw [down.mem, zero, Function.comp, Nat.zero_add, sink_of_lt hi, lies_iff.1 r.out i hi]

theorem Rep.finish (h : d.Rep s C) :
    d.zone.Exec Θ (sinkC 6 ;; point 0 11) C (10 * s.out.length + 3) (d.Ended s) := by
  have area := h.area_le
  have short := h.short
  refine .seq (k₁ := 10 * s.out.length + 2) ((run_sinkC (.zero h.level h.area) h.written (by omega) h.zero rfl
    (show _ ≤ d.top by omega) le_rfl).mono fun _ D down => ?_)
  have zero := (down.aregs 11 (by omega)).trans h.zero
  refine .le (.point zero.le ⟨C.setAddr 0 0, h.same rfl (fun _ _ => rfl) fun a ha => by simp [ha], ?_, by simp [zero]⟩)
  rw [Nat.zero_add] at down
  exact ⟨down.mem, down.low, down.area, fun a ha => by
    simp only [Store.setAddr_aregs, Function.update_apply, zero, down.aregs a ha], down.regs⟩

/-- Fewer words are left to read. -/
theorem Rep.take (h : d.Rep { s with low := false } C) (n : ℕ) :
    d.Rep { s with inp := s.inp.take n, low := false } C :=
  { h with inp := h.inp.of_prefix (List.take_prefix ..)
           place := (Nat.add_le_add_left (List.take_sublist ..).length_le _).trans h.place }

/-- A row that is in use lies between the input and the end of the zone. -/
private theorem Rep.row_le (h : d.Rep s C) {i : ℕ} (lt : i < s.cap) :
    d.input.length ≤ d.row i ∧ d.row i + (d.w + 1) ≤ d.top :=
  ⟨le_self_add.trans (le_row i), (row_lt lt).trans (by have := h.area_le; omega)⟩

/-- One more row may be filled. -/
private theorem Rep.grow (h : d.Rep s C) (lt : s.cap < d.Y) (out : s.out = []) (inp : s.inp = [] ∨ s.low) :
    d.Rep { s with cap := s.cap + 1 } ((C.setAddr 5 (d.row (s.cap + 1))).setAddr 4 (d.row (s.cap + 1))) :=
  { h with
    cap := lt
    area := rfl
    height := fun j hj => (h.height j hj).trans (Nat.le_succ _)
    head := fun j hj => by simpa [show 20 + j ≠ 4 by omega, show 20 + j ≠ 5 by omega] using h.head j hj
    write := by simp [out]
    out := out ▸ .nil
    inp := by
      obtain e | e := inp
      exacts [e ▸ .nil, by simpa [e] using h.inp]
    place := h.place }

/-- Only the stack `j` changes. -/
private theorem Rep.stack (h : d.Rep s C) (hj : j ≤ d.w) {σ : St} {mem} (same : ∀ i, i ≠ j → σ i = s.st i)
    (le : (σ j).length ≤ s.cap) (col : d.Column mem j (σ j))
    (keep : ∀ a, (∀ i < s.cap, a ≠ d.row i + j) → mem a = C.mem a) :
    d.Rep { s with st := σ } ({ C with mem := mem }.setAddr (20 + j) (d.row (σ j).length)) := by
  have off {a} (ha : a < 20) : a ≠ 20 + j := by omega
  have kept {a n v} (e : C.aregs a = n) (ha : a < 20 := by omega) : Function.update C.aregs (20 + j) v a = n :=
    (Function.update_of_ne (off ha) ..).trans e
  have outside a (ha : a < d.input.length ∨ d.row s.cap ≤ a) : mem a = C.mem a := keep a fun i hi => by
    have above : d.input.length + i ≤ d.row i := le_row i
    have below : d.row i + (d.w + 1) ≤ d.row s.cap := row_lt hi
    omega
  have inp : Lies mem (if s.low then C.aregs 3 else C.aregs 4) s.inp := h.inp.frame fun i hi => outside _ (by
    have place := h.place
    have write := h.write
    split_ifs at place ⊢ <;> omega)
  refine { h with
    first := kept h.first, second := kept h.second, zero := kept h.zero, level := kept h.level, area := kept h.area
    written := kept h.written, write := kept h.write, cnt := kept h.cnt
    input := h.input.frame fun i hi => outside _ (by omega), out := h.out.frame fun i _ => outside _ (by omega)
    inp := by simpa [off] using inp, place := by simpa [off] using h.place
    height i hi := ?_, head i hi := ?_, column i hi := ?_ }
  all_goals obtain rfl | e := eq_or_ne i j
  · exact le
  · simpa [same i e] using h.height i hi
  · simp
  · simpa [e, same i e] using h.head i hi
  · exact col
  · simpa [same i e] using (h.column i hi).frame fun _ _ => keep _ fun _ _ x => e (cell_inj hi hj x).2

namespace Tr

private theorem prim {a : α} {n : ℕ} (h : ∀ C, d.Rep s C → d.zone.Run (c.code d.w g) C (.done a : Comp Θ α) n fun a D =>
    ∃ s', d.Rep s' D ∧ Q a s') (hn : n ≤ 10 * (d.w + 1) := by omega) : d.Tr g c s (.done a : Comp Θ α) 1 Q :=
  fun C r => (h C r).le (hn.trans_eq (one_mul _).symm)

theorem mono (h : d.Tr g c s t k₁ P) (hi : ∀ a s', P a s' → Q a s') (hk : k₁ ≤ k := by omega) : d.Tr g c s t k Q :=
  fun C r => (h C r).mono (fun a _ ⟨s', r, p⟩ => ⟨s', r, hi a s' p⟩) (Nat.mul_le_mul_right _ hk)

theorem le (h : d.Tr g c s t k₁ Q) (hk : k₁ ≤ k := by omega) : d.Tr g c s t k Q := h.mono (fun _ _ => id) hk

theorem map {f : α → β} {Q : β → State → Prop} (h : d.Tr g c s t k fun a => Q (f a)) : d.Tr g c s (t.map f) k Q :=
  fun C r => (h C r).map

theorem ret {a : α} (h : d.Tp g Θ c s k (Q a)) : d.Tr g c s (.done a : Comp Θ α) k Q := h.map (f := fun _ => a)

theorem skip (h : R s) : d.Tp g Θ .skip s k R := fun _ r => .skip ⟨s, r, h⟩

open Cmd in
/-- First a part without effects. -/
theorem seq (h : d.Tp g Θ c₁ s k₁ fun s' => d.Tr g c₂ s' t (k - k₁) Q) (hk : k₁ ≤ k := by omega) :
    d.Tr g (c₁ ⨟ c₂) s t k Q := fun C r =>
  .seq ((h C r).mono fun _ D ⟨_, r, h⟩ => Nat.sub_mul .. ▸ h D r) (Nat.mul_le_mul_right _ hk)

open Cmd in
/-- The same, from what is known of the first part. -/
theorem use (h : d.Tp g Θ c₁ s k₁ R) (h' : ∀ s', R s' → d.Tr g c₂ s' t (k - k₁) Q) (hk : k₁ ≤ k := by omega) :
    d.Tr g (c₁ ⨟ c₂) s t k Q := seq (h.mono fun _ => h') hk

open Cmd in
/-- Then a part without effects. -/
theorem last (h : d.Tr g c₁ s t k₁ P) (h' : ∀ a s', P a s' → d.Tp g Θ c₂ s' (k - k₁) (Q a)) (hk : k₁ ≤ k := by omega) :
    d.Tr g (c₁ ⨟ c₂) s t k Q := fun C r =>
  .last ((h C r).mono fun a D ⟨s', r, p⟩ => Nat.sub_mul .. ▸ h' a s' p D r) (Nat.mul_le_mul_right _ hk)

private theorem spare (hk : 1 ≤ k) : (k - 1) * d.unit + 10 ≤ k * d.unit := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  exact Nat.add_le_add_left ten_le _

theorem ifZero_pos (hx : s.x = 0) (h : d.Tr g c₁ s t (k - 1) Q) (hk : 1 ≤ k := by omega) :
    d.Tr g (.ifZero c₁ c₂) s t k Q :=
  fun C r => have := spare (d := d) hk; .ite_pos (r.x.trans hx) (h C r).le

theorem ifZero_neg (hx : s.x ≠ 0) (h : d.Tr g c₂ s t (k - 1) Q) (hk : 1 ≤ k := by omega) :
    d.Tr g (.ifZero c₁ c₂) s t k Q :=
  fun C r => have := spare (d := d) hk; .ite_neg (fun e => hx (r.x.symm.trans e)) (h C r).le

/-- A loop that ends when `stop` holds; in states with `I n` at most `n` rounds are left. -/
private theorem loop {l : Cmd} {test : Test} {stop : State → Prop} (code : l.code d.w g = whileNot test (c.code d.w g))
    (means : ∀ s C, d.Rep s C → (test.Holds C ↔ stop s)) (I : ℕ → State → Prop)
    (step : ∀ n s, I n s → stop s ∧ R s ∨ ¬stop s ∧ ∃ m < n, d.Tp g Θ c s k (I m)) {n} (h : I n s) :
    d.Tp g Θ l s (n * (k + 1) + 1) R := by
  induction n using Nat.strong_induction_on generalizing s with | _ n ih =>
  intro C r
  rw [code]
  obtain ⟨hs, hR⟩ | ⟨hs, m, lt, body⟩ := step n s h
  · exact .exit ((means s C r).2 hs) ⟨s, r, hR⟩ (by have := spare (d := d) (k := n * (k + 1) + 1); omega)
  have cost : (m * (k + 1) + 1) * d.unit + (k * d.unit + 2) ≤ (n * (k + 1) + 1) * d.unit :=
    calc _ ≤ ((m + 1) * (k + 1) + 1) * d.unit := by unfold unit; ring_nf; omega
      _ ≤ _ := by gcongr; omega
  exact .again (k₁ := k * d.unit) (mt (means s C r).1 hs)
    ((body C r).mono fun _ D ⟨_, r, hI⟩ => (code ▸ ih m lt hI D r).le)

theorem whileSet (I : ℕ → State → Prop) (step : ∀ n s, I n s → s.x = 0 ∧ R s ∨ s.x ≠ 0 ∧ ∃ m < n, d.Tp g Θ c s k (I m))
    {n} (h : I n s) : d.Tp g Θ (.whileSet c) s (n * (k + 1) + 1) R :=
  loop (test := .zero 0) rfl (fun _ _ r => by simp [r.x]) I step h

/-- `I n` holds when the counter is `n`. -/
theorem whileCount (I : ℕ → State → Prop) (cnt : ∀ n s, I n s → s.cnt = n)
    (step : ∀ n s, I (n + 1) s → d.Tp g Θ c s k (I n)) {n} (h : I n s) :
    d.Tp g Θ (.whileCount c) s (n * (k + 1) + 1) (I 0) :=
  loop (test := .eq (.reg 7) (.reg 11)) (stop := (·.cnt = 0)) rfl (fun _ _ r => by simp [r.cnt, r.zero]) I (fun
    | 0, s, h => .inl ⟨cnt _ _ h, h⟩
    | n + 1, s, h => .inr ⟨by simp [cnt _ _ h], n, n.lt_succ_self, step n s h⟩) h

/-- `I i` holds after `i` rounds. -/
theorem times (I : ℕ → State → Prop) (n : ℕ) (start : I 0 s) (step : ∀ i < n, ∀ s, I i s → d.Tp g Θ c s k (I (i + 1))) :
    d.Tp g Θ (.times n c) s (n * k) (I n) := by
  induction n generalizing I s with
  | zero => exact skip start
  | succ n ih =>
    rw [Nat.succ_mul]
    exact use (step 0 n.succ_pos s start) fun s h => (ih (fun i => I (i + 1)) h fun i hi => step (i + 1) (by omega)).le

theorem set {v} (h : R { s with x := v }) : d.Tp g Θ (.set v) s 1 R :=
  prim fun _ r => .mov ⟨_, r.setX v, h⟩

theorem opX {f v} (h : R { s with x := f.eval s.x (.ofNat _ v) }) : d.Tp g Θ (.opX f v) s 1 R :=
  prim fun _ r => .op ⟨_, r.setX _, by simpa [r.x] using h⟩

theorem opY {f v} (h : R { s with y := f.eval s.y (.ofNat _ v) }) : d.Tp g Θ (.opY f v) s 1 R :=
  prim fun _ r => .op ⟨_, r.setY _, by simpa [r.y] using h⟩

theorem load (h : R { s with x := s.y }) : d.Tp g Θ .load s 1 R := prim fun _ r => .mov ⟨_, r.setX _, r.y.symm ▸ h⟩

theorem merge (h : R { s with y := s.y ||| s.x }) : d.Tp g Θ .merge s 1 R :=
  prim fun _ r => .op ⟨_, r.setY _, by simpa [r.x, r.y, Op.eval] using h⟩

private theorem le_unit (k : ℕ) : k ≤ k * d.unit := Nat.le_mul_of_pos_right _ (ten_le.trans' (by decide))

theorem count (h : R { s with cnt := s.out.length }) : d.Tp g Θ .count s (s.out.length + 1) R :=
  fun _ r => .le (.point r.written.le ⟨_, r.written ▸ r.setCount _, h⟩) (le_unit _)

theorem tick (h : R { s with cnt := s.cnt - 1 }) : d.Tp g Θ .tick s 1 R :=
  prim fun _ r => .dec ⟨_, r.cnt ▸ r.setCount _, h⟩

theorem param {b} (h : R { s with cnt := bif b then d.L else d.input.length }) :
    d.Tp g Θ (.param b) s ((bif b then d.L else d.input.length) + 1) R := fun _ r =>
  .le (.point (by cases b <;> simp [r.first, r.second])
    ⟨_, r.setCount _, by cases b <;> simpa [r.first, r.second] using h⟩) (le_unit _)

theorem clear (h : R { s with out := [], inp := [], low := false }) : d.Tp g Θ .clear s (s.out.length + 1) R := by
  have back {n} {C D : Store} (count : D.aregs 6 = n) (write : D.aregs 4 = d.row s.cap + n) (r : d.Rep s C)
      (mem : D.mem = C.mem) (regs : D.regs = C.regs) (keep : ∀ a, a ≠ 4 ∧ a ≠ 6 → D.aregs a = C.aregs a) :
      d.zone.Exec Θ (Cmd.clear.code d.w g) D (4 * n + 1) (d.Rep { s with out := [], inp := [], low := false }) := by
    induction n generalizing D with
    | zero =>
      exact .exit (count.trans ((keep 11 (by omega)).trans r.zero).symm) (r.words (fun a _ => keep a (by omega))
        (fun _ _ => congrFun mem _) ⟨regs ▸ r.x, regs ▸ r.y⟩ ⟨count, write, .nil⟩ (Nat.zero_le _)
        ((keep 7 (by omega)).trans r.cnt) .nil (by simp))
    | succ n ih =>
      refine .again (k₁ := 2) (by simp [count, keep 11 (by omega), r.zero]) (.seq (k₁ := 1) (.dec (.dec ?_)))
      refine .le (k₁ := 4 * n + 1) (ih (by simp [count]) (by simp [write]) mem regs fun a ha => ?_)
      simp [ha, keep a ha]
  refine fun C r => (back r.written r.write r rfl rfl fun _ _ => rfl).mono (fun _ _ r => ⟨_, r, h⟩) ?_
  unfold unit; nlinarith

theorem emit (room : s.out.length ≤ d.Y) (h : R { s with out := s.out ++ [s.y], inp := [], low := false }) :
    d.Tp g Θ .emit s 1 R := by
  refine prim (n := 3) fun C r => ?_
  have le : C.aregs 4 < d.top ∧ C.aregs 6 < d.top := by
    have := r.area_le
    have := r.write
    have := r.written
    omega
  refine .seq (.st (Nat.zero_le _) le.1
    (.seq (.inc le.1 (.inc le.2 ⟨_, r.words ?_ ?_ ⟨r.x, r.y⟩ ?_ (by simp; omega) r.cnt .nil (by simp; omega), h⟩))))
  · exact fun a _ => by simp [show a ≠ 4 by omega, show a ≠ 6 by omega]
  · exact fun a ha => writeAt_single_ne _ (by have := r.write; omega) _
  · exact ⟨by simp [r.written], by simp [r.write, Nat.add_assoc], by simpa [r.write, r.y] using r.out.append [s.y]⟩

theorem rewind (h : R { s with inp := d.input, low := true }) : d.Tp g Θ .rewind s 1 R :=
  prim (n := 1) fun _ r => .point r.zero.le ⟨_, r.words (fun _ _ => Function.update_of_ne (by omega) ..)
    (fun _ _ => rfl) ⟨r.x, r.y⟩ ⟨r.written, r.write, r.out⟩ r.short r.cnt (by simpa [r.zero] using r.input)
    (by simp [r.zero]), h⟩

/-- A word is read; a word of the area then counts as written. -/
theorem next {a l} (e : s.inp = a :: l)
    (h : R { s with y := a, inp := l, out := if s.low then s.out else s.out ++ [a] }) :
    d.Tp g Θ (.next s.low) s 1 R := by
  refine prim (n := 3) fun C r => ?_
  have place := r.place
  have inp := (e ▸ r.inp).tail
  have area := r.area_le
  have write := r.write
  have written := r.written
  rw [e, List.length_cons] at place
  cases low : s.low <;> simp only [low, Bool.false_eq_true, ite_true, ite_false] at place inp h
  · refine .seq (.ld (.seq (k₁ := 1) (.inc (show _ ≤ d.top by simp; omega) (.inc (show _ ≤ d.top by simp; omega)
      ⟨_, r.words (low := false) ?_ (fun _ _ => rfl) ⟨r.x, inp.1⟩
        ⟨by simp [written], by simp [write, Nat.add_assoc], ?_⟩ (by simp; omega) r.cnt inp.2 (by simp; omega), h⟩))))
    · exact fun a _ => by simp [show a ≠ 4 by omega, show a ≠ 6 by omega]
    · exact lies_append.2 ⟨r.out, lies_singleton.2 (by simpa [write] using inp.1)⟩
  · exact .seq (.ld (.le (.inc (show _ ≤ d.top by simp; omega) ⟨_, r.words (low := true)
      (fun _ _ => Function.update_of_ne (by omega) ..) (fun _ _ => rfl) ⟨r.x, inp.1⟩ ⟨written, write, r.out⟩
      r.short r.cnt inp.2 (by simp; omega), h⟩)))

theorem call {t : Comp Θ (List Word)} {Q : List Word → State → Prop}
    (ans : (d.zone.low s.out.length s.cnt).Answers g s.out s.cnt t k) (room : s.out.length ≤ d.Y ∧ s.cnt ≤ d.Y)
    (h : ∀ ws, ws.length = s.cnt → Q ws { s with inp := ws, low := false }) :
    d.Tr g .call s t (k + 2 * (s.out.length + s.cnt + 1)) Q := by
  intro C r
  have time : k + 20 * (s.out.length + s.cnt + 1) ≤ (k + 2 * (s.out.length + s.cnt + 1)) * d.unit := by
    unfold unit; nlinarith
  refine .seq (k₁ := 10 * (s.out.length + s.cnt + 1)) ((r.sinkCall room).mono fun _ D ⟨down, asked⟩ => ?_)
  refine .last (k₁ := k) (((ans D asked).inside le_rfl asked.far).mono fun ws E ⟨wrote, outside⟩ => ?_)
  exact (r.raise (by omega) down wrote fun v hv => outside v (.inr hv)).mono fun _ F rep =>
    ⟨_, rep, h ws wrote.length⟩

theorem pop (hj : j ≤ d.w) (h : R { s with st := s.st.pop j, x := symW (s.st.top j) }) : d.Tp g Θ (.pop j) s 1 R := by
  refine prim (n := 2 * d.w + 7) fun C r => ?_
  have hd := r.head j hj
  simp only [Cmd.code, Cmd.head, min_eq_left hj]
  cases e : s.st j with
  | nil =>
    have same : s.st.pop j = s.st := St.ext fun i => by rw [St.pop_apply]; split <;> simp [*]
    refine .ite_pos (by simp [hd, e, r.first, row]) (.le (.mov ⟨_, r.setX 0, ?_⟩))
    simpa [same, St.top, e, symW] using h
  | cons a l =>
    have col := e ▸ r.column j hj
    have len : l.length < s.cap := by simpa [e] using r.height j hj
    have inside := r.row_le len
    have popped := r.stack hj (σ := s.st.pop j) (fun _ => St.pop_ne) (by simpa [e] using len.le)
      (by simpa [e] using col.2) fun _ _ => rfl
    rw [e, List.length_cons, row_succ] at hd
    have cell : d.row l.length + (d.w + 1) - (d.w + 1 - j) = d.row l.length + j := by omega
    refine .ite_neg (by simp [hd, r.first]; omega) (.seq (.dec (.seq (.ld (.le (.dec ⟨_, ?_, h⟩))))))
    simpa [St.top, e, hd, cell, col.1, Store.setAddr, Store.setReg] using popped.setX (symW a)

/-- The part of `push` that writes the symbol. -/
private theorem put {a : Sym} (hj : j ≤ d.w) (hx : s.x = symW a) (lt : (s.st j).length < s.cap) (r : d.Rep s C) :
    d.zone.Exec Θ (inc (20 + j) j ;; atom (.st (.reg (20 + j)) (.reg 0)) ;; inc (20 + j) (d.w + 1 - j))
    C (d.w + 2)
      (d.Rep { s with st := s.st.put j [a] }) := by
  have hd := r.head j hj
  have inside := r.row_le lt
  have col : d.Column (writeAt C.mem (d.row (s.st j).length + j) [symW a]) j (a :: s.st j) :=
    ⟨by simp, (r.column j hj).frame fun i hi => writeAt_single_ne _ (fun x => hi.ne (cell_inj hj hj x).1) _⟩
  have pushed := r.stack hj (σ := s.st.put j [a]) (fun _ => St.put_ne)
    (by simpa using lt) (by simpa using col) fun _ ne => writeAt_single_ne _ (ne _ lt) _
  have next : d.row (s.st j).length + j + (d.w + 1 - j) = d.row (s.st j).length + (d.w + 1) := by omega
  refine .seq (.inc ?_ (.seq (.st (Nat.zero_le _) ?_ (.le (.inc ?_ ?_)))))
  iterate 3 simp [zone, hd]; omega
  simpa [Store.setAddr, Store.write, hd, next, row_succ, r.x, hx] using pushed

theorem push {a : Sym} (hj : j ≤ d.w) (hx : s.x = symW a) (room : d.Room s j 1)
    (h : R { s with st := s.st.put j [a], cap := max s.cap ((s.st j).length + 1) }) : d.Tp g Θ (.push j) s 1 R := by
  refine prim (n := 4 * d.w + 9) fun C r => ?_
  simp only [Cmd.code, Cmd.head, min_eq_left hj]
  have le := r.height j hj
  by_cases full : (s.st j).length = s.cap
  · obtain ⟨lt, out, inp⟩ := room.resolve_left (by omega)
    have := r.area_le
    have at₄ : C.aregs 4 = d.row s.cap := by simp [r.write, out]
    have grown := r.grow (by omega) out inp
    rw [max_eq_right (by omega), full] at h
    refine .seq (k₁ := 2 * d.w + 5)
      (.ite_pos (by simp [r.head j hj, r.area, full]) (.seq (.inc ?_ (.le (.inc ?_ ?_)))))
    iterate 2 simp [zone, r.area, at₄]; omega
    exact (put (s := { s with cap := s.cap + 1 }) hj hx (by simp [full])
      (by simpa [r.area, at₄, row_succ] using grown)).mono
      fun _ _ r => ⟨_, r, h⟩
  · rw [max_eq_left (by omega)] at h
    exact .seq (k₁ := 3) (.ite_neg (by simp [r.head j hj, r.area, row_inj, full])
      (.skip ((put hj hx (by omega) r).mono fun _ _ r => ⟨_, r, h⟩)))

/-- A row that was in use is filled again. -/
theorem refill {a : Sym} (hj : j ≤ d.w) (hx : s.x = symW a) (lt : (s.st j).length < s.cap)
    (h : R { s with st := s.st.put j [a] }) : d.Tp g Θ (.push j) s 1 R :=
  push hj hx (.inl lt) (by rwa [max_eq_left lt])

/-- What holds of every state that a store holds. -/
theorem known (h : (∀ j ≤ d.w, (s.st j).length ≤ s.cap) → s.cap ≤ d.Y → d.Tr g c s t k Q) : d.Tr g c s t k Q :=
  fun C r => h r.height r.cap C r

end Tr

end Dims

/-! ## Between a stack and the area: bits are packed into words, words are unpacked -/

namespace Cmd

/-- The top bit of the stack `j` enters `y` from above; at the mark a zero enters, and the mark stays. -/
@[expose] def packBit (j : ℕ) : Cmd := pop j ⨟ ifZero (push j) skip ⨟ opY .shr 1 ⨟ opX .shl 63 ⨟ merge

/-- The bits above the mark go to the area; the mark is removed. -/
@[expose] def packAll (j : ℕ) : Cmd := pop j ⨟ whileSet (push j ⨟ times 64 (packBit j) ⨟ emit ⨟ pop j)

/-- The lowest bit of `y` goes to the stack `j`. -/
@[expose] def pushBit (j : ℕ) : Cmd := load ⨟ opX .and 1 ⨟ opX .or 2 ⨟ push j ⨟ opY .shr 1

/-- A mark and the bits of the words that are left to read go to the stack `j`. -/
@[expose] def unpackAll (j : ℕ) (low : Bool) : Cmd :=
  set 0 ⨟ push j ⨟ whileCount (tick ⨟ next low ⨟ times 64 (pushBit j))

/-- The symbol `a` is pushed `n` times. -/
@[expose] def fill (j n : ℕ) (a : Sym) : Cmd := set (symW a) ⨟ times n (push j)

end Cmd

private theorem shift_in (y : Word) (a : Sym) {p : ℕ} (hp : p < 64) :
    (Op.eval .shr y (.ofNat _ 1) ||| Op.eval .shl (symW a) (.ofNat _ 63)).getLsbD p =
      if p = 63 then a.getD false else y.getLsbD (p + 1) := by
  change (y >>> 1 ||| symW a <<< 63).getLsbD p = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_comm 1]
  split
  · subst p; rcases a with _ | _ | _ <;> simp [symW] <;> rfl
  · simp [show p < 63 by omega]

private theorem low_bit (y : Word) : y &&& 1 ||| 2 = symW (some (y.getLsbD 0)) := by
  rw [show y &&& 1 = _ from shiftRight_and_one y 0]; cases y.getLsbD 0 <;> rfl

@[simp] theorem symW_some_ne (b : Bool) : symW (some b) ≠ 0#wordBits := by cases b <;> decide

namespace Dims

variable {d : Dims} {g : Code Ω Ξ} {s : State} {σ : St} {j m n : ℕ}
  {R : State → Prop} {l : List Bool} {a : Sym} {x y : Word}

/-- New rows may be filled while the area is not in use. -/
theorem Room.fresh (high : (s.st j).length + m ≤ d.Y) (out : s.out = []) (inp : s.inp = []) : d.Room s j m :=
  .inr ⟨high, out, .inl inp⟩

theorem Room.mono (h : d.Room s j m) (le : n ≤ m) : d.Room s j n :=
  h.imp (fun _ => by omega) (.imp_left fun _ => by omega)

theorem Room.push (h : d.Room s j (m + 1)) :
    d.Room { s with st := s.st.put j [a], cap := max s.cap ((s.st j).length + 1), x := x, y := y } j m :=
  h.imp (fun _ => by simp; omega) (.imp_left fun _ => by simp; omega)

namespace Tr

variable (hj : j ≤ d.w)
include hj

/-! ## Packing -/

private theorem packBit (e : s.st = σ.put j (l.map some ++ [none])) (h : ∀ x y : Word, (∀ p < 64, y.getLsbD p =
    if p = 63 then l.headD false else s.y.getLsbD (p + 1)) →
      R { s with st := σ.put j (l.tail.map some ++ [none]), x, y }) :
    d.Tp g Θ (.packBit j) s 6 R := by
  refine known fun height _ => seq (pop hj ?_)
  cases l with
  | nil =>
    have room : (σ j).length < s.cap := by simpa [e] using height j hj
    refine seq (k₁ := 2) (ifZero_pos (by simp [e, symW]) (refill (a := none) hj (by simp [e]) (by simpa [e]) ?_))
    refine seq (opY (seq (opX (merge ?_))))
    simpa [e] using h _ _ fun p hp => shift_in s.y none hp
  | cons b l =>
    refine seq (k₁ := 2) (ifZero_neg (by simp [e]) (.le (k₁ := 0) (skip ?_)))
    refine seq (opY (seq (opX (merge ?_))))
    simpa [e] using h _ _ fun p hp => shift_in s.y (some b) hp

private theorem packWord (e : s.st = σ.put j (l.map some ++ [none]))
    (h : ∀ x, R { s with st := σ.put j ((l.drop 64).map some ++ [none]), x, y := Common.word 64 l }) :
    d.Tp g Θ (.times 64 (.packBit j)) s 384 R := by
  let I i (s' : State) := ∃ x y : Word, s' = { s with st := σ.put j ((l.drop i).map some ++ [none]), x, y } ∧
    ∀ p < 64, 64 ≤ p + i → y.getLsbD p = l.getD (p + i - 64) false
  refine (times (k := 6) I 64 ⟨s.x, s.y, by simp [← e], fun _ _ _ => by omega⟩ ?_).mono ?_
  · rintro i hi _ ⟨x, y, rfl, bits⟩
    refine packBit hj rfl fun x' y' bits' => ⟨x', y', by simp, fun p hp le => ?_⟩
    rw [bits' p hp]
    split
    · simp [show p + (i + 1) - 64 = i by omega, List.headD_eq_head?_getD]
    · exact (bits (p + 1) (by omega) (by omega)).trans (by congr 1; omega)
  · rintro _ _ ⟨x, y, rfl, bits⟩
    obtain rfl : y = Common.word 64 l := BitVec.eq_of_getLsbD_eq fun p (hp : p < 64) => by
      rw [bits p hp (by omega)]; simp [Common.word, hp]
    exact h x

theorem packAll (e : s.st = σ.put j (l.map some ++ [none])) (inp : s.inp = []) (out : s.out.length ≤ 1)
    (h : ∀ x y low, R { s with st := σ, x, y, out := s.out ++ pack l, low }) :
    d.Tp g Θ (.packAll j) s (400 * ((pack l).length + 1)) R := by
  refine known fun height cap => seq (pop hj ?_)
  have high : l.length + ((σ j).length + 1) ≤ s.cap := by simpa [e] using height j hj
  let I n (s' : State) := ∃ (r : List Bool) (u : List Word) (y : Word) (low : Bool),
    n = (pack r).length ∧ r.length ≤ l.length ∧ u ++ pack r = pack l ∧ s' = { s with
      st := (σ.put j (r.map some ++ [none])).pop j, x := symW ((σ.put j (r.map some ++ [none])).top j), y,
      out := s.out ++ u, low }
  refine (whileSet (k := 387) I ?_ ⟨l, [], s.y, s.low, rfl, le_rfl, rfl, by simp [e]⟩).le
  rintro _ _ ⟨_ | ⟨b, r⟩, u, y, low, rfl, len, all, rfl⟩
  · exact .inl ⟨by simp [symW], by simpa [← all, show pack [] = [] from rfl] using h (symW none) y low⟩
  have words := pack_eq_cons (List.cons_ne_nil b r)
  have short : u.length < l.length :=
    calc u.length < (pack l).length := by simp [← all, words]
      _ ≤ l.length := by
        rw [length_pack]
        simp at len
        omega
  refine .inr ⟨by simp, _, by rw [words]; exact Nat.lt_succ_self _, ?_⟩
  refine seq (refill (a := some b) hj (by simp) (by simp at len ⊢; omega) ?_)
  refine seq (packWord hj (σ := σ) (l := b :: r) (by simp) fun x => seq (emit (by simp; omega) (pop hj ?_)))
  exact ⟨(b :: r).drop 64, u ++ [Common.word 64 (b :: r)], Common.word 64 (b :: r), false, rfl,
    by simp at len ⊢; omega, by simp [← all, words], by simp [inp]⟩

/-! ## Unpacking -/

theorem pushBit (room : d.Room s j (m + 1)) (h : ∀ cap x, d.Room { s with st := s.st.put j [s.y.getLsbD 0], cap } j m →
    R { s with st := s.st.put j [s.y.getLsbD 0], cap, x, y := s.y >>> 1 }) : d.Tp g Θ (.pushBit j) s 5 R := by
  refine seq (load (seq (opX (seq (opX ?_)))))
  exact seq (push hj (low_bit s.y) (room.mono (by omega)) (opY (h _ _ room.push)))

private theorem unpackWord (room : d.Room s j (m + 64))
    (h : ∀ cap x y, d.Room { s with st := s.st.put j (laid (bitList s.y)), cap } j m →
      R { s with st := s.st.put j (laid (bitList s.y)), cap, x, y }) :
    d.Tp g Θ (.times 64 (.pushBit j)) s 320 R := by
  have len := length_bitList_word s.y
  let I i (s' : State) := (∃ cap x, s' = { s with
    st := s.st.put j (laid ((bitList s.y).take i)), cap, x, y := s.y >>> i }) ∧ d.Room s' j (m + (64 - i))
  refine (times (k := 5) I 64 ⟨⟨s.cap, s.x, by simp [-List.ofFn_succ]⟩, room⟩ ?_).mono ?_
  · rintro i hi _ ⟨⟨cap, x, rfl⟩, room⟩
    refine pushBit hj (m := m + (64 - (i + 1))) (room.mono (by omega)) fun cap x room => ⟨⟨cap, x, ?_⟩, room⟩
    have bit : (bitList s.y).take (i + 1) = (bitList s.y).take i ++ [(s.y >>> i).getLsbD 0] := by
      rw [List.take_succ_eq_append_getElem (len ▸ hi), BitVec.getLsbD_ushiftRight]
      exact congrArg (_ ++ [·]) (List.getElem_ofFn _)
    rw [bit, BitVec.shiftRight_add, laid_append, St.put_put]
    rfl
  · rintro _ _ ⟨⟨cap, x, rfl⟩, room⟩
    rw [List.take_of_length_le len.le] at room ⊢
    exact h _ _ _ room

theorem unpackAll {low} (cnt : s.cnt = n) (len : s.inp.length = n) (place : s.low = low)
    (room : d.Room s j (64 * n + 1)) (h : ∀ cap x y, R { s with
      st := s.st.put j (laid (unpack s.inp) ++ [none]), cap, x, y, cnt := 0, inp := [],
      out := if low then s.out else s.out ++ s.inp }) : d.Tp g Θ (.unpackAll j low) s (400 * (n + 1)) R := by
  subst place
  refine seq (set (seq (push (a := none) hj rfl (room.mono (by omega)) ?_)))
  let I n (s' : State) := (∃ (u r : List Word) (cap : ℕ) (x y : Word), u ++ r = s.inp ∧ n = r.length ∧ s' = { s with
    st := s.st.put j (laid (unpack u) ++ [none]), cap, x, y, cnt := n, inp := r,
    out := if s.low then s.out else s.out ++ u }) ∧ d.Room s' j (64 * n)
  refine (whileCount (k := 322) (n := n) I ?_ ?_
    ⟨⟨[], s.inp, max s.cap ((s.st j).length + 1), 0, s.y, rfl, len.symm, by simp [unpack, cnt]⟩, room.push⟩).mono ?_
  · rintro _ _ ⟨⟨_, _, _, _, _, -, -, rfl⟩, -⟩; rfl
  · rintro n _ ⟨⟨u, _ | ⟨a, r⟩, cap, x, y, all, ⟨⟩, rfl⟩, room⟩
    have left : d.Room { s with
        st := s.st.put j (laid (unpack u) ++ [none]), cap, x, y := a, cnt := r.length, inp := r,
        out := if s.low then s.out else s.out ++ (u ++ [a]) } j (64 * r.length + 64) := room.imp_right fun h =>
      have low : s.low := h.2.2.resolve_left nofun
      ⟨h.1, by simpa [low] using h.2.1, .inr low⟩
    have more : (if s.low then (if s.low then s.out else s.out ++ u)
        else (if s.low then s.out else s.out ++ u) ++ [a]) =
        if s.low then s.out else s.out ++ (u ++ [a]) := by cases s.low <;> simp
    refine seq (tick (seq (next rfl (more ▸ unpackWord hj left fun cap x y room => ⟨?_, room⟩))))
    exact ⟨u ++ [a], r, cap, x, y, by simp [← all], rfl, by simp [unpack, -List.ofFn_succ]⟩
  · rintro _ _ ⟨⟨u, _ | _, cap, x, y, all, ⟨⟩, rfl⟩, -⟩
    exact List.append_nil u ▸ all ▸ h cap x y

theorem fill (room : d.Room s j (m + n)) (h : ∀ cap x, d.Room { s with st := s.st.put j (.replicate n a), cap } j m →
    R { s with st := s.st.put j (.replicate n a), cap, x }) : d.Tp g Θ (.fill j n a) s (n + 1) R := by
  let I i (s' : State) := (∃ cap, s' = { s with st := s.st.put j (.replicate i a), cap, x := symW a }) ∧
    d.Room s' j (m + (n - i))
  refine seq (set ((times (s := { s with x := symW a }) (k := 1) I n ⟨⟨s.cap, by simp⟩, room⟩ ?_).mono ?_ (by omega)))
  · rintro i hi _ ⟨⟨cap, rfl⟩, room⟩
    exact push hj rfl (room.mono (by omega)) ⟨⟨_, by rw [St.put_put]; rfl⟩, (room.mono (by omega)).push⟩
  · rintro _ _ ⟨⟨cap, rfl⟩, room⟩
    exact h _ _ (room.mono (by omega))

end Tr

end Dims

end QL.Tape
