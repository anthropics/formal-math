/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Pack
public import QL.Machine.Compose.Repeat
public import QL.Run.Short.Sim.World
import Crypto.Asm.Overhead
import Crypto.Words.Memory

/-! # The machine of the host: assembly code with bounded addresses, and commands for stacks of symbols

The stacks `0, …, w` lie interleaved above the input, one word for a symbol; the area for calls begins at the first free
row. Address registers: 0 result, 1 and 2 parameters, 3 next word of the input, 4 next word of the area, 5 the area, 6
words written, 7 counter, 8 cells sunk, 9 and 10 scratch, 11 zero, `20 + j` the first free row of the stack `j`. While
the stacks are worked on, no long address is copied: pointers move by single steps. -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Asm Asm.Code
open Prog (Store wt)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- A symbol as a word. -/
@[expose] def symW : Sym → Word
  | none => 0
  | some false => 2
  | some true => 3

/-- `c`, `k` times. -/
@[expose] def times (k : ℕ) (c : Code Ω Ξ) : Code Ω Ξ := Nat.repeat (Code.seq c) k .skip

/-- `a := a + k` -/
@[expose] def inc (a k : ℕ) : Code Ω Ξ := times k (atom (.aadd a (.lit 1)))

/-- `a := a - k` -/
@[expose] def dec (a k : ℕ) : Code Ω Ξ := times k (atom (.asub a (.lit 1)))

/-- `a := b` -/
abbrev point (a b : ℕ) : Code Ω Ξ := atom (.acopy a (.reg b))

@[simp] theorem length_times (k : ℕ) (c : Code Ω Ξ) : (times k c).length = k * c.length := by
  induction k with
  | zero => simp [times, Nat.repeat, Code.length]
  | succ k ih => rw [Nat.succ_mul, ← ih, Nat.add_comm _ c.length]; rfl

@[simp] theorem avoids_times {k : ℕ} {c : Code Ω Ξ} {q n} (h : c.Avoids q n) : (times k c).Avoids q n := by
  induction k with
  | zero => trivial
  | succ _ ih => exact ⟨h, ih⟩

@[simp] theorem avoids_inc (a k : ℕ) (q n) : (inc a k : Code Ω Ξ).Avoids q n := avoids_times trivial

@[simp] theorem avoids_dec (a k : ℕ) (q n) : (dec a k : Code Ω Ξ).Avoids q n := avoids_times trivial

/-! ## Few literals, few registers -/

/-- The machine registers that code with registers below `r` writes. -/
@[expose] def regsBelow (r : ℕ) : Finset (ℕ ⊕ ℕ) := (Finset.range (2 * r + 130)).disjSum ((Finset.range r).image areg)

/-- No literal addresses, literal words up to 64, registers below `r`. -/
structure Tame (r : ℕ) {ρ : Role} (c : Code Ω Ξ ρ) : Prop where
  pool : c.pool ⊆ ⟨.ofList (List.range 65), .ofList []⟩
  targets : c.dests ⊆ regsBelow r

/-- A test on registers. -/
@[expose] def Tame.plain : Test → Bool
  | .eq (.lit _) _ | .eq _ (.lit _) => false
  | _ => true

private theorem Tame.pool_of_plain {t : Test} (h : plain t) (p : Pool) : t.pool ⊆ p := by
  rcases t with _ | _ | _ | ⟨x | x, y | y⟩ <;> first | exact Pool.empty_subset _ | cases h

/-- A register, or a word up to 64. -/
@[expose] def Tame.modest : DOp → Bool
  | .reg _ => true
  | .lit v => v.toNat ≤ 64

/-- A test for `Tame` that can be evaluated, for code without guests. -/
@[expose] def Tame.check (r : ℕ) : {ρ : Role} → Code Ω Ξ ρ → Bool
  | _, .skip | _, .call _ (.reg _) => true
  | _, .atom (.mov d _) | _, .atom (.acopy d (.reg _)) | _, .atom (.ld d (.reg _)) => d < r
  | _, .atom (.op _ d x y) => d < r && modest x && modest y
  | _, .atom (.aset a x) | _, .atom (.aadd a x) | _, .atom (.asub a x) => a < r && modest x
  | _, .atom (.st (.reg _) x) => modest x
  | _, .atom (.ald a (.reg _) (.reg _)) => a < r
  | _, .seq c c' => check r c && check r c'
  | _, .ite t c c' => plain t && check r c && check r c'
  | _, .loop t c .always => plain t && check r c
  | _, _ => false

/-- The space of code that writes registers below `r` only. -/
theorem spaceBound_le_of_subset {r : ℕ} {G : Finset (ℕ ⊕ ℕ)} (hG : G ⊆ regsBelow r) (a : ℕ) (A : Finset ℕ) :
    spaceBound G a A ≤ 2 * r + 130 + r * wt a + A.card := by
  have data : G.toLeft.card ≤ 2 * r + 130 :=
    (Finset.card_le_card (Finset.toLeft_subset_toLeft hG)).trans (by simp [regsBelow])
  have addr : G.toRight.card ≤ r := (Finset.card_le_card (Finset.toRight_subset_toRight hG)).trans (by
    simpa [regsBelow] using Finset.card_image_le (s := .range r) (f := areg))
  unfold spaceBound
  gcongr

/-- Code with registers below `r` has led from `D` to `E`. -/
theorem near_after {r T : ℕ} {G A A' B D E T'} (h : Near (regsBelow r) A B T D) (hG : G ⊆ regsBelow r)
    (near : Near G A' D T' E) (mem : ∀ v ∉ A, E.mem v = D.mem v) (bnd : ∀ a, (decode E).aregs a ≤ T) :
    Near (regsBelow r) A B T E := by
  refine ⟨fun r hr => (near.regs r (mt (@hG _) hr)).trans (h.regs r hr),
    fun r hr => (near.aregs r (mt (@hG _) hr)).trans (h.aregs r hr), fun v hv => (mem v hv).trans (h.mem v hv),
    fun a => ?_, near.input.trans h.input⟩
  by_cases e : .inr a ∈ regsBelow r
  · obtain ⟨b, -, rfl⟩ : ∃ b < r, areg b = a := by simpa [regsBelow] using e
    exact Nat.cast_le.2 (bnd b)
  · exact near.aregs a (mt (@hG _) e) ▸ h.bound a

namespace Tame

variable {r r' a b : ℕ} {c c' : Code Ω Ξ} {t : Test}

theorem regsBelow_mono (hr : r ≤ r') : regsBelow r ⊆ regsBelow r' :=
  Finset.disjSum_mono (Finset.range_subset_range.2 (by omega))
    (Finset.image_subset_image (Finset.range_subset_range.2 hr))

theorem mono (h : Tame r c) (hr : r ≤ r') : Tame r' c := ⟨h.pool, h.targets.trans (regsBelow_mono hr)⟩

theorem skip : Tame r (.skip : Code Ω Ξ) := ⟨Pool.empty_subset _, Finset.empty_subset _⟩

theorem seq (h : Tame r c) (h' : Tame r c') : Tame r (c ;; c') :=
  ⟨Pool.union_subset.2 ⟨h.pool, h'.pool⟩, Finset.union_subset h.targets h'.targets⟩

theorem ite (h : Tame r c) (h' : Tame r c') (ht : plain t := by rfl) : Tame r (.ite t c c') :=
  ⟨Pool.union_subset.2 ⟨Pool.union_subset.2 ⟨pool_of_plain ht _, h.pool⟩, h'.pool⟩,
    Finset.union_subset h.targets h'.targets⟩

theorem whileNot (h : Tame r c) (ht : plain t := by rfl) : Tame r (whileNot t c) :=
  ⟨Pool.union_subset.2 ⟨Pool.union_subset.2 ⟨pool_of_plain ht _, h.pool⟩, Pool.empty_subset _⟩, h.targets⟩

theorem times (h : Tame r c) (k : ℕ) : Tame r (times k c) := by
  induction k with
  | zero => exact skip
  | succ k ih => exact h.seq ih

theorem of_check {ρ} {c : Code Ω Ξ ρ} (h : check r c) : Tame r c := by
  have none := Pool.empty_subset ⟨.ofList (List.range 65), .ofList []⟩
  have word {x : DOp} (h : modest x) : x.pool ⊆ ⟨.ofList (List.range 65), .ofList []⟩ := by
    cases x
    exacts [none, by simpa [modest, Nat.lt_succ_iff] using h]
  have data {d} (h : d < r) : ({.inl (2 * d)} : Finset (ℕ ⊕ ℕ)) ⊆ regsBelow r := by simp [regsBelow]; omega
  have addr {a} (h : a < r) : ({.inr (areg a)} : Finset (ℕ ⊕ ℕ)) ⊆ regsBelow r := by
    simpa [regsBelow] using ⟨a, h, rfl⟩
  fun_induction check r c <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · exact skip
  · exact ⟨none, Finset.empty_subset _⟩
  next x => exact ⟨none, by cases x <;> exact data h⟩
  · exact ⟨none, addr h⟩
  · exact ⟨none, data h⟩
  · exact ⟨Pool.union_subset.2 ⟨word h.1.2, word h.2⟩, data h.1.1⟩
  iterate 3 exact ⟨word h.2, addr h.1⟩
  · exact ⟨Pool.union_subset.2 ⟨none, word h⟩, Finset.empty_subset _⟩
  · exact ⟨Pool.union_subset.2 ⟨none, none⟩, addr h⟩
  next first second => exact (first h.1).seq (second h.2)
  next yes no => exact (yes h.1.2).ite (no h.2) h.1.1
  next body => exact (body h.2).whileNot h.1
  · cases h

theorem inc (h : a < r) (k : ℕ) : Tame r (inc a k : Code Ω Ξ) := times (of_check (by simpa [check, modest])) k

theorem dec (h : a < r) (k : ℕ) : Tame r (dec a k : Code Ω Ξ) := times (of_check (by simpa [check, modest])) k

theorem point (h : a < r) : Tame r (point a b : Code Ω Ξ) := of_check (decide_eq_true h)

theorem pool_length_le (h : Tame r c) : c.pool.length ≤ 65 := by simpa using Pool.length_le_of_short h.pool nofun

theorem length_assemble_le (h : Tame r c) : c.assemble.length ≤ 65 + c.length := by
  rw [length_assemble]
  exact Nat.add_le_add_right h.pool_length_le _

theorem written (h : Tame r c) : c.written ⊆ regsBelow r := by
  have none (v) (hv : v ∈ c.pool.addr) : False := by simpa using h.pool.2 v hv
  refine written_subset.2 ⟨h.targets, c.pool.forall_load (fun v hv _ => ?_) fun v hv => (none v hv).elim⟩
  obtain (word | addr) | ⟨_, addr, -⟩ := Pool.mem_words_iff.1 hv
  · have small : v < 65 := by simpa using h.pool.1 v word
    simp [dest, regsBelow]; omega
  all_goals exact (none _ addr).elim

end Tame

/-! ## Runs -/

/-- The cells from `lo` up to `hi` may be written, addresses are at most `far`, guests take the space `hosted`. -/
structure Zone : Type where
  (lo hi far hosted : ℕ)

namespace Zone

variable (Z : Zone)

/-- What may be written. -/
@[expose] def foot : WriteSet := inMemory (Set.Ico Z.lo Z.hi) Z.hosted

/-- All addresses are bounded. -/
@[expose] def Bnd (C : Store) : Prop := ∀ a, C.aregs a ≤ Z.far

/-- The code runs as `s` within `k` steps and keeps the addresses bounded. -/
@[expose] def Run {α : Type} (c : Code Ω Ξ) (C : Store) (s : Comp Θ α) (k : ℕ) (Q : α → Store → Prop) : Prop :=
  Z.Bnd C → c.Runs Θ 0 Z.foot 0 C s fun a D n => Z.Bnd D ∧ Q a D ∧ n ≤ k

/-- The same without effects. -/
abbrev Exec (Θ : QSig Ω Ξ) (c : Code Ω Ξ) (C : Store) (k : ℕ) (Q : Store → Prop) : Prop :=
  Z.Run (Θ := Θ) c C (.done ()) k fun _ => Q

variable {Z} {α β : Type} {c c₁ c₂ : Code Ω Ξ} {C : Store} {s : Comp Θ α} {k k₁ : ℕ} {P Q : α → Store → Prop}
  {R : Store → Prop} {t : Test} {a b r n : ℕ} {x y : DOp}

theorem Bnd.setAddr (h : Z.Bnd C) (a) {v} (hv : v ≤ Z.far) : Z.Bnd (C.setAddr a v) := fun r => by
  simp only [Store.setAddr_aregs, Function.update_apply]
  split
  exacts [hv, h r]

private theorem size_le (t : Test) : t.size ≤ 1 := by cases t <;> simp

namespace Run

theorem mono (h : Z.Run c C s k₁ P) (hi : ∀ a D, P a D → Q a D) (hk : k₁ ≤ k := by omega) : Z.Run c C s k Q :=
  fun b => (h b).mono fun a D _ h => ⟨h.1, hi a D h.2.1, h.2.2.trans hk⟩

theorem le (h : Z.Run c C s k₁ Q) (hk : k₁ ≤ k := by omega) : Z.Run c C s k Q := h.mono (fun _ _ => id) hk

theorem congr {s' : Comp Θ α} (h : Z.Run c C s k Q) (e : s = s') : Z.Run c C s' k Q := e ▸ h

theorem map {f : α → β} {Q : β → Store → Prop} (h : Z.Run c C s k fun a => Q (f a)) : Z.Run c C (s.map f) k Q :=
  fun b => (h b).map

theorem skip {a : α} (h : Q a C) : Z.Run (Θ := Θ) .skip C (.done a) k Q := fun b => .skip ⟨b, h, Nat.zero_le _⟩

theorem bind {f : α → Comp Θ β} {Q : β → Store → Prop} (h : Z.Run c₁ C s k₁ fun a D => Z.Run c₂ D (f a) (k - k₁) Q)
    (hk : k₁ ≤ k := by omega) : Z.Run (c₁ ;; c₂) C (s.bind f) k Q := fun b =>
  .seq ((h b).mono fun _ _ _ h => (h.2.1 h.1).mono fun _ _ _ h' =>
    ⟨h'.1, h'.2.1, by have := h.2.2; have := h'.2.2; omega⟩)

/-- First a part without effects. -/
theorem seq (h : Z.Exec Θ c₁ C k₁ fun D => Z.Run c₂ D s (k - k₁) Q) (hk : k₁ ≤ k := by omega) :
    Z.Run (c₁ ;; c₂) C s k Q := bind (f := fun _ => s) h hk

/-- Then a part without effects. -/
theorem last (h : Z.Run c₁ C s k₁ fun a D => Z.Exec Θ c₂ D (k - k₁) (Q a)) (hk : k₁ ≤ k := by omega) :
    Z.Run (c₁ ;; c₂) C s k Q :=
  (bind (f := .done) (h.mono fun a _ p => map (s := .done ()) (f := fun _ => a) p) hk).congr s.bind_done

/-- A run in a part of the zone changes no cell outside that part. -/
theorem inside {lo hi : ℕ} (h : Run { Z with lo, hi } c C s k Q) (low : Z.lo ≤ lo) (high : hi ≤ Z.hi) :
    Z.Run c C s k fun a D => Q a D ∧ ∀ v, v < lo ∨ hi ≤ v → D.mem v = C.mem v := fun b =>
  (h b).use (le_inMemory (Set.Ico_subset_Ico low high) le_rfl) fun _ _ _ r same =>
    ⟨r.1, ⟨r.2.1, fun v hv => same.mem v fun m => by have := m.1; have := m.2; dsimp only at *; omega⟩, r.2.2⟩

private theorem atom {u : Atom} (hu : u.WritesInside Z.foot C) (hs : Z.Bnd C → Z.Bnd (u.act C)) (h : R (u.act C))
    (hk : u.steps C ≤ k := by exact le_rfl) : Z.Exec Θ (.atom u) C k R := fun b => .atom hu ⟨hs b, h, hk⟩

theorem mov (h : R (C.setReg r (x.eval C.regs))) : Z.Exec Θ (.atom (.mov r x)) C 1 R := atom trivial id h

theorem op {f} (h : R (C.setReg r (f.eval (x.eval C.regs) (y.eval C.regs)))) : Z.Exec Θ (.atom (.op f r x y)) C 1 R :=
  atom trivial id h

theorem ld (h : R (C.setReg r (C.mem (C.aregs a)))) : Z.Exec Θ (.atom (.ld r (.reg a))) C 1 R := atom trivial id h

theorem st (lo : Z.lo ≤ C.aregs a) (hi : C.aregs a < Z.hi) (h : R (C.write (C.aregs a) [C.regs r])) :
    Z.Exec Θ (.atom (.st (.reg a) (.reg r))) C 1 R := atom ⟨lo, hi⟩ id h

/-- To copy a number takes at most one step more than the number. -/
theorem point (le : C.aregs b ≤ n) (h : R (C.setAddr a (C.aregs b))) : Z.Exec Θ (point a b) C (n + 1) R :=
  atom trivial (fun e => e.setAddr _ (e b)) h <| by
    have := Prog.awt_le_self (C.aregs b)
    simp only [Atom.steps, Operand.eval_reg]; omega

theorem aset (hv : (x.eval C.regs).toNat ≤ Z.far) (h : R (C.setAddr a (x.eval C.regs).toNat)) :
    Z.Exec Θ (.atom (.aset a x)) C 1 R := atom trivial (·.setAddr _ hv) h

theorem ite_pos (ht : t.Holds C) (h : Z.Run c₁ C s (k - 2) Q) (hk : 2 ≤ k := by omega) :
    Z.Run (.ite t c₁ c₂) C s k Q := fun b => .ite_pos ht ((h b).mono fun _ _ _ h =>
      ⟨h.1, h.2.1, by have := size_le t; have := h.2.2; omega⟩)

theorem ite_neg (ht : ¬t.Holds C) (h : Z.Run c₂ C s (k - 2) Q) (hk : 2 ≤ k := by omega) :
    Z.Run (.ite t c₁ c₂) C s k Q := fun b => .ite_neg ht ((h b).mono fun _ _ _ h =>
      ⟨h.1, h.2.1, by have := size_le t; have := h.2.2; omega⟩)

/-- A loop is left. -/
theorem exit {a : α} (ht : t.Holds C) (h : Q a C) (hk : 1 ≤ k := by omega) :
    Z.Run (Θ := Θ) (whileNot t c) C (.done a) k Q := fun b => .loop_exit ht ⟨b, h, (size_le t).trans hk⟩

/-- One round of a loop. -/
theorem round {f : α → Comp Θ β} {Q : β → Store → Prop} (ht : ¬t.Holds C)
    (h : Z.Run c C s k₁ fun a D => Z.Run (whileNot t c) D (f a) (k - (k₁ + 2)) Q) (hk : k₁ + 2 ≤ k := by omega) :
    Z.Run (whileNot t c) C (s.bind f) k Q := fun b =>
  .whileNot_body ht ((h b).mono fun _ _ _ h => (h.2.1 h.1).mono fun _ _ _ h' => ⟨h'.1, h'.2.1, by
    have := size_le t; have := h.2.2; have := h'.2.2; omega⟩)

/-- One round without effects. -/
theorem again (ht : ¬t.Holds C) (h : Z.Exec Θ c C k₁ fun D => Z.Run (whileNot t c) D s (k - (k₁ + 2)) Q)
    (hk : k₁ + 2 ≤ k := by omega) : Z.Run (whileNot t c) C s k Q := round (f := fun _ => s) ht h hk

theorem inc (le : C.aregs a + n ≤ Z.far) (h : R (C.setAddr a (C.aregs a + n))) : Z.Exec Θ (inc a n) C n R := by
  induction n generalizing C with
  | zero => exact skip (by simpa [Store.setAddr] using h)
  | succ n ih =>
    have le₁ : C.aregs a + 1 ≤ Z.far := by omega
    refine seq (k₁ := 1) (atom trivial (·.setAddr _ le₁) (ih (by simp; omega) ?_))
    simpa [Store.setAddr, Nat.add_assoc, Nat.add_comm 1] using h

theorem dec (h : R (C.setAddr a (C.aregs a - n))) : Z.Exec Θ (dec a n) C n R := by
  induction n generalizing C with
  | zero => exact skip (by simpa [Store.setAddr] using h)
  | succ n ih =>
    refine seq (k₁ := 1) (atom trivial (fun b => b.setAddr _ ((Nat.sub_le ..).trans (b a))) (ih ?_))
    simpa [Store.setAddr, Nat.sub_sub, Nat.add_comm 1] using h

theorem call {o : Ω} {Q : BitVec (Θ.outW o) → Store → Prop} (lo : Z.lo ≤ C.aregs a)
    (hi : C.aregs a + words (Θ.inW o) + words (Θ.outW o) ≤ Z.hi) (hk : words (Θ.inW o) + words (Θ.outW o) + 1 ≤ k)
    (h : ∀ r, Q r (C.answered (C.aregs a) (Θ.inW o) r)) :
    Z.Run (call o (.reg a)) C (perform (.call o) (readBits C.mem (C.aregs a) _)) k Q := fun b =>
  .call rfl (fun i _ => ⟨by omega, by omega⟩) fun r => ⟨b, h r, hk⟩

end Run

end Zone

/-! ## The area is sunk to the address zero

A guest is entered at a short address: the first `k` cells of the memory change places with the area before the call,
and again after it. -/

/-- The cells `i` and `B + i` change places, for `i = 0, …, k - 1` in turn. -/
@[expose] def sink (B : ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => 1
  | k + 1 => sink B k * Equiv.swap k (B + k)

private theorem sink_of_le {B k v : ℕ} (h : B + k ≤ v) : sink B k v = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sink, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ih (by omega)]

theorem sink_of_lt {B k i : ℕ} (h : i < k) : sink B k i = B + i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sink, Equiv.Perm.mul_apply]
    obtain rfl | lt := (Nat.le_of_lt_succ h).eq_or_lt
    · rw [Equiv.swap_apply_left, sink_of_le le_rfl]
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ih lt]

/-- The words at the registers `8` and `5` change places. -/
@[expose] def swapC : Code Ω Ξ :=
  atom (.ld 3 (.reg 8)) ;; atom (.ld 4 (.reg 5)) ;; atom (.st (.reg 8) (.reg 4)) ;; atom (.st (.reg 5) (.reg 3))

/-- One more cell is sunk. -/
@[expose] def sinkOne : Code Ω Ξ := swapC ;; inc 8 1 ;; inc 5 1

/-- As many cells as the register `a` says are sunk. -/
@[expose] def sinkC (a : ℕ) : Code Ω Ξ := point 10 a ;; whileNot (.eq (.reg 10) (.reg 11)) (sinkOne ;; dec 10 1)

/-- The places of the query and of the answer are sunk, and one more cell. -/
@[expose] def sinkCall : Code Ω Ξ := sinkC 6 ;; sinkC 7 ;; sinkOne

/-- All cells go back to their places. -/
@[expose] def raiseC : Code Ω Ξ := whileNot (.eq (.reg 8) (.reg 11)) (dec 8 1 ;; dec 5 1 ;; swapC)

theorem tame_sinkCall : Tame 20 (sinkCall : Code Ω Ξ) := .of_check rfl

theorem tame_raiseC : Tame 20 (raiseC : Code Ω Ξ) := .of_check rfl

@[simp] theorem avoids_sinkC (a : ℕ) (q n) : (sinkC a : Code Ω Ξ).Avoids q n := by simp [sinkC, sinkOne, swapC]

@[simp] theorem avoids_sinkCall (q n) : (sinkCall : Code Ω Ξ).Avoids q n := by simp [sinkCall, sinkOne, swapC]

@[simp] theorem avoids_raiseC (q n) : (raiseC : Code Ω Ξ).Avoids q n := by simp [raiseC, swapC]

@[simp] theorem length_sinkC (a : ℕ) : (sinkC a : Code Ω Ξ).length = 10 := by
  simp [sinkC, sinkOne, swapC, inc, dec, Code.length]

@[simp] theorem length_sinkCall : (sinkCall : Code Ω Ξ).length = 26 := by
  simp [sinkCall, sinkOne, swapC, inc, Code.length]

@[simp] theorem length_raiseC : (raiseC : Code Ω Ξ).length = 8 := by simp [raiseC, swapC, dec, Code.length]

/-- The store `D` is `C` with `k` cells of the area at `B` sunk. -/
structure Sunk (B k : ℕ) (C D : Store) : Prop where
  mem : D.mem = C.mem ∘ sink B k
  low : D.aregs 8 = k
  area : D.aregs 5 = B + k
  aregs : ∀ a, a ≠ 5 ∧ a ≠ 8 ∧ a ≠ 10 → D.aregs a = C.aregs a
  regs : ∀ r < 2, D.regs r = C.regs r

section
variable {Z : Zone} {B k n a : ℕ} {C D : Store}

theorem Sunk.zero (low : C.aregs 8 = 0) (area : C.aregs 5 = B) : Sunk B 0 C C :=
  ⟨rfl, low, area, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem run_swapC (lo : Z.lo = 0) (low : D.aregs 8 = k) (area : D.aregs 5 = B + k) (hi : B + k < Z.hi) :
    Z.Exec Θ swapC D 4 fun E =>
      E.mem = D.mem ∘ Equiv.swap k (B + k) ∧ E.aregs = D.aregs ∧ ∀ r < 2, E.regs r = D.regs r := by
  refine .seq (.ld (.seq (.ld (.seq (.st (by omega) (by simp; omega) (.st (by omega) (by simp; omega)
    ⟨funext fun v => ?_, rfl, fun r _ => by simp [show r ≠ 3 by omega, show r ≠ 4 by omega]⟩))))))
  simp only [Store.setReg_mem, Store.setReg_aregs, Store.setReg_regs, low, area, writeAt_single_ite, Function.comp,
    Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem Sunk.count (h : Sunk B k C D) (v : ℕ) : Sunk B k C (D.setAddr 10 v) :=
  ⟨h.mem, h.low, h.area, fun a ha => by simp [ha, h.aregs a ha], h.regs⟩

private theorem run_sinkOne (h : Sunk B k C D) (lo : Z.lo = 0) (hi : B + k < Z.hi) (far : Z.hi ≤ Z.far) :
    Z.Exec Θ sinkOne D 6 fun E => Sunk B (k + 1) C E ∧ E.aregs 10 = D.aregs 10 := by
  refine .seq (k₁ := 4) ((run_swapC lo h.low h.area hi).mono fun _ E ⟨mem, aregs, regs⟩ => ?_)
  refine .seq (k₁ := 1) (.inc (by rw [aregs, h.low]; omega)
    (.inc (by simp [aregs, h.area]; omega) ⟨?_, by simp [aregs]⟩))
  exact ⟨by simp [mem, h.mem, sink, Function.comp_assoc], by simp [aregs, h.low], by simp [aregs, h.area]; omega,
    fun a ha => by simp [aregs, ha, h.aregs a ha], fun r hr => (regs r hr).trans (h.regs r hr)⟩

theorem run_sinkC (h : Sunk B k C D) (count : C.aregs a = n) (ha : a ≠ 5 ∧ a ≠ 8 ∧ a ≠ 10) (zero : C.aregs 11 = 0)
    (lo : Z.lo = 0) (hi : B + k + n ≤ Z.hi) (far : Z.hi ≤ Z.far) :
    Z.Exec Θ (sinkC a) D (10 * n + 2) (Sunk B (k + n) C) := by
  have loop {n k D} (h : Sunk B k C D) (cnt : D.aregs 10 = n) (hi : B + k + n ≤ Z.hi) :
      Z.Exec Θ (whileNot (.eq (.reg 10) (.reg 11)) (sinkOne ;; dec 10 1)) D (9 * n + 1) (Sunk B (k + n) C) := by
    induction n generalizing k D with
    | zero => exact .exit (cnt.trans ((h.aregs 11 (by omega)).trans zero).symm) h
    | succ n ih =>
      refine .again (k₁ := 7) (by simp [cnt, h.aregs 11 (by omega), zero]) (.seq (k₁ := 6)
        ((run_sinkOne h lo (by omega) far).mono fun _ E ⟨sunk, same⟩ => .dec ?_))
      exact (ih (sunk.count _) (by simp [same, cnt]) (by omega)).mono fun _ _ => Nat.add_right_comm k 1 n ▸ id
  have value := (h.aregs a ha).trans count
  exact .seq (k₁ := n + 1) (.point value.le (loop (h.count _) (by simp [value]) hi).le)

theorem run_sinkCall {ℓ : ℕ} (low : C.aregs 8 = 0) (area : C.aregs 5 = B) (written : C.aregs 6 = ℓ)
    (count : C.aregs 7 = n) (zero : C.aregs 11 = 0) (lo : Z.lo = 0) (hi : B + ℓ + n < Z.hi) (far : Z.hi ≤ Z.far) :
    Z.Exec Θ sinkCall C (10 * (ℓ + n + 1)) (Sunk B (ℓ + n + 1) C) := by
  refine .seq (k₁ := 10 * ℓ + 2) ((run_sinkC (.zero low area) written (by omega) zero lo (by omega) far).mono ?_)
  refine fun _ _ query => .seq (k₁ := 10 * n + 2) ((run_sinkC query count (by omega) zero lo (by omega) far).mono ?_)
  exact fun _ _ answer => (run_sinkOne answer lo (by omega) far).mono fun _ _ h => by simpa using h.1

theorem run_raiseC (low : D.aregs 8 = k) (area : D.aregs 5 = B + k) (zero : D.aregs 11 = 0) (lo : Z.lo = 0)
    (hi : B + k ≤ Z.hi) : Z.Exec Θ raiseC D (8 * k + 1) fun C => Sunk B k C D ∧ C.aregs 8 = 0 ∧ C.aregs 5 = B := by
  induction k generalizing D with
  | zero => exact .exit (low.trans zero.symm) ⟨.zero low area, low, area⟩
  | succ k ih =>
    refine .again (k₁ := 6) (by simp [low, zero]) (.seq (.dec (.seq (.dec
      ((run_swapC (k := k) (B := B) lo (by simp [low]) (by simp [area]) (by omega)).mono
        fun _ E ⟨mem, aregs, regs⟩ => ?_)))))
    refine (ih (by simp [aregs, low]) (by simp [aregs, area]) (by simpa [aregs] using zero) (by omega)).mono
      fun _ C ⟨sunk, rest⟩ =>
        ⟨⟨?_, low, area, fun a ha => ?_, fun r hr => (regs r hr).symm.trans (sunk.regs r hr)⟩, rest⟩
    · rw [sink, Equiv.Perm.coe_mul, ← Function.comp_assoc, ← sunk.mem, mem]
      funext v; simp
    · simpa [aregs, ha] using sunk.aregs a ha

end

/-! ## The language of the host: stacks of symbols, two words, an area for calls -/

/-- Commands; `x` and `y` are the data registers 0 and 1. -/
inductive Cmd : Type
  | skip
  | seq (a b : Cmd)
  | ifZero (a b : Cmd)
  | whileSet (c : Cmd)
  | whileCount (c : Cmd)
  | set (v : Word)
  | opX (f : Op) (v : Fin 64)
  | opY (f : Op) (v : Fin 64)
  | load | merge
  | push (j : ℕ)
  | pop (j : ℕ)
  | clear | emit | count | tick | rewind
  | next (low : Bool)
  | param (second : Bool)
  | call

namespace Cmd

/-- One command after the other. -/
scoped infixr:30 " ⨟ " => Cmd.seq

/-- `c`, `k` times. -/
@[expose] def times (k : ℕ) (c : Cmd) : Cmd := Nat.repeat (seq c) k skip

/-- The register that points to the first free row of the stack `j`; the last stack is `w`. -/
@[expose] def head (w j : ℕ) : ℕ := 20 + min j w

/-- The code; `g` answers the calls. -/
@[expose] def code (w : ℕ) (g : Code Ω Ξ) : Cmd → Code Ω Ξ
  | skip => .skip
  | seq a b => a.code w g ;; b.code w g
  | ifZero a b => .ite (.zero 0) (a.code w g) (b.code w g)
  | whileSet c => whileNot (.zero 0) (c.code w g)
  | whileCount c => whileNot (.eq (.reg 7) (.reg 11)) (c.code w g)
  | set v => atom (.mov 0 (.lit v))
  | opX f v => atom (.op f 0 (.reg 0) (.lit (.ofNat _ v)))
  | opY f v => atom (.op f 1 (.reg 1) (.lit (.ofNat _ v)))
  | load => atom (.mov 0 (.reg 1))
  | merge => atom (.op .or 1 (.reg 1) (.reg 0))
  | push j => .ite (.eq (.reg (head w j)) (.reg 5)) (inc 5 (w + 1) ;; inc 4 (w + 1)) .skip ;;
      inc (head w j) (min j w) ;; atom (.st (.reg (head w j)) (.reg 0)) ;; inc (head w j) (w + 1 - min j w)
  | pop j => .ite (.eq (.reg (head w j)) (.reg 1)) (atom (.mov 0 (.lit 0)))
      (dec (head w j) (w + 1 - min j w) ;; atom (.ld 0 (.reg (head w j))) ;; dec (head w j) (min j w))
  | clear => whileNot (.eq (.reg 6) (.reg 11)) (dec 4 1 ;; dec 6 1)
  | emit => atom (.st (.reg 4) (.reg 1)) ;; inc 4 1 ;; inc 6 1
  | count => point 7 6
  | tick => dec 7 1
  | rewind => point 3 11
  | next true => atom (.ld 1 (.reg 3)) ;; inc 3 1
  | next false => atom (.ld 1 (.reg 4)) ;; inc 4 1 ;; inc 6 1
  | param b => point 7 (bif b then 2 else 1)
  | call => sinkCall ;; g ;; raiseC

theorem avoids_code {w : ℕ} {g : Code Ω Ξ} {q n} (h : g.Avoids q n) (c : Cmd) :
    (c.code w g).Avoids q n := by
  fun_induction code w g c <;> simp [*]

/-- A command counts `u`, a call `f + 4 u`. -/
@[expose] def size (u f : ℕ) : Cmd → ℕ
  | skip => 0
  | seq a b => a.size u f + b.size u f
  | ifZero a b => a.size u f + b.size u f + u
  | whileSet c | whileCount c => c.size u f + u
  | call => f + 4 * u
  | _ => u

@[simp] theorem size_times (u f k) (c : Cmd) : (times k c).size u f = k * c.size u f := by
  induction k with
  | zero => simp [times, Nat.repeat, size]
  | succ k ih => rw [Nat.succ_mul, ← ih, Nat.add_comm _ (c.size u f)]; rfl

variable {w : ℕ} {g : Code Ω Ξ}

theorem length_code (c : Cmd) : (c.code w g).length ≤ c.size (10 * (w + 1)) g.length := by
  fun_induction code w g c <;>
    simp only [size, Code.length, inc, dec, length_times, Test.size, length_sinkCall, length_raiseC] <;> omega

theorem tame (hg : Tame 20 g) (c : Cmd) : Tame (21 + w) (c.code w g) := by
  have hd (j) : head w j < 21 + w := by unfold head; omega
  have low {a} (h : a < 21 := by omega) : a < 21 + w := by omega
  have fixed {c : Code Ω Ξ} (h : Tame.check 20 c) : Tame (21 + w) c := (Tame.of_check h).mono (by omega)
  induction c with
  | seq _ _ ih ih' => exact ih.seq ih'
  | ifZero _ _ ih ih' => exact ih.ite ih'
  | whileSet _ ih | whileCount _ ih => exact ih.whileNot
  | opX _ v | opY _ v => exact fixed (decide_eq_true (by simp; omega))
  | push j =>
    exact (((Tame.inc low _).seq (.inc low _)).ite .skip).seq
      ((Tame.inc (hd j) _).seq ((fixed rfl).seq (.inc (hd j) _)))
  | pop j => exact (fixed rfl).ite ((Tame.dec (hd j) _).seq ((fixed rfl).seq (.dec (hd j) _)))
  | next b => cases b <;> exact fixed rfl
  | call => exact (tame_sinkCall.seq (hg.seq tame_raiseC)).mono (by omega)
  | _ => exact fixed rfl

end Cmd

/-- The stacks, the number of rows that they may fill, the two words, the words written to the area, the counter, the
words that are left to read, and whether these are words of the input or lie after the words written. -/
structure State : Type where
  st : St
  cap : ℕ
  (x y : Word)
  out : List Word
  cnt : ℕ
  inp : List Word
  low : Bool

/-- The last stack, a bound for the heights, for the time of a round, for the space of guests that halt; the number
in the second register and the input; the space of guests that need not halt; the second parameter and the
memory at the start. -/
structure Dims : Type where
  (w Y N S L : ℕ)
  input : List Word
  E : ℕ∞ := 0
  told : ℕ := L
  whole : List Word := input

/-- The words `l` lie in the memory from the address `a` on. -/
@[expose] def Lies (mem : ℕ → Word) (a : ℕ) (l : List Word) : Prop := readWords mem a l.length = l

theorem lies_iff {mem a l} : Lies mem a l ↔ ∀ i (h : i < l.length), mem (a + i) = l[i] :=
  ⟨fun e i h => by simpa [readWords] using List.getElem_of_eq e (i := i) (by simpa using h),
    fun h => List.ext_getElem (by simp) fun i _ hi => by simpa [readWords] using h i hi⟩

theorem Lies.nil {mem a} : Lies mem a [] := rfl

theorem lies_memOf (l) : Lies (Prog.memOf l) 0 l := readWords_writeAt _ 0 l

theorem Lies.frame {mem mem' a l} (h : Lies mem a l) (e : ∀ i < l.length, mem' (a + i) = mem (a + i)) : Lies mem' a l :=
  lies_iff.2 fun i hi => (e i hi).trans (lies_iff.1 h i hi)

theorem lies_writeAt (mem : ℕ → Word) (a : ℕ) (l : List Word) : Lies (writeAt mem a l) a l := readWords_writeAt ..

theorem lies_append {mem a s q} : Lies mem a (s ++ q) ↔ Lies mem a s ∧ Lies mem (a + s.length) q := by
  rw [Lies, List.length_append, readWords_add]
  exact ⟨fun h => List.append_inj h (length_readWords ..), fun h => by rw [h.1, h.2]⟩

theorem Lies.of_prefix {mem a l u} (h : Lies mem a l) (e : u <+: l) : Lies mem a u :=
  have ⟨_, e⟩ := e
  (lies_append.1 (e ▸ h)).1

/-- Words are written behind those that lie there. -/
theorem Lies.append {mem a s} (h : Lies mem a s) (q : List Word) : Lies (writeAt mem (a + s.length) q) a (s ++ q) :=
  lies_append.2 ⟨h.frame fun _ _ => writeAt_outside _ _ _ (by omega), lies_writeAt ..⟩

theorem lies_singleton {mem a x} : Lies mem a [x] ↔ mem a = x := List.singleton_inj

theorem lies_cons {mem a x l} : Lies mem a (x :: l) ↔ mem a = x ∧ Lies mem (a + 1) l :=
  (lies_append (s := [x])).trans (and_congr_left' lies_singleton)

theorem Lies.tail {mem a x l} (h : Lies mem a (x :: l)) : mem a = x ∧ Lies mem (a + 1) l := lies_cons.1 h

theorem Lies.shows {mem a l} (h : Lies mem a (pack l)) : Shows mem a l := fun j hj => by
  have lt : j / 64 < (pack l).length := by rw [length_pack]; omega
  rw [← getLsbD_pack, lies_iff.1 h _ lt, List.getD_eq_getElem _ _ lt]

/-- The number `a` in `n` words. -/
@[expose] def numWords : ℕ → ℕ → List Word
  | 0, _ => []
  | n + 1, a => .ofNat 64 a :: numWords n (a / 2 ^ 64)

@[simp] theorem length_numWords (n a : ℕ) : (numWords n a).length = n := by
  induction n generalizing a <;> simp [numWords, *]

theorem numWords_succ (n a : ℕ) : numWords (n + 1) a = numWords n a ++ [.ofNat 64 (a / 2 ^ (64 * n))] := by
  induction n generalizing a with
  | zero => simp [numWords]
  | succ n ih => rw [numWords, ih, numWords, Nat.div_div_eq_div_mul, ← pow_add, add_comm 64]; rfl

theorem getElem_numWords {n a i : ℕ} (h : i < (numWords n a).length) :
    (numWords n a)[i] = .ofNat 64 (a / 2 ^ (64 * i)) := by
  induction n generalizing a i with
  | zero => simp at h
  | succ n ih =>
    obtain _ | i := i
    · simp [numWords]
    · simp only [numWords, List.getElem_cons_succ, ih, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm 64]

theorem wordsNum_append (l l' : List Word) : wordsNum (l ++ l') = wordsNum l + 2 ^ (64 * l.length) * wordsNum l' := by
  induction l with
  | nil => simp [show wordsNum [] = 0 from rfl]
  | cons a l ih =>
    rw [List.cons_append, show wordsNum (_ :: _) = _ + 2 ^ 64 * _ from rfl, ih,
      show wordsNum (a :: l) = _ + 2 ^ 64 * _ from rfl, List.length_cons]
    ring

theorem numWords_wordsNum (l : List Word) : numWords l.length (wordsNum l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, numWords, show wordsNum (a :: l) = a.toNat + 2 ^ 64 * wordsNum l from rfl,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a.isLt, Nat.zero_add, ih]
    exact congrArg (· :: l) (BitVec.eq_of_toNat_eq (by simpa [wordBits] using a.isLt))

theorem numWords_zero (n : ℕ) : numWords n 0 = .replicate n 0 := by
  induction n <;> simp [numWords, List.replicate_succ, *]

theorem wordsNum_numWords {n a : ℕ} (h : a < 2 ^ (64 * n)) : wordsNum (numWords n a) = a := by
  induction n generalizing a with
  | zero => exact (Nat.lt_one_iff.1 h).symm
  | succ n ih =>
    rw [numWords, show wordsNum (_ :: _) = _ + 2 ^ 64 * _ from rfl,
      ih (Nat.div_lt_of_lt_mul (by rwa [← pow_add, add_comm])), BitVec.toNat_ofNat, Nat.mod_add_div]

namespace Dims

variable (d : Dims)

/-- The address of the row `i`. -/
@[expose] def row (i : ℕ) : ℕ := d.input.length + (d.w + 1) * i

/-- A bound for all addresses. -/
@[expose] def top : ℕ := d.row d.Y + 2 * d.Y + d.told + d.w + 70

/-- The memory. -/
@[expose] def zone : Zone := ⟨0, d.top, d.top, d.S + d.top + 20 * wt d.top⟩

/-- The column `j` holds the symbols, the top in the highest row. -/
@[expose] def Column (mem : ℕ → Word) (j : ℕ) : List Sym → Prop
  | [] => True
  | s :: l => mem (d.row l.length + j) = symW s ∧ Column mem j l

/-- The store holds the state. -/
structure Rep (s : State) (C : Store) : Prop where
  first : C.aregs 1 = d.input.length
  second : C.aregs 2 = d.L
  zero : C.aregs 11 = 0
  level : C.aregs 8 = 0
  input : Lies C.mem 0 d.input
  x : C.regs 0 = s.x
  y : C.regs 1 = s.y
  cap : s.cap ≤ d.Y
  area : C.aregs 5 = d.row s.cap
  height : ∀ j ≤ d.w, (s.st j).length ≤ s.cap
  head : ∀ j ≤ d.w, C.aregs (20 + j) = d.row (s.st j).length
  column : ∀ j ≤ d.w, d.Column C.mem j (s.st j)
  written : C.aregs 6 = s.out.length
  write : C.aregs 4 = d.row s.cap + s.out.length
  out : Lies C.mem (d.row s.cap) s.out
  short : s.out.length ≤ 2 * d.Y + 1
  cnt : C.aregs 7 = s.cnt
  inp : Lies C.mem (if s.low then C.aregs 3 else C.aregs 4) s.inp
  place : if s.low then C.aregs 3 + s.inp.length ≤ d.input.length else s.out.length + s.inp.length ≤ 2 * d.Y + 1

variable {d} {i i' j j' : ℕ} {mem mem' : ℕ → Word} {l : List Sym} {s : State} {C : Store}

theorem row_succ (i : ℕ) : d.row (i + 1) = d.row i + (d.w + 1) := by simp [row, Nat.mul_add, Nat.add_assoc]
theorem row_mono (h : i ≤ i') : d.row i ≤ d.row i' := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
theorem le_row (i : ℕ) : d.input.length + i ≤ d.row i := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ d.w.succ_pos) _
theorem row_lt (h : i < i') : d.row i + (d.w + 1) ≤ d.row i' := row_succ i ▸ row_mono h

theorem row_inj : d.row i = d.row i' ↔ i = i' := by
  refine ⟨fun e => ?_, congrArg _⟩
  rcases lt_trichotomy i i' with h | h | h
  exacts [by have := row_lt (d := d) h; omega, h, by have := row_lt (d := d) h; omega]

theorem cell_inj (hj : j ≤ d.w) (hj' : j' ≤ d.w) (e : d.row i + j = d.row i' + j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with h | rfl | h
  exacts [by have := row_lt (d := d) h; omega, by omega, by have := row_lt (d := d) h; omega]

theorem Column.frame (h : d.Column mem j l) (e : ∀ i < l.length, mem' (d.row i + j) = mem (d.row i + j)) :
    d.Column mem' j l := by
  induction l with
  | nil => trivial
  | cons s l ih => exact ⟨(e _ (by simp)).trans h.1, ih h.2 fun i hi => e i (by simp; omega)⟩

theorem Column.of_row {d' : Dims} (e : d'.row = d.row) (h : d.Column mem j l) : d'.Column mem j l := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ⟨e ▸ h.1, ih h.2⟩

theorem Rep.area_le (h : d.Rep s C) :
    d.input.length ≤ d.row s.cap ∧ d.row s.cap + 2 * d.Y + d.told + d.w + 70 ≤ d.top := by
  have := le_row (d := d) s.cap; have := row_mono (d := d) h.cap
  unfold top; omega

/-- The memory below the area is as before. -/
theorem Rep.below (h : d.Rep s C) (e : ∀ a < d.row s.cap, mem a = C.mem a) :
    Lies mem 0 d.input ∧ ∀ j ≤ d.w, d.Column mem j (s.st j) :=
  ⟨h.input.frame fun i hi => e _ (by have := h.area_le; omega), fun j hj => (h.column j hj).frame fun i hi =>
    e _ (by have := row_lt (d := d) (hi.trans_le (h.height j hj)); omega)⟩

end Dims

end QL.Tape
