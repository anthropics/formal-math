/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Machine
public import Crypto.Words.Memory

/-! # Code that loads addresses and halts, and numbers of several words -/

public section

open scoped ENNReal

namespace QL.Pointer

open Crypto Crypto.Comp Crypto.Asm Asm.Code Tape
open Prog (Store wt)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-! ## The rules -/

/-- The number of cells that are not zero. -/
@[expose] noncomputable def filled (C : Store) : ℕ∞ := {v | C.mem v ≠ 0}.encard

theorem filled_le {C : Store} {n : ℕ} (h : ∀ v, n ≤ v → C.mem v = 0) : filled C ≤ n :=
  (Set.encard_le_encard (t := Set.Iio n) fun v hv => not_le.1 (mt (h v) hv)).trans
      (by simp [← Finset.coe_Iio])

theorem filled_write (C : Store) (a : ℕ) (y : Word) : filled (C.write a [y]) ≤ filled C + 1 :=
  (Set.encard_le_encard (t := insert a {v | C.mem v ≠ 0}) fun v hv =>
    or_iff_not_imp_left.2 fun ne => by simpa [ne] using hv).trans (Set.encard_insert_le ..)

/-- Registers below `regs`, addresses up to `far`, which have at most `unit` words, and `cells` cells. -/
structure Bounds : Type where
  (regs far unit cells : ℕ)
  wide : wt far ≤ unit

namespace Bounds

variable (b : Bounds)

/-- The space. -/
@[expose] def space : ℕ := 2 * b.regs + 130 + b.regs * b.unit + b.cells

/-- What the stores keep. -/
@[expose] def invariant (p : Pool) : Invariant where
  pool := p
  space := b.space
  Holds D := p.Loaded D ∧ Near (regsBelow b.regs) .univ {} ⊤ D ∧ (∀ a, (decode D).aregs a ≤ b.far) ∧ filled D ≤ b.cells
  loaded _ h := h.1
  fits D := by
    rintro ⟨-, near, low, few⟩
    have finite : {v | D.mem v ≠ 0}.Finite := Set.finite_of_encard_le_coe few
    have fp := Near.fp_le (A := finite.toFinset) (T := b.far) { near with mem v hv := by simpa using hv } fun a ha => by
      obtain ⟨a, -, rfl⟩ : ∃ r < b.regs, areg r = a := by simpa [regsBelow] using ha
      exact low a
    have cells : finite.toFinset.card ≤ b.cells := Nat.cast_le.1 (finite.encard_eq_coe_toFinset_card.ge.trans few)
    have regs := spaceBound_le_of_subset (r := b.regs) subset_rfl b.far finite.toFinset
    have := Nat.mul_le_mul_left b.regs b.wide
    exact Nat.cast_le.2 (by simp only [space, show Store.fp {} = 0 by simp [Store.fp]] at *; omega)

/-- The code runs from `C` without effects to a store with `Q`, within `k` steps and these bounds; it loads no
address above those that it holds. -/
@[expose] def Steps (Θ : QSig Ω Ξ) (c : Code Ω Ξ) (C : Store) (k : ℕ) (Q : Store → Prop) : Prop :=
  Tame b.regs c → ∀ (W : Watch) (ω : Type) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) p post μ B, V.Good ⊤ →
    W.top ≤ W.own → filled C + k ≤ b.cells →
    (∀ E, filled E ≤ filled C + k → Q E → post E μ ≤ B) → c.Value (b.invariant p) V τ 0 C post μ (τ * k + B)

variable {b} {c c₁ c₂ : Code Ω Ξ} {C : Store} {k k₁ a a' r n : ℕ} {P Q : Store → Prop} {t : Test} {x y : DOp}

private theorem parts {ρ ρ₁ ρ₂} {c : Code Ω Ξ ρ} {c₁ : Code Ω Ξ ρ₁} {c₂ : Code Ω Ξ ρ₂} (h : Tame r c)
    (pool : ∀ p, c.pool ⊆ p → c₁.pool ⊆ p ∧ c₂.pool ⊆ p) (dests : c.dests = c₁.dests ∪ c₂.dests) :
    Tame r c₁ ∧ Tame r c₂ :=
  have := Finset.union_subset_iff.1 (dests ▸ h.targets)
  ⟨⟨(pool _ h.pool).1, this.1⟩, (pool _ h.pool).2, this.2⟩

namespace Steps

theorem mono (h : b.Steps Θ c C k₁ P) (le : ∀ E, P E → Q E) (hk : k₁ ≤ k := by omega) : b.Steps Θ c C k Q :=
  fun tame W ω V τ p post μ B hV own room after => (h tame W ω V τ p post μ B hV own (le_trans (by gcongr) room)
    fun E few hE => after E (few.trans (by gcongr)) (le E hE)).le (by gcongr)

theorem le (h : b.Steps Θ c C k₁ Q) (hk : k₁ ≤ k := by omega) : b.Steps Θ c C k Q := h.mono (fun _ => id) hk

theorem skip (h : Q C) : b.Steps Θ .skip C k Q :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ after => .le .skip (le_add_left (after C le_self_add h))

theorem seq (h : b.Steps Θ c₁ C k₁ fun D => b.Steps Θ c₂ D (k - k₁) Q) (hk : k₁ ≤ k := by omega) :
    b.Steps Θ (c₁ ;; c₂) C k Q := by
  intro tame W ω V τ p post μ B hV own room after
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨left, right⟩ := parts tame (fun _ => Pool.union_subset.1) rfl
  rw [Nat.add_sub_cancel_left] at h
  rw [Nat.cast_add, ← add_assoc] at room after
  refine .le (.seq_least (h left W ω V τ p _ μ (τ * k + B) hV own (le_of_add_le_left room) fun D few rest =>
    Value.least_le (rest right W ω V τ p post μ B hV own (le_trans (by gcongr) room)
      fun E more => after E (more.trans (by gcongr))))) (le_of_eq (by push_cast; ring))

theorem bind (h : b.Steps Θ c₁ C k₁ P) (rest : ∀ D, P D → b.Steps Θ c₂ D (k - k₁) Q) (hk : k₁ ≤ k := by omega) :
    b.Steps Θ (c₁ ;; c₂) C k Q := seq (h.mono rest le_rfl) hk

private theorem later (h : b.Steps Θ c C (k - n) Q) (hk : n ≤ k) {c' : Code Ω Ξ} (tame : Tame b.regs c' → Tame b.regs c)
    (value : ∀ (_ : Watch) ω (V : FnT (effSig Θ) ω) τ Z post μ B, V.Good ⊤ → c.Value Z V τ 0 C post μ B →
      c'.Value Z V τ 0 C post μ (τ * n + B)) : b.Steps Θ c' C k Q := by
  intro whole W ω V τ p post μ B hV own room after
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at h
  exact (value W ω V τ _ post μ _ hV (h (tame whole) W ω V τ p post μ B hV own (le_trans (by gcongr; omega) room)
    fun E few => after E (few.trans (by gcongr; omega)))).le (le_of_eq (by push_cast; ring))

private theorem size_le (τ : ℝ≥0∞) : τ * t.size ≤ τ := mul_le_of_le_one_right' (by cases t <;> simp [Test.size])

private theorem branches (h : Tame r (ite t c₁ c₂)) : Tame r c₁ ∧ Tame r c₂ :=
  parts h (fun _ h => by simp only [Code.pool, Pool.union_subset] at h; tauto) rfl

theorem ite_pos (ht : t.Holds C) (h : b.Steps Θ c₁ C (k - 2) Q) (hk : 2 ≤ k := by omega) :
    b.Steps Θ (ite t c₁ c₂) C k Q :=
  h.later hk (fun h => (branches h).1) fun _ _ _ τ _ _ _ _ hV h => (h.ite_pos hV ht).le
    (add_le_add_left ((size_le τ).trans (le_mul_of_one_le_right' (by norm_num))) _)

theorem ite_neg (ht : ¬t.Holds C) (h : b.Steps Θ c₂ C (k - 2) Q) (hk : 2 ≤ k := by omega) :
    b.Steps Θ (ite t c₁ c₂) C k Q :=
  h.later hk (fun h => (branches h).2) fun _ _ _ τ _ _ _ _ hV h =>
      (Value.ite_neg hV ht (h.of_le hV fun _ _ => le_rfl)).le
    (by grw [size_le, ← add_assoc, ← mul_two]; rfl)

theorem exit (ht : t.Holds C) (h : Q C) (hk : 1 ≤ k := by omega) : b.Steps Θ (whileNot t c) C k Q :=
  fun _ _ _ _ τ _ _ _ _ hV _ _ after => (Value.loop_exit hV ht).le
    (add_le_add ((size_le τ).trans (le_mul_of_one_le_right' (Nat.one_le_cast.2 hk))) (after C le_self_add h))

theorem again (ht : ¬t.Holds C) (h : b.Steps Θ c C k₁ fun D => b.Steps Θ (whileNot t c) D (k - (k₁ + 2)) Q)
    (hk : k₁ + 2 ≤ k := by omega) : b.Steps Θ (whileNot t c) C k Q := by
  intro tame W ω V τ p post μ B hV own room after
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at h
  have le : (k₁ : ℕ∞) + k ≤ (k₁ + 2 + k : ℕ) := mod_cast (by omega)
  refine .le (.loop_again hV ht (h ⟨(Pool.union_subset.1 (Pool.union_subset.1 tame.pool).1).2, tame.targets⟩ W ω V τ p
      _ μ
    (τ + (τ * k + B)) hV own (le_trans (by gcongr; omega) room) fun D few rest => add_le_add_right (Value.least_le
      (rest tame W ω V τ p post μ B hV own (by grw [few, add_assoc, le, room])
        fun E more => after E (by grw [more, few, add_assoc, le]))) τ)) ?_
  grw [size_le]
  exact le_of_eq (by push_cast; ring)

private theorem atom {u : Atom} (h : Q (u.act C)) (cost : (∀ a, C.aregs a ≤ b.far) → u.steps C ≤ k) (pos : 1 ≤ k)
    (low : (∀ a, C.aregs a ≤ b.far) → ∀ a, (u.act C).aregs a ≤ b.far) (few : filled (u.act C) ≤ filled C + 1)
    (loads : ∀ D, decode D = C → ∃ j, u.lower.Loads (C.aregs j) D := by exact fun _ _ => ⟨0, fun _ _ _ => nofun⟩) :
        b.Steps Θ (.atom u) C k Q := by
  intro tame W ω V τ p post μ B hV own room after
  have more : filled (u.act C) ≤ filled C + k := few.trans (by gcongr; exact_mod_cast pos)
  refine .of_pool fun hp => .of_holds fun D shown held => .atom_of_watched fun seen =>
      (Value.atom_of_keeps hV u ?_ ?_).le
    (add_le_add (mul_le_mul_right (Nat.cast_le.2 (cost (shown ▸ held.2.2.1))) τ) (after _ more h))
  · rintro D rfl ⟨loaded, near, bound, -⟩
    obtain ⟨same, -, loaded'⟩ := loaded.atom hp
    refine ⟨loaded', (near.atom tame.targets (loaded.tame hp (M := ⊤) ?_ subset_rfl fun _ => rfl)).mono le_top,
      same ▸ low bound, ?_⟩
    · cases u <;> first | trivial | exact ⟨trivial, .inr rfl⟩
    · exact (congrArg filled same).trans_le (more.trans room)
  · exact fun E same A le _ _ _ e => have ⟨j, low⟩ := loads E same
      (low _ _ _ e).trans (Nat.cast_le.1 ((seen j).trans (own.trans le)))

private theorem low_set (low : ∀ a, C.aregs a ≤ b.far) {v} (hv : v ≤ b.far) (r) : (C.setAddr a v).aregs r ≤ b.far := by
  simp only [Store.setAddr_aregs, Function.update_apply]
  split
  exacts [hv, low r]

theorem mov {v} (h : Q (C.setReg r v)) : b.Steps Θ (.atom (.mov r (.lit v))) C 1 Q :=
  atom h (fun _ => le_rfl) le_rfl id le_self_add

theorem op {f} (h : Q (C.setReg r (f.eval (x.eval C.regs) (y.eval C.regs)))) : b.Steps Θ (.atom (.op f r x y)) C 1 Q :=
  atom h (fun _ => le_rfl) le_rfl id le_self_add

theorem ld (h : Q (C.setReg r (C.mem (C.aregs a)))) : b.Steps Θ (.atom (.ld r (.reg a))) C 1 Q :=
  atom h (fun _ => le_rfl) le_rfl id le_self_add

theorem st (h : Q (C.write (C.aregs a) [x.eval C.regs])) : b.Steps Θ (.atom (.st (.reg a) x)) C 1 Q :=
  atom h (fun _ => le_rfl) le_rfl id (filled_write ..)

theorem point (h : Q (C.setAddr a (C.aregs a'))) : b.Steps Θ (point a a') C b.unit Q :=
  atom h (fun low => (Prog.wt_eq _).ge.trans ((Prog.wt_mono (low a')).trans b.wide)) ((Prog.one_le_wt _).trans b.wide)
    (fun low => low_set low (low a')) le_self_add

theorem succ (le : C.aregs a < b.far) (h : Q (C.setAddr a (C.aregs a + 1))) :
    b.Steps Θ (.atom (.aadd a (.lit 1))) C 1 Q := atom h (fun _ => le_rfl) le_rfl (low_set · le) le_self_add

theorem pred (h : Q (C.setAddr a (C.aregs a - 1))) : b.Steps Θ (.atom (.asub a (.lit 1))) C 1 Q :=
  atom h (fun _ => le_rfl) le_rfl (fun low => low_set low ((Nat.sub_le ..).trans (low a))) le_self_add

theorem aset {v : Word} (le : v.toNat ≤ b.far) (h : Q (C.setAddr a v.toNat)) :
    b.Steps Θ (.atom (.aset a (.lit v))) C 1 Q := atom h (fun _ => le_rfl) le_rfl (low_set · le) le_self_add

/-- The words `l` are loaded as an address; the register `j` holds one that is as large. -/
theorem load {l : List Word} (lies : Lies C.mem (C.aregs a') l) (len : C.aregs r = l.length) (j : ℕ)
    (le : wordsNum l ≤ C.aregs j) (h : Q (C.setAddr a (wordsNum l))) :
    b.Steps Θ (.atom (.ald a (.reg a') (.reg r))) C (l.length + 1) Q := by
  have read : readWords C.mem (C.aregs a') (C.aregs r) = l := len ▸ lies
  refine atom (by simpa [read] using h) (fun _ => by simp [len, Nat.add_comm]) le_add_self
    (fun low => by simpa [read] using low_set low (le.trans (low j))) le_self_add ?_
  rintro D rfl
  refine ⟨j, ?_⟩
  rintro _ _ _ ⟨⟩
  exact read.symm ▸ le

/-- A part that halts, and then any code. -/
theorem value_seq {W : Watch} {ω : Type} {V : FnT (effSig Θ) ω} {τ p post μ B} (h : b.Steps Θ c₁ C k Q)
    (tame : Tame b.regs c₁) (hV : V.Good ⊤) (own : W.top ≤ W.own) (room : filled C + k ≤ b.cells)
    (rest : ∀ D, Q D → c₂.Value (b.invariant p) V τ 0 D post μ B) :
    (c₁ ;; c₂).Value (b.invariant p) V τ 0 C post μ (τ * k + B) :=
  .seq_least (h tame W ω V τ p _ μ B hV own room fun D _ hD => Value.least_le (rest D hD))

end Steps

end Bounds

/-! ## Numbers and blocks of words

The register `11` holds zero, `10` counts, `8` and `9` point to source and target. -/

/-- As often as the register `n` says. -/
@[expose] def often (n : ℕ) (c : Code Ω Ξ) : Code Ω Ξ :=
  point 10 n ;; whileNot (.eq (.reg 10) (.reg 11)) (c ;; atom (.asub 10 (.lit 1)))

/-- `a := a + n` -/
@[expose] def advance (a n : ℕ) : Code Ω Ξ := often n (atom (.aadd a (.lit 1)))

/-- `a := a - n` -/
@[expose] def retreat (a n : ℕ) : Code Ω Ξ := often n (atom (.asub a (.lit 1)))

/-- A word is copied. -/
@[expose] def carry : Code Ω Ξ :=
  atom (.ld 0 (.reg 8)) ;; atom (.st (.reg 9) (.reg 0)) ;; atom (.aadd 8 (.lit 1)) ;; atom (.aadd 9 (.lit 1))

/-- A word is cleared. -/
@[expose] def wipe : Code Ω Ξ := atom (.st (.reg 9) (.lit 0)) ;; atom (.aadd 9 (.lit 1))

/-- The number of `n` words at the register `9` grows by one. -/
@[expose] def count (n : ℕ) : Code Ω Ξ :=
  atom (.mov 1 (.lit 1)) ;; point 8 9 ;; often n (atom (.ld 0 (.reg 8)) ;; atom (.op .add 0 (.reg 0) (.reg 1)) ;;
    atom (.st (.reg 8) (.reg 0)) ;; atom (.op .eq 0 (.reg 0) (.lit 0)) ;; atom (.op .and 1 (.reg 0) (.reg 1)) ;;
    atom (.aadd 8 (.lit 1)))

/-- It grows by what the register `z` holds. -/
@[expose] def bump (n z : ℕ) : Code Ω Ξ :=
  point 7 z ;; whileNot (.eq (.reg 7) (.reg 11)) (count n ;; atom (.asub 7 (.lit 1)))

theorem writeAt_over {f : ℕ → Word} {a : ℕ} {l l' : List Word} (le : l.length ≤ l'.length) :
    writeAt (writeAt f a l) a l' = writeAt f a l' := by
  funext i; simp only [writeAt_apply]; grind

theorem writeAt_of_lies {f : ℕ → Word} {a : ℕ} {l : List Word} (h : Lies f a l) : writeAt f a l = f := by
  funext i
  rw [writeAt_apply]
  split
  next inside => rw [← lies_iff.1 h _ inside.2, Nat.add_sub_cancel' inside.1]
  next => rfl

/-- The memory is `m`, and the address registers outside `l` are as in `C`. -/
structure Changed (C : Store) (l : List ℕ) (m : ℕ → Word) (D : Store) : Prop where
  mem : D.mem = m
  aregs : ∀ a ∉ l, D.aregs a = C.aregs a

/-- `kept_by h [k₁, k₂]`: a register that `h` places outside a list is kept by the steps with the facts `k₁`, `k₂`. -/
macro "kept_by " h:ident " [" facts:term,* "]" : tactic => `(tactic|
  (simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h:ident; simp [$[$facts:term],*, $h:ident]))

open Bounds

variable {b : Bounds} {C : Store} {a n N j : ℕ}

/-- `I i` holds after `i` rounds, each of `j` steps; the loop ends after `N` rounds. -/
theorem steps_while {c : Code Ω Ξ} {t : Test} (I : ℕ → Store → Prop) (first : I 0 C)
    (test : ∀ i ≤ N, ∀ D, I i D → (t.Holds D ↔ i = N)) (round : ∀ i < N, ∀ D, I i D → b.Steps Θ c D j (I (i + 1))) :
    b.Steps Θ (whileNot t c) C ((j + 2) * N + 1) (I N) := by
  suffices ∀ m ≤ N, ∀ D, I (N - m) D → b.Steps Θ (whileNot t c) D ((j + 2) * m + 1) (I N) from
    this N le_rfl C (by rwa [Nat.sub_self])
  intro m le
  induction m with
  | zero => exact fun D h => .exit ((test _ le_rfl D h).2 rfl) h
  | succ m ih =>
    exact fun D h => .again (k₁ := j) (mt (test _ (by omega) D h).1 (by omega)) ((round _ (by omega) D h).mono
      fun E next => (ih (by omega) E (by rwa [show N - m = N - (m + 1) + 1 by omega])).le (by rw [Nat.mul_succ]; omega))
      (by rw [Nat.mul_succ]; omega)

theorem steps_often {c : Code Ω Ξ} (I : ℕ → Store → Prop) (times : C.aregs n = N) (zero : C.aregs 11 = 0)
    (first : I 0 (C.setAddr 10 N)) (free : ∀ i D v, I i D → I i (D.setAddr 10 v))
    (round : ∀ i < N, ∀ D, I i D → b.Steps Θ c D j fun E => I (i + 1) E ∧ E.aregs 10 = D.aregs 10 ∧
      E.aregs 11 = D.aregs 11) : b.Steps Θ (often n c) C (b.unit + (j + 3) * N + 1) (I N) := by
  subst times
  exact .seq (k₁ := b.unit) (.point ((steps_while (j := j + 1)
    (fun i D => I i D ∧ D.aregs 10 = C.aregs n - i ∧ D.aregs 11 = 0) ⟨first, by simp, by simpa⟩
    (fun i le D h => by simp [h.2]; omega) fun i lt D h => (round i lt D h.1).bind fun E ⟨next, ten, eleven⟩ =>
      .le (k₁ := 1) (.pred ⟨free _ _ _ next, by simp [ten, h.2.1, Nat.sub_sub], by simp [eleven, h.2.2]⟩)).mono
        (fun _ h => h.1) (by rw [Nat.add_assoc j]; omega)))

section
variable (times : C.aregs n = N) (zero : C.aregs 11 = 0) (short : N ≤ b.unit)
include times zero short

theorem steps_advance (far : C.aregs a + N ≤ b.far) (free : a ≠ 10 ∧ a ≠ 11 := by omega) :
    b.Steps Θ (advance a n) C (6 * b.unit) fun D => Changed C [a, 10] C.mem D ∧ D.aregs a = C.aregs a + N := by
  have := (Prog.one_le_wt _).trans b.wide
  refine (steps_often (j := 1) (fun i D => Changed C [a, 10] C.mem D ∧ D.aregs a = C.aregs a + i) times zero
    ⟨⟨rfl, fun _ h => by simp_all⟩, by simp [free]⟩
    (fun _ _ _ h => ⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [free, h.2]⟩)
    fun i _ D h => .succ (by omega) ⟨⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [h.2]; omega⟩,
      by simp [free.1.symm], by simp [free.2.symm]⟩).le

theorem steps_retreat (free : a ≠ 10 ∧ a ≠ 11 := by omega) :
    b.Steps Θ (retreat a n) C (6 * b.unit) fun D => Changed C [a, 10] C.mem D ∧ D.aregs a = C.aregs a - N := by
  have := (Prog.one_le_wt _).trans b.wide
  refine (steps_often (j := 1) (fun i D => Changed C [a, 10] C.mem D ∧ D.aregs a = C.aregs a - i) times zero
    ⟨⟨rfl, fun _ h => by simp_all⟩, by simp [free]⟩
    (fun _ _ _ h => ⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [free, h.2]⟩)
    fun i _ D h => .pred ⟨⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [h.2]; omega⟩,
      by simp [free.1.symm], by simp [free.2.symm]⟩).le

end

theorem steps_carry {s d i : ℕ} {D : Store} (apart : d ≤ s ∨ s + N ≤ d) (far : s + N ≤ b.far ∧ d + N ≤ b.far)
    (lt : i < N)
    (h : Changed C [8, 9, 10] (writeAt C.mem d (readWords C.mem s i)) D ∧ D.aregs 8 = s + i ∧ D.aregs 9 = d + i) :
    b.Steps Θ carry D 4 fun E => (Changed C [8, 9, 10] (writeAt C.mem d (readWords C.mem s (i + 1))) E ∧
      E.aregs 8 = s + (i + 1) ∧ E.aregs 9 = d + (i + 1)) ∧ ∀ r, r ≠ 8 ∧ r ≠ 9 → E.aregs r = D.aregs r := by
  obtain ⟨⟨mem, kept⟩, source, target⟩ := h
  refine .seq (k₁ := 1) (.ld (.seq (k₁ := 1) (.st (.seq (k₁ := 1) (.succ (by simp; omega) (.succ (by simp; omega)
    ⟨⟨⟨?_, fun r hr => by simp_all [kept r hr]⟩, by simp [source]; omega, by simp [target]; omega⟩,
      fun r hr => by simp [hr]⟩))))))
  have word : writeAt C.mem d (readWords C.mem s i) (s + i) = C.mem (s + i) := writeAt_outside _ _ _ (by simp; omega)
  rw [readWords_add, ← writeAt_append, show readWords C.mem (s + i) 1 = [C.mem (s + i)] by simp [readWords]]
  simp [mem, source, target, word]

theorem steps_wipe {d i : ℕ} {D : Store} (far : d + i < b.far)
    (h : Changed C [9, 10] (writeAt C.mem d (.replicate i 0)) D ∧ D.aregs 9 = d + i) :
    b.Steps Θ wipe D 2 fun E => (Changed C [9, 10] (writeAt C.mem d (.replicate (i + 1) 0)) E ∧
      E.aregs 9 = d + (i + 1)) ∧ ∀ r ≠ 9, E.aregs r = D.aregs r := by
  obtain ⟨⟨mem, kept⟩, target⟩ := h
  refine .seq (k₁ := 1) (.st (.succ (by simp; omega)
    ⟨⟨⟨?_, fun r hr => by simp_all [kept r hr]⟩, by simp [target]; omega⟩, fun r hr => by simp [hr]⟩))
  rw [List.replicate_succ', ← writeAt_append]
  simp [mem, target]

section
variable (times : C.aregs n = N) (zero : C.aregs 11 = 0) (short : N ≤ b.unit)
include times zero short

/-- The words `l` are copied. -/
theorem steps_copy {l : List Word} (lies : Lies C.mem (C.aregs 8) l) (len : l.length = N)
    (apart : C.aregs 9 ≤ C.aregs 8 ∨ C.aregs 8 + N ≤ C.aregs 9)
    (far : C.aregs 8 + N ≤ b.far ∧ C.aregs 9 + N ≤ b.far) : b.Steps Θ (often n carry) C (9 * b.unit) fun D =>
      Changed C [8, 9, 10] (writeAt C.mem (C.aregs 9) l) D ∧ D.aregs 9 = C.aregs 9 + N := by
  have := (Prog.one_le_wt _).trans b.wide
  refine (steps_often (j := 4) (fun i D => Changed C [8, 9, 10] (writeAt C.mem (C.aregs 9)
      (readWords C.mem (C.aregs 8) i)) D ∧ D.aregs 8 = C.aregs 8 + i ∧ D.aregs 9 = C.aregs 9 + i) times zero
    ⟨⟨by simp [readWords], fun _ h => by simp_all⟩, by simp, by simp⟩
    (fun _ _ _ h => ⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [h.2.1], by simp [h.2.2]⟩)
    fun i lt D h => (steps_carry apart far lt h).mono fun _ h => ⟨h.1, h.2 10 (by omega), h.2 11 (by omega)⟩).mono
      fun _ h => ⟨by simpa only [← len, show readWords _ _ l.length = l from lies] using h.1, h.2.2⟩

private theorem steps_count {v : ℕ} (lies : Lies C.mem (C.aregs 9) (numWords N v)) (far : C.aregs 9 + N ≤ b.far)
    (free : n ≠ 8) : b.Steps Θ (count n) C (12 * b.unit + 1)
      (Changed C [8, 10] (writeAt C.mem (C.aregs 9) (numWords N (v + 1)))) := by
  have := (Prog.one_le_wt _).trans b.wide
  refine .seq (k₁ := 1) (.mov (.seq (k₁ := b.unit) (.point ((steps_often (j := 6) (N := N) (fun i D => Changed C [8, 10]
      (writeAt C.mem (C.aregs 9) (numWords i (v + 1))) D ∧ D.aregs 8 = C.aregs 9 + i ∧
      (v + 1) / 2 ^ (64 * i) = v / 2 ^ (64 * i) + (D.regs 1).toNat ∧ (D.regs 1).toNat ≤ 1) (by simpa [free])
    (by simpa) ⟨⟨by simp [numWords], fun _ h => by simp_all⟩, by simp, by simp, by simp⟩
    (fun _ _ _ h => ⟨⟨h.1.mem, fun r hr => by simp_all [h.1.aregs r hr]⟩, by simp [h.2.1], h.2.2⟩)
    fun i lt D ⟨⟨mem, kept⟩, place, sum, bit⟩ => ?_).mono fun _ h => h.1))))
  have word : D.mem (C.aregs 9 + i) = .ofNat 64 (v / 2 ^ (64 * i)) := by
    rw [mem, writeAt_outside _ _ _ (.inr (by simp)), lies_iff.1 lies i (by simpa), getElem_numWords]
  refine .seq (k₁ := 1) (.ld (.seq (k₁ := 1) (.op (.seq (k₁ := 1) (.st (.seq (k₁ := 1) (.op (.seq (k₁ := 1) (.op
    (.succ (by simp; omega) ⟨⟨⟨?_, fun r hr => by simp_all [kept r hr]⟩, by simp [place]; omega, ?_⟩, by simp,
      by simp⟩))))))))))
  · rw [numWords_succ, ← writeAt_append, ← mem]
    simp [place, word, sum, Op.eval, BitVec.ofNat_add]
  · rw [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, sum]
    simp only [Store.setAddr_regs, Store.setReg_regs, Store.write, place, word, Function.update_self, Operand.eval_reg,
      Operand.eval_lit, Op.eval, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    generalize v / 2 ^ (64 * i) = x, D.regs 1 = c at *
    obtain rfl | rfl : c = 0 ∨ c = 1 := by simp [← BitVec.toNat_inj, wordBits]; omega
    · simp
    · split <;> rename_i e <;> simp [← BitVec.toNat_inj, wordBits] at e ⊢ <;> omega

/-- The number `v` becomes `v + Z`. -/
theorem steps_bump {v z Z : ℕ} (lies : Lies C.mem (C.aregs 9) (numWords N v)) (far : C.aregs 9 + N ≤ b.far)
    (by' : C.aregs z = Z) (small : Z ≤ b.unit) (free : n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 10 := by omega) :
    b.Steps Θ (bump n z) C (18 * b.unit ^ 2)
      (Changed C [7, 8, 10] (writeAt C.mem (C.aregs 9) (numWords N (v + Z)))) := by
  have pos := (Prog.one_le_wt _).trans b.wide
  have loop m D (left : D.aregs 7 = m) (le : m ≤ Z)
      (h : Changed C [7, 8, 10] (writeAt C.mem (C.aregs 9) (numWords N (v + (Z - m)))) D) :
      b.Steps Θ (whileNot (.eq (.reg 7) (.reg 11)) (count n ;; atom (.asub 7 (.lit 1)))) D (16 * b.unit * m + 1)
        (Changed C [7, 8, 10] (writeAt C.mem (C.aregs 9) (numWords N (v + Z)))) := by
    induction m generalizing D with
    | zero => exact .exit (left.trans ((h.aregs 11 (by simp)).trans zero).symm) h
    | succ m ih =>
      have nine := h.aregs 9 (by simp)
      have none := (h.aregs 11 (by simp)).trans zero
      refine .again (k₁ := 12 * b.unit + 2) (by simp [left, none]) (.seq (k₁ := 12 * b.unit + 1) ((steps_count
        ((h.aregs n (by simp [free])).trans times) none short (v := v + (Z - (m + 1)))
        (by rw [nine, h.mem]; exact lies_writeAt ..) (nine ▸ far) free.2.1).mono fun E next => .mono (k₁ := 1) (.pred
          ((ih _ (by simp [next.aregs 7 (by simp), left]) (by omega) ⟨?_, fun r hr => ?_⟩).le
              (by rw [Nat.mul_succ]; omega))) fun _ => id)) (by rw [Nat.mul_succ]; omega)
      · rw [Store.setAddr_mem, next.mem, nine, h.mem, writeAt_over (by simp),
          show v + (Z - (m + 1)) + 1 = v + (Z - m) by omega]
      · simp_all [next.aregs r (by simp_all), h.aregs r hr]
  refine .seq (k₁ := b.unit) (.point ((loop Z _ (by simpa) le_rfl
      ⟨by simpa using (writeAt_of_lies lies).symm, fun r hr => by simp_all⟩).le
          (Nat.le_sub_of_add_le (by nlinarith)))) (by nlinarith)

end

end QL.Pointer
