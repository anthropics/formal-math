/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Law

/-! # The calls of a template, counted for each of the two subroutines, and its tests and exchanges -/

public section

namespace QL

variable {ι κ ρ σ : Type} {a o : ℕ}

/-- The gate calls the first (`k = false`) or the second subroutine. -/
@[expose] def HGate.Calls (k : Bool) (g : HGate ι ρ) : Bool := g.flag.isSome && g.second == k

/-- The gate is a test for zero or an exchange of registers. -/
@[expose] def HGate.Tests : HGate ι ρ → Bool
  | .zero .. | .swap .. => true
  | _ => false

/-- The gate is a call on a register that is not `fixed`. -/
@[expose] def HGate.Strays (fixed : ρ → Bool) : HGate ι ρ → Bool
  | .call _ _ _ r _ => !fixed r
  | _ => false

/-- The register is the last one of `r`. -/
@[expose] def UnaryNumber.IsLast (r : ℕ) (k : UnaryNumber) : Bool := k.n + 1 == r

/-- The register is the last one. -/
@[expose] def lastRegister {r : ℕ} (k : Fin r) : Bool := UnaryNumber.IsLast r ⟨k⟩

namespace HCirc

variable {C D : HCirc ι ρ} {fixed : ρ → Bool}

/-- The numbers of copies of the first and of the second subroutine. -/
@[expose] def kinds (C : HCirc ι ρ) (k : Bool) : ℕ := C.unroll.countP (HGate.Calls k)

@[simp] theorem kinds_append : (C ++ D).kinds = C.kinds + D.kinds := funext fun _ => by simp [kinds]

@[simp] theorem kinds_rep (n : ℕ) : (C.rep n).kinds = n • C.kinds :=
  funext fun _ => by simp [kinds, unroll_rep, List.countP_flatten]

@[simp] theorem kinds_on (e : ι → κ) (f : ρ → σ) : (C.on e f).kinds = C.kinds :=
  funext fun _ => countP_on e f fun g => by cases g <;> rfl

@[simp] theorem kinds_adj : C.adj.kinds = C.kinds := funext fun _ => countP_adj fun g => by
  rcases g with (_ | _ | _) | _ | _ | _ <;>
    simp [HGate.inv, Gate.inv, HGate.Calls, HGate.flag, HGate.second, List.countP_cons]

theorem kinds_call {b ins outs r k} : (of [.call b ins outs r k] : HCirc ι ρ).kinds = Pi.single k 1 :=
  funext fun k' => by cases k <;> cases k' <;> simp [kinds, HGate.Calls, HGate.flag, HGate.second]

theorem calls_eq_kinds : C.calls = C.kinds false + C.kinds true := by
  simp only [calls, flags, kinds]
  induction C.unroll with
  | nil => rfl
  | cons g l ih =>
    rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ <;> simp_all [HGate.Calls, HGate.flag, HGate.second, List.filterMap_cons]
      <;> omega

theorem kinds_eq_zero (h : C.calls = 0) : C.kinds = 0 := by
  rw [calls_eq_kinds, Nat.add_eq_zero_iff] at h
  exact funext (Bool.rec h.1 h.2)

/-- The number of tests and exchanges. -/
@[expose] def tests (C : HCirc ι ρ) : ℕ := C.unroll.countP HGate.Tests

theorem tests_on (e : ι → κ) (f : ρ → σ) : (C.on e f).tests = C.tests := countP_on e f fun g => by cases g <;> rfl

/-- The number of calls on registers that are not `fixed`. -/
@[expose] def strays (C : HCirc ι ρ) (fixed : ρ → Bool) : ℕ := C.unroll.countP (HGate.Strays fixed)

theorem strays_on (e : ι → κ) (f : ρ → σ) (fixed : σ → Bool) :
    (C.on e f).strays fixed = C.strays fun k => fixed (f k) := countP_on e f fun g => by cases g <;> rfl

theorem strays_eq_zero (h : C.calls = 0) : C.strays fixed = 0 := List.countP_eq_zero.2 fun g hg => by
  have unflagged := List.filterMap_eq_nil_iff.1 (List.length_eq_zero_iff.1 h) g hg
  cases g <;> simp_all [HGate.Strays, HGate.flag]

/-- The steps that act on the registers: copies of the two subroutines, tests and exchanges, and the copies on registers
that are not `fixed`. -/
@[expose] def tally (C : HCirc ι ρ) (fixed : ρ → Bool) : (Bool → ℕ) × ℕ × ℕ := (C.kinds, C.tests, C.strays fixed)

@[simp] theorem tally_nil : tally ([] : HCirc ι ρ) fixed = 0 := rfl

@[simp] theorem tally_append : (C ++ D).tally fixed = C.tally fixed + D.tally fixed :=
  Prod.ext kinds_append (by simp [tally, tests, strays])

@[simp] theorem tally_rep (n : ℕ) : (C.rep n).tally fixed = n • C.tally fixed :=
  Prod.ext (kinds_rep n) (by simp [tally, tests, strays, unroll_rep, List.countP_flatten])

@[simp] theorem tally_on (e : ι → κ) (f : ρ → σ) (fixed : σ → Bool) :
    (C.on e f).tally fixed = C.tally fun k => fixed (f k) :=
  Prod.ext (kinds_on e f) (Prod.ext (tests_on e f) (strays_on e f fixed))

@[simp] theorem tally_adj : C.adj.tally fixed = C.tally fixed := by
  refine Prod.ext kinds_adj (Prod.ext (countP_adj fun g => ?_) (countP_adj fun g => ?_)) <;>
    rcases g with (_ | _ | _) | _ | _ | _ <;>
    simp [HGate.inv, Gate.inv, HGate.Tests, HGate.Strays, List.countP_cons]

theorem tally_eq_zero (h : ∀ g ∈ C.unroll, g.regs = []) : C.tally fixed = 0 := by
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_) <;> refine List.countP_eq_zero.2 fun g hg => ?_ <;>
    have := h g hg <;> cases g <;> simp_all [HGate.regs, HGate.Calls, HGate.flag, HGate.Tests, HGate.Strays]

theorem countP_regs : C.unroll.countP (!·.regs.isEmpty) = C.calls + C.tests := by
  simp only [calls, flags, tests]
  induction C.unroll with
  | nil => rfl
  | cons g l ih =>
    rw [List.countP_cons, List.countP_cons, ih]
    cases g <;> simp [HGate.regs, HGate.flag, HGate.Tests, List.filterMap_cons] <;> omega

@[simp] theorem tally_small (C : Circ ι) : (small C : HCirc ι ρ).tally fixed = 0 :=
  tally_eq_zero (by simp [small, HGate.regs])

end HCirc

theorem HJob.tally_load {J : HJob} {l fixed} : (J.load l).gates.tally fixed = J.gates.tally fixed :=
  HCirc.tally_append.trans (by rw [HCirc.tally_eq_zero (by simp [HGate.regs]), zero_add])

/-- What is known of a bound for the number of calls, the numbers of copies of the two subroutines, the number of
tests and exchanges and the number of copies that do not act on the last register; it is kept when templates are put one
after the other. -/
abbrev Tally : Type := AddSubmonoid (ℕ × (Bool → ℕ) × ℕ × ℕ)

namespace Tally

/-- All copies are copies of the first (`k = false`) or of the second subroutine, and the bound is their number. -/
@[expose] def only (k : Bool) : Tally where
  carrier := {p | p.2.1 = Pi.single k p.1}
  zero_mem' := (Pi.single_zero k).symm
  add_mem' h h' := (congrArg₂ (· + ·) h h').trans (Pi.single_add ..).symm

/-- A copy of the first subroutine counts two and one of the second three, so that the bound for one copy names the
subroutine. -/
@[expose] def weighed : Tally where
  carrier := {p | p.1 = 2 * p.2.1 false + 3 * p.2.1 true}
  zero_mem' := rfl
  add_mem' h h' := (congrArg₂ (· + ·) h h').trans (by simp [mul_add]; omega)

/-- The same, and there are as many copies of the second subroutine as of the first, if there is one (`two`). -/
@[expose] def shared (two : Bool) : Tally where
  carrier := {p | p.1 = (3 * two.toNat + 2) * p.2.1 false ∧ p.2.1 true = two.toNat * p.2.1 false}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' h h' := ⟨(congrArg₂ (· + ·) h.1 h'.1).trans (mul_add ..).symm,
    (congrArg₂ (· + ·) h.2 h'.2).trans (mul_add ..).symm⟩

/-- There are at most `k` tests and exchanges for each call that the bound allows. -/
@[expose] def tests (k : ℕ) : Tally where
  carrier := {p | p.2.2.1 ≤ k * p.1}
  zero_mem' := Nat.zero_le _
  add_mem' {p p'} (h : p.2.2.1 ≤ _) (h' : p'.2.2.1 ≤ _) := (add_le_add h h').trans_eq (mul_add k p.1 p'.1).symm

/-- There are no calls, and the bound is one for the tests and exchanges. -/
@[expose] def idle : Tally where
  carrier := {p | p.2.1 = 0 ∧ p.2.2.1 ≤ p.1}
  zero_mem' := ⟨rfl, le_rfl⟩
  add_mem' h h' := ⟨(congrArg₂ (· + ·) h.1 h'.1).trans (add_zero _), add_le_add h.2 h'.2⟩

/-- All copies act on the last register. -/
@[expose] def fixed : Tally where
  carrier := {p | p.2.2.2 = 0}
  zero_mem' := rfl
  add_mem' h h' := congrArg₂ (· + ·) h h'

theorem add_sum_mem {T : Tally} {c n : ℕ} {d : ℕ → ℕ} {u} {v : ℕ → _} (h : (c, u) ∈ T) (h' : ∀ l < n, (d l, v l) ∈ T) :
    (c + ∑ l ∈ Finset.range n, d l, u + ∑ l ∈ Finset.range n, v l) ∈ T :=
  add_mem h (prod_mk_sum (Finset.range n) d v ▸ sum_mem fun l hl => h' l (Finset.mem_range.1 hl))

theorem of_mem_shared {two : Bool} {n : ℕ} {u : (Bool → ℕ) × ℕ × ℕ}
    (h : ((3 * two.toNat + 2) * n, u) ∈ shared two) : u.1 false = n ∧ u.1 true = two.toNat * n := by
  obtain rfl : n = u.1 false := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h.1
  exact ⟨rfl, h.2⟩

end Tally

/-- The unit contains `n` copies of the first subroutine and, if there is a second one (`two`), `n` copies of that. -/
@[expose] def HUnit.Shares (T : HUnit a o) (two : Bool) (n : ℕ) : Prop :=
  T.gates.kinds false = n ∧ T.gates.kinds true = two.toNat * n

/-- All copies act on one register, the last one. -/
@[expose] def HUnit.OnFixed (T : HUnit a o) : Prop := T.gates.strays lastRegister = 0

theorem HUnit.Shares.calls_eq {T : HUnit a o} {n : ℕ} (h : T.Shares false n) : T.calls = n := by
  rw [HUnit.calls, HCirc.calls_eq_kinds, h.1, h.2, Bool.toNat_false, zero_mul, add_zero]

end QL
