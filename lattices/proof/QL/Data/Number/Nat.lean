/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Compare
public import QL.Data.Basic.Descent
import QL.Poly.Tactic.Reuse.Keep
public import QL.Tree.Size.Nat
import QL.Num.Nat.Recurrence
import QL.Num.Nat.Pow

/-! # Polynomial time: natural numbers in binary

Each operation is a recursion over the binary digits (`recDown`, `nat_halve`): a step function computes the value from
the value at the halves, and a lemma says that the operation obeys this recursion. -/

public section

namespace QL

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {a b c n : Γ.ι → ℕ}

/-! ## Sizes -/

theorem PBd.size (h : Poly Γ n) : PBd Γ fun i => (n i).size := h.leafCount.of_le fun _ => (size_lt_leafCount _).le

@[poly] theorem PBd.div (h : PBd Γ a) : PBd Γ fun i => a i / b i := h.of_le fun _ => Nat.div_le_self ..

@[poly] theorem PBd.min_left (h : PBd Γ a) : PBd Γ fun i => Min.min (a i) (b i) :=
  h.of_le fun _ => Nat.min_le_left ..

@[poly low] theorem PBd.min_right (h : PBd Γ b) : PBd Γ fun i => Min.min (a i) (b i) :=
  h.of_le fun _ => Nat.min_le_right ..

theorem Small.nat_le (h : Poly Γ n) : Small Γ (fun _ => ℕ) fun i m => m ≤ n i :=
  .of_le (m := fun i => 2 * leafCount (n i)) (by poly) fun _ _ => leafCount_nat_mono

theorem Small.nat_le_two_pow (h : PBd Γ n) : Small Γ (fun _ => ℕ) fun i m => m ≤ 2 ^ n i :=
  .of_le (m := fun i => 2 * n i + 3) (by poly) fun _ _ => leafCount_nat_le_of_le

theorem Small.nat_size (h : PBd Γ n) : Small Γ (fun _ => ℕ) fun i m => m.size ≤ n i :=
  (nat_le_two_pow h).mono fun _ _ h => (Nat.size_le.1 h).le

theorem Small.mem_range (h : PBd Γ n) : Small Γ (fun _ => ℕ) fun i t => t ∈ List.range (n i) :=
  (Small.nat_size h.lg).mono fun _ _ ht => Nat.size_le_size (List.mem_range.1 ht).le

theorem Small.nat_le_of_bd (h : PBd Γ n) : Small Γ (fun _ => ℕ) fun i m => m ≤ n i :=
  (nat_size h.lg).mono fun _ _ => Nat.size_le_size

attribute [local poly] PBd.size

/-! ## Digits -/

@[poly] theorem Poly.nat_bits (hn : Poly Γ n) : Poly Γ fun i => (n i).bits := hn

@[local poly high] theorem Poly.nat_eq_zero (hn : Poly Γ n) : Poly Γ fun i => n i = 0 :=
  hn.nat_bits.list_eq_nil.congr_iff fun i => by
    rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero]

@[poly] theorem Poly.nat_bit {d : Γ.ι → Bool} (hd : Poly Γ d) (hn : Poly Γ n) :
    Poly Γ fun i => Nat.bit (d i) (n i) := by
  have digits : Poly Γ fun i => if n i = 0 ∧ d i = false then [] else d i :: (n i).bits := by poly
  refine digits.congr (a' := fun i => (Nat.bit (d i) (n i)).bits) fun i => ?_
  split_ifs with h
  · simp [h]
  · exact (Nat.bits_append_bit _ _ (by simpa using h)).symm

@[poly] theorem Poly.nat_div2 (hn : Poly Γ n) : Poly Γ fun i => (n i).div2 :=
  hn.nat_bits.list_tail.congr (a' := fun i => (n i).div2.bits) fun _ => (Nat.div2_bits_eq_tail _).symm

@[poly] theorem Poly.nat_bodd (hn : Poly Γ n) : Poly Γ fun i => (n i).bodd :=
  (hn.nat_bits.list_headD (const false)).congr fun i => by
    rw [Nat.bodd_eq_bits_head]
    cases (n i).bits <;> rfl

/-- The number with these digits, the lowest first. -/
@[poly] theorem Poly.nat_ofBits {l : Γ.ι → List Bool} (hl : Poly Γ l) : Poly Γ fun i => (l i).foldr Nat.bit 0 :=
  foldr_add (f := fun _ => Nat.bit) hl (const 0) (by poly) (.const 2) fun _ x y _ => leafCount_bit_le y x

@[local poly high] private theorem Poly.half (hn : Poly Γ n) : Poly Γ fun i => n i / 2 :=
  hn.nat_div2.congr fun _ => Nat.div2_val _

@[local poly high] theorem Poly.mod_two (hn : Poly Γ n) : Poly Γ fun i => n i % 2 = 1 :=
  hn.nat_bodd.eq_true.congr_iff fun i => by
    rw [Nat.mod_two_of_bodd]
    cases (n i).bodd <;> simp

@[local poly high] private theorem Poly.double (hn : Poly Γ n) : Poly Γ fun i => 2 * n i :=
  ((const false).nat_bit hn).congr fun _ => Nat.bit_val ..

@[local poly high] private theorem Poly.double_succ (hn : Poly Γ n) : Poly Γ fun i => 2 * n i + 1 :=
  ((const true).nat_bit hn).congr fun _ => Nat.bit_val ..

private theorem size_half_lt {m : ℕ} (h : m ≠ 0) : (m / 2).size < m.size := (Nat.size_div_two h).le

namespace Poly

/-- A recursion over the digits from the top. -/
theorem nat_halve (F : ∀ i, ℕ → β i) (step : ∀ i, ℕ → β i → β i) (hn : Poly Γ n) (h₀ : Poly Γ fun i => F i 0)
    (hF : ∀ i m, m ≤ n i → m ≠ 0 → F i m = step i m (F i (m / 2)))
    (small : Small Γ β fun i z => ∃ m ≤ n i, z = F i m)
    (hstep : Poly (Γ.ext (fun i => ℕ × β i) fun i p => p.1 ≤ n i ∧ p.2 = F i (p.1 / 2))
      fun p => step p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => F i (n i) := by
  refine recDown F (T := fun _ m => m = 0) (h := fun _ m => m / 2) (base := fun i _ => F i 0) step
    (I := fun i m => m ≤ n i) (μ := fun _ => Nat.size) hn (.size hn) (fun _ => le_rfl) ?stop ?go (.nat_le hn) small
    var.nat_eq_zero var.half h₀.weaken hstep
  case stop => exact fun _ _ _ e => e ▸ rfl
  case go => exact fun i m le ne => ⟨hF i m le ne, by omega, size_half_lt ne⟩

/-- The same for two numbers. -/
theorem nat_halve₂ (F : ∀ i, ℕ → ℕ → β i) (step : ∀ i, ℕ → ℕ → β i → β i) (ha : Poly Γ a) (hb : Poly Γ b)
    (h₀ : Poly Γ fun i => F i 0 0) (hF : ∀ i m k, F i m k = step i m k (F i (m / 2) (k / 2)))
    (small : Small Γ β fun i z => ∃ m ≤ a i, ∃ k ≤ b i, z = F i m k)
    (hstep : Poly (Γ.ext (fun i => (ℕ × ℕ) × β i) fun _ _ => True) fun p => step p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2) :
    Poly Γ fun i => F i (a i) (b i) := by
  refine recDown (F := fun i p => F i p.1 p.2) (T := fun _ p => p.1 = 0 ∧ p.2 = 0)
    (h := fun _ p => (p.1 / 2, p.2 / 2)) (base := fun i _ => F i 0 0) (step := fun i p => step i p.1 p.2)
    (I := fun i p => p.1 ≤ a i ∧ p.2 ≤ b i) (μ := fun _ p => p.1.size + p.2.size) (ha.mk hb) ?depth
    (fun _ => ⟨le_rfl, le_rfl⟩) ?stop ?go ((Small.nat_le ha).prod (.nat_le hb)) (small.mono ?small) ?test ?next
    h₀.weaken ?round
  case depth | test | next => poly
  case stop =>
    rintro _ ⟨_, _⟩ _ ⟨rfl, rfl⟩
    rfl
  case go =>
    rintro i ⟨m, k⟩ le ne
    have half_le (j : ℕ) : (j / 2).size ≤ j.size := Nat.size_le_size (j.div_le_self 2)
    refine ⟨hF .., by omega, ?_⟩
    rcases not_and_or.1 ne with ne | ne
    exacts [Nat.add_lt_add_of_lt_of_le (size_half_lt ne) (half_le k),
      Nat.add_lt_add_of_le_of_lt (half_le m) (size_half_lt ne)]
  case small => exact fun _ _ ⟨p, le, e⟩ => ⟨_, le.1, _, le.2, e⟩
  case round => exact hstep.extMono fun _ _ _ => trivial

/-! ## Sum, difference and order -/

/-- A result with at most about as many digits as both arguments together. -/
private theorem resize_size (h : Poly Γ n) (ha : Poly Γ a) (hb : Poly Γ b)
    (le : ∀ i, (n i).size ≤ 2 * max (a i).size (b i).size + 2) : Poly Γ n := by
  refine h.resize (((PBd.two_pow 2).succ_mul (ha.leafCount.max hb.leafCount)).of_le fun i => ?_)
  have := leafCount_nat_le (n i)
  have := size_lt_leafCount (a i)
  have := size_lt_leafCount (b i)
  have := le i
  omega

@[poly low] theorem nat_succ (ha : Poly Γ a) : Poly Γ fun i => (a i).succ := by
  refine resize_size ?_ ha ha fun i => (Nat.size_add_le (a i) 1).trans (by rw [Nat.size_one]; omega)
  refine nat_halve (fun _ m => m + 1) (fun _ m z => if m % 2 = 1 then 2 * z else 2 * (m / 2) + 1) ha (const 1)
    (fun _ _ _ _ => ?recursion) ((Small.nat_le ha.double_succ).mono fun _ _ _ => ?small) (by poly)
  case recursion => split <;> omega
  case small => omega

@[poly] theorem nat_pred (ha : Poly Γ a) : Poly Γ fun i => (a i).pred := by
  refine nat_halve (fun _ m => m - 1) (fun _ m z => if m % 2 = 1 then 2 * (m / 2) else 2 * z + 1) ha (const 0)
    (fun _ _ _ _ => ?recursion) ((Small.nat_le ha).mono fun _ _ _ => ?small) (by poly)
  case recursion => split <;> omega
  case small => omega

/-- The sum `m + k` and its successor, from those for the halves. -/
private def addStep (m k : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  if m % 2 = 1 ∧ k % 2 = 1 then (2 * z.2, 2 * z.2 + 1)
  else if m % 2 = 1 ∨ k % 2 = 1 then (2 * z.1 + 1, 2 * z.2)
  else (2 * z.1, 2 * z.1 + 1)

private theorem addStep_half (m k : ℕ) : (m + k, m + k + 1) = addStep m k (m / 2 + k / 2, m / 2 + k / 2 + 1) := by
  unfold addStep
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

@[poly] theorem nat_add (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i + b i := by
  have short := Small.nat_size (by poly : PBd Γ fun i => max (a i).size (b i).size + 2)
  suffices withSucc : Poly Γ fun i => (a i + b i, a i + b i + 1) from
    withSucc.fst.resize_size ha hb fun _ => (Nat.size_add_le ..).trans (by omega)
  refine nat_halve₂ (fun _ m k => (m + k, m + k + 1)) (fun _ => addStep) ha hb (const (0, 1))
    (fun _ => addStep_half) ((short.prod short).mono ?small) (by poly [addStep])
  rintro i _ ⟨m, hm, k, hk, rfl⟩
  have sum_le : (m + k).size ≤ max (a i).size (b i).size + 1 :=
    (Nat.size_le_size (Nat.add_le_add hm hk)).trans (Nat.size_add_le ..)
  have succ_le : (m + k + 1).size ≤ max (m + k).size 1 + 1 := Nat.size_add_le (m + k) 1
  dsimp only
  omega

/-- The tests `m < k` and `m = k`, from those for the halves. -/
private def compareStep (m k : ℕ) (z : Prop × Prop) : Prop × Prop :=
  (z.1 ∨ z.2 ∧ ¬m % 2 = 1 ∧ k % 2 = 1, z.2 ∧ (m % 2 = 1 ↔ k % 2 = 1))

private theorem compareStep_half (m k : ℕ) : (m < k, m = k) = compareStep m k (m / 2 < k / 2, m / 2 = k / 2) := by
  unfold compareStep
  exact Prod.ext (propext (by omega)) (propext (by omega))

@[poly] theorem nat_lt (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i < b i := by
  have start : Poly Γ fun _ => (0 < 0, 0 = 0) := (Poly.false.mk .true).congr fun _ => by simp
  suffices withEq : Poly Γ fun i => (a i < b i, a i = b i) from withEq.fst
  exact nat_halve₂ (fun _ m k => (m < k, m = k)) (fun _ => compareStep) ha hb start (fun _ => compareStep_half)
    ((Small.prop.prod .prop).mono fun _ _ _ => ⟨trivial, trivial⟩) (by poly [compareStep])

@[poly] theorem nat_le (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ≤ b i :=
  (hb.nat_lt ha).not.congr_iff fun _ => not_lt

/-- The difference `m - k`, its predecessor and the test `m < k`, from those for the halves. -/
private def subStep (m k : ℕ) (z : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  if z.2 = true then z
  else if m % 2 = 1 ∧ ¬k % 2 = 1 then ((2 * z.1.1 + 1, 2 * z.1.1), false)
  else if z.1.1 = 0 then ((0, 0), Decidable.decide (¬m % 2 = 1 ∧ k % 2 = 1))
  else if m % 2 = 1 ∨ ¬k % 2 = 1 then ((2 * z.1.1, 2 * z.1.2 + 1), false)
  else ((2 * z.1.2 + 1, 2 * z.1.2), false)

private theorem subStep_half (m k : ℕ) : ((m - k, m - k - 1), Decidable.decide (m < k)) =
    subStep m k ((m / 2 - k / 2, m / 2 - k / 2 - 1), Decidable.decide (m / 2 < k / 2)) := by
  unfold subStep
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_decide, decide_eq_false_iff_not] at * <;> omega

@[poly] theorem nat_sub (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i - b i := by
  have short := Small.nat_le ha
  have flag : Small Γ (fun _ => Bool) fun _ _ => True := .bool
  suffices all : Poly Γ fun i => ((a i - b i, a i - b i - 1), Decidable.decide (a i < b i)) from all.fst.fst
  refine nat_halve₂ (fun _ m k => ((m - k, m - k - 1), Decidable.decide (m < k))) (fun _ => subStep) ha hb
    (const ((0, 0), false)) (fun _ => subStep_half) (((short.prod short).prod flag).mono ?small) (by poly [subStep])
  rintro i _ ⟨m, hm, k, -, rfl⟩
  exact ⟨by dsimp only; omega, trivial⟩

@[poly] theorem nat_min (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => min (a i) (b i) :=
  (ha.nat_le hb).min_of_le_test ha hb

@[poly] theorem nat_max (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => max (a i) (b i) :=
  (ha.nat_le hb).max_of_le_test ha hb

@[poly] theorem nat_even (ha : Poly Γ a) : Poly Γ fun i => Even (a i) :=
  ha.mod_two.not.congr_iff fun _ => Nat.odd_iff.symm.not.trans Nat.not_odd_iff_even

@[poly] theorem nat_odd (ha : Poly Γ a) : Poly Γ fun i => Odd (a i) := ha.mod_two.congr_iff fun _ => Nat.odd_iff.symm

@[poly] theorem bool_toNat {d : Γ.ι → Bool} (hd : Poly Γ d) : Poly Γ fun i => (d i).toNat :=
  (hd.nat_bit (const 0)).congr fun i => by cases d i <;> rfl

/-! ## Product, quotient and square root -/

/-- In the product `m * b + c`: the carry `c`, with `b` added if the last digit of `m` is one. -/
private def mulCarry (b : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 % 2 = 1 then p.2 + b else p.2

private theorem mul_add_eq_bit (b m c : ℕ) :
    m * b + c = Nat.bit (mulCarry b (m, c)).bodd (m / 2 * b + mulCarry b (m, c) / 2) := by
  have digit := Nat.bit_bodd_div2 (mulCarry b (m, c))
  have split : m * b = 2 * (m / 2 * b) + m % 2 * b := by rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
  have carry : mulCarry b (m, c) = m % 2 * b + c := by
    obtain h | h := Nat.mod_two_eq_zero_or_one m <;> simp [mulCarry, h, add_comm]
  simp only [Nat.bit_val, Nat.div2_val] at digit ⊢
  omega

@[local poly] private theorem mulCarry_rule {p : Γ.ι → ℕ × ℕ} (hb : Poly Γ b) (hp : Poly Γ p)
    (le : ∀ i, (p i).2 ≤ b i) : Poly Γ fun i => mulCarry (b i) (p i) := by
  poly [mulCarry, hp.snd.resize_small (.nat_le hb) le]

/-- The digits of the product come out from the bottom; `b` is computed once, before the rounds. -/
@[poly] theorem nat_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i := by
  refine resize_size (hb.share ?_) ha hb fun _ => (Nat.size_mul_le ..).trans (by omega)
  keep hb
  have digits : PBd Γ fun i => (a i).size + (b i).size + 1 := by poly
  refine recDown (F := fun i (p : ℕ × ℕ) => p.1 * b i + p.2) (T := fun _ p => p.1 = 0)
    (h := fun i p => (p.1 / 2, mulCarry (b i) p / 2)) (base := fun _ p => p.2)
    (step := fun i p z => Nat.bit (mulCarry (b i) p).bodd z) (I := fun i p => p.1 ≤ a i ∧ p.2 ≤ b i)
    (μ := fun _ p => p.1.size) (ha.mk (const 0)) (.size ha) (fun _ => ⟨le_rfl, Nat.zero_le _⟩) ?stop ?go
    ((Small.nat_le ha).prod (.nat_le hb)) ((Small.nat_size digits).mono ?small) ?test ?next ?base ?round
  case test | next | base | round => poly
  case stop =>
    intro _ _ _ zero
    simp [zero]
  case go =>
    rintro i ⟨m, c⟩ le ne
    refine ⟨mul_add_eq_bit .., ?_, size_half_lt ne⟩
    unfold mulCarry
    split <;> omega
  case small =>
    rintro i _ ⟨⟨m, c⟩, ⟨hm, hc⟩, rfl⟩
    calc (m * b i + c).size ≤ (a i * b i + b i).size := Nat.size_le_size (by gcongr)
      _ ≤ max (a i * b i).size (b i).size + 1 := Nat.size_add_le ..
      _ ≤ (a i).size + (b i).size + 1 := by have := Nat.size_mul_le (a i) (b i); omega

/-- One more digit of a quotient `q`: it is one if `d` can be taken from the remainder `r`. -/
private def subtractStep (d q r : ℕ) : ℕ × ℕ := if d ≤ r then (2 * q + 1, r - d) else (2 * q, r)

@[local poly] private theorem subtractStep_rule (ha : Poly Γ a) (hb : Poly Γ b) (hc : Poly Γ c) :
    Poly Γ fun i => subtractStep (a i) (b i) (c i) := by
  poly [subtractStep]

private theorem divMod_half {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (m / c, m % c) = subtractStep c (m / 2 / c) (Nat.bit m.bodd (m / 2 % c)) := by
  have digit := Nat.bit_bodd_div2 m
  have division := Nat.div_add_mod (m / 2) c
  have rest_lt := Nat.mod_lt (m / 2) hc
  simp only [subtractStep, Nat.bit_val, Nat.div2_val] at digit ⊢
  split_ifs <;> refine Prod.ext_iff.2 ((Nat.div_mod_unique hc).2 ⟨?_, by omega⟩) <;>
    simp only [mul_add, mul_left_comm c 2] <;> omega

/-- Long division by a positive number. -/
private theorem divLoop (ha : Poly Γ a) (hb : Poly Γ b) (h : ∀ i, 0 < b i) :
    Poly Γ fun i => (a i / b i, a i % b i) := by
  have rest_small := Small.nat_le hb
  refine nat_halve (fun i m => (m / b i, m % b i)) (fun i m z => subtractStep (b i) z.1 (Nat.bit m.bodd z.2)) ha
    ((const (0, 0)).congr fun _ => by simp) (fun i m _ _ => divMod_half (h i) m)
    (((Small.nat_le ha).prod rest_small).mono ?small) ?round
  case small =>
    rintro i _ ⟨m, hm, rfl⟩
    exact ⟨(Nat.div_le_self ..).trans hm, (Nat.mod_lt _ (h i)).le⟩
  case round =>
    refine subtractStep_rule (by poly) (by poly) (nat_bit (by poly) (resize_small (by poly) rest_small.weaken ?_))
    intro p
    obtain ⟨-, state⟩ := p.2.2
    rw [state]
    exact (Nat.mod_lt _ (h p.1)).le

/-- The divisor is computed once, before the rounds. -/
private theorem divMod (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => (a i / b i, a i % b i) := by
  refine hb.share ?_
  keep hb
  refine (hb.nat_eq_zero.ite (b := fun i => (0, a i)) (b' := fun i => (a i / b i, a i % b i)) (by poly)
    (divLoop ha.weakenSub hb.weakenSub fun p => Nat.pos_of_ne_zero p.2)).congr fun i => ?_
  split <;> simp [*]

@[poly] theorem nat_div (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i / b i :=
  (divMod ha hb).fst.resize_small (.nat_le ha) fun _ => Nat.div_le_self ..

@[poly] theorem nat_mod (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i % b i :=
  (divMod ha hb).snd.resize_small (.nat_le ha) fun _ => Nat.mod_le ..

@[poly] theorem nat_dvd (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ∣ b i :=
  (hb.nat_mod ha).nat_eq_zero.congr_iff fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

/-- The root of `m` and the remainder, from those of `m` without its last two digits. -/
private theorem sqrt_quarter (m : ℕ) : (m.sqrt, m - m.sqrt * m.sqrt) =
    subtractStep (2 * (2 * (m / 2 / 2).sqrt) + 1) (m / 2 / 2).sqrt
      (Nat.bit m.bodd (Nat.bit (m / 2).bodd (m / 2 / 2 - (m / 2 / 2).sqrt * (m / 2 / 2).sqrt))) := by
  have digit := Nat.bit_bodd_div2 m
  have digit' := Nat.bit_bodd_div2 (m / 2)
  have root_le := Nat.sqrt_le (m / 4)
  simp only [subtractStep, Nat.bit_val, Nat.div2_val, Nat.div_div_eq_div_mul, Nat.reduceMul] at digit digit' ⊢
  rw [Nat.sqrt_rec m]
  generalize (m / 4).sqrt = z at *
  have sq_odd : (2 * z + 1) * (2 * z + 1) = 4 * (z * z) + 4 * z + 1 := by ring
  have sq_even : (2 * z + 0) * (2 * z + 0) = 4 * (z * z) := by ring
  split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

@[poly] theorem nat_sqrt (ha : Poly Γ a) : Poly Γ fun i => (a i).sqrt := by
  have short := Small.nat_le ha
  suffices withRest : Poly Γ fun i => ((a i).sqrt, a i - (a i).sqrt * (a i).sqrt) from
    withRest.fst.resize_small short fun _ => Nat.sqrt_le_self _
  refine recDown (x := a) (F := fun _ m => (m.sqrt, m - m.sqrt * m.sqrt)) (T := fun _ m => m = 0)
    (h := fun _ m => m / 2 / 2) (base := fun _ _ => (0, 0))
    (step := fun _ m z => subtractStep (2 * (2 * z.1) + 1) z.1 (Nat.bit m.bodd (Nat.bit (m / 2).bodd z.2)))
    (I := fun i m => m ≤ a i) (μ := fun _ => Nat.size) ha (.size ha) (fun _ => le_rfl) ?stop ?go short
    ((short.prod short).mono ?small) ?test ?next ?base ?round
  case test | next | base | round => poly
  case stop =>
    rintro _ _ _ rfl
    simp
  case go =>
    intro _ m le ne
    exact ⟨sqrt_quarter m, by omega, (Nat.size_le_size (Nat.div_le_self ..)).trans_lt (size_half_lt ne)⟩
  case small =>
    rintro _ _ ⟨m, hm, rfl⟩
    exact ⟨(Nat.sqrt_le_self _).trans hm, (Nat.sub_le ..).trans hm⟩

/-! ## Sums and products of lists -/

theorem nat_foldr {l : Γ.ι → List ℕ} {f : ℕ → ℕ → ℕ} (s : ℕ) (hl : Poly Γ l)
    (hf : Poly (.of (ℕ × ℕ)) fun p => f p.1 p.2) (h : ∀ x y, (f x y).size ≤ x.size + y.size + 1) :
    Poly Γ fun i => (l i).foldr f s := by
  have size_le (v : List ℕ) : (v.foldr f s).size ≤ QL.leafCount v + s.size := by
    induction v with
    | nil => simp
    | cons x v ih =>
      calc (f x (v.foldr f s)).size ≤ x.size + 1 + (v.foldr f s).size := (h ..).trans_eq (by ring)
        _ ≤ QL.leafCount x + (QL.leafCount v + s.size) := Nat.add_le_add (size_lt_leafCount x) ih
        _ = QL.leafCount (x :: v) + s.size := (add_assoc ..).symm
  refine foldr (f := fun _ => f) hl (const s) (hf.call var)
    ((Small.nat_size (by poly : PBd Γ fun i => QL.leafCount (l i) + s.size)).mono ?_)
  rintro i _ ⟨u, v, split, rfl⟩
  exact (size_le v).trans (Nat.add_le_add_right (leafCount_le_of_sublist (split ▸ List.sublist_append_right u v)) _)

@[poly] theorem nat_list_sum {l : Γ.ι → List ℕ} (hl : Poly Γ l) : Poly Γ fun i => (l i).sum :=
  nat_foldr 0 hl (by poly) fun x y => (Nat.size_add_le x y).trans (by omega)

@[poly] theorem nat_list_prod {l : Γ.ι → List ℕ} (hl : Poly Γ l) : Poly Γ fun i => (l i).prod :=
  nat_foldr 1 hl (by poly) fun x y => (Nat.size_mul_le x y).trans (by omega)

end Poly

end QL
