/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Nat
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Nat.Recurrence
import QL.Num.Nat.Size

/-! # Polynomial time: between unary and binary; logarithms, powers, factorials -/

public section

namespace QL

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {a b n : Γ.ι → ℕ}

attribute [local poly] PBd.size
attribute [local poly high] Poly.mod_two

open Poly in
private theorem PolyU.count (hn : PolyU Γ n) : Poly Γ n := by
  have short := Small.nat_le_of_bd hn.bd
  exact seq (fun _ j => j) (fun _ _ => Nat.succ) hn (const 0) (fun _ _ _ => rfl)
    (var.snd.resize_small short.weaken fun p => (p.2.2.2.trans_lt p.2.2.1).le).nat_succ
    (short.mono fun _ _ ⟨_, le, e⟩ => e ▸ le)

@[poly_fwd, poly_role binary, extract_inline, extract_light]
theorem PolyU.toPoly (hn : PolyU Γ n) : Poly Γ n :=
  hn.count.resize_small (.nat_le_of_bd hn.bd) fun _ => le_rfl

open Poly in
@[poly_role unary]
theorem PolyU.of_bd (hn : Poly Γ n) (h : PBd Γ n) : PolyU Γ n := by
  refine nat_halve (fun _ => UnaryNumber.mk) (fun _ m z => if m % 2 = 1 then ⟨z.n + z.n + 1⟩ else ⟨z.n + z.n⟩) hn
    (const _)
    (fun _ _ _ _ => ?recursion) ((Small.un h).mono ?small)
    (ite' var.fst.mod_two (un_succ (un_add ?half ?half)) (un_add ?half ?half))
  case recursion => split <;> simp <;> omega
  case small =>
    rintro _ _ ⟨m, le, rfl⟩
    exact le
  case half => exact var.snd.un_n

/-- A constant in unary; a large one is written in binary and unfolded by the program. -/
@[poly high] theorem Poly.un_const (c : ℕ) : PolyU Γ fun _ => c :=
  match small : min (c / 64) 1 with
  | 0 => (const (UnaryNumber.mk (c % 64))).congr fun _ => congrArg UnaryNumber.mk (show c % 64 = c by omega)
  | _ + 1 => .of_bd (.const c) (.const c)

theorem PolyU.of_le (ha : Poly Γ a) (hn : PolyU Γ n) (h : ∀ i, a i ≤ n i) : PolyU Γ a :=
  .of_bd ha (hn.bd.of_le h)

namespace Poly

@[poly] theorem nat_of_un {u : Γ.ι → UnaryNumber} (h : Poly Γ u) : Poly Γ fun i => (u i).n := h.un_n.toPoly

@[poly] theorem un_pred (ha : PolyU Γ a) : PolyU Γ fun i => (a i).pred :=
  .of_le ha.toPoly.nat_pred ha fun _ => Nat.pred_le _

/-- The subtrahend may be given in binary (in unary: `un_sub`). -/
theorem un_sub_nat (ha : PolyU Γ a) (hb : Poly Γ b) : PolyU Γ fun i => a i - b i :=
  .of_le (ha.toPoly.nat_sub hb) ha fun _ => Nat.sub_le ..

@[poly] theorem un_min_left (ha : PolyU Γ a) (hb : Poly Γ b) : PolyU Γ fun i => min (a i) (b i) :=
  .of_le (ha.toPoly.nat_min hb) ha fun _ => min_le_left ..

@[poly low] theorem un_min_right (ha : Poly Γ a) (hb : PolyU Γ b) : PolyU Γ fun i => min (a i) (b i) :=
  .of_le (ha.nat_min hb.toPoly) hb fun _ => min_le_right ..

@[poly] theorem un_max (ha : PolyU Γ a) (hb : PolyU Γ b) : PolyU Γ fun i => max (a i) (b i) :=
  .of_bd (ha.toPoly.nat_max hb.toPoly) (ha.bd.max hb.bd)

@[poly] theorem un_div (ha : PolyU Γ a) (hb : Poly Γ b) : PolyU Γ fun i => a i / b i :=
  .of_le (ha.toPoly.nat_div hb) ha fun _ => Nat.div_le_self ..

@[poly] theorem un_mod (ha : PolyU Γ a) (hb : Poly Γ b) : PolyU Γ fun i => a i % b i :=
  .of_le (ha.toPoly.nat_mod hb) ha fun _ => Nat.mod_le ..

@[poly] theorem un_sqrt (ha : PolyU Γ a) : PolyU Γ fun i => (a i).sqrt :=
  .of_le ha.toPoly.nat_sqrt ha fun _ => Nat.sqrt_le_self _

/-! ## Number of digits and logarithms -/

@[poly] theorem un_size (ha : Poly Γ a) : PolyU Γ fun i => (a i).size :=
  ha.nat_bits.un_length.congr fun _ => congrArg _ (Nat.size_eq_bits_len _)

/-- The number of divisions by the base `b`, which is computed once, before the rounds. -/
@[poly] theorem un_log (hb : Poly Γ b) (ha : Poly Γ a) : PolyU Γ fun i => Nat.log (b i) (a i) := by
  refine hb.share ?_
  keep hb
  refine recDown (F := fun i m => UnaryNumber.mk (Nat.log (b i) m)) (T := fun i m => ¬(1 < b i ∧ b i ≤ m))
    (h := fun i m => m / b i) (base := fun _ _ => ⟨0⟩) (step := fun _ _ z => ⟨z.n + 1⟩) (I := fun i m => m ≤ a i)
    (μ := fun _ => Nat.size) ha (.size ha) (fun _ => le_rfl) ?stop ?go (.nat_le ha)
    ((Small.un (.size ha)).mono ?small) ?test ?next ?base (un_succ var.snd.un_n)
  case test | next | base => poly
  case stop =>
    intro _ _ _ below
    rw [Nat.log_rec, ite_eq_right below]
  case go =>
    intro i m le above
    obtain ⟨base, base_le⟩ := not_not.1 above
    refine ⟨by rw [Nat.log_rec, ite_eq_left ⟨base, base_le⟩], (Nat.div_le_self ..).trans le, ?_⟩
    exact (Nat.size_le_size (Nat.div_le_div_left base two_pos)).trans_lt (Nat.size_div_two (by omega)).le
  case small =>
    rintro _ _ ⟨m, le, rfl⟩
    exact (Nat.log_le_size ..).trans (Nat.size_le_size le)

@[poly] theorem un_log2 (ha : Poly Γ a) : PolyU Γ fun i => (a i).log2 :=
  ((const 2).un_log ha).congr fun _ => congrArg _ Nat.log2_eq_log_two.symm

@[poly] theorem un_clog (hb : Poly Γ b) (ha : Poly Γ a) : PolyU Γ fun i => Nat.clog (b i) (a i) := by
  have test : Poly Γ fun i => 1 < b i ∧ 1 < a i := by poly
  refine (ite' test (un_succ (hb.un_log ha.nat_pred)) (const ⟨0⟩)).congr fun _ => ?_
  simp only [Nat.clog_eq_log_pred]
  split <;> rfl

@[poly] theorem nat_size (ha : Poly Γ a) : Poly Γ fun i => (a i).size := ha.un_size.toPoly

@[poly] theorem nat_log2 (ha : Poly Γ a) : Poly Γ fun i => (a i).log2 := ha.un_log2.toPoly

@[poly] theorem nat_log (hb : Poly Γ b) (ha : Poly Γ a) : Poly Γ fun i => Nat.log (b i) (a i) := (hb.un_log ha).toPoly

@[poly] theorem nat_clog (hb : Poly Γ b) (ha : Poly Γ a) : Poly Γ fun i => Nat.clog (b i) (a i) :=
  (hb.un_clog ha).toPoly

/-! ## Powers, shifts, factorials -/

/-- A sequence of states, each computed from its number (in binary) and the state before. -/
theorem nat_seq (S : ∀ i, ℕ → β i) (f : ∀ i, ℕ → β i → β i) (hn : PolyU Γ n) (h₀ : Poly Γ fun i => S i 0)
    (hS : ∀ i, ∀ j < n i, S i (j + 1) = f i j (S i j)) (small : Small Γ β fun i x => ∃ j ≤ n i, x = S i j)
    (hf : Poly (Γ.ext (fun i => ℕ × β i) fun i p => p.1 < n i ∧ p.2 = S i p.1) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => S i (n i) := by
  have short := Small.nat_le_of_bd hn.bd
  refine snd (seq (fun i j => (j, S i j)) (fun i _ x => (x.1.succ, f i x.1 x.2)) hn ((const 0).mk h₀)
    (fun i j hj => by rw [hS i j hj]) ?round ((short.prod small).mono ?small))
  case small =>
    rintro _ _ ⟨j, le, rfl⟩
    exact ⟨le, j, le, rfl⟩
  case round =>
    refine mk (nat_succ ?counter) (feed₂ hf Ctx.Le.refl.ext ?counter (snd (snd var)) ?state)
    case counter =>
      refine (fst (snd var)).resize_small short.weaken ?_
      intro p
      obtain ⟨lt, state⟩ := p.2.2
      rw [state]
      exact lt.le
    case state =>
      intro p
      obtain ⟨lt, state⟩ := p.2.2
      rw [state]
      exact ⟨lt, rfl⟩

private theorem small_le_pow (ha : Poly Γ a) (hn : PolyU Γ n) :
    Small Γ (fun _ => ℕ) fun i z => ∃ j ≤ n i, z ≤ a i ^ j := by
  refine (Small.nat_size (by poly [hn.bd] : PBd Γ fun i => n i * (a i).size + 1)).mono ?_
  rintro i z ⟨j, le, z_le⟩
  calc z.size ≤ (a i ^ j).size := Nat.size_le_size z_le
    _ ≤ j * (a i).size + 1 := Nat.size_pow_le ..
    _ ≤ n i * (a i).size + 1 := by gcongr

/-- Repeated multiplication by `a`, which is computed once. -/
@[poly] theorem nat_pow (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => a i ^ n i := by
  refine ha.share ?_
  keep ha
  exact seq (fun i j => a i ^ j) (fun i _ z => a i * z) hn (const 1) (fun _ _ _ => pow_succ' ..) (by poly)
    ((small_le_pow ha hn).mono fun _ _ ⟨j, le, e⟩ => ⟨j, le, e.le⟩)

private theorem small_un_pow (ha : PBd Γ a) (k : ℕ) :
    Small Γ (fun _ => UnaryNumber) fun i u => ∃ j ≤ k, u.n = a i ^ j := by
  refine (Small.un ((ha.succ_pow k).add (.const 1))).mono ?_
  rintro i u ⟨j, le, e⟩
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (a i).succ_pos)]
  calc u.n = a i ^ j := e
    _ ≤ (a i + 1) ^ j := Nat.pow_le_pow_left (a i).le_succ j
    _ ≤ (a i + 1) ^ k := Nat.pow_le_pow_right (a i).succ_pos le

@[poly] theorem un_pow (ha : PolyU Γ a) (k : ℕ) : PolyU Γ fun i => a i ^ k := by
  refine nat_halve (fun i m => UnaryNumber.mk (a i ^ m))
    (fun i m z => if m % 2 = 1 then ⟨z.n * z.n * a i⟩ else ⟨z.n * z.n⟩) (const k) (const (UnaryNumber.mk 1))
    (fun _ m _ _ => ?recursion) ((small_un_pow ha.bd k).mono ?small)
    (ite var.fst.mod_two (un_mul (un_mul ?odd ?odd) ha.weaken⁺) (un_mul ?even ?even))
  case recursion =>
    rw [pow_eq_mul_self_of_half]
    split <;> rfl
  case small =>
    rintro _ _ ⟨j, le, rfl⟩
    exact ⟨j, le, rfl⟩
  case even =>
    refine resize_small (by poly) (small_un_pow ha.bd (k / 2)).weaken⁺ ?_
    rintro ⟨⟨_, _, le, state⟩, _⟩
    exact ⟨_, Nat.div_le_div_right le, congrArg UnaryNumber.n state⟩
  case odd =>
    refine resize_small (by poly) (small_un_pow ha.bd ((k - 1) / 2)).weaken⁺ ?_
    rintro ⟨⟨_, ⟨m, _⟩, le : m ≤ k, state⟩, odd : m % 2 = 1⟩
    exact ⟨m / 2, by omega, congrArg UnaryNumber.n state⟩

/-- The exponent is in binary. -/
theorem nat_pow_mod (ha : Poly Γ a) (hn : Poly Γ n) (hb : Poly Γ b) (h : ∀ i, b i ≠ 0) :
    Poly Γ fun i => a i ^ n i % b i := by
  refine nat_halve (fun i m => a i ^ m % b i) (fun i m z => (if m % 2 = 1 then z * z * a i else z * z) % b i) hn
    ((const 1).nat_mod hb) (fun i m _ _ => ?recursion) ((Small.nat_le hb).mono ?small) (by poly)
  case recursion =>
    rw [pow_eq_mul_self_of_half]
    split <;> simp [Nat.mul_mod]
  case small =>
    rintro i _ ⟨_, _, rfl⟩
    exact (Nat.mod_lt _ (h i).pos).le

@[poly] theorem nat_shiftRight (ha : Poly Γ a) (hn : Poly Γ n) : Poly Γ fun i => a i >>> n i := by
  refine (ha.nat_div ((const 2).nat_pow (hn.un_min_right ha.un_size))).congr fun i => ?_
  rw [Nat.shiftRight_eq_div_pow]
  obtain h | h := le_total (n i) (a i).size
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt (Nat.lt_size_self _), Nat.div_eq_of_lt (Nat.size_le.1 h)]

@[poly] theorem nat_testBit (ha : Poly Γ a) (hn : Poly Γ n) : Poly Γ fun i => (a i).testBit (n i) :=
  (ha.nat_shiftRight hn).mod_two.decide.congr fun _ => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

/-- The product of `a, a - 1, …`; `a` is computed once. -/
@[poly] theorem nat_descFactorial (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => (a i).descFactorial (n i) := by
  refine ha.share ?_
  keep ha
  exact nat_seq (fun i => (a i).descFactorial) (fun i j z => (a i - j) * z) hn (const 1) (fun _ _ _ => rfl)
    ((small_le_pow ha hn).mono fun _ _ ⟨j, le, e⟩ => ⟨j, le, e.trans_le (Nat.descFactorial_le_pow ..)⟩) (by poly)

@[poly] theorem nat_factorial (hn : PolyU Γ n) : Poly Γ fun i => (n i).factorial :=
  (hn.toPoly.nat_descFactorial hn).congr fun _ => Nat.descFactorial_self _

@[poly] theorem nat_choose (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => (a i).choose (n i) :=
  ((ha.nat_descFactorial hn).nat_div (nat_factorial hn)).congr fun _ =>
    (Nat.choose_eq_descFactorial_div_factorial ..).symm

/-- Binary search: a bounded number `r` is found, digit by digit from the top, from the test `y ≤ r`. -/
theorem binarySearch {r : Γ.ι → ℕ} (hb : Poly Γ b) (le : ∀ i, r i ≤ b i)
    (test : Poly (Γ.ext (fun _ => ℕ) fun _ _ => True) fun p => p.2.1 ≤ r p.1) : Poly Γ r := by
  refine (nat_seq (fun i j => r i / 2 ^ ((b i).size - j))
    (fun i j y => if (2 * y + 1) * 2 ^ ((b i).size - (j + 1)) ≤ r i then 2 * y + 1 else 2 * y)
    hb.un_size ((const 0).congr fun i => ?start) (fun i j hj => ?step) ((Small.nat_le hb).mono ?small) ?round).congr
    fun i => by simp
  case start => exact (Nat.div_eq_of_lt ((le i).trans_lt (Nat.lt_size_self _))).symm
  case step => rw [Nat.div_two_pow_eq, ← Nat.sub_sub, Nat.sub_add_cancel (by omega)]
  case small =>
    rintro i _ ⟨j, -, rfl⟩
    exact (Nat.div_le_self ..).trans (le i)
  case round =>
    have double {P : Γ.ι → ℕ × ℕ → Prop} := (const 2).nat_mul (var (P := P)).snd
    refine ite' (feed (f := fun i y => y ≤ r i) test Ctx.Le.refl.ext
      (double.nat_succ.nat_mul ((const 2).nat_pow ?_)) fun _ => trivial) double.nat_succ double
    exact .of_le (hb.nat_size.weaken.nat_sub (fst var).nat_succ) hb.un_size.weaken fun _ => Nat.sub_le ..

end Poly

/-- The least power of `b` from `n` on. -/
theorem PolyU.pow_clog (hb : PolyU Γ b) (hn : PolyU Γ n) : PolyU Γ fun i => b i ^ Nat.clog (b i) (n i) :=
  .of_le (by poly) (n := fun i => b i * n i + 1) (by poly) fun _ => Nat.pow_clog_le_mul_succ ..

@[poly_fwd] theorem PolyU.of_two_pow (h : PolyU Γ fun i => 2 ^ n i) : PolyU Γ n :=
  h.toPoly.un_log2.congr fun _ => congrArg UnaryNumber.mk Nat.log2_two_pow

theorem PBd.clog_two (hn : PBd Γ n) : PBd Γ fun i => Nat.clog 2 (n i) :=
  hn.lg.of_le fun i => (Nat.clog_le_iff_le_pow one_lt_two).2 (n i).lt_size_self.le

/-- A number in unary, with a smaller polynomial bound than its computation gives. -/
theorem PolyU.resize_un (h : PolyU Γ n) (hn : PBd Γ n) : PolyU Γ n := h.resize hn.leafCount_un

end QL
