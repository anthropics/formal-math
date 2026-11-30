/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic
import QL.Num.Logs.Basic

/-! # Situations whose size has three parts -/

public section

namespace QL

open Monomial

/-- Bounds in `Γ` are polynomials in the three numbers `x i`, `y i` and `z i`. -/
@[expose] def Ctx.Three (Γ : Ctx) (x y z : Γ.ι → ℕ) : Prop := ∀ i, Γ.parts.vars i = [x i, y i, z i]

/-- The number of factors `(x + 1)² (y + 1)`, of further factors `β` and of factors `2` that bound a monomial. -/
private def shape : Monomial → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | [t] => (0, t.deg, t.deg)
  | [a, t] => ((a.deg + 1) / 2, t.deg, 0)
  | a :: b :: c :: _ => (max ((a.deg + 1) / 2) b.deg, c.deg, 0)

private theorem eval_le_shape {x y z β : ℕ} (rest : y + z + 1 ≤ β) (all : x + (y + z) ≤ β) (a : Monomial) :
    eval a [x, y, z] ≤ ((x + 1) ^ 2 * (y + 1)) ^ (shape a).1 * (β ^ (shape a).2.1 * 2 ^ (shape a).2.2) := by
  have pair {a b : Power} {t : ℕ} (ha : a.deg ≤ 2 * t) (hb : b.deg ≤ t) :
      a.val x * b.val y ≤ ((x + 1) ^ 2 * (y + 1)) ^ t := by
    refine (Nat.mul_le_mul Power.val_le_pow Power.val_le_pow).trans ?_
    rw [mul_pow, ← pow_mul]
    gcongr
  have single {u γ : ℕ} (le : u + 1 ≤ γ) (e : Power) : e.val u ≤ γ ^ e.deg :=
    Power.val_le_pow.trans (Nat.pow_le_pow_left le _)
  match a with
  | [] => simp [eval, shape]
  | [t] => simpa [eval, shape, ← mul_pow] using single (show x + (y + z) + 1 ≤ β * 2 by omega) t
  | [a, t] =>
    simpa [eval, shape] using Nat.mul_le_mul (pair (a := a) (b := 0) (t := (a.deg + 1) / 2) (by omega) (by simp))
      (single rest t)
  | a :: b :: c :: r =>
    have := Nat.mul_le_mul (pair (a := a) (b := b) (t := max ((a.deg + 1) / 2) b.deg) (by omega) (by omega))
      (single (show z + 1 ≤ β by omega) c)
    cases r <;> simpa [eval, eval_nil, shape, mul_assoc] using this

/-- The exponent of `β` for `2^K` times a monomial of the shape `p`. -/
private def shapeExp (r s K : ℕ) (p : ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + ((K + p.2.2 - r * p.1) / s + 1)

private theorem le_pow_shapeExp {r s K M X β : ℕ} {p : ℕ × ℕ × ℕ} (pos : 0 < s) (floor : 2 ^ s ≤ β)
    (square : 2 ^ r * X ≤ β) (h : M ≤ X ^ p.1 * (β ^ p.2.1 * 2 ^ p.2.2)) : 2 ^ K * M ≤ β ^ shapeExp r s K p := by
  have constant : 2 ^ (K + p.2.2 - r * p.1) ≤ β ^ ((K + p.2.2 - r * p.1) / s + 1) := by
    logs [(Nat.lt_mul_div_succ (K + p.2.2 - r * p.1) pos).le]
  have first : (2 ^ r) ^ p.1 * X ^ p.1 ≤ β ^ p.1 := (mul_pow ..).ge.trans (Nat.pow_le_pow_left square _)
  generalize X ^ p.1 = Y at first h
  logs [shapeExp, (le_add_tsub : K + p.2.2 ≤ r * p.1 + (K + p.2.2 - r * p.1))]

variable {Γ Δ : Ctx} {x y z n : Γ.ι → ℕ}

private theorem bounds_three (hx : PBd Γ x) (hy : PBd Γ y) (hz : PBd Γ z) :
    ∃ᵈ σ : ℕ → Pol × Pol, ∀ i, Pol.Bounds σ [x i, y i, z i] (Γ.parts.vars i) :=
  have ⟨d, hx⟩ := hx; have ⟨e, hy⟩ := hy; have ⟨f, hz⟩ := hz
  ⟨d.cons (e.cons fun _ => (f, f)), fun i =>
    ((Pol.Bounds.of_sum (v := [z i]) (by simpa using hz i)).cons (hy i)).cons (hx i)⟩

theorem PBd.pol_val (hx : PBd Γ x) (hy : PBd Γ y) (hz : PBd Γ z) (d : Pol) : PBd Γ fun i => d.val [x i, y i, z i] :=
  have ⟨σ, three⟩ := bounds_three hx hy hz
  have pred : PBd Γ fun i => d.val [x i, y i, z i] - 1 :=
    ⟨d.subst σ, fun i => (Nat.sub_lt Pol.val_pos one_pos).trans_le (Pol.le_subst (three i))⟩
  (pred.add (.const 1)).of_le fun _ => by omega

namespace Ctx.Three

variable (h : Γ.Three x y z)
include h

theorem fst : PBd Γ x := (PBd.part 0).of_le fun i => by simp [h i]

theorem snd : PBd Γ y := (PBd.part 1).of_le fun i => by simp [h i]

theorem trd : PBd Γ z := (PBd.part 2).of_le fun i => by simp [h i]

theorem le {φ : Δ.ι → Γ.ι} (inp : Computes Δ fun j => Γ.inp (φ j)) (hx : PBd Δ fun j => x (φ j))
    (hy : PBd Δ fun j => y (φ j)) (hz : PBd Δ fun j => z (φ j)) : Δ.Le Γ φ :=
  ⟨inp, (bounds_three hx hy hz).imp fun _ three j => h (φ j) ▸ three j⟩

/-- A bound as a power of `β`, if `(x + 1)² (y + 1) 2^r ≤ β` and `2^s ≤ β`: the exponent of `x` counts half, and the
constants are paid by these two inequalities. -/
theorem exists_le_pow {β : Γ.ι → ℕ} (r s : ℕ) (pos : 0 < s) (floor : ∀ i, 2 ^ s ≤ β i)
    (square : ∀ i, 2 ^ r * ((x i + 1) ^ 2 * (y i + 1)) ≤ β i) (rest : ∀ i, y i + z i + 1 ≤ β i)
    (all : ∀ i, x i + (y i + z i) ≤ β i) (hn : PBd Γ n) : ∃ᵈ e : ℕ, ∀ i, n i ≤ β i ^ e := by
  obtain ⟨d, lt⟩ := hn
  refine ⟨(d.alone.flatMap fun t => ([] :: t.monos).map fun a => shapeExp r s t.bits (shape a)).foldr max 0,
    fun i => ?_⟩
  obtain ⟨t, ht, le⟩ := d.exists_alone [x i, y i, z i]
  obtain ⟨a, ha, e⟩ := exists_evalMax t.monos [x i, y i, z i]
  refine (lt i).le.trans (h i ▸ le.trans ?_)
  rw [Tier.val, e]
  exact (Nat.mul_le_mul_right _ Factor.le_bits).trans <|
    (le_pow_shapeExp pos (floor i) (square i) (eval_le_shape (rest i) (all i) a)).trans (Nat.pow_le_pow_right
      (Nat.one_le_two_pow.trans (floor i))
      (List.le_max_of_le (List.mem_flatMap.2 ⟨t, ht, List.mem_map_of_mem ha⟩) le_rfl))

end Ctx.Three

end QL
