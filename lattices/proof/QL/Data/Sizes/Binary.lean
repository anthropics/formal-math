/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Fin
public import QL.Poly.Sizes.Three
public import QL.Comb.Indifferent

/-! # Bounds that are computed in binary -/

public section

namespace QL

open Monomial
open scoped Function

/-- A function of the parameters whose code is the key. -/
theorem Indifferent.of_enc {ι α β : Type} [Enc β] [Enc.Injective β] {p : ι → β} (f : β → α) :
    Indifferent (Eq on fun i => enc (p i)) fun i => f (p i) := fun _ _ e => congrArg f (Enc.Injective.inj e)

/-- What is computed depends on what is given only. -/
theorem Poly.indifferent {Γ : Ctx} {α : Type} [Enc α] [Enc.Injective α] {f : Γ.ι → α} (h : Poly Γ f) :
    Indifferent (Eq on Γ.inp) f :=
  have ⟨_, _, _, run⟩ := h.1
  fun i i' (e : Γ.inp i = Γ.inp i') => Enc.Injective.inj (congrArg Prod.fst
    (((run i).mono (le_max_left ..)).iterate.symm.trans (e ▸ ((run i').mono (le_max_right ..)).iterate)))

/-- Polynomial bounds are computed in binary; they do not tell situations apart that are the `same`. -/
@[expose] def Ctx.Binary (Γ : Ctx) (same : Γ.ι → Γ.ι → Prop := ⊥) : Prop :=
  ∀ n, PBd Γ n → ∃ m, Poly Γ m ∧ PBd Γ m ∧ (∀ i, n i ≤ m i) ∧ Indifferent same m

theorem Ctx.Binary.mono {Γ : Ctx} {same same'} (h : Γ.Binary same) (le : ∀ i i', same' i i' → same i i' := by nofun) :
    Γ.Binary same' := fun n hn =>
  have ⟨m, known, bound, above, blind⟩ := h n hn; ⟨m, known, bound, above, blind.mono le⟩

variable {Γ : Ctx} {x y z : Γ.ι → ℕ}

/-- The exponents of a monomial at the bases `u + 1` and `u.size + 1` for `u = x`, `y`, `z`, `y + z`, `x + y + z`. -/
private def spread : Monomial → List ℕ
  | [] => []
  | [t] => [0, 0, 0, 0, 0, 0, 0, 0, t.lin, t.log]
  | [a, t] => [a.lin, a.log, 0, 0, 0, 0, t.lin, t.log]
  | a :: b :: c :: _ => [a.lin, a.log, b.lin, b.log, c.lin, c.log]

/-- The bases at which `spread` gives the exponents. -/
private def bases (u : List ℕ) : List ℕ := u.flatMap fun x => [x + 1, x.size + 1]

/-- The product of the powers of the bases `b`, the exponents `a` being cut off at `E`. -/
private def powers (E : ℕ) (b a : List ℕ) : ℕ := (List.zipWith (fun u e => u ^ min e E) b a).prod

/-- The bound whose monomials are given by their exponents at the bases `b`. -/
private def valAt (E : ℕ) (b : List ℕ) (t : ℕ × List (List ℕ)) : ℕ := 2 ^ min t.1 E * (t.2.map (powers E b)).foldr max 1

private theorem poly_powers {E : Γ.ι → ℕ} {b a : Γ.ι → List ℕ} (hE : PolyU Γ E) (hb : Poly Γ b) (ha : Poly Γ a) :
    Poly Γ fun i => powers (E i) (b i) (a i) :=
  (hb.list_zipWith ha (Poly.var.fst.nat_pow
    (.of_le (Poly.var.snd.nat_min hE.toPoly.weaken) hE.weaken fun _ => min_le_right ..))).nat_list_prod

/-- One program evaluates all bounds. -/
private theorem poly_valAt {E : Γ.ι → ℕ} {b : Γ.ι → List ℕ} {t : Γ.ι → ℕ × List (List ℕ)} (hE : PolyU Γ E)
    (hb : Poly Γ b) (ht : Poly Γ t) : Poly Γ fun i => valAt (E i) (b i) (t i) := by
  refine Poly.nat_mul ((Poly.const 2).nat_pow ?_) ?_
  · exact .of_le (.nat_min ht.fst hE.toPoly) hE fun _ => min_le_right ..
  · refine .nat_foldr 1 (ht.snd.list_map (poly_powers hE.weaken hb.weaken .var)) (by poly) fun u v => ?_
    obtain le | le := le_total u v
    · simp [le]; omega
    · simp [le]; omega

private theorem powers_spread {E x y z : ℕ} {a : Monomial} (small : a.sum.deg ≤ E) :
    powers E (bases [x, y, z, y + z, x + (y + z)]) (spread a) = eval a [x, y, z] := by
  have cut {e : Power} (le : e.deg ≤ a.sum.deg) : min e.lin E = e.lin ∧ min e.log E = e.log :=
    ⟨min_eq_left ((Nat.le_add_right ..).trans (le.trans small)),
      min_eq_left ((Nat.le_add_left ..).trans (le.trans small))⟩
  match a with
  | [] => rfl
  | [t] => simp [powers, bases, spread, eval, Power.val, cut (e := t) (by simp)]
  | [a, t] => simp [powers, bases, spread, eval, Power.val, mul_assoc, cut (e := a) (by simp), cut (e := t) (by simp)]
  | a :: b :: c :: r =>
    have first := cut (e := a) (by simp)
    have second := cut (e := b) (by simp; omega)
    have third := cut (e := c) (by simp; omega)
    cases r <;> simp [powers, bases, spread, eval, eval_nil, Power.val, mul_assoc, first, second, third]

/-- The value of a bound at three numbers that are computed. -/
theorem Poly.pol_val (hx : Poly Γ x) (hy : Poly Γ y) (hz : Poly Γ z) (d : Pol) :
    Poly Γ fun i => d.val [x i, y i, z i] := by
  let E := (d.tiers.map fun t => max t.factor.exp t.deg).foldr max 0
  have small t (ht : t ∈ d.tiers) : max t.factor.exp t.deg ≤ E := List.le_max_of_le (List.mem_map_of_mem ht) le_rfl
  have rest := hy.nat_add hz
  have more {u : Γ.ι → ℕ} {l : Γ.ι → List ℕ} (hu : Poly Γ u) (hl : Poly Γ fun i => bases (l i)) :
      Poly Γ fun i => bases (u i :: l i) := hu.nat_succ.cons (hu.nat_size.nat_succ.cons hl)
  have all := more hx (more hy (more hz (more rest (more (hx.nat_add rest) (l := fun _ => []) .nil))))
  refine ((Poly.const (d.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map spread))).list_map
    (f := fun i t => t.1 * valAt E (bases [x i, y i, z i, y i + z i, x i + (y i + z i)]) t.2) ?_
    ).nat_list_sum.congr fun i => ?_
  · exact Poly.var.fst.nat_mul (poly_valAt (.of_bd (.const E) (.const E)) all.weaken Poly.var.snd)
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have monomials : (t.monos.map spread).map (powers E _) = t.monos.map (eval · [x i, y i, z i]) :=
    List.map_map.trans (List.map_congr_left fun a ha =>
      powers_spread ((Tier.le_deg_of_mem ha).trans (le_of_max_le_right (small t ht))))
  rw [Function.comp, valAt, min_eq_left (le_of_max_le_left (small t ht)), monomials, List.foldr_map, ← mul_assoc]
  rfl

/-- The value of the bound is computed from the three parts. -/
theorem Ctx.Three.binary (h : Γ.Three x y z) (hx : Poly Γ x) (hy : Poly Γ y) (hz : Poly Γ z) :
    Γ.Binary (Eq on Γ.parts.vars) := fun _ ⟨d, lt⟩ =>
  have value : Poly Γ fun i => d.val (Γ.parts.vars i) - 1 :=
    ((hx.pol_val hy hz d).nat_sub (.const 1)).congr fun i => by rw [h i]
  ⟨_, value, .val d, fun i => Nat.le_sub_one_of_lt (lt i),
    fun _ _ => congrArg (d.val · - 1)⟩

end QL
