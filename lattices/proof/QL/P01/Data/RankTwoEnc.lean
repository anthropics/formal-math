/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Oracles
public import QL.P01.Data.Input.Input
import QL.P01.Data.Poly.Mod
import QL.Poly.Tactic.Enc.Derive

/-! # The inputs and the answers of a rank-two oracle in the encoding of Definition C.2 -/

public section

namespace QL

open RankTwo

namespace RankTwo.Query

variable {k : ℕ} (q : Query (EN k))

theorem two_pow_le_bits : 2 ^ k * 2 ≤ q.bits :=
  (QL.two_pow_le_bits _).trans ((bits_entry_le q.gram 0 0).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))

@[sign] theorem two_le_bits : 2 ≤ q.bits := (Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos k)).trans q.two_pow_le_bits

/-- The numbers r and t are read off the Gram matrix. -/
theorem tr_gram : tr (q.gram 0 0) = q.r := by
  rw [show q.gram 0 0 = q.r • 1 by simp [Query.gram, RankTwo.gram, Rat.smul_def], map_smul, tr_one, smul_eq_mul,
    mul_one]

@[inherit_doc tr_gram] theorem neg_gram_div : -q.gram 0 1 / q.gram 0 0 = q.t := by
  have : (q.r : EN k) ≠ 0 := Rat.cast_ne_zero.2 q.r_pos.ne'
  simp [Query.gram, RankTwo.gram, this]

attribute [fields] instEncEN

instance : Enc.Injective (Query (EN k)) := ⟨fun q q' h => by
  have parts : (q.gram, q.x) = (q'.gram, q'.x) := Enc.Injective.inj (congrArg (fun v => v.hd.tl ⫶ v.tl) h)
  obtain ⟨gram, x⟩ := Prod.mk.inj parts
  have r : q.r = q'.r := by rw [← q.tr_gram, gram, tr_gram]
  have t : q.t = q'.t := by rw [← q.neg_gram_div, gram, neg_gram_div]
  cases q
  cases q'
  congr⟩

end RankTwo.Query

namespace Poly

@[poly] theorem planeGram {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [PField K] {r : Γ.ι → ℚ}
    {t : ∀ i, K i} (h1 : Poly Γ fun i => (1 : K i)) (hr : Poly Γ r)
    (ht : Poly Γ t) : Poly Γ fun i => gram (r i) (t i) := by
  have h := h1.field_ratCast hr
  have mixed := ring_neg (ring_mul h ht)
  have last := ring_add (ring_mul h (ring_pow ht (const (UnaryNumber.mk 2)))) (field_inv h)
  exact matrix_of
    ((h.vecCons (mixed.vecCons vecEmpty)).vecCons ((mixed.vecCons (last.vecCons vecEmpty)).vecCons vecEmpty))

variable {Γ : Ctx} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i))}

@[poly] theorem query_gram (hq : Poly Γ q) : Poly Γ fun i => (q i).gram := (LatData.poly_T (Query.poly_data hq))

@[poly] theorem standard (hk : PolyU Γ fun i => 2 ^ k i) : Poly Γ fun i => standard (EN (k i)) :=
  (fun_const .const (Poly.ideal_one hk)).mk
    (planeGram (en_one hk) (const 1) (en_one hk).ring_zero)

theorem query_degree (hq : Poly Γ q) : PolyU Γ fun i => 2 ^ k i := (Query.poly_data hq).lat_degree fun _ => two_pos

theorem query_level (hq : Poly Γ q) : PolyU Γ k := (en_one hq.query_degree).en_level

@[poly] theorem query_mk {r x : Γ.ι → ℚ} {t : ∀ i, EN (k i)} {h₁ : ∀ i, IsPow2 (r i)} {h₂ : ∀ i, IsPow2 (x i)}
    {h₃ : ∀ i, 1 ≤ x i} (hk : PolyU Γ fun i => 2 ^ k i) (hr : Poly Γ r) (ht : Poly Γ t) (hx : Poly Γ x) :
    Poly Γ fun i => (⟨r i, t i, x i, h₁ i, h₂ i, h₃ i⟩ : Query (EN (k i))) :=
  ((fun_const .const (Poly.ideal_one hk)).mk (planeGram (en_one hk) hr ht)).mk hx

end Poly

variable {Γ : Ctx} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i))}

theorem RankTwo.Query.pbd_leafCount (h : PBd Γ fun i => (q i).bits) : PBd Γ fun i => leafCount (q i) :=
  .leafCount_of_bits (x := fun i => ((q i).data, (q i).x)) h

theorem RankTwo.Query.pbd_bits (hq : Poly Γ q) : PBd Γ fun i => (q i).bits :=
  Poly.bits_bd (x := fun i => ((q i).data, (q i).x)) hq

end QL
