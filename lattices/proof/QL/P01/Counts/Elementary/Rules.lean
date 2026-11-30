/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Check.Plain
public import QL.P01.Counts.Elementary.Passed
import QL.P01.Data.Poly.Form
public import QL.Run.Short.Basic
import QL.P01.Data.Check.Text
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Major.Normal

/-! # Index sets, linear maps, sampling instances and the numbers `ϱ` in polynomial time -/

public section

set_option linter.unusedSectionVars false

namespace QL

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι κ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
  [∀ i, Enc.Injective (κ i)]

/-- The order of an index type is decided in polynomial time. -/
abbrev PolyLe (Γ : Ctx) (J : Γ.ι → Type) [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, LE (J i)] : Prop :=
  Poly Γ fun i (a b : J i) => a ≤ b

section
variable [∀ i, LinearOrder (κ i)] {a b : ∀ i, κ i} (h : PolyLe Γ κ) (ha : Poly Γ a) (hb : Poly Γ b)
include h ha hb

@[poly low] theorem Poly.enum_le : Poly Γ fun i => a i ≤ b i := (h.app ha).app hb

@[poly low] theorem Poly.enum_lt : Poly Γ fun i => a i < b i := (enum_le h hb ha).not.congr fun _ => propext not_le

end

section
variable {N m : Γ.ι → ℕ} (hN : Poly Γ N) (hm : Poly Γ m) (h : ∀ i, 1 ≤ N i ∧ 1 ≤ m i)
include hN hm h

theorem PolyA.theta0 : PolyA Γ fun i => app (Theta0 (N i) (m i)) :=
  ((ofNat 17).mul (natCast hN)).mul (log (((ofNat 2).mul (natCast hN)).mul (natCast hm))
    (fun i => mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_pos.2 (h i).1).ne') (Nat.cast_pos.2 (h i).2).ne')
    (((PLog.ofNat 2).mul (PLog.natCast hN)).mul (PLog.natCast hm))).sqrt

theorem PLog.theta0 : PLog Γ fun i => Theta0 (N i) (m i) :=
  PLog.of_one_le (.theta0 hN hm h) fun i => by
    have h1 : (1 : ℝ) ≤ N i := mod_cast (h i).1
    exact le_abs.2 (.inl (by linarith [le_Theta0 h1 (show (1 : ℝ) ≤ m i from mod_cast (h i).2)]))

/-- The number `e` is `ε²`, and `|log ε|` is bounded as in Step 1 of the proof of D.4. -/
theorem Poly.nearRho {e s : Γ.ι → ℚ} (he : Poly Γ e) (eps : PLog Γ fun i => √(e i)) (hs : Poly Γ s)
    (h' : ∀ i, 0 < e i ∧ 0 < s i) : Poly Γ fun i => nearRho (N i) (m i) (e i) (s i) :=
  simeq_of_app (((PLog.theta0 hN hm h).mul eps).mul (PLog.ratCast hs).sqrt)
    (((PolyA.theta0 hN hm h).mul (.sqrtRat he)).mul (.sqrtRat hs))
    fun i => mul_ne_zero (mul_ne_zero (Theta0_pos (Nat.one_le_cast.2 (h i).1) (Nat.one_le_cast.2 (h i).2)).ne'
      (Real.sqrt_pos.2 (Rat.cast_pos.2 (h' i).1)).ne') (Real.sqrt_pos.2 (Rat.cast_pos.2 (h' i).2)).ne'

end

attribute [poly high] Poly.two_pow_mul

section
variable (hk : PolyU Γ fun i => 2 ^ k i) {lift : ∀ i, (ι i → EN (k i)) →ₗ[EN (k i)] Matrix (κ i) (κ i) (EN (k i))}
include hk

/-- The value of a linear map into matrices. -/
@[poly] theorem Poly.matMap_apply {u : ∀ i, ι i → EN (k i)} (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (hl : Poly Γ lift)
    (hu : Poly Γ u) : Poly Γ fun i => lift i (u i) :=
  have units : Poly Γ fun i j => lift i (Pi.single j 1) := hl
  resize_ht (en_one hk) hκ hκ ((hu.leafCount.add hl.leafCount).add hu.leafCount)
    (fun i => (((HtMaps.single (lift i)).apply (.values (u i)) fun _ => card_le_two_pow_leafCount (u i)).of_le
      (by omega)).ht fun a b => ⟨(), _, a, b, fun j => ⟨j, rfl⟩, rfl⟩) <|
  (matrix_sum (f := fun i j => u i j • lift i (Pi.single j 1)) (en_one hk) hκ hκ (finset_univ hι)
    (smul_matrix (hu.weaken.app var) (units.weaken.app var))).congr fun i => by
      simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']

omit [∀ i, Fintype (ι i)] [∀ i, Enc.Injective (κ i)] in
theorem Poly.matMap_of (hι : PolyEnum Γ ι) (hl : Poly (Γ.all fun i => ι i → EN (k i)) fun p => lift p.1 p.2.1) :
    Poly Γ lift := lam (f := fun i j => lift i (Pi.single j 1)) hι (by poly)

variable {S : ∀ i, NLat (EN (k i)) (ι i)} {c : ∀ i, ι i → EN (k i)}

private theorem Poly.nlat_sharp (hι : PolyEnum Γ ι) (hS : Poly Γ S)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) : Poly Γ fun i => QL.sharpMod (S i).carrierModule :=
  (data_sharp hk hι (NLat.poly_data hS) sharp).congr fun i => by rw [NLat.lat_data]

variable (hι : PolyEnum Γ ι) (hS : Poly Γ S)
include hι hS

variable {O : Γ.ι → Interface} [∀ i, InterfaceCode (O i)] {ans : ∀ i, AllowedAnswers (O i)}

/-- Lemma C.6 (a): the basis of `𝓞^♯ Σ` and the sampling instance on it. -/
theorem Feas.nlat_inst {F G : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {b : Γ.ι → Bool}
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) (hF : Poly Γ F) (hG : Poly Γ G) (hc : Poly Γ c) (hb : Poly Γ b) :
    Feas Γ ans fun i => Test.instText (S i).toHermitianLattice (F i) (G i) (c i) (b i) := by
  keep basis : Poly Γ fun i => (S i).sharpBasis := .zb (.nlat_sharp hk hι hS sharp)
  refine (test_reader hk hι (Poly.nlat_sharp hk hι hS sharp).leafCount basis).plain_bind
    (fun _ => Test.plain_readerText _) ?_
  keep data
  exact step _ (PolyT.cons (Poly.lat_inst hk hι basis hF hG hc hb) data)

omit [∀ i, InterfaceCode (O i)] in
/-- The bit length of the sampling instance alone. -/
theorem PBd.nlat_inst {F G : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {b : Γ.ι → Bool} (hF : Poly Γ F) (hG : Poly Γ G)
    (hc : Poly Γ c) (hb : Poly Γ b) : PBd Γ fun i => leafCount ((S i).inst (F i) (G i) (c i) (b i)) :=
  (Poly.lat_inst hk hι (.zb (.nlat_sharp hk hι hS (.sharp hk))) hF hG hc hb).leafCount

/-- Lemma C.6 (a): `χ` from `tr ∘ χ` and the data of the basis. The lattice `hS` bounds the sizes only. -/
theorem Feas.nlat_functional (data : Poly Γ fun i => Test.reader (S i).sharpBasis)
    {y : ∀ i, Fin (zrk (sharpMod (S i).carrierModule)) → ℤ} (hy : Poly Γ y) :
    Feas Γ ans fun i => Test.functionalOn (Test.reader (S i).sharpBasis) (y i) :=
  test_functionalOn hk hι (Poly.zb (.nlat_sharp hk hι hS (.sharp hk))).leafCount data hy

end

variable {𝒜 : Γ.ι → Type} [∀ i, LinearOrder (𝒜 i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] {κ : ∀ i, 𝒜 i → Type}
  [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)] [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)]
  [∀ i α, Enc.Injective (κ i α)] {C : ∀ i, Filtered (EN (k i)) (ι i) (𝒜 i) (κ i)} {α : ∀ i, 𝒜 i}

/-- The index sets of a filtered space can be listed. -/
abbrev PolyIdx (Γ : Ctx) (ι : Γ.ι → Type) {𝒜 : Γ.ι → Type} (κ : ∀ i, 𝒜 i → Type) [∀ i, Enumeration (ι i)]
    [∀ i, Enc (ι i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] :
    Prop :=
  Poly Γ fun i => ((Enumeration.list : List (ι i)), fun α => (Enumeration.list : List (κ i α)))

namespace Poly

omit [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, LinearOrder (𝒜 i)] [∀ i α, Enc.Injective (κ i α)]

theorem filtered_enum [∀ i, Enc.Injective (𝒜 i)] (hC : Poly Γ C) (hα : Poly Γ α) : PolyEnum Γ fun i => κ i (α i) :=
  enum_of_fun (f := fun i j => (C i).lift (α i) (Pi.single j 1)) ((Filtered.poly_lift hC).app hα)

@[poly_fwd] theorem filtered_enum_index (hC : Poly Γ C) : PolyEnum Γ 𝒜 := (Filtered.poly_L hC).enum_of_fun

theorem filtered_idx [∀ i, Enc.Injective (𝒜 i)] (hι : PolyEnum Γ ι) (hC : Poly Γ C) : PolyIdx Γ ι κ :=
  hι.mk (lam hC.filtered_enum_index (hC.weaken.filtered_enum var))

omit [∀ i, Fintype (ι i)] [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)]

theorem idx_κ [∀ i, Enc.Injective (𝒜 i)] (hz : PolyIdx Γ ι κ) (hα : Poly Γ α) : PolyEnum Γ fun i => κ i (α i) :=
  app (f := fun i α => (Enumeration.list : List (κ i α))) hz.snd hα

@[poly_fwd] theorem idx_fibres [∀ i, Enc.Injective (𝒜 i)] (hz : PolyIdx Γ ι κ) :
    PolyEnum (Γ.all 𝒜) fun p => κ p.1 p.2.1 := hz.weaken.idx_κ var

@[poly_fwd] theorem idx_ι (hz : PolyIdx Γ ι κ) : PolyEnum Γ ι := hz.fst

@[poly_fwd] theorem idx_𝒜 (hz : PolyIdx Γ ι κ) : PolyEnum Γ 𝒜 :=
  enum_of_fun (f := fun i α => (Enumeration.list : List (κ i α))) hz.snd

end Poly

end QL
