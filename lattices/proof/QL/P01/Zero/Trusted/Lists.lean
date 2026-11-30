/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Zero.Trusted.Written
import QL.P01.MLWE.Oracle
public import QL.P01.MLWE.Decode
import QL.P01.MLWE.Poly
import QL.P01.Decode.PacedBelow
import QL.P01.Decode.Lattice.VJ
public import QL.P01.Zero.Answers.Queries
public import QL.P01.Decode.Radius

/-! # The algorithms of Corollary 11.17 and Theorem C as algorithms to which Corollary 9.11 applies -/

public section

namespace QL

section

/-- `2^((J+1)²)` for the least `J` with `v_J < γ`. -/
@[expose] noncomputable def listRoom (γ : ℚ) : ℕ := 2 ^ (leastListIndex γ + 1) ^ 2

/-- Proofs of Theorems B (a) and C (a): `J + 1 ≤ 2 k_*`. -/
private theorem succ_leastJ_le (k : ℕ) (γ : ℚ) : leastListIndex γ + 1 ≤ 2 * decodingRank k γ := by
  unfold decodingRank
  omega

theorem listRoom_le (k : ℕ) (γ : ℚ) : listRoom γ ≤ 2 ^ (2 * decodingRank k γ) ^ 2 :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (succ_leastJ_le k γ) 2)

variable {Γ : Ctx} {γ : Γ.ι → ℚ}

theorem oracular_decodeBelow {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {τ : ∀ i, Fin (r i) → ℚ} (hn : PolyU Γ n)
    (hq : Poly Γ q) (hτ : Poly Γ τ) (hγ : Poly Γ γ) (hv : ∀ i, (q i).Valid (n i) (k i)) (hk : ∀ i, 1 ≤ k i)
    (h1 : ∀ i, 1 < γ i) (hb : PBd Γ fun i => listRoom (γ i)) :
    Oracular Γ n (fun i => decodingRank (k i) (γ i)) (fun i => 2 + (n i).log2) fun i =>
      decodeBelow (n i) (q i) (τ i) (γ i) :=
  have hm i := (hv i).realizes.isModLat (hv i)
  { brisk := Feas.decodeBelow hn hq hτ hγ hv h1 hb
    within i := decodeBelow_within (hv i).realizes (hm i) (h1 i) (hk i)
    queries := Poly.un_add (.const (UnaryNumber.mk 2)) hn.toPoly.un_log2
    pos _ := by omega
    count i := decodeBelow_calls .. }

end

namespace ModuleLattices

open Real

variable {C n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hC : 2 ≤ C) (γ : ℚ)
include hn hk hC

/-- Proof of Theorem B (a): `J + 1 ≤ 2 k_* ≤ log m_*`. -/
theorem succ_leastJ_le_log :
    leastListIndex γ + 1 ≤ 2 * decodingRank k γ ∧ (2 * decodingRank k γ : ℝ) ≤
      log (samplingRank C n (decodingRank k γ)) := by
  have h : 2 ≤ decodingRank k γ := by unfold decodingRank; omega
  refine ⟨succ_leastJ_le k γ, le_trans ?_ (le_log_mStar hn (one_le_two.trans h) hC).2⟩
  have : (2 : ℝ) ≤ decodingRank k γ := mod_cast h
  nlinarith [pow_le_pow_left₀ zero_le_two this 3]

/-- Proof of Theorem B (a): the factor `2^((J+1)²)` in the number of steps is at most `2^(log² m_*)`. -/
theorem listRoom_le_rpow : (listRoom γ : ℝ) ≤ 2 ^ (log (samplingRank C n (decodingRank k γ)) ^ 2 : ℝ) := by
  obtain ⟨h₁, h₂⟩ := succ_leastJ_le_log hn hk hC γ
  rw [listRoom, Nat.cast_pow, ← rpow_natCast, Nat.cast_pow]
  exact rpow_le_rpow_of_exponent_le one_le_two (pow_le_pow_left₀ (by positivity) (le_trans (mod_cast h₁) h₂) 2)

end ModuleLattices

namespace MLWE

section Rows

variable {n d m : ℕ} [NeZero n]

theorem ofRows_rowsOf (p : Sol n d m) : (Negacyclic.ofRows (rowsOf p).1, Negacyclic.ofRows (rowsOf p).2) = p :=
  Prod.ext (funext fun _ => Negacyclic.coefficients_injective (Negacyclic.coefficients_ofCoefficients _))
    (funext fun _ => Negacyclic.coefficients_injective (Negacyclic.coefficients_ofCoefficients _))

theorem rowsOf_ofRows (p : Pair d m n) : rowsOf (Negacyclic.ofRows p.1, Negacyclic.ofRows p.2) = p := by
  ext <;> simp [rowsOf]

end Rows

theorem _root_.QL.Poly.rowsOf {Γ : Ctx} {n d m : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    {p : ∀ i, Sol (n i) (d i) (m i)} (h : Poly Γ p) : Poly Γ fun i => rowsOf (p i) :=
  .mk (h.fst.fun_map (φ := fun _ => Negacyclic.coefficients) (.cyc_coef .var))
    (h.snd.fun_map (φ := fun _ => Negacyclic.coefficients) (.cyc_coef .var))

variable {Γ : Ctx} {a q d m : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (2 ^ a i) (q i))}
  {u : ∀ i, Fin (m i) → NegacyclicMod (2 ^ a i) (q i)} {ω : Γ.ι → ℝ} {ωsq γ₀ η : Γ.ι → ℚ}
  (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hA : Poly Γ A) (hu : Poly Γ u)
  (hω : Poly Γ ωsq) (hγ : Poly Γ γ₀) (hη : Poly Γ η) (h : ∀ i, Numbers (d i) (m i) (q i) (ω i) (ωsq i) (γ₀ i) (η i))
  (hb : PBd Γ fun i => listRoom (γ₀ i))
include hn

/-- The bound `1 + lg n` for the number of queries. -/
private theorem queries : PolyU Γ fun i => 1 + (2 ^ a i).log2 :=
  Poly.un_add (.const (UnaryNumber.mk 1)) hn.toPoly.un_log2

include hq hd hm hA hu hω hγ hη h hb

/-- Theorem C (a), first half, with a filtration oracle: the queries and the steps. -/
theorem oracular_listDecode :
    Oracular Γ (fun i => 2 ^ a i) (fun i => decodingRank (d i + m i) (γ₀ i)) (fun i => 1 + (2 ^ a i).log2)
    fun i => listDecode (A i) (u i) (ωsq i) (γ₀ i) (η i) :=
  { brisk := feas_listDecode hn hq hd hm hA hu hω hγ hη h hb
    within i := have := NeZero.mk (two_pos.trans_le (h i).two_le).ne'; listDecode_within (h i) _ _
    queries := queries hn
    pos _ := Nat.le_add_right ..
    count _ := listDecode_calls .. }

omit hω hγ hη h hb in
/-- Theorem 9.1 is the case `γ₀ = 21/10`, `η = 1/2`, `ω = 1` of Theorem C (a), in which `J = 1` and `k_* = k + 1`. -/
theorem oracular_searchText (d1 : ∀ i, 1 ≤ d i) (m1 : ∀ i, 1 ≤ m i) (q2 : ∀ i, 2 ≤ q i) :
    Oracular Γ (fun i => 2 ^ a i) (fun i => d i + m i + 1) (fun i => 1 + (2 ^ a i).log2)
      fun i => searchText (A i) (u i) :=
  have one : leastListIndex (21 / 10 : ℚ) = 1 := leastJ_eq_one (by norm_num)
  have rank i : decodingRank (d i + m i) (21 / 10 : ℚ) = d i + m i + 1 := by
    rw [decodingRank, one, max_eq_left (by omega)]
  have theoremC := oracular_listDecode (ω := fun _ => 1) hn hq hd hm hA hu (.const 1) (.const (21 / 10))
    (.const (1 / 2)) (fun i => numbers_search (d1 i) (m1 i) (q2 i))
    ((PBd.const 16).of_le fun _ => by rw [listRoom, one]; rfl)
  { theoremC with
    brisk := theoremC.brisk.bind (.step _ (poly_firstPair hn.weaken hd.weaken hm.weaken .var))
    within i := rank i ▸ (theoremC.within i).bind fun _ _ => .step }

/-- Theorem C (b): part (a) for the matrix `-A A₁⁻¹` and the vector `u - A A₁⁻¹ u₁`. -/
theorem oracular_secretsText {A₁ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (NegacyclicMod (2 ^ a i) (q i))}
    {u₁ : ∀ i, Fin (d i) → NegacyclicMod (2 ^ a i) (q i)} (hA₁ : Poly Γ A₁) (hu₁ : Poly Γ u₁) :
    Oracular Γ (fun i => 2 ^ a i) (fun i => decodingRank (d i + m i) (γ₀ i)) (fun i => 1 + (2 ^ a i).log2)
      fun i => secretsText (A₁ i) (u₁ i) (A i) (u i) (ωsq i) (γ₀ i) (η i) := by
  have : ∀ i, NeZero (q i) := fun i => ⟨(two_pos.trans_le (h i).two_le).ne'⟩
  have inverse : Poly Γ fun i => (A₁ i)⁻¹ :=
    .resize_small (by poly) (.matrix (.fin hd) (.fin hd) (.cyc_zmod hn hq)) fun _ _ _ => trivial
  refine ⟨?_, fun i => secretsText_within (h i) _ _ _ _, queries hn, fun _ => Nat.le_add_right ..,
    fun _ => secretsText_calls ..⟩
  refine .step_share inverse fun hB => .step_share (.resize_small (by poly)
    (.matrix (.fin hm.weaken) (.fin hd.weaken) (.cyc_zmod hn.weaken hq.weaken)) fun _ _ _ => trivial) fun hC =>
    .step_share (by poly) fun hx => .bind (oracular_listDecode (by poly) (by poly) (by poly) (by poly) hx.fst hx.snd
      (by poly) (by poly) (by poly) (fun p => h p.1.1.1) hb.weaken⁺).brisk ?_
  poly [secretsOf]

omit hq hd hm hA hu hω hγ hη h hb

section Fixed

variable {d m : ℕ} {ω : ℝ} {ωsq γ₀ η : ℚ}

/-- The number `k_*`, computed. -/
@[expose] def findK (k : ℕ) (γ : ℚ) : ℕ := max (k + 1) (2 * findJ γ - 1)

/-- For fixed ranks and fixed `ω`, `γ₀`, `η` the time is polynomial. -/
theorem oracular_fixed {A : ∀ i, Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a i) (q i))}
    {u : ∀ i, Fin m → NegacyclicMod (2 ^ a i) (q i)} (hq : Poly Γ q) (hA : Poly Γ A) (hu : Poly Γ u) (hγ : 1 < γ₀)
    (num : ∀ i, Numbers d m (q i) ω ωsq γ₀ η) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (d + m) γ₀) (fun i => 1 + (2 ^ a i).log2)
      fun i => listDecode (A i) (u i) ωsq γ₀ η := by
  have room : PBd Γ fun _ => listRoom γ₀ := ((PBd.two_pow ((findJ γ₀ + 1) ^ 2)).add (.const 1)).of_le fun _ => by
    rw [listRoom, ← findJ_eq hγ, Nat.sub_add_cancel Nat.one_le_two_pow]
  have decode :=
    oracular_listDecode hn hq (.const (UnaryNumber.mk d)) (.const (UnaryNumber.mk m)) hA hu (.const ωsq) (.const γ₀)
      (.const η)
    num room
  have rank : decodingRank (d + m) γ₀ = findK (d + m) γ₀ := by rw [findK, findJ_eq hγ, decodingRank]
  rwa [rank] at decode

theorem oracular_listThen {A : ∀ i, Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a i) (q i))}
    {u : ∀ i, Fin m → NegacyclicMod (2 ^ a i) (q i)} {write : ∀ i, List (Sol (2 ^ a i) d m) → List Bool} (hq : Poly Γ q)
    (hA : Poly Γ A) (hu : Poly Γ u) (hγ : 1 < γ₀) (num : ∀ i, Numbers d m (q i) ω ωsq γ₀ η)
    (hw : Poly (Γ.all fun i => List (Sol (2 ^ a i) d m)) fun p => write p.1 p.2.1) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (d + m) γ₀) (fun i => 1 + (2 ^ a i).log2)
      fun i => listThen (A i) (u i) ωsq γ₀ η (write i) := by poly [oracular_fixed, Oracular.map, listThen]

end Fixed

end MLWE

end QL
