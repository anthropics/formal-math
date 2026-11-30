/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QL.Run.Short.Lists
public import QL.Prob.Uniform.Range
public import QL.Data.Ring.ZMod
public import QL.Run.Short.Coins
import QL.Num.Bits.Basic

/-! # Random bits (P02 Fact A.1): uniform and Bernoulli variables -/

public section

open scoped ENNReal

namespace QL

open Alg

namespace Draw

/-- The distribution of `unif a p`. -/
@[expose] noncomputable def unifApx (a p : ℕ) : PMF ℕ := (uniformBelow (2 ^ (Nat.clog 2 a + p))).map (· % a)

/-- The distribution of `bern θ' p`. -/
@[expose] noncomputable def bernApx (θ' : ℚ) (p : ℕ) : PMF Bool :=
  (uniformBelow (2 ^ p)).map fun x : ℕ => decide ((x : ℚ) / 2 ^ p < θ')

variable {a p : ℕ}

theorem dist_flips (n : ℕ) : (flips n).Dist .fair (PMF.uniformOfFintype _) := .ask rfl

theorem num_lt {n : ℕ} (ω : Fin n → Bool) : num ω < 2 ^ n := (natOfBits_lt _).trans_eq (by rw [List.length_ofFn])

theorem num_injective {n : ℕ} : Function.Injective (num : (Fin n → Bool) → ℕ) :=
  fun _ _ e => List.ofFn_injective (eq_of_natOfBits_eq (by simp) e)

private theorem num_bijective (n : ℕ) : Function.Bijective fun ω : Fin n → Bool => (⟨num ω, num_lt ω⟩ : Fin (2 ^ n)) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => num_injective (congrArg Fin.val e), by simp⟩

theorem exists_num_eq {n y : ℕ} (h : y < 2 ^ n) : ∃ ω : Fin n → Bool, num ω = y :=
  ((num_bijective n).2 ⟨y, h⟩).imp fun _ => congrArg Fin.val

theorem map_num (n : ℕ) : (PMF.uniformOfFintype (Fin n → Bool)).map num = uniformBelow (2 ^ n) := by
  rw [uniformBelow_eq, ← PMF.map_uniform_of_bijective (num_bijective n), PMF.map_comp]
  rfl

theorem dist_bits (p : ℕ) : (bits p).Dist .fair (uniformBelow (2 ^ p)) := map_num p ▸ (dist_flips p).map _
theorem dist_unif (a p : ℕ) : (unif a p).Dist .fair (unifApx a p) := (dist_bits _).map _
theorem dist_unifMod (q p : ℕ) : (unifMod q p).Dist .fair ((unifApx q p).map (↑)) := (dist_unif q p).map _
theorem dist_bern (θ' : ℚ) (p : ℕ) : (bern θ' p).Dist .fair (bernApx θ' p) := .step_bind ((dist_bits _).map _)

theorem sure_bits {ans} : (bits p).Sure ans (· < 2 ^ p) := by
  rintro _ ⟨ω, -, rfl⟩
  exact num_lt ω

theorem sure_unif {ans} (ha : 1 ≤ a) : (unif a p).Sure ans (· < a) := by
  rintro _ ⟨x, -, rfl⟩
  exact Nat.mod_lt _ ha

/-- P02 Fact A.1 (a), uniform variables. -/
theorem tv_unifApx (ha : 1 ≤ a) (p : ℕ) : (unifApx a p).totalVariation (uniformBelow a) ≤ 2⁻¹ ^ p := by
  refine (tv_map_mod ha Nat.one_le_two_pow).trans ?_
  rw [inv_pow, div_le_iff₀ (by positivity), le_inv_mul_iff₀' (by positivity)]
  exact_mod_cast pow_add 2 _ p ▸ Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two a)

theorem tv_unifMod (q p : ℕ) [NeZero q] :
    ((unifApx q p).map (↑)).totalVariation (.uniformOfFintype (ZMod q)) ≤ 2⁻¹ ^ p :=
  map_uniformBelow_zmod q ▸ (PMF.tv_map_le ..).trans (tv_unifApx NeZero.one_le p)

theorem tv_bernApx {θ e : ℝ} {θ' : ℚ} (h : θ ∈ Set.Icc 0 1) (he : |θ' - θ| ≤ e) (p : ℕ) :
    (bernApx θ' p).totalVariation (PMF.bernoulliReal θ) ≤ e + 2⁻¹ ^ p := by
  simpa [bernApx, ← Rat.cast_lt (K := ℝ)] using tv_bernoulliReal_real h he p

variable {Γ : Ctx} {a p : Γ.ι → ℕ}

@[poly] theorem poly_num {ω : ∀ i, Fin (p i) → Bool} (h : Poly Γ ω) : Poly Γ fun i => num (ω i) := by
  exact .nat_ofBits (.ofFn_fun h)

theorem swift_flips (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => flips (p i) := Feas.coin hp

@[poly] theorem swift_bits (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => bits (p i) := by poly [swift_flips, bits]

@[poly] theorem swift_unif (ha : Poly Γ a) (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => unif (a i) (p i) := by
  poly [unif]

@[poly] theorem swift_unifMod (ha : Poly Γ a) (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => unifMod (a i) (p i) := by
  poly [unifMod]

@[poly] theorem swift_bern {θ : Γ.ι → ℚ} (hθ : Poly Γ θ) (hp : PolyU Γ p) :
    Brisk Γ (fun _ => ⊤) fun i => bern (θ i) (p i) := by poly [bern]

end Draw

end QL
