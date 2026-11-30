/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Pairs
import QL.Papers.P01.Classes
import QL.P01.Adjoint.Chains.Series

/-! # Paper 1, Proposition 35.3 in its plain form -/

public section

namespace QL.P01

theorem proposition_35_3 : Proposition_35_3 := fun _ _ _ _ Ω pair => by
  replace pair := isPair_iff.1 pair
  obtain ⟨⟨pos, le⟩, multiples, -⟩ := pair.faithful (Ω := Ω) (κ := 2) le_rfl
  rw [operatorRing_eq]
  refine ⟨⟨pos, le.trans_eq (by simp), multiples⟩, fun _ _ chain => ?_, fun _ _ le two mul one pow => ?_,
    fun single => ?_⟩
  · obtain ⟨O, same, finite, two, onto, -⟩ :=
      (Pair.groupOfChain (κ := 2) pair le_rfl (isAdmissibleChain_iff.1 chain)).embedding
    rw [isometryGroup_eq, ← same]
    exact ⟨⟨O, rfl, finite, two⟩, onto⟩
  · simpa using Pair.IsNil.pow_card_succ_le pair ⟨le, two, mul, one, pow⟩
  · rw [isometryGroup_eq]
    exact Pair.boolean_BBE pair single

open Pair Matrix Pointwise

/-- The automorphism that `1 + X` induces is the element `Gam.of X`. -/
private theorem carries_iff {r κ : ℕ} {G : Square r ℚ} {N L : Sublattice r} {Ω 𝔮 X} (h : Setup G L N Ω 𝔮 κ)
    (hX : X ∈ 𝔮) {γ : Cls L ((2 : ℤ) ^ κ • N) ≃ₗ[ℤ] _} :
    Carries (1 + X) (γ.toLinearMap ∘ₗ quot L _) (quot L _) ↔ γ = Gam.toAut L _ 𝔮 (Gam.of L _ 𝔮 X) := by
  have acts (y y' : L) (e : y'.1 = (1 + X) *ᵥ y.1) : Gam.toAut L _ 𝔮 (Gam.of L _ 𝔮 X) (quot L _ y) = quot L _ y' :=
    h.of_smul_mk hX y y' (by rw [e, add_mulVec, one_mulVec])
  refine ⟨fun carries => LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)),
    fun e y y' same => e ▸ (acts y y' same).symm⟩
  have moved : (⟨y + X *ᵥ y, L.add_mem y.2 (h.mem_L hX y y.2)⟩ : L).1 = (1 + X) *ᵥ y.1 := by
    rw [add_mulVec, one_mulVec]
  exact (carries y _ moved).symm.trans (acts y _ moved).symm

/-- The isomorphism of (b), on elements. -/
private theorem layer {r κ j₀ j : ℕ} {G : Square r ℚ} {N L : Sublattice r} {Ω 𝔮 X X'} (pair : Pair.IsPair G N L)
    (two : 2 ≤ κ) (chain : IsChain (rr L N Ω) 𝔮 j₀) (hj : j < j₀ + κ - 1) (hX : X ∈ extChain (rr L N Ω) 𝔮 j₀ j)
    (hX' : X' ∈ extChain (rr L N Ω) 𝔮 j₀ j) :
    let one := Gam.of L ((2 : ℤ) ^ κ • N) (𝔮 0)
    ((one X)⁻¹ * one X' ∈ chainLayer L N Ω κ 𝔮 j₀ (j + 1) ↔ X - X' ∈ extChain (rr L N Ω) 𝔮 j₀ (j + 1)) ∧
      (one (X + X'))⁻¹ * (one X * one X') ∈ chainLayer L N Ω κ 𝔮 j₀ (j + 1) := by
  intro one
  obtain ⟨-, -, members, normal, -, -, -, layers, -⟩ := chain.series pair two
  obtain ⟨e, value⟩ := layers j hj
  have := normal (j + 1)
  let member {Y} (hY : Y ∈ extChain (rr L N Ω) 𝔮 j₀ j) : chainLayer L N Ω κ 𝔮 j₀ j :=
    ⟨one Y, (members j _).2 ⟨Y, hY, (chain.setup pair two).val_of (chain.extChain_le j hY)⟩⟩
  have image {Y} (hY : Y ∈ extChain (rr L N Ω) 𝔮 j₀ j) := value ⟨Y, hY⟩ (member hY) rfl
  have same (a b : chainLayer L N Ω κ 𝔮 j₀ j) := QuotientGroup.eq (a := a) (b := b)
    (s := (chainLayer L N Ω κ 𝔮 j₀ (j + 1)).subgroupOf _)
  refine ⟨(same (member hX) (member hX')).symm.trans ?_,
    (same (member (add_mem hX hX')) (member hX * member hX')).1 ?_⟩
  · exact (Eq.congr (image hX) (image hX')).symm.trans (e.injective.eq_iff.trans (Submodule.Quotient.eq _))
  · exact (image (add_mem hX hX')).symm.trans ((map_mul e (.ofAdd (Submodule.Quotient.mk ⟨X, hX⟩))
      (.ofAdd (Submodule.Quotient.mk ⟨X', hX'⟩))).trans (congrArg₂ (· * ·) (image hX) (image hX')))

theorem proposition_35_3_automorphisms : Proposition_35_3_automorphisms := by
  intro r G N L Ω 𝔮 j₀ κ
  rw [operatorRing_eq]
  intro pair chain two 𝔯 M ψ Induces term
  replace pair := isPair_iff.1 pair
  replace chain := isAdmissibleChain_iff.1 chain
  have h := chain.setup pair two
  obtain ⟨-, -, maps, faithful⟩ := pair.faithful (Ω := Ω) two
  obtain ⟨finite, group, members, normal, top, bottom, double, -, central⟩ := chain.series pair two
  have zero {X} (hX : X ∈ nn L N) : X ∈ homs L M ↔ induce L M X = 0 :=
    (induce_eq_zero (nn_mono le_rfl pair.le hX) (maps X hX).1).symm
  have inj : Function.Injective (Gam.toAut L M (𝔮 0)) := Gam.toAut_injective
  have le j : term j ≤ 𝔮 0 := chain.extChain_le j
  have of_mem {j X} (hX : X ∈ term j) : Gam.of L M (𝔮 0) X ∈ chainLayer L N Ω κ 𝔮 j₀ j :=
    (members j _).2 ⟨X, hX, h.val_of (le j hX)⟩
  let Γ j := (chainLayer L N Ω κ 𝔮 j₀ j).map (Gam.toAut L M (𝔮 0))
  have mem {j g} : Gam.toAut L M (𝔮 0) g ∈ Γ j ↔ g ∈ chainLayer L N Ω κ 𝔮 j₀ j := Subgroup.mem_map_iff_mem inj
  have whole g : Gam.toAut L M (𝔮 0) g ∈ Γ 0 := mem.2 (top ▸ trivial)
  let onto := (⊤ : Subgroup _).equivMapOfInjective _ inj
  have range : Γ 0 = (⊤ : Subgroup _).map (Gam.toAut L M (𝔮 0)) := congrArg (Subgroup.map _) top
  refine ⟨fun X hX => ⟨(maps X hX).1, (zero hX).trans (maps X hX).2⟩, fun X hX => (zero hX.1).trans (faithful X hX),
    Γ, fun X hX => ⟨_, (carries_iff h hX).2 rfl⟩, fun j γ => ⟨?_, ?_⟩, range ▸ .of_equiv _ onto.toEquiv,
    range ▸ (group.to_subgroup ⊤).of_equiv onto, fun j => ⟨Subgroup.map_mono (top ▸ le_top), ⟨?_⟩⟩,
    (congrArg _ bottom).trans (Subgroup.map_bot _), fun j hj => ⟨chain.extChain_anti j.le_succ, double j, ?_⟩, ?_,
    _, (Gam.toAut L M (𝔮 0)).comp h.barHom, isometryGroup_eq.symm, inj.comp h.embedding.2.1.1,
    fun g => ⟨whole _, h.induces_barHom g⟩, fun ν s sStar hν hs hStar data γ hγ => ?_⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨X, hX, e⟩ := (members j g).1 hg
    exact ⟨X, hX, (carries_iff h (le j hX)).2
      (congrArg _ (Subtype.ext (Units.ext (e.trans (h.val_of (le j hX)).symm))))⟩
  · rintro ⟨X, hX, carries⟩
    exact (carries_iff h (le j hX)).1 carries ▸ mem.2 (of_mem hX)
  · rintro ⟨_, -⟩ ⟨a, ha, rfl⟩ ⟨_, g, -, rfl⟩
    exact ⟨g * a * g⁻¹, (normal j).conj_mem a ha g, by simp⟩
  · intro X hX X' hX' γ γ' carries carries'
    obtain ⟨apart, adds⟩ := layer pair two chain hj hX hX'
    obtain rfl := (carries_iff h (le j hX)).1 carries
    obtain rfl := (carries_iff h (le j hX')).1 carries'
    refine ⟨by rw [← map_inv, ← map_mul]; exact mem.trans apart, fun γ'' carries'' => ?_⟩
    obtain rfl := (carries_iff h (le j (add_mem hX hX'))).1 carries''
    rw [← map_inv, ← map_mul, ← map_mul]
    exact mem.2 adds
  · rintro zero j _ ⟨g, -, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨_, central zero j g a ha, by simp⟩
  · obtain ⟨g, -, rfl⟩ := hγ
    have := h.isLevel.1.finite
    obtain ⟨-, -, -, -, H, inH, hides⟩ := theorem_33_7 r ν s sStar _ G G Ω Ω L L ψ ψ hν hs hStar data data rfl
    have same : Gam.toAut L M (𝔮 0) g ∈ H ↔ Gam.toAut L M (𝔮 0) g ∈ ((Gam.toAut L M (𝔮 0)).comp h.barHom).range := by
      rw [← MonoidHom.map_range, Subgroup.mem_map_iff_mem inj, ← h.comap_induced, inH]
      exact exists_congr fun _ => ⟨fun h => ⟨⟨⟨h.1.1, h.1.2⟩, h.2.1⟩, h.2.2⟩,
        fun h => ⟨⟨h.1.1.form, h.1.1.onto⟩, h.1.2, h.2⟩⟩
    classical
    exact (hides _).trans (if_congr same rfl rfl)

end QL.P01
