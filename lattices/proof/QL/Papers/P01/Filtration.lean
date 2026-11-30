/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QL.P01.Zero.Trusted.Filtration
import QL.P01.Lemmas.Trusted.Machine.Towers
import QL.P01.Main.NP
import QL.P01.Main.Slopes
import QL.Papers.P01.Sampling
import QL.P01.Witness.Modules

/-! # Paper 1, Theorems 10.1 and A, Corollaries 9.9, 24.8 and 24.9 in their minimal forms -/

public section

namespace QL.P01

open Crypto Euclid ModuleLattices

theorem theorem_10_1_detailed : Theorem_10_1_detailed := fun F _ _ _ X lattice => by
  obtain ⟨Y, s, h⟩ := ModuleLattices.canonicalFiltration F X lattice
  refine ⟨Y, s, h.stable, h.unique, h.isometry, fun a k ζ ⟨_, rank, fixed, power⟩ => ?_, (h.canonical Y s).2 h.stable⟩
  have parts := h.submodules (2 ^ a) k ζ ⟨⟨a, rfl⟩, lattice, rank, SetLike.coe_injective fixed, power⟩
  exact ⟨fun i hi => congrArg SetLike.coe (parts.1 i hi).act_eq, parts.2⟩

theorem theorem_10_1 : Theorem_10_1 := by
  refine ⟨fun F _ _ _ X lattice => ?_, fun Λ Y s canonical => ?_⟩
  · obtain ⟨Y, s, stable, unique, isometry, -, canonical⟩ := theorem_10_1_detailed F X lattice
    exact ⟨Y, s, stable, unique, isometry, canonical⟩
  obtain ⟨ζ, realizes, module⟩ := Λ.exists_realizes
  obtain ⟨Y', s', h⟩ := ModuleLattices.canonicalFiltration _ _ module.isLat
  obtain ⟨rfl, same⟩ := h.unique Y s ((h.canonical Y s).1 canonical)
  have parts := h.submodules _ _ ζ module
  refine ⟨parts.2, fun i hi x => ?_⟩
  rw [same i hi, show rationalPoint Λ.b _ = _ from realizes.zeta x]
  refine ⟨(parts.1 i hi).apply_mem, fun mem => ?_⟩
  obtain ⟨_, hy, image⟩ := Euclid.mem_act.1 ((parts.1 i hi).act_eq.ge mem)
  exact ζ.injective image ▸ hy

section
variable [Part3.Apps]

/-- The outputs of Find on `Λ` with a certificate of the printed length are finitely long. -/
private theorem exists_bound (Λ : ModuleLattice) (l : ℕ) :
    ∃ w, ∀ o : Λ.Output, Λ.find.Out ⊤ o → o.2.length ≤ l → bitSize o < w := by
  refine ⟨2 * (leafCount ((filtrationOf Λ.query.q.G).map basisRows) + (l * 2 + 1)), ?_⟩
  rintro _ ⟨r, out, rfl⟩ short
  have chain := (Λ.valid.find_sure Λ.one_le_k _ r out).1
  have string : leafCount r.2 ≤ l * 2 + 1 :=
    (leafCount_le_mul (k := 2) fun b _ => by cases b <;> decide).trans (by gcongr; exact short)
  have whole : bitSize (Λ.plain r) + 1 = 2 * (leafCount (r.1.map basisRows) + leafCount r.2) := length_bitsOf _
  rw [chain] at whole
  omega

theorem isVerifierOfTheoremA {V C₀ F C} (h : TheoremA V C₀ F C) : IsVerifierOfTheoremA V C₀ := by
  refine ⟨h.verifier.time, h.verifier.only, F, fun cs => ⟨C cs, fun Λ β hβ => ?_⟩⟩
  have run := h.finder cs Λ β hβ
  obtain ⟨w, short⟩ := exists_bound Λ ((2 * Λ.k * Λ.n) ^ (C₀ * Λ.k ^ 2) * bitSize Λ.data ^ C₀)
  exact composes_of_solves ((Part3.Samples.solves { run with outputs := run.outputs.and fun _ => id }
    fun o good => short o good.2 good.1.2.1).imp fun _ ⟨good, r, _, written⟩ =>
      good.imp_left (.intro (written ▸ Λ.isHNF_plain r)))

theorem theorem_A_of {V C₀ F C} (h : TheoremA V C₀ F C) : Theorem_A :=
  have ⟨time, only, find, finds⟩ := isVerifierOfTheoremA h
  ⟨find, V, C₀, ⟨time, only⟩, fun cs => (finds cs).imp fun _ h Λ => (h Λ _ le_rfl).alone⟩

theorem corollary_9_9_detailed_of {V C₀ F C P C'} (h : TheoremA V C₀ F C) (quantum : Filtration P V C') :
    Corollary_9_9_detailed :=
  ⟨V, C₀, isVerifierOfTheoremA h, P, C', quantum⟩

theorem corollary_24_8_detailed_of {V C₀ F C} (h : TheoremA V C₀ F C) : Corollary_24_8_detailed :=
  ⟨V, C₀, isVerifierOfTheoremA h, h.verifier.certificate⟩

end

theorem corollary_24_8_of (detailed : Corollary_24_8_detailed) : Corollary_24_8 :=
  have ⟨verify, C, ⟨time, only, find, finds⟩, certificates⟩ := detailed
  ⟨find, verify, C, ⟨⟨time, only⟩, fun cs => (finds cs).imp fun _ h Λ => (h Λ _ le_rfl).alone⟩, certificates⟩

theorem corollary_24_9 : Corollary_24_9 := fun k₀ => by
  obtain ⟨_, _, _, semistable⟩ := exists_semistables k₀
  obtain ⟨_, _, _, triples⟩ := exists_triples k₀
  simp only [Promise.language, Prod.exists, and_assoc]
  exact ⟨semistable.inBoth.1.inNP, semistable.inBoth.2.inNP, triples.inBoth.1.inNP, triples.inBoth.2.inNP⟩

/-! ## The statements are not empty -/

/-- Every module lattice has a canonical filtration that can be written, and the empty chain is not one. -/
theorem exists_isFiltrationOf (Λ : ModuleLattice) : (∃ Y, IsFiltrationOf Λ Y) ∧ ¬IsFiltrationOf Λ [] :=
  ⟨(Consistency.hasFiltration_unique Λ).1, fun h => h.1 rfl⟩

end QL.P01
