/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Test.Planted
public import QL.Close.Party.Next
public import QL.Analysis.Negligible.Basic
public import QL.Data.Sizes.Parameter
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Prob.Uniform.Coins
import QL.Prob.Distance.Rules

/-! # The judgment `Eff` and the trusted notion `PPT` -/

public section

namespace QL

open Cryptography Process Machine

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
  {P : ∀ i, β i → Prop}

/-- To be given `x i` and then to learn an object with `P` is to be given both. -/
theorem Ctx.ext_le_given :
    ((Ctx.given x).ext β P).Le (.given (ι := Σ i, {y // P i y}) fun p => (x p.1, p.2.1)) fun p => p :=
  Poly.le_given (.mk Poly.given.weaken .var)

end

/-! ## Random tapes -/

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {K : ∀ i, PMF (β i)}

theorem Eff.exists_ppt (h : Eff (.given x) exact K) :
    ∃ᵈ (s : Source) (C : ℕ) (c : ℕ), PPTBy s.plain C c x K := by
  obtain ⟨_, f, hρ, hf, law⟩ := h.exists_tape
  obtain ⟨c, enough⟩ := hρ.bd.exists_polyIn
  have input := Poly.given (ι := Σ i, {r : List Bool // r.length = polyIn c (x i)}) (x := fun p => (x p.1, p.2.1))
  obtain ⟨s, C, runs⟩ := (hf.feed input.fst.le_given input.snd fun p => (enough p.1).trans p.2.2.ge).exists_fp
  exact ⟨s, C, c, f, runs C le_rfl, fun i => law i _ (enough i)⟩

theorem Eff.ppt (h : Eff (.given x) exact K) : PPT x K :=
  have ⟨_, _, _, h⟩ := h.exists_ppt
  ⟨_, _, _, h⟩

theorem Cryptography.PPTBy.eff {V C c} [ProgramTable.Tabled nofun V] (h : PPTBy V C c x K) {ex} :
    Eff (.given x) ex K := by
  obtain ⟨f, hf, law⟩ := h
  let Δ := (Ctx.given x).ext (fun _ => List Bool) fun i r => r ∈ (Cryptography.coins (polyIn c (x i))).support
  have tape : Δ.Le (.given (ι := Σ i, {r : List Bool // r.length = polyIn c (x i)}) fun p => (x p.1, p.2.1))
      fun p => ⟨p.1, p.2.1, length_of_mem_coins p.2.2⟩ := Poly.le_given (.mk Poly.given.weaken .var)
  exact (Eff.map (f := f) (.coins (polyU_polyIn .given c)) (hf.poly.le tape)).congr fun i => (law i).symm

theorem Cryptography.PPT.eff (h : PPT x K) {ex} : Eff (.given x) ex K :=
  have ⟨_, _, _, h⟩ := h
  h.eff

end

end QL
