/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Relay
public import QL.Run.Party.Texts.Basic
public import QL.Run.Texts.Ask
import QL.Prob.Uniform.Coins

/-! # All coins are tossed at the beginning -/

public section

namespace QL

open Cryptography Process

instance {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} : (Ctx.given x).Metered :=
  .of_sz Poly.given.un_leafCount

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {K : ∀ i, PMF (β i)}

/-- All coins are tossed at the beginning; the records and the output are computed from them. -/
theorem EffI.exists_tape [Γ.Metered] {t : ∀ i, Text silent (β i)} {ex} (h : EffT Γ ex (fun _ => ⊤) t) {L : Γ.ι → ℕ}
    (hL : PolyU Γ L) : ∃ (ρ : Γ.ι → ℕ) (g : ∀ i, List Bool → List BinaryTree × β i), PolyU Γ ρ ∧
      Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) (fun p => g p.1 p.2.1) ∧ ∀ i n, ρ i ≤ n →
        ((Cryptography.coins n).map (g i)).support ⊆ (t i).traced.support ∧
          ((Cryptography.coins n).map (g i)).totalVariation (t i).traced ≤ err (ex i) (L i) := by
  obtain ⟨u, hu, near⟩ := h.prec .refl hL
  obtain ⟨_, hn, fair⟩ := hu.exists_fair
  obtain ⟨m, hm, le⟩ := hn.exists_unary
  refine ⟨m, fun i r => ((upTo ((u i).tape r) []).1, Process.value ((u i).tape r)), hm,
    (hu.le Ctx.Le.refl.ext).poly_traced .var, fun i n hn => ?_⟩
  have taped : traced (.draw (Cryptography.coins n) (u i).tape) =
      (Cryptography.coins n).map fun r => ((upTo ((u i).tape r) []).1, Process.value ((u i).tape r)) :=
    congrArg _ (funext fun r => (certain_tape (u i) r).traced)
  simpa only [taped, zero_add] using (((fair i).near_tape ((le i).trans hn)).trans (near i)).traced

/-- All coins are tossed at the beginning. -/
theorem Eff.exists_tape [Γ.Metered] (h : Eff Γ exact K) :
    ∃ (ρ : Γ.ι → ℕ) (f : ∀ i, List Bool → β i), PolyU Γ ρ ∧
    Poly (Γ.ext (fun _ => List Bool) fun i r => ρ i ≤ r.length) (fun p => f p.1 p.2.1) ∧
      ∀ i n, ρ i ≤ n → K i = (Cryptography.coins n).map (f i) := by
  obtain ⟨ρ, g, hρ, hg, near⟩ := (EffI.lift (S := fun _ => silent ⊞ markSig) h).exists_tape (Poly.un_const 0)
  have law i n (hn : ρ i ≤ n) : K i = (Cryptography.coins n).map fun r => (g i r).2 := by
    rw [← law_lift (K i), ← map_snd_traced, ← PMF.eq_of_tv_le_zero (near i n hn).2, PMF.map_comp]
    rfl
  exact ⟨ρ, fun i r => (g i r).2, hρ, hg.snd.ofAll.resize (h.small.weaken.leafCount_le fun p =>
    law _ _ p.2.2 ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem_support_coins.2 rfl, rfl⟩), law⟩

/-- A text that draws nothing: its records and its value are computed. -/
theorem EffI.poly_records {t : ∀ i, Text silent (β i)} {ex} (h : EffT Γ ex (fun _ => ⊤) t)
    (certain : ∀ i, (t i).Certain) : Poly Γ fun i => (((t i).upTo []).1, (t i).value) := by
  obtain ⟨u, hu, near⟩ := h.prec .refl (Poly.un_const 0)
  obtain ⟨_, -, fair⟩ := hu.exists_fair
  refine (hu.poly_traced (r := fun _ => []) .nil).congr fun i => ?_
  have mem : ((upTo ((u i).tape []) []).1, Process.value ((u i).tape [])) ∈ (t i).traced.support :=
    (near i).traced.1 ((fair i).mem_traced_tape [])
  rwa [(certain i).traced, PMF.mem_support_pure_iff] at mem

end QL
