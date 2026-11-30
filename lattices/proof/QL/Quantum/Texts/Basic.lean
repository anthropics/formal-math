/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Next
import QL.Data.Sizes.Total
public import QL.Quantum.Registers.Ctx
import QL.Prob.Distance.Rules

/-! # Situations in which circuits are uniform; laws of rounds -/

public section

namespace QL

theorem QCtx.Ok.all {Q : QCtx} (h : Q.Ok) : (QCtx.of Q.all).Ok :=
  ⟨fun _ hn => have ⟨_, hm, le⟩ := h.exists_le hn; ⟨_, h.poly hm, le⟩, .refl, h.inp, .refl, _, .sz,
    fun _ => Nat.lt_two_pow_self⟩

theorem QCtx.Ok.ofExt {Γ : Ctx} (h : (QCtx.of Γ).Ok) {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    (QCtx.of (Γ.ext α P)).Ok := h.extPar α P

theorem QCtx.Hom.of {Γ Δ : Ctx} {φ : Δ.ι → Γ.ι} (h : Δ.Le Γ φ) : QCtx.Hom (.of Δ) (.of Γ) φ φ := ⟨fun _ => rfl, h, h⟩

theorem QCtx.Ok.metered (Γ : Ctx) [Γ.Metered] (h : PBd Γ fun i => (Γ.inp i).size) : (QCtx.of Γ).Ok :=
  .of Ctx.Metered.sz h

theorem QCtx.Ok.given {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} : (QCtx.of (.given x)).Ok :=
  .metered _ .sz

variable {σ τ : Type}

/-- `n` steps. -/
@[expose] noncomputable def walkLaw (step : σ → PMF σ) (μ : PMF σ) : ℕ → PMF σ
  | 0 => μ
  | n + 1 => (walkLaw step μ n).bind step

theorem walkLaw_bind (step : σ → PMF σ) (μ : PMF τ) (g : τ → PMF σ) (n : ℕ) :
    walkLaw step (μ.bind g) n = μ.bind fun x => walkLaw step (g x) n := by
  induction n <;> simp [walkLaw, *]

theorem walkLaw_succ' (step : σ → PMF σ) (s : σ) (n : ℕ) :
    walkLaw step (.pure s) (n + 1) = (step s).bind fun s' => walkLaw step (.pure s') n := by
  rw [← walkLaw_bind, PMF.bind_pure]
  induction n <;> simp_all [walkLaw]

end QL
