/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Main.ThmC
import QL.P01.MLWE.Rates
public import QL.P01.Dense.Cvp
import QL.Machine.Runs.Halting
import QL.P01.Main.Dictionary
import QL.P01.Decode.Lattice.VJ
import QL.Prob.Pmf.Indep

/-! # The output of the algorithm of Corollary 9.11 is read by a classical function -/

public section

namespace QL

open Alg

variable {α β : Type} [Enc α] [Enc β]
  {x : α}

namespace FiltProblem

variable {ι : Type} {In Out : ι → Type} [∀ i, Enc (In i)] [∀ i, Enc (Out i)]
  {p : FiltProblem In Out} {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

variable (p stop) in
/-- The quantum algorithm of Corollary 9.11, whose output is read by `f`. -/
@[expose] noncomputable def read (i : ι) (f : Out i → Option β) : Alg runSig (Option β) :=
  (p.reported i stop).bind fun o => .pure (o.bind fun y => f y.1)

variable {i : ι} {f : Out i → Option β}

omit [∀ i, Enc (In i)] [∀ i, Enc (Out i)] in
/-- If every output of the algorithm with the oracle is read as a good one, the quantum algorithm has zero error. -/
theorem Asking.noError_read {β : Type} {f : Out i → Option β} (h : p.Asking i) (hs : Certifies stop) {good : β → Prop}
    (sure : (p.text i).Sure filtAns fun y => ∃ z ∈ f y, good z) : NoError (p.read stop i f) good := by
  have reads (y) (out : (p.reported i stop).Out runLaws.ans (some y)) : ∃ z ∈ f y.1, good z :=
    sure _ (h.verified_reported hs _ out y rfl).out
  refine ⟨?_, (prob_bind_pure _).le.trans ((prob_mono ?_).trans (h.prob_reported hs))⟩
  · rintro _ ⟨_ | y, out, rfl⟩ z hz
    · cases hz
    · obtain ⟨_, same, good_z⟩ := reads y out
      exact Option.mem_unique same hz ▸ good_z
  · rintro (_ | y) out failed
    · rfl
    · obtain ⟨_, same, -⟩ := reads y out
      cases failed.symm.trans same

/-- The input `φ j` is computed, the time for it is allowed, and the output is read in polynomial time. -/
theorem Reports.prompt_read (h : p.Reports stop) {Γ : Ctx} {φ : Γ.ι → ι} {β : Γ.ι → Type} [∀ j, Enc (β j)]
    {f : ∀ j, Out (φ j) → Option (β j)} (data : Poly Γ fun j => p.data (φ j))
    (time : PBd Γ fun j => budget (p.n (φ j)) (p.k (φ j)))
    (hf : Poly (Γ.all fun j => Out (φ j)) fun y => f y.1 y.2.1) : Long.Prompt Γ fun j => p.read stop (φ j) (f j) :=
  (h.prompt.le (.of_two data.1 time data.2)).map (by poly)

variable (p stop) in
/-- The program `P` carries out the algorithms of Corollary 9.11 and reads their output by `f`. -/
structure ReadBy {β : ι → Type} [∀ i, Enc (β i)] (f : ∀ i, Out i → Option (β i)) (P : Long.Source) : Prop where
  asking : ∀ i, p.Asking i
  executes : ∃ tier : ℕ → BinaryTree → ℕ, ∀ i κ, ∃ T,
    Long.Runs P κ (enc (p.data i)) (p.read stop i (f i)) T {tier κ (p.key i)}

/-- ONE program computes with zero error what is read from the sure outputs of the algorithms with the oracle. -/
theorem Feasible.exists_readBy [∀ i, Enc.Injective (Out i)] (h : p.Feasible) (hs : Certifies stop) {β : ι → Type}
    [∀ i, Enc (β i)] {f : ∀ i, Out i → Option (β i)}
    (hf : Poly ((budgeted p.n p.k fun i => enc (p.data i)).all Out) fun y => f y.1 y.2.1) :
    ∃ᵈ (P : Long.Source) (C : ℕ × ℕ), p.ReadBy stop f P ∧
      ∀ i κ good, ((p.text i).Sure filtAns fun y => ∃ z ∈ f i y, good z) →
        SolvesWithin P.prog κ (p.data i) (budgetTime C (p.n i) (p.k i) κ) good := by
  have reports := h.reports hs
  obtain ⟨k', rank, between, blind⟩ := h.rank
  let Γ := budgeted p.n p.k fun i => enc (p.data i)
  have data : Poly Γ p.data := polyT_budgeted
  have prompt : Long.Prompt Γ fun i => p.read stop i (f i) :=
    reports.prompt_read (Γ := Γ) (φ := fun i => i) data pbd_budgeted hf
  obtain ⟨P, C, tier, executes⟩ := prompt.performs_self _ (fun i => one_le_two.trans (h.two_le i))
    (h.degree.budgetExp rank) (fun i => budget_le_of_le (between i).1) (fun i => two_pow_budgetExp_le (between i).2)
    (blind.comp fun x => budgetExp x.1 x.2)
  exact ⟨P, C, ⟨reports.asking, tier, fun i κ => ⟨_, executes i κ⟩⟩, fun i κ good sure =>
    (executes i κ).solvesWithin ((reports.asking i).noError_read hs sure) le_rfl⟩

end FiltProblem

end QL
