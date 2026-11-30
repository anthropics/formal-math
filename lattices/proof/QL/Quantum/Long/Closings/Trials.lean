/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Opens
import QL.Machine.Runs.Halting

/-! # The closing for one staged circuit -/

public section

namespace QL.Long

open Crypto
open scoped Function

namespace Opens

variable {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input) {α : Γ.ι → Type}
  [∀ i, Enc (α i)] {S S' : Γ.ι → ℝ} (le : ∀ i, S' i ≤ S i) {N V : Γ.ι → ℕ} {κ : Type} {par : Γ.ι → κ}
  (hN : Gauge Γ (fun i => N i + 1) S (Eq on par)) (hV : Gauge Γ (fun i => V i + 1) S' (Eq on par)) {μ : ∀ i, PMF (α i)}
include o le hN hV

/-- One program runs the circuit `F i` on its input and writes the output `a` as `w i a`, with `k i` words for an
entry. Its plan depends on the numbers that it is told and on the parameters `par i` of the circuit. -/
theorem runsOn {F : ∀ i, InputTrial (α i)} {J : Γ.ι → Stream} {out : ∀ i, List Bool → α i} {τ}
    (feas : Feas Γ (fun _ => runAns) fun i => (J i).run (out i)) (sized : Sized Γ N V fun i => (J i).run (out i))
    (runs : ∀ i, (J i).RunsUnder τ (out i) (F i))
    (tells : Indifferent (Eq on fun i => Set.range (F i).bits) par) (law : ∀ i, ((F i).R (F i).input).HasLaw (μ i))
    (small : Small Γ α fun i => (· ∈ (μ i).support)) {r c k : Γ.ι → ℕ} {w : ∀ i, α i → Matrix (Fin (r i)) (Fin (c i)) ℤ}
    (hk : PolyU Γ k) (pos : ∀ i, 1 ≤ k i) (hr : PolyU Γ r) (hc : PolyU Γ c)
    (hw : Poly (Γ.ext α fun i => (· ∈ (μ i).support)) fun p => w p.1 p.2.1)
    (fit : ∀ i, ∀ a ∈ (μ i).support, Fit (k i) (w i a)) :
    ∃ᵈ (P : Source) (C : ℕ), ∃ plans, ∀ i, WritesOnInput P.prog (ps i) (input i) (k i) plans ((F i).map (w i)) ∧
      ∀ C' ≥ C, Within P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
        (RendersLaw (k := k i) (μ i) (w i)) := by
  have same i : (J i).law.map (out i) = μ i := (runs i).runsOn.hasLaw.unique (law i)
  have output i : ((J i).run (out i)).OutLaw (μ i) := same i ▸ Stream.outLaw_run ..
  let key i := (ps i, Set.range (F i).bits)
  have parameters : Indifferent (Eq on key) par := tells.mono fun _ _ => congrArg Prod.snd
  obtain ⟨P, C, Λ, level, H⟩ := o.within (same := Eq on key) (fun _ _ => congrArg Prod.fst) (hN.apart parameters)
    (hV.apart parameters) le hk pos hr.bd hc.bd
    ((Timed.run feas sized (small.mono fun i _ hy => same i ▸ hy)).map (f := w)
      (hw.extMono fun i => (output i).sure)) fun i _ ⟨a, ha, eq⟩ => eq ▸ fit i a ((output i).sure a ha)
  obtain ⟨plans, planned⟩ := ((level.mk fun _ _ => congrArg Prod.snd).comp fun x => planOf x.1 (τ x.2)).exists_comp
  refine ⟨P, C, plans.curry, fun i => ⟨⟨_, fun x : BitVec (J i).b => w i (out i (bitList x)),
    ((H i).1 _ (sees_planned _)).mono fun l a _ run spells => ⟨a, Behavior.to_loose ?_, spells⟩⟩, fun C' hC =>
    ((H i).2 C' hC).mono le_rfl le_rfl fun _ s good => (s.law ((output i).map _) good).trans (PMF.pr_map ..)⟩⟩
  have ⟨first, l', e, idle, shown⟩ := ((runs i).map (w i)).shown rfl (Stream.shown_run_map run)
  have listed : (planOf · (τ (key i).2)) '' {Λ i} = {plans (key i)} := planned i ▸ Set.image_singleton
  exact ⟨first, l', e, idle, InputTrial.following_mono listed.le shown.1⟩

end Opens

end QL.Long
