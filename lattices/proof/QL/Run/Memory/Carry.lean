/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Memory.Access
public import QL.Run.Long.Paced.Calls
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Cases

/-! # Texts over a data structure: the time of the text whose operations are replaced -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Keeper

variable {Γ : Ctx} {S D D₀ : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (D i)]
  [∀ i, SigBig (D i)] [∀ i, InterfaceCode (D₀ i)] [∀ i, SigBig (D₀ i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ansD : ∀ i, AllowedAnswers (D i)} {ans₀ : ∀ i, AllowedAnswers (D₀ i)}
  {t : ∀ i, Alg (S i ⊞ D i) (β i)} {V : Γ.ι → List BinaryTree} {T : Γ.ι → ℕ}
  {M : Γ.ι → ℕ∞}

private theorem Paced.wider (h : Paced Γ V T M (fun i => (ans i).add (ansD i)) t) :
    Paced Γ V T M (fun i => ((ans i).add (ans₀ i)).add (ansD i)) fun i => (t i).subst (wider _ (D₀ i) _) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  have events i {u : Alg (S i ⊞ D i) (β i)} (h : u.events (.on ((ans i).add (ansD i))) ≤ n i) :
      (u.subst (QL.wider _ (D₀ i) _)).events (.on (((ans i).add (ans₀ i)).add (ansD i))) ≤ n i :=
    (wp_subst_le_on (good_on ..) (fun q _ => sure_wider q) (fun q _ => by cases q <;> exact events_ask ..) 0).trans h
  exact ⟨_, n, big.wider, time, fun i => ⟨(costed i).mimics.subst (fun q _ => sure_wider q) fun _ _ => .refl,
    events i (costed i).events, events i (costed i).rounds⟩⟩

/-! ## The operations are carried out by texts -/

section
variable {h : ∀ i, ∀ q : (D i).Query, Alg (S i ⊞ D₀ i) ((D i).Answer q)} {asked : ∀ i, (D i).Query → Prop}
  (short : ∀ i q, asked i q → SigBig.Small q)
  (small : Small (Γ.query D asked) (fun p => (D p.1).Answer p.2.1) fun p => ansD p.1 p.2.1)
  (sure : ∀ i q, asked i q → (h i q).Sure ((ans i).add (ans₀ i)) (ansD i q))
  (asks : ∀ i q, (t i).Asked ((ans i).add (ansD i)) (.inr q) → asked i q)
include short small sure asks

theorem Paced.carry (ht : Paced Γ V T M (fun i => (ans i).add (ansD i)) t)
    (hh : Brisk (Γ.query D asked) (fun p => (ans p.1).add (ans₀ p.1)) fun p => h p.1 p.2.1)
    (brief : ∀ i q, asked i q → (h i q).Asks ((ans i).add (ans₀ i)) SigBig.Small) :
    Paced Γ V T M (fun i => (ans i).add (ans₀ i)) fun i => (t i).subst (carry (h i)) := by
  have wide := ht.wider (ans₀ := ans₀)
  obtain ⟨n, time, events⟩ := wide.events
  have seen := Ctx.Le.refl.ext.cut (P := asked) (Δ := Γ.query D fun i q =>
    ((t i).subst (QL.wider _ (D₀ i) _)).Asked (((ans i).add (ans₀ i)).add (ansD i)) (.inr q)) .var
    fun p => asks _ _ (asked_wider p.2.2)
  have answered :=
    wide.answer (h := h) (c := n) (fun _ _ => 0) (feas (hh.le seen) fun p => brief _ _ (asks _ _ (asked_wider p.2.2)))
    (fun i q o => short i q (asks i q (asked_wider o))) (small.le seen)
      (fun i q o => sure i q (asks i q (asked_wider o)))
    (fun i => (count_le_events (by rintro (_ | _) <;> simp)).trans (events i)) time
  simp only [answer_wider] at answered
  have sure' i := sure_carry fun q o => sure i q (asks i q o)
  refine answered.mimic_le (fun i => Alike.refl.subst (sure' i) ?_) fun i => ?_
  · rintro (q | q) -
    exacts [.refl, .tick]
  · simp only [Alg.events, wp_subst]
    refine wp_mono_fn ((good_on ..).subst _) le_rfl ?_
    rintro (q | q) - f
    exacts [le_rfl, le_add_self.trans (le_wp_tick (f := fun _ => (h i q).wp _ 1 f))]

end

omit [∀ i, SigBig (S i)] [∀ i, SigBig (D i)] [∀ i, SigBig (D₀ i)] in
/-- The same for texts on short data; the answers to the calls that stay are short. -/
theorem Feas.carry {pace : Pace} {h : ∀ i, ∀ q : (D i).Query, Alg (S i ⊞ D₀ i) ((D i).Answer q)}
    (ht : Feas Γ (fun i => (ans i).add (ansD i)) t)
    (hh : Feas (Γ.query D fun i q => (t i).Asked ((ans i).add (ansD i)) (.inr q)) (fun p => (ans p.1).add (ans₀ p.1))
      fun p => h p.1 p.2.1)
    (small : Small (Γ.query S fun i q => (t i).Asked ((ans i).add (ansD i)) (.inl q)) (fun p => (S p.1).Answer p.2.1)
      fun p => ans p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ansD i)) (.inr q) → (h i q).Sure ((ans i).add (ans₀ i)) (ansD i q))
    (event : ∀ i q, (h i q).Event) : Feas Γ (fun i => (ans i).add (ans₀ i)) fun i => (t i).subst (carry (h i)) := by
  refine ht.subst (.query_add (ans := fun i => (ans i).add (ans₀ i)) (h := fun i => Keeper.carry (h i))
    (.ask ((PolyT.const nil).cons Poly.var) small) hh)
    (fun i => sure_carry (sure i)) ?_
  rintro i (q | q)
  exacts [trivial, event i q]

end QL
