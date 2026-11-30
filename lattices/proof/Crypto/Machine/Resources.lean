/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Certificates
public import CryptoDefs.Problem
import Crypto.Machine.Paths
import Crypto.Machine.Runs

/-! # Bounds on resources: consequence, and what a time bound gives -/

namespace Crypto

/-- The steps and the price of a call. -/
@[expose] public def Arity.askCost {Ω Ξ : Type} (ar : Arity Ω Ξ) : Prices Ω Ξ :=
  Sum.elim (callCost ar) (callCost ar.sub)

@[simp] public theorem Arity.askCost_inl {Ω Ξ : Type} (ar : Arity Ω Ξ) (o : Ω) : ar.askCost (.inl o) = callCost ar o :=
  rfl
@[simp] public theorem Arity.askCost_inr {Ω Ξ : Type} (ar : Arity Ω Ξ) (ξ : Ξ) :
    ar.askCost (.inr ξ) = callCost ar.sub ξ :=
  rfl

public theorem Arity.askCost_eq {Ω Ξ : Type} (ar : Arity Ω Ξ) (o : Ω ⊕ Ξ) :
    ar.askCost o = ar.qsig.callSteps o + ar.prices o := by
  cases o <;> rfl

public theorem Arity.askCost_pos {Ω Ξ : Type} (ar : Arity Ω Ξ) (q : Ω ⊕ Ξ) : 0 < ar.askCost q := by
  cases q <;> simp only [askCost_inl, askCost_inr, callCost] <;> omega

namespace Prog

open ITree Crypto.Comp

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {P : Prog Ω Ξ} {ps : List ℕ} {w T : ℕ}
  {Inp : List Word → Prop}

/-! ## Consequence -/

public theorem OnRuns.imp {fuel : ℕ} {Φ Ψ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : P.OnRuns ar ps w fuel Φ Inp)
    (h : ∀ r, Φ r → Ψ r) : P.OnRuns ar ps w fuel Ψ Inp :=
  fun O R input hi r hr => h _ (hΦ O R input hi r hr)

/-- What holds on a set of inputs holds on a smaller one. -/
public theorem OnRuns.on {fuel : ℕ} {Φ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : P.OnRuns ar ps w fuel Φ Inp)
    {Inp' : List Word → Prop} (h : ∀ l, Inp' l → Inp l) : P.OnRuns ar ps w fuel Φ Inp' :=
  fun O R input hi => hΦ O R input (h input hi)

public theorem AtHalt.imp {Φ Ψ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : P.AtHalt ar ps w Φ Inp) (h : ∀ r, Φ r → Ψ r) :
    P.AtHalt ar ps w Ψ Inp :=
  fun fuel => (hΦ fuel).imp fun r hr hh => h r (hr hh)

@[inherit_doc OnRuns.on]
public theorem Within.on (hT : P.Within ar ps w T Inp) {Inp' : List Word → Prop}
    (h : ∀ l, Inp' l → Inp l := by exact fun _ _ => trivial) : P.Within ar ps w T Inp' :=
  OnRuns.on hT h

@[inherit_doc OnRuns.on]
public theorem SpaceWithin.on {S : ℕ} (hS : P.SpaceWithin ar ps w S Inp) {Inp' : List Word → Prop}
    (h : ∀ l, Inp' l → Inp l := by exact fun _ _ => trivial) : P.SpaceWithin ar ps w S Inp' :=
  fun fuel => (hS fuel).on h

variable (ar P ps w) in
/-- The call counts of every halted run satisfy `Feas`. -/
@[expose] public def AsksIn (Feas : Counts (Ω ⊕ Ξ) → Prop) (Inp : List Word → Prop := fun _ => True) : Prop :=
  P.AtHalt ar ps w (fun r => Feas r.calls) Inp

public theorem depthWithin_top : P.DepthWithin ar ps w ⊤ Inp := fun _ _ _ _ _ _ _ _ => le_top

/-! ## What a time bound gives -/

public theorem Within.mono {T' : ℕ} (h : P.Within ar ps w T Inp) (hT : T ≤ T') : P.Within ar ps w T' Inp :=
  within_iff.2 fun l hl => tree_eq_of_total (within_iff.1 h l hl).total hT ▸
    (within_iff.1 h l hl).mono fun _ _ h => h.trans hT

/-- On a path the calls, each at its cost, are paid by the steps and the prices. -/
public theorem askCost_le [Fintype Ω] [Fintype Ξ] {pc C f es l} (p : (P.tree ar.qsig w pc C f).Path es l) :
    ∑ o, ar.askCost o * Trace.counts es o ≤ l.2.steps + Trace.weight (Eff.charge ar.prices) es := by
  rw [Trace.sum_mul_counts, funext ar.askCost_eq]
  exact (Trace.weight_mono (Eff.count_le_charge _) es).trans
    ((Trace.weight_charge_add ..).trans_le (Nat.add_le_add_right (weight_callSteps_le p) _))

/-- A time bound pays for the calls. -/
public theorem Within.asksCost [Fintype Ω] [Fintype Ξ] (h : P.Within ar ps w T Inp) :
    P.AsksIn ar ps w (fun c => ∑ q, c q * ar.askCost q ≤ T) Inp :=
  atHalt_of_runs (Φ := fun c _ => ∑ q, c q * ar.askCost q ≤ T) (fun l hl => runs_tree (within_iff.1 h l hl).total)
    fun l hl es _ p => by
      have := askCost_le p
      have := (within_iff.1 h l hl).path p
      simp only [Nat.mul_comm _ (ar.askCost _)]
      omega

public theorem Within.asksSum [Fintype Ω] [Fintype Ξ] (h : P.Within ar ps w T Inp) (F : ℕ) :
    P.OnRuns ar ps w F (fun r => r.halted = true → ∑ q, r.calls q ≤ T) Inp :=
  (h.asksCost F).imp fun _ h hh =>
    (Finset.sum_le_sum fun o _ => Nat.le_mul_of_pos_right _ (ar.askCost_pos o)).trans (h hh)

end Prog

/-! ## Resource bounds -/

section
variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ]

/-- The price 1 for the names that are counted, classical or coherent, and 0 for the others. -/
@[expose] public def Arity.counting (ar : Arity Ω Ξ) (counted : Ω → Bool) : Prices Ω Ξ :=
  fun o => if counted (o.elim id ar.emb) then 1 else 0

/-- The counted calls on a path are its weight at the counting prices. -/
public theorem Arity.sum_counts (ar : Arity Ω Ξ) (counted : Ω → Bool) (es : Comp.Trace ar.qsig) :
    ∑ o with counted (o.elim id ar.emb), es.counts o = es.weight (Eff.count (ar.counting counted)) := by
  simp [← Comp.Trace.sum_mul_counts, counting, Finset.sum_filter]

end

namespace Prog

variable {Ω Ξ : Type} {ar : Arity Ω Ξ} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ]
  {P : Prog Ω Ξ} {ps : List ℕ} {T w Q : ℕ} {D : ℕ∞} {c : Ω → Bool}

/-- At most `Q` calls of counted names in a halted run. -/
@[expose] public def Counted (P : Prog Ω Ξ) (ar : Arity Ω Ξ) (ps : List ℕ) (w Q : ℕ)
    (counted : Ω → Bool := fun _ => true) : Prop :=
  P.AtHalt ar ps w fun r => ∑ o with counted (o.elim id ar.emb), r.calls o ≤ Q

omit [Fintype Ω] [Fintype Ξ] in
theorem atHalt_true {Φ : Outcome Ω Ξ Unit 0 → Prop} (h : ∀ r, Φ r) : P.AtHalt ar ps w Φ :=
  fun _ _ _ _ _ _ _ _ => h _

section
variable {B : Resources} (h : P.Uses ar ps B c)
include h

public theorem Uses.time : P.Within ar ps 0 B.time :=
  fun O R l _ _ hr => ⟨(h.halts O R l _ hr).1, (h.halts O R l _ hr).2.1⟩

theorem Uses.atHalt : P.AtHalt ar ps 0 fun r => r.space ≤ B.space ∧ r.depth ≤ B.depth ∧
    (∑ o with c (o.elim id ar.emb), r.calls o : ℕ) ≤ B.queries :=
  atHalt_of_onRuns (fun _ _ => id) fun O R l _ _ hr => ⟨(h.halts O R l _ hr).1, (h.halts O R l _ hr).2.2⟩

public theorem Uses.space : P.AtHalt ar ps 0 fun r => r.space ≤ B.space := h.atHalt.imp fun _ e => e.1

public theorem Uses.depth : P.DepthWithin ar ps 0 B.depth := h.atHalt.imp fun _ e => e.2.1

public theorem Uses.queries :
    P.AtHalt ar ps 0 fun r => (∑ o with c (o.elim id ar.emb), r.calls o : ℕ) ≤ B.queries :=
  h.atHalt.imp fun _ e => e.2.2

end

public theorem Uses.intro {B : Resources} (time : P.Within ar ps 0 B.time)
    (qubits : P.QubitsWithin ar ps B.qubits) (space : P.AtHalt ar ps 0 fun r => r.space ≤ B.space)
    (queries : P.AtHalt ar ps 0 fun r => (∑ o with c (o.elim id ar.emb), r.calls o : ℕ) ≤ B.queries)
    (depth : P.DepthWithin ar ps 0 B.depth) : P.Uses ar ps B c :=
  ⟨qubits, fun O R l r hr => have ht := time O R l trivial r hr
    ⟨ht.1, ht.2, space _ O R l trivial r hr ht.1, depth _ O R l trivial r hr ht.1, queries _ O R l trivial r hr ht.1⟩⟩

public theorem uses_depth_iff : P.Uses ar ps { time := T, depth := D } c ↔
    P.Within ar ps 0 T ∧ P.DepthWithin ar ps 0 D :=
  ⟨fun h => ⟨h.time, h.depth⟩, fun h => .intro h.1 (fun _ _ _ _ _ _ => le_top) (atHalt_true fun _ => le_top)
    (atHalt_true fun _ => le_top) h.2⟩

public theorem uses_time_iff : P.Uses ar ps { time := T } c ↔ P.Within ar ps 0 T :=
  uses_depth_iff.trans (and_iff_left depthWithin_top)

public theorem uses_space_iff {S : ℕ} : P.Uses ar ps { time := T, space := S } c ↔
    P.Within ar ps 0 T ∧ P.SpaceWithin ar ps 0 S :=
  ⟨fun h => ⟨h.time, h.atHalt.imp fun _ e => Nat.cast_le.1 e.1⟩, fun h => .intro h.1 (fun _ _ _ _ _ _ => le_top)
    (AtHalt.imp h.2 fun _ => Nat.cast_le.2) (atHalt_true fun _ => le_top) depthWithin_top⟩

public theorem uses_queries_iff : P.Uses ar ps { time := T, queries := Q, depth := D } c ↔
    P.Within ar ps 0 T ∧ P.Counted ar ps 0 Q c ∧ P.DepthWithin ar ps 0 D :=
  ⟨fun h => ⟨h.time, h.queries.imp fun _ => Nat.cast_le.1, h.depth⟩, fun h =>
    .intro h.1 (fun _ _ _ _ _ _ => le_top) (atHalt_true fun _ => le_top) (AtHalt.imp h.2.1 fun _ => Nat.cast_le.2)
      h.2.2⟩

end Prog

end Crypto
