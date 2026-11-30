/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Scope

/-! # The weight of a trace

A path weighs the sum of the weights of its effects: oracle prices for time, indicators for call counts. -/

namespace Crypto

open ITree

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {α σ : Type}

/-- Calls weigh `c` of their name, everything else nothing. -/
@[expose] public def Eff.count (c : Prices Ω Ξ) : Eff Ω Ξ → ℕ
  | .call o => c (.inl o)
  | .qcall o => c (.inr o)
  | _ => 0

/-- As `count`, and an ill-formed coherent call weighs what a well-formed one does. -/
@[expose] public def Eff.charge (c : Prices Ω Ξ) : Eff Ω Ξ → ℕ
  | .call o => c (.inl o)
  | .qcall o | .idle o => c (.inr o)
  | _ => 0

/-- Operations on qubits weigh nothing. -/
public abbrev Eff.OnNames (p : Eff Ω Ξ → ℕ) : Prop := ∀ e, e.OnQubits → p e = 0

public theorem Eff.onNames_count (c : Prices Ω Ξ) : OnNames (count c) :=
  fun e h => by cases e <;> first | rfl | cases h

public theorem Eff.onNames_charge (c : Prices Ω Ξ) : OnNames (charge c) :=
  fun e h => by cases e <;> first | rfl | cases h

public theorem Eff.count_le_charge (c : Prices Ω Ξ) (e : Eff Ω Ξ) : count c e ≤ charge c e := by
  cases e <;> simp [count, charge]

/-- The price of each name. -/
@[expose] public def Arity.prices (ar : Arity Ω Ξ) : Prices Ω Ξ := Sum.elim ar.price ar.qprice

/-- The prices of the names of `Θ` when those of `Θ'` are `p`. -/
public abbrev QSig.Hom.prices {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') (p : Prices Ω' Ξ') : Prices Ω Ξ :=
  p ∘ Sum.map φ.call φ.qcall

namespace Comp

/-- The sum of the weights of the effects. -/
@[expose] public def Trace.weight (p : Eff Ω Ξ → ℕ) (es : Trace Θ) : ℕ := (es.map fun e => p e.name).sum

/-- The names called, in order. -/
@[expose] public def Trace.calls (es : Trace Θ) : List (Ω ⊕ Ξ) :=
  es.filterMap fun e => match e.name with | .call o => some (.inl o) | .qcall o => some (.inr o) | _ => none

/-- How many times each name is called. -/
@[expose] public def Trace.counts [DecidableEq Ω] [DecidableEq Ξ] (es : Trace Θ) : Prog.Counts (Ω ⊕ Ξ) :=
  fun x => (Trace.calls es).countP (· = x)

namespace Trace
variable {p p' : Eff Ω Ξ → ℕ}

@[simp] public theorem weight_nil : weight p ([] : Trace Θ) = 0 := rfl

@[simp] public theorem weight_cons (e : Event Θ.effects) (es : Trace Θ) :
    weight p (e :: es) = p e.name + weight p es := rfl

@[simp] public theorem weight_append (es es' : Trace Θ) : weight p (es ++ es') = weight p es + weight p es' := by
  simp [weight]

@[simp] public theorem weight_rename (ρ : ℕ → ℕ) (es : Trace Θ) : weight p (rename ρ es) = weight p es := by
  simp [weight, rename, Function.comp_def]

public theorem weight_mono (h : ∀ e, p e ≤ p' e) (es : Trace Θ) : weight p es ≤ weight p' es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact Nat.add_le_add (h _) ih

public theorem weight_charge_add (c c' : Prices Ω Ξ) (es : Trace Θ) :
    weight (Eff.charge (c + c')) es = weight (Eff.charge c) es + weight (Eff.charge c') es := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨e, q, r⟩ := e; cases e <;> simp [ih, Eff.charge] <;> omega

@[simp] public theorem calls_append (es es' : Trace Θ) : calls (es ++ es') = calls es ++ calls es' :=
  List.filterMap_append

public theorem weight_count (c : Prices Ω Ξ) (es : Trace Θ) : weight (Eff.count c) es = ((calls es).map c).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨e, q, r⟩ := e
    cases e <;> first | exact congrArg (_ + ·) ih | exact (Nat.zero_add _).trans ih

/-- A weighted sum of the call counts is the weight of the path. -/
public theorem sum_mul_counts [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ] (c : Prices Ω Ξ)
    (es : Trace Θ) : ∑ x, c x * counts es x = weight (Eff.count c) es := by
  rw [weight_count]; unfold counts
  induction calls es with
  | nil => simp
  | cons x l ih => simp [List.countP_cons, Nat.mul_add, Finset.sum_add_distrib, ih, Nat.add_comm, -Fintype.sum_sum_type]

public theorem weight_indicator (N : Ω ⊕ Ξ → Bool) (es : Trace Θ) :
    weight (Eff.count fun c => if N c then 1 else 0) es = (calls es).countP N := by
  rw [weight_count]; induction calls es <;> simp [*, List.countP_cons, Nat.add_comm]

public theorem weight_le_mul {p p' : Eff Ω Ξ → ℕ} {x : ℕ} (h : ∀ e, p e ≤ x * p' e) (es : Trace Θ) :
    weight p es ≤ x * weight p' es := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e _ ih => exact (Nat.add_le_add (h _) ih).trans_eq (Nat.mul_add ..).symm

end Trace

/-- A path under other names is a path with the same charges and the same calls. -/
public theorem exists_path_of_mapNames {Θ' : QSig Ω' Ξ'} {φ : Θ.Hom Θ'} {t : Comp Θ α} {es a}
    (path : (mapNames φ t).Path es a) : ∃ es', t.Path es' a ∧
      (∀ p, Trace.weight (Eff.charge p) es = Trace.weight (Eff.charge (φ.prices p)) es') ∧
      Trace.calls es = (Trace.calls es').map (Sum.map φ.call φ.qcall) := by
  induction t generalizing es with
  | done => cases path; exact ⟨_, .done _, fun _ => rfl, rfl⟩
  | ask e q k ih =>
    cases e <;> cases path
    case abort.ask r _ => exact r.elim
    all_goals
      obtain ⟨_, rest, same, calls⟩ := ih _ ‹_›
      exact ⟨_, .ask _ rest, fun p => congrArg₂ (· + ·) rfl (same p), by first | exact calls | exact congrArg _ calls⟩

@[inherit_doc exists_path_of_mapNames]
public theorem path_of_mapNames {Θ' : QSig Ω' Ξ'} {φ : Θ.Hom Θ'} {t : Comp Θ α} {es a}
    (path : (mapNames φ t).Path es a) :
    ∃ es', t.Path es' a ∧ ∀ p, Trace.weight (Eff.charge p) es = Trace.weight (Eff.charge (φ.prices p)) es' :=
  (exists_path_of_mapNames path).imp fun _ h => ⟨h.1, h.2.1⟩

/-- On every path, ended or not, the calls weigh at most `b` at the weights `c`. -/
public abbrev CallsWithin (t : Comp Θ α) (c : Prices Ω Ξ) (b : ℕ) : Prop := t.Within (fun e _ => Eff.count c e) b

/-- A bound on the weight of every path is a budget. -/
public theorem within_of_all {t : Comp Θ α} {p : Eff Ω Ξ → ℕ} {N : ℕ}
    (h : t.All fun es _ => Trace.weight p es ≤ N) : t.Within (fun e _ => p e) N := by
  induction t generalizing N with
  | done => trivial
  | ask e q k ih =>
    obtain ⟨_, _, path⟩ := h.exists_path
    obtain ⟨r, es, rfl, -⟩ := path_ask.1 path
    exact ⟨(Nat.le_add_right ..).trans (h.path path), fun r => ih r ((h.next r).mono fun _ _ => Nat.le_sub_of_add_le')⟩

/-! ## Bounds on the calls -/

/-- Every path ends, and its calls cost at most `n` at the prices `p`. -/
public abbrev CallsLe (t : Comp Θ α) (p : Prices Ω Ξ) (n : ℕ) : Prop :=
  t.All fun es _ => Trace.weight (Eff.count p) es ≤ n

/-- Taking and returning qubits weighs nothing. -/
public theorem all_withQubits {p : Eff Ω Ξ → ℕ} (hp : Eff.OnNames p) {t : Comp Θ α} {Φ : ℕ → α → Prop}
    (h : t.All fun es => Φ (Trace.weight p es)) (k : ℕ) : (withQubits k t).All fun es => Φ (Trace.weight p es) := by
  unfold withQubits alloc free; split <;> simpa [all_bind, hp .alloc trivial, hp .free trivial] using h

namespace CallsLe

variable {p : Prices Ω Ξ} {m n : ℕ} {t : Comp Θ α}

public theorem mono (h : t.CallsLe p m) (hn : m ≤ n) : t.CallsLe p n := All.mono h fun _ _ h => h.trans hn

public theorem bind {f : α → Comp Θ σ} (h : t.CallsLe p m) (hf : ∀ a, (f a).CallsLe p n) :
    CallsLe (t.bind f) p (m + n) :=
  all_bind.2 <| All.mono h fun _ a h => All.mono (hf a) fun _ _ h' => by rw [Trace.weight_append]; omega

public theorem withQubits (h : t.CallsLe p n) (k : ℕ) : (withQubits k t).CallsLe p n :=
  all_withQubits (Eff.onNames_count p) (Φ := fun m _ => m ≤ n) h k

public theorem mapNames {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') {p : Prices Ω' Ξ'} (h : t.CallsLe (φ.prices p) n) :
    (mapNames φ t).CallsLe p n := by
  refine (all_mapNames.2 h.total).of_path fun es a path => ?_
  obtain ⟨_, path, -, calls⟩ := exists_path_of_mapNames path
  simpa only [Trace.weight_count, calls, List.map_map] using h.path path

end CallsLe

end Comp

end Crypto
