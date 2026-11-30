/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Scope

/-! # The coherent depth of a path -/

namespace Crypto

open ITree Crypto.Comp Prog

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The events on qubits along a path from `top` qubits; a coherent call of `o` has depth `d o`. -/
@[expose] public def Comp.Trace.qevents (d : Ξ → ℕ) : (top : ℕ) → Trace Θ → List Prog.QEvent
  | _, [] => []
  | top, ⟨.qcall o, q, _⟩ :: es => .act (d o) (List.ofFn q) :: qevents d top es
  | top, ⟨.gate _, q, _⟩ :: es => .act 1 (List.ofFn q) :: qevents d top es
  | top, ⟨.measure, q, _⟩ :: es => .read q :: qevents d top es
  | top, ⟨.alloc, n, _⟩ :: es => qevents d (top + n) es
  | top, ⟨.free, n, _⟩ :: es => .gone (top - n) :: qevents d (top - n) es
  | top, _ :: es => qevents d top es

/-- The coherent depth of a path of a computation on `w` qubits. -/
@[expose] public def Comp.Trace.depth (d : Ξ → ℕ) (w : ℕ) (es : Trace Θ) : ℕ∞ :=
  Prog.cohDepth (qevents d w es) [] []

/-! ## Bounds -/

section
variable {es : Trace Θ} {d : Ξ → ℕ} {D top : ℕ}

/-- An act lays `d` layers on qubits that lie at most `M` deep. -/
theorem cohDepth_act_le {evs qs live sealed} {d M : ℕ} {N : ℕ∞} (deep : ∀ p ∈ live, p.2 ≤ M) (here : ↑(M + d) ≤ N)
    (rest : ∀ live : List (ℕ × ℕ), (∀ p ∈ live, p.2 ≤ M + d) → cohDepth evs live sealed = ⊤ ∨
      cohDepth evs live sealed ≤ N) :
    cohDepth (.act d qs :: evs) live sealed = ⊤ ∨ cohDepth (.act d qs :: evs) live sealed ≤ N := by
  have below : ((live.filter (·.1 ∈ qs)).map (·.2)).foldr max 0 ≤ M :=
    List.max_le_of_forall_le _ _ (by grind)
  rw [cohDepth]
  split
  · exact .inl rfl
  · refine (rest _ (by grind)).imp (fun infinite => ?_) (max_le ?_)
    · exact top_unique (infinite.ge.trans (le_max_right ..))
    · exact le_trans (Nat.cast_le.2 (by omega)) here

/-- From live qubits at most `M` deep, each effect adds at most `D` layers, unless the depth is infinite. -/
theorem cohDepth_le (gate : 1 ≤ D) (oracle : ∀ o, d o ≤ D) {live sealed M} (deep : ∀ p ∈ live, p.2 ≤ M) :
    cohDepth (es.qevents d top) live sealed = ⊤ ∨
      cohDepth (es.qevents d top) live sealed ≤ (M + es.length * D : ℕ) := by
  induction es generalizing top live sealed M with
  | nil => exact .inr zero_le
  | cons e es ih =>
    have room {k} (hk : k ≤ D) : ((M + k + es.length * D : ℕ) : ℕ∞) ≤ (M + (es.length + 1) * D : ℕ) :=
      Nat.cast_le.2 (by rw [Nat.succ_mul]; omega)
    have here {k} (hk : k ≤ D) := (Nat.cast_le.2 (Nat.le_add_right ..)).trans (room hk)
    have later {top sealed k} {live : List (ℕ × ℕ)} (hk : k ≤ D) (deep : ∀ p ∈ live, p.2 ≤ M + k) :=
      (ih (top := top) (sealed := sealed) deep).imp_right (·.trans (room hk))
    obtain ⟨e, q, _⟩ := e
    cases e
    case gate => exact cohDepth_act_le deep (here gate) fun _ => later gate
    case qcall => exact cohDepth_act_le deep (here (oracle _)) fun _ => later (oracle _)
    case measure => rw [Trace.qevents, cohDepth]; split; exacts [later D.zero_le nofun, later D.zero_le deep]
    case free => exact later D.zero_le fun p hp => deep p (List.mem_of_mem_filter hp)
    all_goals exact later D.zero_le deep

/-- A finite depth is at most `D` for each effect. -/
public theorem Comp.Trace.depth_le_length_mul (gate : 1 ≤ D) (oracle : ∀ o, d o ≤ D) :
    es.depth d top = ⊤ ∨ es.depth d top ≤ (es.length * D : ℕ) :=
  Nat.zero_add (es.length * D) ▸ cohDepth_le gate oracle (List.forall_mem_nil _)

/-- A path of a classical computation has no event on qubits. -/
public theorem Comp.Classical.qevents_eq_nil {α : Type} {t : Comp Θ α} {a} (cl : t.Classical) (path : t.Path es a) :
    es.qevents d top = [] := by
  induction path with
  | done => rfl
  | @ask e _ _ r _ _ _ ih =>
    cases e
    case call => exact ih (cl r)
    case idle => exact ih cl
    case abort => exact r.elim
    all_goals exact cl.elim

end

/-! ## Events without effect on the depth -/

/-- The events have the same depth from every state of the qubits below `top`. -/
@[expose] public def Prog.SameDepth (top : ℕ) (evs evs' : List QEvent) : Prop :=
  ∀ live sealed, (∀ p ∈ live, p.1 < top) → (∀ q ∈ sealed, q < top) →
    cohDepth evs live sealed = cohDepth evs' live sealed

namespace Prog.SameDepth
variable {top : ℕ} {evs evs' : List QEvent}

public theorem refl (top : ℕ) (evs : List QEvent) : SameDepth top evs evs := fun _ _ _ _ => rfl

public theorem anti {top' : ℕ} (h : SameDepth top' evs evs') (ht : top ≤ top') : SameDepth top evs evs' :=
  fun _ _ hl hs => h _ _ (fun p hp => (hl p hp).trans_le ht) fun q hq => (hs q hq).trans_le ht

public theorem act (h : SameDepth top evs evs') (l : ℕ) {qs : List ℕ} (hq : ∀ q ∈ qs, q < top) :
    SameDepth top (.act l qs :: evs) (.act l qs :: evs') := fun live sealed hl hs => by
  simp only [cohDepth]
  rw [h _ _ (by grind) hs]

public theorem read (h : SameDepth top evs evs') (q : ℕ) : SameDepth top (.read q :: evs) (.read q :: evs') :=
  fun live sealed hl hs => by
    simp only [cohDepth]
    rw [h [] _ nofun (by grind), h live _ hl (by grind)]

public theorem gone {W : ℕ} (h : SameDepth W evs evs') : SameDepth top (.gone W :: evs) (.gone W :: evs') :=
  fun _ _ _ _ => h _ _ (by simp) (by simp)

public theorem gone_top (h : SameDepth top evs evs') : SameDepth top (.gone top :: evs) evs' := by
  intro live sealed hl hs
  rw [cohDepth, List.filter_eq_self.2 (by simpa using hl), List.filter_eq_self.2 (by simpa using hs), h _ _ hl hs]

end Prog.SameDepth

end Crypto
