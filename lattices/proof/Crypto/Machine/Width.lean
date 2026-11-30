/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Exec
import Crypto.Machine.Paths
import Crypto.Machine.Runs

/-! # The qubits that a run holds are those that its computation uses -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {c : Control Ω Ξ Unit} {base top : ℕ} {s : ℕ∞} {A : Prog Ω Ξ} {w : ℕ}

/-- A run on less fuel needs no more qubits. -/
public theorem qubitsWithin_of_le {f f' : ℕ} (le : f ≤ f') (h : Comp.QubitsWithin s top (c.tree Θ base f')) :
    Comp.QubitsWithin s top (c.tree Θ base f) := by
  induction f generalizing c f' top with
  | zero =>
    unfold Control.tree; split
    exacts [h.le, ⟨h.le, nofun⟩]
  | succ f ih =>
    obtain ⟨f', rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    by_cases hc : c.Final
    · exact Control.tree_final hc _ ▸ h.le
    rw [Control.tree_succ hc] at h ⊢
    rcases c.next_shape (Θ := Θ) (base := base) with ⟨r, e⟩ | ⟨o, q, r, -, e⟩ <;> rw [e] at h ⊢
    · exact qubitsWithin_map.2 (ih (by omega) (qubitsWithin_map.1 h))
    · exact ⟨h.1, fun a => qubitsWithin_map.2 (ih (by omega) (qubitsWithin_map.1 (h.2 a)))⟩

/-- A program that runs as `t` needs no more qubits than `t`. -/
public theorem Runs.qubitsWithin {t : Comp Θ α} {C : Store} {R : α → Store → Cost → Prop} (h : A.Runs Θ w 0 C t R)
    (ht : Comp.QubitsWithin s w t) (T : ℕ) : Comp.QubitsWithin s w (A.tree Θ w 0 C T) :=
  have ⟨_, rel, le⟩ := ((Control.Runs.eventually h).and (Filter.eventually_ge_atTop T)).exists
  qubitsWithin_of_le le (rel.qubitsWithin ht)

variable [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {F : QOracle ar}

/-- The converse of `width_le_of_mem_exec`: each path is taken against some oracle. -/
public theorem qubitsWithin_tree {O₀ : Oracle ar} {K : QBank} {x : Transcript ar} (h : c.WellFormed True base K.W)
    (hs : ∀ O, AgreeBelow x.length O O₀ → ∀ f, ∀ r ∈ exec ar O F f (c.cfg K x), r.1.bank.W ≤ s) (fuel : ℕ) :
    Comp.QubitsWithin s K.W (c.tree ar.qsig base fuel) := by
  induction fuel generalizing c K x O₀ with
  | zero =>
    have le := hs O₀ (fun _ _ _ _ => rfl) 0 _ (List.mem_singleton_self _)
    unfold Control.tree; split
    exacts [le, ⟨le, nofun⟩]
  | succ fuel ih =>
    have le := hs O₀ (fun _ _ _ _ => rfl) 0 _ (List.mem_singleton_self _)
    unfold Control.tree; split
    · exact le
    have rest {es r top} (p : (c.next ar.qsig base).Path es r) (hl : r.1.WellFormed True base top) :
        Comp.QubitsWithin s top ((r.1.tree ar.qsig base fuel).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)) := by
      obtain ⟨O₁, x', K', le, agree, hl', step⟩ := exists_step (R := F) (x := x) h p O₀
      rw [hl.top_eq, ← hl'.top_eq]
      refine qubitsWithin_map.2 (ih (O₀ := O₁) (x := x') hl' fun O hO f r' hr => ?_)
      obtain ⟨τ, hm, -⟩ := step O hO
      have width := hs O (hO.trans le agree) (f + 1) _ (List.mem_flatMap.2 ⟨_, hm, List.mem_map_of_mem (a := r') hr⟩)
      exact width
    have hn := h.next (Θ := ar.qsig)
    generalize c.next ar.qsig base = t at hn rest
    cases hn
    case silent h => exact rest (.done _) h
    case measure h | call h => exact ⟨le, fun r => rest (.ask r (.done _)) (h r)⟩
    case gate h | alloc h | free h | qcall h | idle h => exact ⟨le, fun r => rest (.ask r (.done _)) h⟩

/-- The machine holds at most `s` qubits if and only if the computation does. -/
public theorem width_le_iff {ps : List ℕ} {l : List Word} :
    (∀ O f, ∀ r ∈ exec ar O F f ⟨⟨.root A 0 id w, [], [.start ps l], []⟩, ⟨w, .basis 0⟩⟩, r.1.bank.W ≤ s) ↔
      ∀ T, Comp.QubitsWithin s w (A.tree ar.qsig w 0 (.start ps l) T) :=
  ⟨fun h => qubitsWithin_tree (O₀ := fun _ _ _ => 0) (x := []) (c := .root A 0 id w (.start ps l)) (K := ⟨w, .basis 0⟩)
      Control.wellFormed_whole fun O _ => h O,
    fun h _ T _ => width_le_of_mem_exec (c := .root A 0 id w (.start ps l)) (K := ⟨w, _⟩)
      Control.wellFormed_start le_rfl (h T)⟩

end Crypto.Prog
