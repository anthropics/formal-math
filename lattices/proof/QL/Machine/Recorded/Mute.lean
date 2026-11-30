/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import Crypto.Machine.Adjoin
public import Crypto.Comp.Trace
public import QL.Machine.Value.Basic
public import QL.Text.Alg.Semantics.Rules

/-! # A computation without the calls of the recorder -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Tape
open scoped ENNReal

universe u v

variable {Ω Ξ : Type} {α : Type u} {β : Type v} {ar : Arity Ω Ξ}

/-- The computation without the calls of the recorder. -/
@[expose] def mute : Comp (recording ar).qsig α → Comp ar.qsig α
  | .done a => .done a
  | .ask (.call none) _ k => mute (k (0 : BitVec 0))
  | .ask (.call (some o)) q k => .ask (.call o) q fun r => mute (k r)
  | .ask (.qcall o) q k => .ask (.qcall o) q fun r => mute (k r)
  | .ask (.idle o) q k => .ask (.idle o) q fun r => mute (k r)
  | .ask (.gate g) q k => .ask (.gate g) q fun r => mute (k r)
  | .ask .measure q k => .ask .measure q fun r => mute (k r)
  | .ask .alloc q k => .ask .alloc q fun r => mute (k r)
  | .ask .free q k => .ask .free q fun r => mute (k r)
  | .ask .abort q _ => .ask .abort q nofun

variable {t : Comp (recording ar).qsig α}

@[simp] theorem mute_done (a : α) : mute (ar := ar) (.done a) = .done a := rfl

theorem mute_abort : mute (ar := ar) (abort : Comp _ α) = abort := congrArg _ (funext nofun)

theorem mute_bind (k : α → Comp (recording ar).qsig β) : mute (t.bind k) = (mute t).bind fun a => mute (k a) := by
  fun_induction mute t <;> simp_all [mute, funext_iff]

theorem mute_map (f : α → β) : mute (t.map f) = (mute t).map f := by
  fun_induction mute t <;> simp_all [mute, funext_iff]

/-- A computation that does not call the recorder. -/
theorem mute_mapNames (φ : ar.qsig.Hom (recording ar).qsig) (h : φ = ar.toAdjoin _) (u : Comp ar.qsig α) :
    mute (mapNames φ u) = u := by
  subst h
  induction u with
  | done => rfl
  | ask e q k ih => cases e <;> simp_all [mapNames, mute, funext_iff]

theorem total_mute (h : t.Total) : (mute t).Total := by
  fun_induction mute t <;> simp_all

theorem rel_mute {R : α → β → Prop} {u : Comp (recording ar).qsig β} (h : Rel R t u) : Rel R (mute t) (mute u) := by
  induction h with
  | done h => exact .done h
  | @ask e _ _ _ _ ih =>
    rcases e with (_ | _) | _ | _ | _ | _ | _ | _ | _
    exacts [ih _, .ask ih, .ask ih, .ask ih, .ask ih, .ask ih, .ask ih, .ask ih, .ask nofun]

theorem scoped_mute {w top : ℕ} (h : ScopedFrom w top t) : ScopedFrom w top (mute t) := by
  fun_induction mute t generalizing top <;> simp_all [ScopedFrom]

theorem qubitsWithin_mute {N : ℕ∞} {top : ℕ} (h : Comp.QubitsWithin N top t) : Comp.QubitsWithin N top (mute t) := by
  fun_induction mute t generalizing top <;> simp_all [Comp.QubitsWithin, topAfter]

/-- An effect among those of a program with the recorder. -/
@[expose] def loudEff : Eff Ω Ξ → Eff (Adjoin Ω) Ξ
  | .call o => .call (some o) | .qcall o => .qcall o | .idle o => .idle o | .gate g => .gate g
  | .measure => .measure | .alloc => .alloc | .free => .free | .abort => .abort

/-- The events without the calls of the recorder. -/
@[expose] def unrecorded : Trace (recording ar).qsig → Trace ar.qsig
  | [] => []
  | ⟨.call none, _, _⟩ :: p => unrecorded p
  | ⟨.call (some o), q, r⟩ :: p => ⟨.call o, q, r⟩ :: unrecorded p
  | ⟨.qcall o, q, r⟩ :: p => ⟨.qcall o, q, r⟩ :: unrecorded p
  | ⟨.idle o, q, r⟩ :: p => ⟨.idle o, q, r⟩ :: unrecorded p
  | ⟨.gate g, q, r⟩ :: p => ⟨.gate g, q, r⟩ :: unrecorded p
  | ⟨.measure, q, r⟩ :: p => ⟨.measure, q, r⟩ :: unrecorded p
  | ⟨.alloc, q, r⟩ :: p => ⟨.alloc, q, r⟩ :: unrecorded p
  | ⟨.free, q, r⟩ :: p => ⟨.free, q, r⟩ :: unrecorded p
  | ⟨.abort, q, r⟩ :: p => ⟨.abort, q, r⟩ :: unrecorded p

theorem path_mute {p a} (path : t.Path p a) : (mute t).Path (unrecorded p) a := by
  induction path with
  | done => exact .done _
  | @ask e _ _ r _ _ _ ih =>
    rcases e with (_ | _) | _ | _ | _ | _ | _ | _ | _
    case call.none => exact Subsingleton.elim (α := BitVec 0) r 0 ▸ ih
    case abort => exact r.elim
    all_goals
      rw [mute]
      exact .ask _ ih

theorem exists_path_of_mute {es a} (path : (mute t).Path es a) : ∃ p, t.Path p a ∧ unrecorded p = es := by
  fun_induction mute t generalizing es
  case case1 => cases path; exact ⟨_, .done _, rfl⟩
  case case2 ih => exact have ⟨_, loud, same⟩ := ih path; ⟨_, .ask _ loud, same⟩
  case case10 => cases path with | ask r => exact r.elim
  all_goals
    rename_i ih
    cases path with | ask r path =>
    obtain ⟨_, loud, rfl⟩ := ih r path
    exact ⟨_, .ask _ loud, rfl⟩

/-- A path without the calls of the recorder comes from a path that has some such calls besides. -/
theorem path_of_mute_records {es a} (p : (mute t).Path es a) :
    ∃ es' n, t.Path es' a ∧ ∀ (f : Eff Ω Ξ → ℕ) (f' : Eff (Adjoin Ω) Ξ → ℕ), (∀ e, f e = f' (loudEff e)) →
      Trace.weight f' es' = Trace.weight f es + n * f' (.call none) := by
  obtain ⟨es', loud, rfl⟩ := exists_path_of_mute p
  refine ⟨es', ?_⟩
  simp only [loud, true_and]
  clear loud p
  fun_induction unrecorded es'
  case case1 => exact ⟨0, fun _ _ _ => by simp⟩
  case case2 ih =>
    obtain ⟨n, same⟩ := ih
    exact ⟨n + 1, fun f f' e => by rw [Trace.weight_cons, same f f' e, Nat.succ_mul]; dsimp only; omega⟩
  all_goals
    rename_i ih
    exact ih.imp fun _ same f f' e => by simp only [Trace.weight_cons, same f f' e, e, loudEff, Nat.add_assoc]

/-- A path without the calls of the recorder comes from a path that weighs no less. -/
theorem path_of_mute {es a} (p : (mute t).Path es a) :
    ∃ es', t.Path es' a ∧ ∀ (f : Eff Ω Ξ → ℕ) (f' : Eff (Adjoin Ω) Ξ → ℕ), (∀ e, f e = f' (loudEff e)) →
      Trace.weight f es ≤ Trace.weight f' es' :=
  have ⟨_, _, p', same⟩ := path_of_mute_records p
  ⟨_, p', fun f f' e => (Nat.le_add_right ..).trans (same f f' e).ge⟩

/-- The valuation for which a call of the recorder changes nothing. -/
@[expose] noncomputable def deaf {ω : Type} (V : FnT (effSig ar.qsig) ω) : FnT (effSig (recording ar).qsig) ω :=
  through V fun q => mute (perform q.1 q.2)

variable {ω : Type} {V : FnT (effSig ar.qsig) ω}

theorem good_deaf (h : V.Good ⊤) : (deaf V).Good ⊤ := good_through h

theorem val_mute (f : α → ω → ℝ≥0∞) : val V (mute t) f = val (deaf V) t f :=
  val_through (fun _ => rfl) (fun e q => mute_bind (t := perform e q)) t

end QL.Machine
