/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Rounds.Again
public import QL.Host.Device.Views
import Crypto.Words.Memory
import QL.Machine.Events.Occurs

/-! # What programs show that make a computation, run guests or repeat a round -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto Crypto.Comp ITree Tape Behavior

variable {Ω Ξ α β σ : Type}

/-! ## The paths of a program from its prices -/

section Logging

variable {Θ : QSig Ω Ξ} {t : Comp Θ α} {f : α → Trace Θ → ℝ≥0∞} {μ : Trace Θ} {B : ℝ≥0∞}

variable (Θ) in
/-- The worst answer; the state is the path so far. -/
@[expose] noncomputable def logging : FnT (effSig Θ) (Trace Θ) := fun q f μ => ⨆ a, f a (μ ++ [⟨q.1, q.2, a⟩])

theorem good_logging : (logging Θ).Good ⊤ :=
  ⟨fun _ _ g _ h μ => iSup_le fun a => (h a trivial _).trans (add_le_add le_rfl (le_iSup (fun a => g a (μ ++ [_])) a))⟩

theorem val_logging_le : Tape.val (logging Θ) t f μ ≤ B ↔ ∀ p a, t.Path p a → f a (μ ++ p) ≤ B := by
  induction t generalizing μ with
  | done => simp
  | ask e q k ih =>
    simp only [Tape.val, logging, iSup_le_iff, ih]
    exact ⟨fun h _ _ path => by cases path with | ask r path => simpa using h r _ _ path,
      fun h r _ _ path => by simpa using h _ _ (.ask r path)⟩

open Classical in
/-- If only the paths in `Φ` are free, the paths of the program are in `Φ`. -/
theorem _root_.QL.Tape.Priced.paths {P : Prog Ω Ξ} {ps input M w} {Φ : Trace Θ → List Bool → Prop}
    (h : Priced P ps input M (logging Θ) 0 (fun o p => if Φ p o then 0 else ⊤) [] 0 w) {fuel m p} {r : BitVec m}
    (path : (P.output Θ ps w fuel input m).Path p r) : ∃ o, Φ p o ∧ Agrees o r := by
  obtain ⟨l, run, rfl⟩ := path_map.1 path
  obtain ⟨o, shows, lt⟩ := by
    simpa [iInf_lt_iff] using (pay_lt ((val_logging_le.1 (h fuel) _ _ (path_tree_iff.1 run)).trans_lt one_pos)).2
  refine ⟨o, ?_, fun j => shows.getLsbD_eq⟩
  by_contra bad
  simp_all

open Classical in
/-- The paths of a loop are free. -/
theorem T_logging {turn : σ → Comp Θ (σ ⊕ List Bool)} {c : σ → ℕ} {s₀ : σ} {x : ℝ≥0∞} (n : ℕ) :
    Sys.T ⟨turn, ⊤, c⟩ (logging Θ) (0 * x) (fun o p => if Turns turn s₀ p o then 0 else ⊤) n s₀ [] ≤ 0 := by
  suffices rounds : ∀ s μ, (∀ p o, Turns turn s p o → Turns turn s₀ (μ ++ p) o) → Sys.T ⟨turn, ⊤, c⟩ (logging Θ)
      (0 * x) (fun o p => if Turns turn s₀ p o then 0 else ⊤) n s μ ≤ 0 from rounds s₀ [] fun _ _ => id
  intro s μ hμ
  induction n generalizing s μ with
  | zero => exact le_rfl
  | succ n ih =>
    refine (iInf_le _ trivial).trans ((add_le_add_left (by simp) _).trans ((zero_add _).trans_le ?_))
    refine val_logging_le.2 ?_
    rintro p (s' | o) path
    · exact ih s' _ fun p' o rest => List.append_assoc .. ▸ hμ _ _ (.more path rest)
    · exact (ite_eq_left (hμ _ _ (.last path))).le

end Logging

/-- The rounds of a loop without the calls of the recorder. -/
theorem T_mute {ar : Arity Ω Empty} {turn : σ → Comp (Rec ar) (σ ⊕ List Bool)} {c : σ → ℕ} {ω : Type}
    {V : FnT (effSig ar.qsig) ω} {τ F n s μ} :
    Sys.T ⟨turn, ⊤, c⟩ (deaf V) τ F n s μ = Sys.T ⟨fun s => mute (turn s), ⊤, c⟩ V τ F n s μ := by
  induction n generalizing s μ with
  | zero => rfl
  | succ n ih => rw [Sys.T, Sys.T, funext₂ fun s μ => ih (μ := μ) (s := s), ← val_mute]

variable {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop} {w k m : ℕ} {B : Behavior (Sight ar) α}

variable [DecidableEq Ω] {P : Prog (Adjoin Ω) Empty} {ps : List ℕ} {input : List Word} {spells : BitVec m → α → Prop}

theorem Exhibits.executes_loose [Withheld none P]
    (h : Exhibits fair 0 (fun p r => ∃ fuel, (P.output (Rec ar) ps 0 fuel input m).Path p r)
      fun l r => ∃ a, B.loose l (some a) ∧ spells r a) : Executes ar fair ps input (silence P) B spells :=
  (h.mono fun _ _ ⟨a, ⟨l, last, e, idle, run⟩, out⟩ => ⟨l, last, a, e, idle, run, out⟩).executes

/-- The computation of a program that makes `t`. -/
theorem Makes.traced {N s n : ℕ} {t : Comp (Rec ar) (Fin n → Word)} (h : Makes P ps input N s t) (hm : m ≤ 64 * n)
    {X : List (Sight ar) → BitVec m → Prop} (traced : Traced fair 0 t fun l x => X l (bitsOfWords m x)) {T}
    (hT : N ≤ T) :
    Traced fair 0 (P.output (Rec ar) ps 0 T input m) X := by
  rw [← Prog.map_outputWords (m := n) (by rw [words_eq]; omega), h.output T hT]
  exact traced.map

/-- Closing for a program whose paths are those of a loop. -/
theorem executes_of_turns [Withheld none P] {τ : Type} {turn : σ → Comp (Rec ar) (σ ⊕ List Bool)}
    {B : τ → Behavior (Sight ar) (τ ⊕ α)} {R : σ → τ → Prop} {s u M} (scope : ∀ s, (turn s).Scoped 0)
    (hB : ∀ u, (B u).Absorbs) (h : ∀ s u, R s u → Exhibits fair 0 (turn s).Path fun l y =>
      ∃ z, (B u).loose l (some z) ∧ Sum.LiftRel R (fun o a => ∀ r, Agrees o r → spells r a) y z) (start : R s u)
    (priced : Priced P ps input M (logging (Rec ar)) 0 (fun o p => by classical exact if Turns turn s p o then 0 else ⊤)
      [] 0) : Executes ar fair ps input (silence P) (Rounds B u) spells := by
  refine Exhibits.executes_loose fun T hT p r ⟨_, path⟩ live => ?_
  obtain ⟨o, loop, opens⟩ := priced.paths path
  refine (Exhibits.turns scope hB h start T (fun r hr => ?_) p o loop live).imp fun a h => ⟨h.1, h.2 r opens⟩
  obtain ⟨p, _, ⟨_, path⟩, rest⟩ := hT r hr
  exact have ⟨o, loop, _⟩ := priced.paths path; ⟨p, o, loop, rest⟩

end QL.Machine
