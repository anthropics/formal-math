/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Certificates
public import Crypto.Machine.Runs
public import Crypto.Comp.Weight
public import Crypto.Comp.Refines
import Crypto.Machine.Forget
import Crypto.Machine.Paths
import Crypto.Words.Memory

/-! # Runs on a meter: one notion for steps and for space

`Tracks`: on each path on which a given computation returns, the program halts too, within a bound on steps or on
space; other paths are free. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ}

/-- What is measured. -/
public inductive Meter : Type where
  | steps | space

/-- The steps or the space of a cost. -/
@[expose] public def Meter.read : Meter → Cost → ℕ
  | .steps, κ => κ.steps
  | .space, κ => κ.space

/-- Both meters are monotone. -/
public theorem Meter.read_mono (μ : Meter) {κ κ' : Cost} (h : κ ≤ κ') : μ.read κ ≤ μ.read κ' := by
  cases μ; exacts [h.1, h.2]

/-- Steps add up, and the larger space is at most the sum. -/
theorem Meter.read_add_le (μ : Meter) (κ κ' : Cost) : μ.read (κ + κ') ≤ μ.read κ + μ.read κ' := by
  cases μ; exacts [le_rfl, max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)]

/-- `P` follows `t` where it returns, to a store with `Φ`, within `B` on the meter. -/
public abbrev Tracks (μ : Meter) (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (w pc : ℕ) (C : Store) (t : Comp Θ α)
    (Φ : α → Store → Prop) (B : ℕ) : Prop :=
  P.Partly Θ w pc C t fun a D κ => Φ a D ∧ μ.read κ ≤ B

/-- Started at level `n` on `l`, `A` follows `t` and puts out what it returns. -/
public abbrev Delivers (μ : Meter) (A : Prog Ω Ξ) (Θ : QSig Ω Ξ) (n : ℕ) (l : List Word) {m : ℕ}
    (t : Comp Θ (BitVec m)) (B : ℕ) : Prop :=
  A.Tracks μ Θ 0 0 (.start [n] l) t (fun y D => y = D.result m) B

variable {μ : Meter} {P : Prog Ω Ξ} {w pc B : ℕ} {C : Store} {t : Comp Θ α} {Φ : α → Store → Prop}

/-- As a guest, whose input takes space; its calls are counted. -/
public theorem Delivers.guest {A : Prog Ω Ξ} {v ℓ lv m : ℕ} {g : Comp Θ (BitVec m)}
    (h : A.Delivers μ Θ lv (readWords C.mem v ℓ) g B) :
    A.Partly Θ 0 0 (C.guest v ℓ lv) (weigh (Eff.count 1) 0 g) fun x G κ =>
      x.1 = G.result m ∧ μ.read κ ≤ μ.read ⟨B, B + ℓ⟩ ∧ x.2 ≤ κ.steps := by
  refine ⟨nofun, fun es x p => ?_⟩
  obtain ⟨f, l, q, κ, hκ, out, le⟩ := h.path (path_weigh.1 p).1
  obtain ⟨l', q', same, steps, space⟩ := (tree_guest [lv] _ f).flip.path q
  have calls := (Trace.weight_mono (Eff.count_le_charge 1) es).trans (weight_le_steps q fun _ => le_rfl)
  refine ⟨f, l', q', _, le_rfl, same ▸ out, ?_, by rw [(path_weigh.1 p).2, steps]; simpa using calls⟩
  have := hκ.1; have := hκ.2
  cases μ <;> simp only [Meter.read, length_readWords] at * <;> omega

namespace Tracks

/-- Claim less of the store and allow more on the meter. -/
public theorem weaken {Φ' : α → Store → Prop} {B' : ℕ} (h : P.Tracks μ Θ w pc C t Φ B) (hΦ : ∀ a D, Φ a D → Φ' a D)
    (hB : B ≤ B') : P.Tracks μ Θ w pc C t Φ' B' :=
  h.mono fun _ _ _ r => ⟨hΦ _ _ r.1, r.2.trans hB⟩

/-- Allow more on the meter. -/
public theorem mono_bound {B' : ℕ} (h : P.Tracks μ Θ w pc C t Φ B) (hB : B ≤ B') : P.Tracks μ Θ w pc C t Φ B' :=
  h.weaken (fun _ _ => id) hB

/-- Keep only the claim on the result. -/
public theorem delivers {n m : ℕ} {l} {t : Comp Θ (BitVec m)} {Ψ : BitVec m → Store → Prop}
    (h : P.Tracks μ Θ 0 0 (.start [n] l) t (fun y D => y = D.result m ∧ Ψ y D) B) : P.Delivers μ Θ n l t B :=
  h.weaken (fun _ _ => And.left) le_rfl

/-- What came before cost `κ`, at most `B'` on the meter. -/
public theorem after {κ : Cost} {B' : ℕ} (h : P.Tracks μ Θ w pc C t Φ B) (before : μ.read κ ≤ B') :
    P.Partly Θ w pc C t fun a D κ' => Φ a D ∧ μ.read (κ + κ') ≤ B' + B :=
  h.mono fun _ _ _ r => ⟨r.1, (μ.read_add_le ..).trans (Nat.add_le_add before r.2)⟩

/-- A run to one result takes some number of steps. -/
public theorem exists_steps {a : α} (h : P.Tracks μ Θ w pc C (.done a) Φ B) :
    ∃ T, P.Tracks .steps Θ w pc C (.done a) Φ T :=
  have ⟨f, r, p, _, _, out, _⟩ := h.path (.done a)
  ⟨r.2.steps, nofun, fun _ _ p' => by cases p'; exact ⟨f, r, p, _, le_rfl, out, le_rfl⟩⟩

end Tracks

/-! ## The run that keeps to a bound -/

section
variable {A : Prog Ω Ξ} {n m T S : ℕ} {l : List Word}

/-- The result of the run on fuel `T`, on the paths that keep to `S` on the meter. -/
public noncomputable abbrev metered (μ : Meter) (Θ : QSig Ω Ξ) (A : Prog Ω Ξ) (n m T S : ℕ) (l : List Word) :
    Comp Θ (BitVec m) :=
  (A.tree Θ 0 0 (.start [n] l) T).bind fun r => if μ.read r.2 ≤ S then .done (r.1.result m) else abort

public theorem delivers_metered : A.Delivers μ Θ n l (metered μ Θ A n m T S l) S :=
  ⟨nofun, fun _ _ p =>
    have ⟨r, q, small, out⟩ := path_guard.1 p
    ⟨T, r, q, _, le_rfl, out, small⟩⟩

public theorem Classical.metered (cl : A.Classical) : (metered μ Θ A n m T S l).Classical :=
  (cl.tree T).bind fun _ => by split <;> trivial

end

/-! ## From and to the timed run -/

variable {ar : Arity Ω Ξ} {A : Prog Ω Ξ} {n m T : ℕ} {l : List Word}

/-- A program delivers its run in time `T` within `T` steps. -/
public theorem delivers_timed : A.Delivers .steps ar.qsig n l (A.timed ar [n] 0 T l m) T := by
  refine ⟨nofun, fun _ _ p => ?_⟩
  obtain ⟨x, q, inTime, rfl⟩ := path_guard.1 p
  exact ⟨T, x.1, (path_weigh.1 q).1, _, le_rfl, rfl, show x.1.2.steps ≤ T by omega⟩

/-- What is delivered in few steps is a path of the timed run; no name costs more than `c`. -/
public theorem Delivers.refines_timed {t : Comp ar.qsig (BitVec m)} (h : A.Delivers .steps ar.qsig n l t B) {c : ℕ}
    (price : ∀ o, ar.prices o ≤ c) (hT : A.length + wt n + (c + 1) * B ≤ T) :
    Refines Eq t (A.timed ar [n] 0 T l m) := fun es _ p => by
  obtain ⟨f, x, q, κ, hκ, rfl, hB⟩ := h.path p
  have steps : x.2.steps ≤ B := hκ.1.trans hB
  have := (weight_le_steps q price).trans (Nat.mul_le_mul_left c steps)
  rw [Nat.add_mul] at hT
  exact ⟨_, path_guard.2 ⟨(x, _), path_weigh.2 ⟨Control.path_tree_of_le q (.inr (show x.2.steps ≤ T by omega)), rfl⟩,
    by simp only [List.map_singleton, List.sum_singleton]; omega, rfl⟩, rfl⟩

/-! ## Total computations: the certificates -/

variable [DecidableEq Ω] [DecidableEq Ξ] {Inp : List Word → Prop} {u : List Word → Comp ar.qsig α}
  {Ψ : List Word → α → Store → Prop} (total : ∀ l, Inp l → (u l).Total)
include total

/-- The certificate for time; no name costs more than `c`. -/
public theorem within_of_tracks (h : ∀ l, Inp l → A.Tracks .steps ar.qsig 0 0 (.start [n] l) (u l) (Ψ l) B) {c : ℕ}
    (price : ∀ o, ar.prices o ≤ c) (hT : A.length + wt n + (c + 1) * B ≤ T) : A.Within ar [n] 0 T Inp := by
  refine within_of_runs (R := fun _ _ _ κ => κ.steps ≤ B)
    (fun l hl => runs_iff_partly.2 ⟨total l hl, (h l hl).mono fun _ _ _ r => r.2⟩) fun l hl es a _ κ p r => ?_
  obtain ⟨_, x, q, _, hκ, -, hB⟩ := (h l hl).path p
  have := (weight_le_steps q price).trans (Nat.mul_le_mul_left c (hκ.1.trans hB))
  simp only [List.map_singleton, List.sum_singleton, Nat.add_mul] at *
  omega

/-- The certificate for space. -/
public theorem spaceWithin_of_tracks (h : ∀ l, Inp l → A.Tracks .space ar.qsig 0 0 (.start [n] l) (u l) (Ψ l) B)
    (hT : A.length + B ≤ T) : A.SpaceWithin ar [n] 0 T Inp :=
  spaceWithin_of_runs (fun l hl => runs_iff_partly.2 ⟨total l hl, h l hl⟩)
    fun _ _ _ _ _ _ _ r => (Nat.add_le_add_left r.2 _).trans hT

end Crypto.Prog
