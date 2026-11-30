/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Emits
public import Crypto.Machine.Computes
import Crypto.Machine.Footprint

/-! # The assembled program runs as the code does -/

namespace Crypto.Asm

open Prog (Store wt)
open ITree Crypto.Comp Setting

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {rest : Prog Ω Ξ} {w pc : ℕ} {α β : Type} {tot : Prop}

namespace Code

variable {M : WriteSet} {c : Code Ω Ξ} {C : Store} {s : Comp Θ α} {Q : α → Store → ℕ → Prop}

/-- The setting of a run of the assembled code from `C`. -/
public noncomputable abbrev setting (c : Code Ω Ξ) (M : WriteSet) (C : Store) : Setting :=
  ⟨c.pool, c.written, M.mem, C, if M.hosted = ⊤ then ⊤ else ⨆ a, C.aregs a⟩

public theorem allows_setting : (c.setting M C).Allows M c :=
  ⟨le_rfl, (ite_eq_left ·), c.pool.subset_refl, (written_subset.1 le_rfl).1⟩

/-- The pool is loaded, the code runs, and the machine goes on; pool and setting may be those of a longer code `d`. -/
public theorem Runs.prologue (h : Runs Θ p M w c (decode C) s Q tot) {d : Code Ω Ξ}
    (allows : (d.setting M C).Allows M c) {k : α × ℕ → Comp Θ β} {R : β → Store → Cost → Prop}
    (hk : ∀ a n₀ n m δ D, n₀ ≤ d.pool.length → Q a (decode D) n → (d.setting M C).Spent 0 0 M.hosted (n₀ + n) m δ D →
      (c.assembleWith d.pool rest).Runs Θ w (d.pool.length + c.size) D (k (a, m)) (after δ R) tot) :
    (c.assembleWith d.pool rest).Runs Θ w 0 C ((weigh (Eff.charge p) 0 s).bind k) R tot := by
  obtain ⟨hC, hl, hn⟩ := d.pool.execAtoms_load C
  have top (a) : C.aregs a ≤ (d.setting M C).top := by
    dsimp only; split
    exacts [le_top, le_iSup (fun a => (C.aregs a : ℕ∞)) a]
  let X := d.setting M C
  let F := (execAtoms d.pool.load C).1
  have tame := d.pool.forall_load (Φ := fun u => ∀ T D, Tame X.cells T D u) (fun _ _ _ _ _ => trivial)
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  refine prologue_induction (c := c) (rest := rest) (J := fun pc D n => ∀ n₀ R, X.Near n₀ D → (∀ δ : Cost, δ.steps = n →
      δ.space ≤ X.peak (n₀ + n) → X.Near (n₀ + n) F → (c.assembleWith d.pool rest).Runs Θ w d.pool.length F
        ((weigh (Eff.charge p) 0 s).bind k) (after δ R) tot) →
      (c.assembleWith d.pool rest).Runs Θ w pc D ((weigh (Eff.charge p) 0 s).bind k) R tot)
    (fun _ _ near next => (next 0 rfl zero_le near).of_after) (fun pc u D n hu here ih n₀ R near next => ?load)
    0 R (.refl fun a => le_add_right (top a)) fun δ steps space near => ?code
  case load =>
    refine .atom here
      (ih _ _ (near.atom ((written_subset.1 le_rfl).2 u hu) (tame u hu _ D)) fun δ steps space last => ?_)
    refine .after_after (next (⟨u.cost D, D.fp⟩ + δ) (congrArg (u.cost D + ·) steps) ?_ (Nat.add_assoc .. ▸ last))
    rw [Cost.add_space, Nat.mono_cast.map_max]
    exact max_le (add_zero (X.peak _) ▸ near.add.fp_le) (Nat.add_assoc .. ▸ space)
  case code =>
    rw [← steps] at space near hn
    have s₁ : X.Spent 0 0 M.hosted δ.steps 0 δ _ := ⟨hl, near, Nat.add_comm .., le_add_right space⟩
    exact (h.emits allows).runs h.total (drop_assembleWith ..) hC hl s₁.near 0
      fun a n m δ' E hQ s₂ => (hk a _ n m _ E hn hQ (s₁.add s₂)).after_after

/-- What holds at the end of a run from `C`, calls having cost `m`; `T` bounds the first addresses, `A` the memory
written. -/
public abbrev Ends (c : Code Ω Ξ) (M : WriteSet) (C : Store) (Q : α → Store → ℕ → Prop) (a : α) (m : ℕ) (D : Store)
    (κ : Cost) : Prop :=
  ∃ n, Q a (decode D) n ∧ κ.steps + m ≤ c.pool.length + n ∧ Near c.written M.mem C ⊤ D ∧
    ∀ (T : ℕ) (A : Finset ℕ), (∀ a, C.aregs a ≤ T) → M.mem ⊆ A →
      κ.space ≤ (C.fp + spaceBound c.written (T + 2 ^ 64 * (c.pool.length + n)) A : ℕ) + M.hosted

public theorem ends_of_spent {a : α} {n₀ n m : ℕ} {δ : Cost} {D : Store} (hn : n₀ ≤ c.pool.length)
    (hQ : Q a (decode D) n) (hs : (c.setting M C).Spent 0 0 M.hosted (n₀ + n) m δ D) :
    c.Ends M C Q a m D (δ + ⟨0, D.fp⟩) := by
  refine ⟨n, hQ, by have := hs.steps; simp; omega, hs.near.mono le_top, fun T A hT hA => ?_⟩
  rcases eq_or_ne M.hosted ⊤ with e | finite
  · simp [e]
  rw [Cost.add_space, Nat.mono_cast.map_max]
  exact (max_le hs.space hs.near.fp_le).trans
    (add_le_add_left (peak_le ((ite_eq_right finite).trans_le (iSup_le fun a => Nat.cast_le.2 (hT a))) hA
      (by omega)) _)

/-- The program runs as the code. -/
public theorem Runs.assemble (h : Runs Θ p M w c (decode C) s Q tot) :
    c.assemble.Runs Θ w 0 C (weigh (Eff.charge p) 0 s) (fun r => c.Ends M C Q r.1 r.2) tot :=
  .of_bind_done <| h.prologue allows_setting fun _ _ _ _ _ _ hn hQ hs =>
    .done (c.at?_assembleWith _ _ 0) (ends_of_spent hn hQ hs)

/-- The same without prices. -/
public theorem Runs.assemble_free (h : Runs Θ p M w c (decode C) s Q tot) :
    c.assemble.Runs Θ w 0 C s (c.Ends M C Q · 0) tot :=
  map_fst_weigh (p := Eff.charge p) 0 s ▸ Prog.Runs.map
    (h.assemble.mono fun _ _ _ ⟨n, hQ, hn, rest⟩ => ⟨n, hQ, (Nat.le_add_right ..).trans hn, rest⟩)

/-- The same without prices and space. -/
public theorem Runs.assemble_steps (h : Runs Θ p M w c (decode C) s Q tot) :
    c.assemble.Runs Θ w 0 C s (tot := tot) fun a D κ => ∃ n, Q a (decode D) n ∧ κ.steps ≤ c.pool.length + n :=
  h.assemble_free.mono fun _ _ _ ⟨n, hQ, hn, _⟩ => ⟨n, hQ, hn⟩

/-- The same with a bound on the length and the steps, from a store that decodes to `C'`. -/
public theorem runs_assemble {C' : Store} {Q : α → Store → Prop} {N : ℕ} (hC : decode C = C')
    (h : Runs Θ p M w c C' s fun a D k => Q a D ∧ c.overhead + k ≤ N) :
    c.assemble.Runs Θ w 0 C s fun a D κ => Q a (decode D) ∧ c.assemble.length + κ.steps ≤ N :=
  (hC ▸ h).assemble_steps.mono fun _ _ _ ⟨_, ⟨hQ, time⟩, steps⟩ => ⟨hQ, by have := c.overhead_eq; omega⟩

/-- The code, then the run from the first position after it. -/
public theorem Runs.assembleWith (h : Runs Θ p M w c (decode C) s Q) {k : α → Comp Θ β} {R : β → Store → Cost → Prop}
    (hk : ∀ a n D δ, Q a (decode D) n → Near c.written M.mem C ⊤ D → δ.steps ≤ c.pool.length + n →
      (c.assembleWith c.pool rest).Runs Θ w (c.pool.length + c.size) D (k a) fun b F κ => R b F (δ + κ)) :
    (c.assembleWith c.pool rest).Runs Θ w 0 C (s.bind k) R := by
  rw [← map_fst_weigh (p := Eff.charge p) 0 s, ITree.bind_map]
  exact h.prologue allows_setting fun a _ n _ δ D _ hQ hs =>
    hk a n D δ hQ (hs.near.mono le_top) (by have := hs.steps; omega)

section Certificates

variable [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {ps : List ℕ} {Inp : List Word → Prop} {B : ℕ}
  {t : List Word → Comp ar.qsig α} {T S : ℕ} {A : Finset ℕ}

variable (hps : ps.length ≤ 4)
include hps

public theorem within_assemble
    (h : ∀ input, Inp input → Runs ar.qsig ar.prices M w c (.start ps input) (t input) fun _ _ n => n ≤ B) :
    c.assemble.Within ar ps w (c.overhead + w + (ps.map wt).sum + B) Inp :=
  Prog.within_of_runs (fun input hi => ((decode_start hps input).symm ▸ h input hi).assemble)
    fun _ _ _ _ _ _ hp ⟨_, hQ, hn, _⟩ => by have := (path_weigh.1 hp).2; have := c.overhead_eq; omega

public theorem spaceWithin_assemble (hT : ∀ v ∈ ps, v ≤ T) (hA : M.mem ⊆ A) (hS : M.hosted ≤ S)
    (h : ∀ input, Inp input → Runs ar.qsig p M w c (.start ps input) (t input) fun _ _ n => n ≤ B) :
    c.assemble.SpaceWithin ar ps w
      (c.assemble.length + w + ps.length * wt T + spaceBound c.written (T + 2 ^ 64 * (c.pool.length + B)) A + S)
      Inp := by
  refine Prog.spaceWithin_of_runs (fun input hi => ((decode_start hps input).symm ▸ h input hi).assemble)
    fun input _ _ _ _ κ _ ⟨n, hQ, _, _, hs⟩ => ?_
  have := (hs T A (Prog.aregs_start_le hT input) hA).trans (add_le_add_right hS _)
  have : spaceBound c.written (T + 2 ^ 64 * (c.pool.length + n)) A ≤
      spaceBound c.written (T + 2 ^ 64 * (c.pool.length + B)) A := by
    gcongr
  have := Store.fp_start_le hT input
  norm_cast at *; omega

end Certificates

/-- Code that returns words computes them once assembled. -/
public theorem computes_assemble {ps : List ℕ} {m : ℕ}
    {t : List Word → Comp Θ (Fin m → Word)} {T : Prices Ω Ξ → ℕ} {Inp : List Word → Prop} (hps : ps.length ≤ 4)
    (hw : ∀ p, w ≤ T p) (h : ∀ p input, Inp input → c.Runs Θ p M w (.start ps input) (t input) fun x D k =>
      x = D.words m ∧ c.overhead + w + (ps.map wt).sum + k ≤ T p) :
    c.assemble.Computes Θ ps w t T Inp Eff.charge :=
  ⟨hw, fun p input hi => ((decode_start hps input).symm ▸ h p input hi).assemble.mono
    fun _ _ _ ⟨_, h, hk, _⟩ => ⟨h.1, by have := c.overhead_eq; omega⟩⟩

end Code

end Crypto.Asm
