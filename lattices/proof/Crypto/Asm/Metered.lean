/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Guest
public import Crypto.Asm.Sound
public import Crypto.Machine.Metered
public import Crypto.Words.PolyBd
import Crypto.Machine.Footprint
import Crypto.Machine.Space
import Crypto.Words.Memory

/-! # Code on a meter

Code that hosts programs which need not halt. If space is measured, there is no bound on their steps; the code then
writes no register, so that its addresses do not grow. -/

namespace Crypto

open ITree Crypto.Comp Asm Prog
open scoped PolyBd

variable {Ω Ξ Ω' Ξ' α β σ : Type} {Θ : QSig Ω Ξ} {μ : Meter} {w B : ℕ} {C : Store}

/-- What code may write if it keeps to `B` on the meter. -/
@[expose] public def Prog.Meter.writeSet : Meter → ℕ → WriteSet
  | .steps, _ => ⊤
  | .space, B => ⟨cells ∅ ∅ (.Iio B), B⟩

public theorem Prog.Meter.covers {v n : ℕ} (h : v + n ≤ B) : (μ.writeSet B).Covers v n := by
  cases μ
  exacts [fun _ _ => trivial, fun i hi => show v + i < B by omega]

public theorem Prog.Meter.writeSet_mono (μ : Meter) {B' : ℕ} (h : B ≤ B') : μ.writeSet B ≤ μ.writeSet B' := by
  cases μ
  exacts [le_rfl, ⟨fun | (.mem, a), lt => Nat.lt_of_lt_of_le (show a < B from lt) h, Nat.cast_le.2 h⟩]

namespace Asm.Code

/-- The code follows `s` where it returns, within `B` on the meter. -/
public abbrev Metered (μ : Meter) (Θ : QSig Ω Ξ) (w : ℕ) (c : Code Ω Ξ) (C : Store) (s : Comp Θ α)
    (Q : α → Store → Prop) (B : ℕ) : Prop :=
  c.Runs Θ 0 (μ.writeSet B) w C s (fun a D j => Q a D ∧ (μ = .steps → j ≤ B)) False

/-- The bindings answer as `H` and keep `I`, each time within `B` on the meter. -/
public structure Answering (μ : Meter) {Θ' : QSig Ω' Ξ'} (H : Handler Θ' Θ σ) (I : σ → Store → Prop) (buf B : ℕ)
    (h : Ω' → Code Ω Ξ (.binding false)) (hq : Ξ' → Code Ω Ξ (.binding true)) : Prop where
  call : ∀ o q s D, I s D →
    Serves Θ 0 (μ.writeSet B) H buf o q s D (fun s' E j => I s' E ∧ (μ = .steps → j ≤ B)) (h o)
  qcall : ∀ o s D, I s D → QServes Θ 0 (μ.writeSet B) H o s D (fun s' E j => I s' E ∧ (μ = .steps → j ≤ B))
    (fun s' E j => I s' E ∧ j = 0) (hq o)

/-- All names are handed on. -/
public theorem answering_fwd {I : Unit → Store → Prop} {buf : ℕ} :
    Answering μ (fwd Θ) I buf B .same .qsame :=
  ⟨fun _ _ _ _ h => .same ⟨rfl, rfl, rfl⟩ ⟨h, fun _ => Nat.zero_le _⟩,
    fun _ _ _ h => .qsame ⟨rfl, rfl, rfl, rfl⟩ ⟨h, fun _ => Nat.zero_le _⟩ ⟨h, rfl⟩⟩

/-- The call of a program on no qubit, for a result of `m` bits. -/
public theorem Metered.host [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {Θ' : QSig Ω' Ξ'}
    {wid emb A h hq} {fr : Frame} {b} {v ℓ lv m Bg Bh : ℕ} (entry : fr.Enters wid emb b C Θ' v ℓ (words m) 0 lv)
    {g : Comp Θ' (BitVec m)} (guest : A.Delivers μ Θ' lv (readWords C.mem v ℓ) g Bg) {H : Handler Θ' Θ σ}
    (own : H.own = w) {I s₀} (start : I s₀ C) (answers : Answering μ H I (v + ℓ + words m) Bh h hq)
    (bound : μ.read (hostCost Θ' v ℓ (words m) 0 lv ⟨Bg, Bg + ℓ⟩ ⟨Bg * Bh, 0⟩) + Bh + (v + ℓ + words m) ≤ B) :
    Metered μ Θ w (.host wid emb A h hq fr b) C (simulate H 0 g s₀)
      (fun x E => x.1 = readBits E.mem (v + ℓ) m ∧ ∃ D ws, I x.2 D ∧ E = D.write (v + ℓ) ws) B := by
  have counted := (rel_tally 1 H 0 g s₀ 0).withQubits 0
  rw [show withQubits 0 (simulate H 0 g s₀) = simulate H 0 g s₀ by simp [withQubits]] at counted
  refine .rel (.host (H := H.tally 1) (S := fun s D j => I s.1 D ∧ (μ = .steps → j ≤ s.2 * Bh))
    (Q := fun x E j => x.1.2 = x.2.2 → (x.1.1 = readBits E.mem (v + ℓ) m ∧ ∃ D ws, I x.2.1 D ∧ E = D.write (v + ℓ) ws) ∧
      (μ = .steps → j ≤ B))
    ⟨entry, own, Meter.covers (by omega), guest.guest, ⟨start, fun _ => Nat.zero_le _⟩,
      μ.writeSet_mono (by omega), ?space, ?post⟩ nofun
    (fun o q s D j hS => (answers.call o q s.1 D hS.1).tally 1 fun _ _ _ h => ⟨h.1, fun e => ?call⟩)
    fun o s D j hS => (answers.qcall o s.1 D hS.1).tally 1 (fun _ _ _ h => ⟨h.1, fun e => ?qcall⟩)
      fun _ _ _ ⟨kept, zero⟩ => ⟨kept, zero ▸ hS.2⟩) counted fun _ _ _ j e hQ => ⟨j, le_rfl, e.1 ▸ hQ e.2⟩
  case call | qcall => exact (Nat.add_le_add (hS.2 e) (h.2 e)).trans_eq (Nat.succ_mul ..).symm
  case space =>
    rintro a G κ ⟨-, le, -⟩
    cases μ
    · exact le_top
    · refine (Nat.cast_add ..).ge.trans (Nat.cast_le.2 ?_)
      simp only [Meter.read, hostCost_space, Cost.zero_space] at *
      omega
  case post =>
    rintro ⟨x, i⟩ G κ ⟨s, _⟩ D j _ - ⟨out, le, calls⟩ ⟨kept, steps⟩ (rfl : i = _)
    refine ⟨⟨out.trans (congrArg (wordsBits · m) ?_), D, _, kept, rfl⟩, ?_⟩
    · exact (length_readWords .. ▸ readWords_writeAt ..).symm
    rintro rfl
    have := (steps rfl).trans (Nat.mul_le_mul_right Bh (calls.trans le))
    simp only [Meter.read, hostCost_steps, Cost.zero_steps] at *
    omega

section
variable {P rest : Prog Ω Ξ} {pc : ℕ} {c : Code Ω Ξ} {q : Pool} {s : Comp Θ α} {Q : α → Store → Prop}

/-- Where the code is emitted, the machine goes over it and on. -/
public theorem Metered.tracks (run : Metered μ Θ w c (decode C) s Q B) (still : μ = .space → c.dests = ∅)
    (here : P.drop pc = c.emit pc rest) (loaded : q.Loaded C) (pool : c.pool ⊆ q) {R Bk : ℕ}
    (small : μ.read ⟨0, C.fp⟩ ≤ R) {k : α → Comp Θ β} {Φ}
    (cont : ∀ a D, Q a (decode D) → q.Loaded D → μ.read ⟨0, D.fp⟩ ≤ R + B →
      P.Tracks μ Θ w (pc + c.size) D (k a) Φ Bk) : P.Tracks μ Θ w pc C (s.bind k) Φ (R + 2 * B + Bk) := by
  let X : Setting := ⟨q, c.dests, (μ.writeSet B).mem, C, ⊤⟩
  rw [← map_fst_weigh (p := Eff.charge 0) 0 s, ITree.bind_map]
  refine (run.emits (X := X) ⟨le_rfl, fun _ => rfl, pool, le_rfl⟩) here rfl loaded (n₀ := 0)
    (.refl fun _ => by simp [X]) 0 fun a n m δ D ⟨post, steps⟩ spent => ?_
  cases μ
  · exact (cont a D post spent.loaded (Nat.zero_le _)).after
      (show δ.steps ≤ _ by have := spent.steps; have := steps rfl; omega)
  have fp {j E} (near : X.Near j E) : E.fp ≤ R + B := by
    have := Near.fp_le (A := .range B) (T := 0) (by rw [Finset.coe_range]; exact near) (by simp [X, still])
    have none : spaceBound ∅ 0 (.range B) = B := by rw [spaceBound, Finset.card_range]; exact Nat.zero_add B
    simp only [X, still rfl, none, Meter.read] at this small
    omega
  have peak : X.peak (0 + n) ≤ (R + B : ℕ) := iSup₂_le fun _ near => Nat.cast_le.2 (fp near)
  have space : δ.space ≤ R + B + B :=
    Nat.cast_le.1 ((spent.space.trans (add_le_add_left peak _)).trans_eq (Nat.cast_add ..).symm)
  exact (cont a D post spent.loaded (fp spent.near)).after (space.trans (by omega))

/-- Code at the end of the program: it takes no more space than steps. -/
public theorem Runs.tracks_last {M} (run : c.Runs Θ 0 M w (decode C) s fun a D j => Q a D ∧ j ≤ B)
    (here : P.drop pc = c.emit pc .nil) (loaded : q.Loaded C) (pool : c.pool ⊆ q) {R : ℕ}
    (small : μ.read ⟨0, C.fp⟩ ≤ R) : P.Tracks μ Θ w pc C s (fun a D => Q a (decode D)) (R + 2 * B) := by
  have steps := Metered.tracks (μ := .steps) (run.partly.use le_top fun _ _ _ h _ => ⟨h.1, fun _ => h.2⟩) nofun here
    loaded pool (Nat.zero_le 0) (k := .done) fun _ _ h _ _ => runs_done here ⟨h, Nat.zero_le 0⟩
  refine (steps.of_bind_done.with_space (R := fun a D j => Q a (decode D) ∧ j ≤ _)).mono fun _ _ _ h => ⟨h.1.1, ?_⟩
  cases μ <;> simp only [Meter.read] at * <;> omega

/-- A bound on either meter for `B` steps of `c`, started with `n`, on the cells below `B`. -/
@[expose] public def reading (c : Code Ω Ξ) (n B : ℕ) : ℕ :=
  c.pool.length + B + (wt n + spaceBound c.written (n + 2 ^ 64 * (c.pool.length + B)) (.range B))

/-- The bound is polynomial. -/
public theorem polyBd_reading (c : Code Ω Ξ) {n B : ℕ → ℕ} (hn : PolyBd n) (hB : PolyBd B) :
    PolyBd fun k => c.reading (n k) (B k) := by
  simp only [reading, spaceBound, Finset.card_range]; poly_bd

/-- The start of a program: code that hosts nothing, takes `B` steps and writes below `B`. -/
public theorem Runs.tracks_first {d : Code Ω Ξ} {n l}
    (run : c.Runs Θ 0 (inMemory (.Iio B) 0) 0 (.start [n] l) s fun a D j => Q a D ∧ j ≤ B) {Bk : ℕ} {k : α → Comp Θ β}
    {Φ} (cont : ∀ a D, Q a (decode D) → (c ;; d).pool.Loaded D → μ.read ⟨0, D.fp⟩ ≤ (c ;; d).reading n B →
      (c ;; d).assemble.Tracks μ Θ 0 ((c ;; d).pool.length + c.size) D (k a) Φ Bk) :
    (c ;; d).assemble.Tracks μ Θ 0 0 (.start [n] l) (s.bind k) Φ ((c ;; d).reading n B + Bk) := by
  rw [← map_fst_weigh (p := Eff.charge 0) 0 s, ITree.bind_map]
  refine ((decode_start (ps := [n]) (by simp) l).symm ▸ run).partly.prologue (d := c ;; d)
    ⟨le_rfl, allows_setting.top, (Pool.union_subset.1 (c ;; d).pool.subset_refl).1,
      Finset.subset_union_left.trans (written_subset (c := c ;; d).1 le_rfl).1⟩ fun a _ j _ δ D hn hQ spent => ?_
  obtain ⟨j, hQ, steps, -, space⟩ := ends_of_spent (Q := fun a D j => Q a D ∧ j ≤ B) hn hQ spent
  have bound : μ.read (δ + ⟨0, D.fp⟩) ≤ (c ;; d).reading n B := by
    have := hQ.2
    cases μ
    · exact le_trans (le_of_add_le_left steps) (by unfold reading; omega)
    · have space := space n (.range B) (aregs_start_le (by simp) l) (Finset.coe_range B).ge
      rw [add_zero, Nat.cast_le] at space
      refine space.trans (le_add_left (Nat.add_le_add (fp_start_level n l) ?_))
      gcongr
  exact (cont a D hQ.1 spent.loaded ((μ.read_mono ⟨Nat.zero_le _, le_max_right ..⟩).trans bound)).after
    (le_trans (μ.read_mono (by exact ⟨le_rfl, le_max_left ..⟩)) bound)

end

end Asm.Code

end Crypto
