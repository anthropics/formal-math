/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.WriteSet
public import Crypto.Asm.Macro

/-! # Code without effects

Code that calls no oracle and touches no qubit takes a store to a store, whatever the oracles around it. -/

namespace Crypto.Asm

open Prog (Store)

namespace Code

/-- The code takes the first store to the second in so many steps, writing inside `M`. -/
public inductive Exec (M : WriteSet) : Code Empty Empty → Store → Store → ℕ → Prop where
  | skip {C} : Exec M skip C C 0
  | atom {u C} : u.WritesInside M C → Exec M (atom u) C (u.act C) (u.steps C)
  | seq {c₁ c₂ C D E m n} : Exec M c₁ C D m → Exec M c₂ D E n → Exec M (seq c₁ c₂) C E (m + n)
  | exit {t c C} : t.Holds C → Exec M (whileNot t c) C C t.size
  | round {t c C D E m n} : ¬t.Holds C → Exec M c C D m → Exec M (whileNot t c) D E n →
      Exec M (whileNot t c) C E (t.size + m + 1 + n)

variable {M N : WriteSet} {c c₁ c₂ : Code Empty Empty} {t : Test} {C D : Store} {n : ℕ} {P Q : Store → ℕ → Prop}

public theorem Exec.agree (h : Exec M c C D n) : Agree M.cells C D := by
  induction h with
  | skip | exit => exact .refl ..
  | atom hu => exact hu.agree
  | seq _ _ ih₁ ih₂ | round _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

public theorem Exec.enlarge (h : Exec M c C D n) (hM : M ≤ N) : Exec N c C D n := by
  induction h with
  | skip => exact .skip
  | atom hu => exact .atom (hu.mono hM)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | exit ht => exact .exit ht
  | round ht _ _ ih₁ ih₂ => exact .round ht ih₁ ih₂

/-- From `C` the code reaches a store, in a number of steps, that satisfy `P`. -/
@[expose] public def Reaches (M : WriteSet) (c : Code Empty Empty) (C : Store) (P : Store → ℕ → Prop) : Prop :=
  ∃ D n, Exec M c C D n ∧ P D n

namespace Reaches

public theorem skip (h : P C 0) : Reaches M .skip C P := ⟨_, _, .skip, h⟩

public theorem atom {u : Atom} (hu : u.WritesInside M C) (h : P (u.act C) (u.steps C)) : Reaches M (.atom u) C P :=
  ⟨_, _, .atom hu, h⟩

public theorem seq (h : Reaches M c₁ C fun D m => Reaches M c₂ D fun E n => P E (m + n)) :
    Reaches M (.seq c₁ c₂) C P :=
  let ⟨_, _, h₁, _, _, h₂, h⟩ := h; ⟨_, _, h₁.seq h₂, h⟩

public theorem atom_seq {u : Atom} (hu : u.WritesInside M C)
    (h : Reaches M c (u.act C) fun E n => P E (u.steps C + n)) :
    Reaches M (.seq (.atom u) c) C P :=
  seq (atom hu h)

public theorem mono (h : Reaches M c C P) (hi : ∀ D n, P D n → Q D n) : Reaches M c C Q :=
  let ⟨D, n, h, hP⟩ := h; ⟨D, n, h, hi D n hP⟩

/-- Code that writes inside `M`, used inside a larger write set: nothing changes outside `M`. -/
public theorem use (h : Reaches M c C P) (hM : M ≤ N) (hi : ∀ D n, P D n → Agree M.cells C D → Q D n) :
    Reaches N c C Q :=
  let ⟨D, n, h, hP⟩ := h; ⟨D, n, h.enlarge hM, hi D n hP h.agree⟩

/-- A loop of `R` rounds: `I i D n` holds after `i` rounds and `n` steps. -/
public theorem whileNot (I : ℕ → Store → ℕ → Prop) (R : ℕ) (start : I 0 C 0)
    (round : ∀ i < R, ∀ D n, I i D n → ¬t.Holds D ∧ Reaches M c D fun E m => I (i + 1) E (n + (t.size + m + 1)))
    (exit : ∀ D n, I R D n → t.Holds D ∧ P D (n + t.size)) : Reaches M (whileNot t c) C P := by
  suffices ∀ r i C n, i + r = R → I i C n → Reaches M (.whileNot t c) C fun D m => P D (n + m) from
    (this R 0 C 0 (Nat.zero_add R) start).mono fun _ _ h => by simpa using h
  intro r
  induction r with
  | zero => rintro i C n rfl h; exact ⟨_, _, .exit (exit C n h).1, (exit C n h).2⟩
  | succ r ih =>
    intro i C n e h
    obtain ⟨ht, D, m, h₁, h⟩ := round i (by omega) C n h
    obtain ⟨E, m', h₂, h⟩ := ih (i + 1) D _ (by omega) h
    exact ⟨E, _, .round ht h₁ h₂, by simpa only [Nat.add_assoc] using h⟩

end Reaches

end Code

/-! ## Straight-line code -/

/-- The block takes `C` to `D`, writing inside `M`, within its cost at `T`, `K`. -/
@[expose] public def Block.Exec (b : Block) (M : WriteSet) (T : ℕ) (C D : Store) (K : ℕ := T) : Prop :=
  ∃ n ≤ b.cost T K, b.body.Exec M C D n

variable {M N : WriteSet} {T T' K K' : ℕ} {C D E : Store} {b b' : Block}

public theorem Block.cost_append (b b' : Block) (T K : ℕ) : (b ++ b').cost T K = b.cost T K + b'.cost T K := by
  induction b <;> simp_all [cost, Nat.add_assoc]

public theorem Block.cost_mono (b : Block) (h : T ≤ T') (hK : min T K ≤ K' := by omega) :
    b.cost T K ≤ b.cost T' K' := by
  have := Prog.awt_mono h
  have : min T K ≤ min T' K' := by omega
  induction b with
  | nil => rfl
  | cons m b ih =>
    refine Nat.add_le_add ?_ ih
    cases m with
    | atom u => cases u <;> simp only [Macro.cost] <;> gcongr
    | addA _ b | subA _ b => cases b <;> simp only [Macro.cost, Macro.addSteps] <;> (try split) <;> gcongr
    | _ => simp only [Macro.cost]; gcongr

namespace Block.Exec

public theorem agree (h : b.Exec M T C D K) : Agree M.cells C D := let ⟨_, _, h⟩ := h; h.agree

public theorem nil : Exec [] M T C C K := ⟨0, le_rfl, .skip⟩

public theorem append (h : b.Exec M T C D K) (h' : b'.Exec M T D E K) : (b ++ b').Exec M T C E K := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n', hn', h'⟩ := h'
  refine ⟨n + n', cost_append .. ▸ Nat.add_le_add hn hn', ?_⟩
  clear hn
  induction b generalizing C n with
  | nil => cases h; exact Nat.zero_add _ ▸ h'
  | cons _ _ ih => cases h with | seq h₁ h₂ => exact Nat.add_assoc .. ▸ h₁.seq (ih _ h₂)

public theorem mono (h : b.Exec M T C D K) (hM : M ≤ N) (hT : T ≤ T') (hK : min T K ≤ K' := by omega) :
    b.Exec N T' C D K' :=
  let ⟨n, hn, h⟩ := h; ⟨n, hn.trans (b.cost_mono hT hK), h.enlarge hM⟩

public theorem enlarge {S S' : Set Cell} (h : b.Exec ⟨S, 0⟩ T C D K) (hS : S ⊆ S') : b.Exec ⟨S', 0⟩ T C D K :=
  h.mono ⟨hS, le_rfl⟩ le_rfl

/-- Operands of address arithmetic are among the values handled. -/
public theorem atPeak (h : b.Exec M T C D K) : b.Exec M T C D := h.mono le_rfl le_rfl

public theorem of_reaches {m : Macro} {P : Store → Prop} (h : m.body.Reaches M C fun D n => P D ∧ n ≤ m.cost T K) :
    ∃ D, Exec [m] M T C D K ∧ P D :=
  let ⟨D, n, h, hP, hn⟩ := h; ⟨D, ⟨n, hn, h.seq .skip⟩, hP⟩

public theorem atom {u : Atom} (hu : u.WritesInside M C) (h : u.steps C ≤ (Macro.atom u).cost T K) :
    Exec [.atom u] M T C (u.act C) K :=
  ⟨_, h, .seq (.atom hu) .skip⟩

public theorem seq {M₁ M₂ : WriteSet} (h : b.Exec M₁ T C D K) (h' : b'.Exec M₂ T D E K)
    (h₁ : M₁ ≤ M := by write_set) (h₂ : M₂ ≤ M := by write_set) : (b ++ b').Exec M T C E K :=
  (h.mono h₁ le_rfl).append (h'.mono h₂ le_rfl)

public theorem seq_atom {u : Atom} (h : b.Exec M T C D K) (hn : u.steps D ≤ (Macro.atom u).cost T K)
    (hu : u.WritesInside N D := by simp) (hM : M ≤ N := by write_set) : (b ++ [Macro.atom u]).Exec N T C (u.act D) K :=
  (h.mono hM le_rfl).append (atom hu hn)

end Block.Exec

end Crypto.Asm
