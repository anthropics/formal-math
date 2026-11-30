/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Formers.While

/-! # Bounds on the static measures of a statement, and their rules -/

namespace Crypto.Lang.Stmt

open Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {S T : Stmt Θ R W Q} {t o o' v n : ℕ}

/-- Bounds on the operations, the calls, the numbers handled, the stack and the further qubits. -/
public structure Measured (S : Stmt Θ R W Q) (o c p s a : ℕ) : Prop where
  ops : S.ops ≤ o
  calls : S.calls 1 ≤ c
  peak : S.peak ≤ p
  stack : S.stack ≤ s
  ancillas : S.ancillas ≤ a

public theorem Measured.mono {c p s a c' p' s' a' : ℕ} (h : Measured S o c p s a) (ho : o ≤ o') (hc : c ≤ c')
    (hp : p ≤ p') (hs : s ≤ s') (ha : a ≤ a') : Measured S o' c' p' s' a' :=
  ⟨h.ops.trans (Nat.cast_le.2 ho), h.calls.trans hc, h.peak.trans hp, h.stack.trans hs, h.ancillas.trans ha⟩

/-- The numbers handled are at most `t`; operations, calls, stack and new qubits are at most `o`; at most `k` operations
copy an address. -/
public structure Takes (S : Stmt Θ R W Q) (t o k : ℕ) : Prop extends Measured S o o t o o where
  copies : S.copies ≤ k

/-- The copies are not counted apart. -/
public abbrev Fits (S : Stmt Θ R W Q) (t o : ℕ) : Prop := S.Takes t o o

public theorem Measured.fits (h : Measured S o o t o o) : S.Fits t o := ⟨h, S.work.le.trans h.ops⟩

namespace Takes

variable {k k' v' : ℕ}

public theorem mono {t' : ℕ} (h : S.Takes t o k) (ho : o ≤ o') (hk : k ≤ k') (ht : t ≤ t' := by rfl) :
    S.Takes t' o' k' :=
  ⟨h.toMeasured.mono ho ho ht ho ho, h.copies.trans (Nat.cast_le.2 hk)⟩

public theorem _root_.Crypto.Lang.Stmt.Fits.mono {t' : ℕ} (h : S.Fits t o) (ho : o ≤ o') (ht : t ≤ t' := by rfl) :
    S.Fits t' o' :=
  Takes.mono h ho ho ht

/-! The rules allow `v` operations for the code that a former adds to its parts, and `v'` copies among them. -/

public theorem leaf (side : S.work.Within v v' ∧ S.calls 1 ≤ v ∧ S.peak ≤ t ∧ S.stack ≤ v ∧ S.ancillas ≤ v) :
    S.Takes t v v' :=
  have ⟨work, calls, peak, stack, ancillas⟩ := side
  ⟨⟨work.1, calls, peak, stack, ancillas⟩, work.2⟩

public theorem skip : (skip : Stmt Θ R W Q).Fits t 0 :=
  Measured.fits ⟨le_rfl, le_rfl, Nat.zero_le _, le_rfl, le_rfl⟩

public theorem seq (h : S.Takes t o k) (h' : T.Takes t o' k') : (S.seq T).Takes t (o + o') (k + k') where
  ops := (add_le_add h.ops h'.ops).trans_eq (Nat.cast_add ..).symm
  calls := Nat.add_le_add h.calls h'.calls
  peak := max_le h.peak h'.peak
  stack := max_le (le_add_right h.stack) (le_add_left h'.stack)
  ancillas := max_le (le_add_right h.ancillas) (le_add_left h'.ancillas)
  copies := (add_le_add h.copies h'.copies).trans_eq (Nat.cast_add ..).symm

public theorem add_le_cast {a : ℕ} {x : ℕ∞} (ha : a ≤ v) (h : x ≤ o) : a + x ≤ (v + o : ℕ) :=
  (add_le_add (Nat.cast_le.2 ha) h).trans_eq (Nat.cast_add ..).symm

public theorem ite {c} (h : S.Takes t o k) (h' : T.Takes t o' k')
    (side : c.demand.work.Within v v' ∧ c.demand.peak ≤ t) : (ite c S T).Takes t (v + (o + o')) (v' + (k + k')) :=
  have h := h.mono (o.le_add_right o') (k.le_add_right k')
  have h' := h'.mono (o'.le_add_left o) (k'.le_add_left k)
  ⟨⟨add_le_cast side.1.1 (max_le h.ops h'.ops), le_add_left (max_le h.calls h'.calls),
    max_le side.2 (max_le h.peak h'.peak), le_add_left (max_le h.stack h'.stack),
    le_add_left (max_le h.ancillas h'.ancillas)⟩, add_le_cast side.1.2 (max_le h.copies h'.copies)⟩

section Declare
variable {κ : Kind} {e : Exp R W κ}

public theorem letR {S : Stmt Θ (κ :: R) W Q} (h : S.Takes t o k)
    (side : e.declareWork.Within v v' ∧ e.stack ≤ v ∧ e.demand.peak ≤ t) : (letR e S).Takes t (v + o) (v' + k) :=
  have ⟨work, stack, peak⟩ := side
  ⟨⟨add_le_cast work.1 h.ops, le_add_left h.calls, max_le peak h.peak, Nat.add_le_add stack h.stack,
    le_add_left h.ancillas⟩, add_le_cast work.2 h.copies⟩

public theorem letW {S : Stmt Θ R (κ :: W) Q} (h : S.Takes t o k)
    (side : e.declareWork.Within v v' ∧ e.stack ≤ v ∧ e.demand.peak ≤ t) : (letW e S).Takes t (v + o) (v' + k) :=
  have ⟨work, stack, peak⟩ := side
  ⟨⟨add_le_cast work.1 h.ops, le_add_left h.calls, max_le peak h.peak, Nat.add_le_add stack h.stack,
    le_add_left h.ancillas⟩, add_le_cast work.2 h.copies⟩

end Declare

public theorem invoke {σ : Actuals R W Q R' W' Q'} {a} {S : Stmt Θ R' W' Q'} (h : S.Takes t o k)
    (side : σ.setup.work.Within v v' ∧ σ.setup.peak ≤ t) : (invoke σ a S).Takes t (v + o) (v' + k) :=
  ⟨⟨add_le_cast side.1.1 h.ops, le_add_left h.calls, max_le side.2 h.peak, le_add_left h.stack, le_add_left h.ancillas⟩,
    add_le_cast side.1.2 h.copies⟩

public theorem fresh {s z a b} {S : Stmt Θ R W (s :: Q)} (h : S.Takes t o k)
    (side : ((freshDemand Q z).work + .copyFree (allocOps s.size)).Within v v' ∧ s.size ≤ v ∧ z.e.peak ≤ t) :
    (fresh s z a b S).Takes t (v + o) (v' + k) :=
  have ⟨work, size, peak⟩ := side
  ⟨⟨add_le_cast work.1 h.ops, le_add_left h.calls, max_le peak h.peak, le_add_left h.stack,
    Nat.add_le_add size h.ancillas⟩, add_le_cast work.2 h.copies⟩

theorem once {a : ℕ} : o ≤ (a + o) * (n + 1) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ n.succ_pos)

theorem times {a : ℕ} : n * o ≤ (a + o) * (n + 1) :=
  Nat.mul_comm .. ▸ Nat.mul_le_mul (Nat.le_add_left ..) n.le_succ

/-- `a` operations, then `n` rounds of `b` operations and a body. -/
theorem rounds {a b w N : ℕ} {x : ℕ∞} (ha : a ≤ w) (hb : b ≤ v) (h : x ≤ o)
    (hN : w + n * (v + o) ≤ N := by ring_nf; omega) : a + n * (b + x) ≤ N :=
  (add_le_cast ha ((mul_le_mul_right (add_le_cast hb h) _).trans_eq (Nat.cast_mul ..).symm)).trans (Nat.cast_le.2 hN)

section Loop
variable {c : Sz R W n} {σ : LoopArgs R W Q n R' W' Q'} {a : ∀ r w i, (σ.at i).Apart r w} {S : Stmt Θ R' W' Q'}

public theorem each (h : S.Takes t o k)
    (side : (σ.setup c).work.Within (v * (n + 1)) (v' * (n + 1)) ∧ (σ.round c).work.Within v v' ∧
      (σ.setup c).peak ≤ t) :
    (each c σ a S).Takes t ((2 * v + o) * (n + 1)) ((2 * v' + k) * (n + 1)) :=
  have ⟨setup, round, peak⟩ := side
  ⟨⟨rounds setup.1 round.1 h.ops, (Nat.mul_le_mul_left n h.calls).trans times, max_le peak h.peak, h.stack.trans once,
    h.ancillas.trans once⟩, rounds setup.2 round.2 h.copies⟩

public theorem eachUntil {e : Cond R' W'} (h : S.Takes t o k)
    (side : (σ.setup c).work.Within (v * (n + 1)) (v' * (n + 1)) ∧ (σ.round c).work.Within v v' ∧ (σ.setup c).peak ≤ t)
    (test : (e.exitWork 1).Within v v' ∧ e.demand.peak ≤ t) :
    (Stmt.each c σ a S e).Takes t (v * (n + 1) + (2 * v + o) * (n + 1)) (v' * (n + 1) + (2 * v' + k) * (n + 1)) :=
  have loop := h.each (a := a) side
  have tests {x u : ℕ} (h : 1 * x + 1 ≤ u) : n * x + 1 ≤ u * (n + 1) := by
    have := Nat.mul_le_mul_left (n + 1) h; ring_nf at this ⊢; omega
  ⟨⟨add_le_cast (tests test.1.1) loop.ops, le_add_left loop.calls, max_le test.2 loop.peak, le_add_left loop.stack,
    le_add_left loop.ancillas⟩, add_le_cast (tests test.1.2) loop.copies⟩

end Loop

public theorem «while» {c hn} (h : S.Takes t o k)
    (side : (c.demand.work + .copyFree 1).Within v v' ∧ c.demand.peak ≤ t) :
    («while» c S n hn).Takes t ((v + o) * (n + 1)) ((v' + k) * (n + 1)) :=
  ⟨⟨rounds side.1.1 side.1.1 h.ops, (Nat.mul_le_mul_left n h.calls).trans times, max_le side.2 h.peak,
    h.stack.trans once, h.ancillas.trans once⟩, rounds side.1.2 side.1.2 h.copies⟩

/-! ## The steps -/

variable (h : S.Takes t o k) {E : Env} {A : Bounds} {T₀ T : ℕ}
include h

/-- There is room for the stack and the new qubits. -/
public theorem within (hA : A.Within T₀ 0 0) (hT : T₀ + t + o ≤ T) : A.Within T S.stack S.ancillas where
  mem := (Nat.add_le_add hA.mem h.stack).trans (by omega)
  wires := (Nat.add_le_add hA.wires h.ancillas).trans (by omega)

/-- The steps at any prices; only the copies pay for the length of an address. -/
public theorem cost_le_copies (p) (hE : E.Q.length = Q.length) (hA : A.Within T₀ 0 0) (hT : T₀ + t + o ≤ T) :
    S.cost p E A ≤ k * copyCost T + o * 30 + S.calls p :=
  S.cost_le_of_copies_le h.copies h.ops hE (h.within hA hT) (h.peak.trans (by omega))

/-- The same with every operation at the price of a copy. -/
public theorem cost_le_add (p) (hE : E.Q.length = Q.length) (hA : A.Within T₀ 0 0) (hT : T₀ + t + o ≤ T) :
    S.cost p E A ≤ o * opCost T + S.calls p :=
  S.cost_le_of_ops_le h.ops hE (h.within hA hT) (h.peak.trans (by omega))

end Takes

end Crypto.Lang.Stmt
