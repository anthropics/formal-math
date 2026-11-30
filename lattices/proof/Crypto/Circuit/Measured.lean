/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basic
public import Crypto.Lang.Measured

/-! # Bounds on the static measures of a circuit -/

namespace Crypto.Lang.Stmt.Takes

open Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {t o o' k k' v v' n : ℕ}

/-- The direction of a loop does not enter the measures of its arguments. -/
theorem measures_rev (σ : LoopArgs R W Q n R' W' Q') (c : Sz R W n) :
    σ.rev.setup c = σ.setup c ∧ σ.rev.round c = σ.round c := by
  have walk {k₀ k} (a : Walk R W n k₀ k) : (∀ m, a.rev.demand m = a.demand m) ∧ a.rev.perRound = a.perRound := by
    cases a <;> exact ⟨fun _ => rfl, rfl⟩
  have read {k} (a : ReadArg R W n k) : (∀ m, a.rev.demand m = a.demand m) ∧ a.rev.perRound = a.perRound := by
    cases a <;> first | exact walk _ | exact ⟨fun _ => rfl, rfl⟩
  simp only [LoopArgs.round, LoopArgs.setup, LoopArgs.before, LoopArgs.during, LoopArgs.rev, Args.toList_map, walk,
    read, and_self]

/-- The measures of the adjoint circuit. -/
structure Adjoint (C : Circ Θ R Q) : Prop where
  ops : C.adj.toStmt.ops ≤ 4 * C.toStmt.ops
  peak : C.adj.toStmt.peak ≤ C.toStmt.peak
  stack : C.adj.toStmt.stack ≤ C.toStmt.stack
  ancillas : C.adj.toStmt.ancillas ≤ C.toStmt.ancillas

theorem adjoint (C : Circ Θ R Q) : Adjoint C := by
  have four (a : ℕ∞) : a ≤ 4 * a := le_mul_of_one_le_left' (by norm_num)
  have glue {a x y : ℕ∞} (h : x ≤ 4 * y) : a + x ≤ 4 * (a + y) := mul_add 4 a y ▸ add_le_add (four a) h
  have swap {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : max b a ≤ max c d :=
    max_le (le_max_of_le_right h') (le_max_of_le_left h)
  induction C with
  | skip | qcall => exact ⟨four _, le_rfl, le_rfl, le_rfl⟩
  | seq C D ih ih' =>
    refine ⟨(add_le_add ih'.ops ih.ops).trans_eq ?_, swap ih.peak ih'.peak, swap ih.stack ih'.stack,
      swap ih.ancillas ih'.ancillas⟩
    rw [← mul_add, add_comm]
    rfl
  | gate g q h =>
    have thrice (x : ℕ∞) : x + (x + x) ≤ 4 * x := le_self_add.trans_eq (show _ + x = _ by ring)
    have fourfold (x : ℕ∞) : x + (x + (x + x)) ≤ 4 * x := le_of_eq (by ring)
    cases g
    case s => exact ⟨thrice _, max_le le_rfl (max_le le_rfl le_rfl), le_rfl, le_rfl⟩
    case t => exact ⟨fourfold _, max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl)), le_rfl, le_rfl⟩
    all_goals exact ⟨four _, le_rfl, le_rfl, le_rfl⟩
  | ite c C D ih ih' =>
    refine ⟨glue (max_le (ih.ops.trans ?_) (ih'.ops.trans ?_)), max_le_max le_rfl (max_le_max ih.peak ih'.peak),
      max_le_max ih.stack ih'.stack, max_le_max ih.ancillas ih'.ancillas⟩
    exacts [mul_le_mul_right (le_max_left ..) _, mul_le_mul_right (le_max_right ..) _]
  | letR e C ih => exact ⟨glue ih.ops, max_le_max le_rfl ih.peak, Nat.add_le_add_left ih.stack _, ih.ancillas⟩
  | invoke σ a C ih => exact ⟨glue ih.ops, max_le_max le_rfl ih.peak, ih.stack, ih.ancillas⟩
  | anc s z pos ne C ih => exact ⟨glue ih.ops, max_le_max le_rfl ih.peak, ih.stack, Nat.add_le_add_left ih.ancillas _⟩
  | each c σ a C ih =>
    refine ⟨?_, ?_, ih.stack, ih.ancillas⟩
    · change ((σ.rev.setup c .self).work.ops : ℕ∞) + _ * ((σ.rev.round c .self).work.ops + C.adj.toStmt.ops) ≤
        4 * ((σ.setup c .self).work.ops + _ * ((σ.round c .self).work.ops + _))
      simp only [measures_rev σ c]
      exact glue ((mul_le_mul_right (glue ih.ops) _).trans_eq (mul_left_comm ..))
    · exact max_le_max (congrArg _ (measures_rev σ c).1).le ih.peak

section
variable {C D : Circ Θ R Q}

public theorem adj (h : C.toStmt.Takes t o k) : C.adj.toStmt.Fits t (4 * o) :=
  Measured.fits ⟨(adjoint C).ops.trans ((mul_le_mul_right h.ops _).trans_eq (by norm_cast)),
    (C.calls_adj _).trans_le (h.calls.trans (by omega)), (adjoint C).peak.trans h.peak,
    ((adjoint C).stack.trans h.stack).trans (by omega), ((adjoint C).ancillas.trans h.ancillas).trans (by omega)⟩

public theorem cseq (h : C.toStmt.Takes t o k) (h' : D.toStmt.Takes t o' k') :
    (C.seq D).toStmt.Takes t (o + o') (k + k') :=
  h.seq h'

public theorem conj (h : C.toStmt.Fits t o) (h' : D.toStmt.Fits t o') : (C.conj D).toStmt.Fits t (o + (o' + 4 * o)) :=
  h.seq (h'.seq h.adj)

end

public theorem cinvoke {σ : Actuals R [] Q R' [] Q'} {a} {C : Circ Θ R' Q'} (h : C.toStmt.Takes t o k)
    (side : σ.setup.work.Within v v' ∧ σ.setup.peak ≤ t) : (C.invoke σ a).toStmt.Takes t (v + o) (v' + k) :=
  h.invoke side

public theorem ceach {c : Sz R [] n} {σ : LoopArgs R [] Q n R' [] Q'} {a} {C : Circ Θ R' Q'} (h : C.toStmt.Takes t o k)
    (side : (σ.setup c).work.Within (v * (n + 1)) (v' * (n + 1)) ∧ (σ.round c).work.Within v v' ∧
      (σ.setup c).peak ≤ t) :
    (C.each c σ a).toStmt.Takes t ((2 * v + o) * (n + 1)) ((2 * v' + k) * (n + 1)) :=
  h.each side

public theorem anc {s z a b} {C : Circ Θ R (s :: Q)} (h : C.toStmt.Takes t o k)
    (side : ((freshDemand Q z).work + .copyFree (allocOps s.size)).Within v v' ∧ s.size ≤ v ∧ z.e.peak ≤ t) :
    (C.anc s z a b).toStmt.Takes t (v + o) (v' + k) :=
  h.fresh side

end Crypto.Lang.Stmt.Takes
