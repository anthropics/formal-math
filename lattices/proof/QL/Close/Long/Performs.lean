/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.Logged
import QL.Tree.Bits

/-! # A program on long data executes its text -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto
open Machine (good_deaf)

/-- One program, valued as in `Big.exists_loud`; it executes the text. -/
theorem Big.exists_performs {ι : Type} {sz : ι → ℕ} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {M : ι → ℕ∞} {S : ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (β i)} {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))}
    {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} {a : ι → ℕ} (ht : Big (bare sz) (fun i => [enc (x i)]) M ans t)
    (ha : PBd (bare sz) a) (hh : Server (bare sz) (fun i => (t i).Asked (ans i)) rans h)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q)) :
    ∃ᵈ (s : Source) (c : ℕ × ℕ), ∀ i (Ω : Type) (ar : Arity Ω Empty) (X : Outside ar.qsig) (xc : Ext Ω)
      (SA : ℕ), Tape.Lends xc X SA → ∀ R N : ℕ, (∀ b q n, X.ok b q n → X.time b q n ≤ N) →
      M i ≤ R ∨ (t i).events (.on (ans i)) ≤ R ∧ Tape.Within (X.stretch 0) (ans i) (t i) (h i) (rans i) (a i) R →
      ∃ ρ z room : ℕ, 1 ≤ ρ ∧ ρ ≤ z ∧ bodyConst s.width s.code + 10 ≤ z ∧ 6 * z ≤ Machine.roundsAt c (sz i) ∧
        z + room ≤ (R + bitSize (x i) + (R + N + bitSize (x i)).log2 + 1) * Machine.roundsAt c (sz i) + 3 * SA ∧
        (∀ (ω : Type) (V : FnT (effSig ar.qsig) ω) τ E (f : β i → ω → ℝ≥0∞) μ, V.Good ⊤ →
          Worth X V (τ * ρ) (ans i) (t i) (h i) (rans i) (a i) E →
          Priced (s.prog xc) [(wordsOf (x i)).length] (wordsOf (x i)) room V τ (fun l μ => said (f · μ) l) μ
            (z * τ * (bitSize (x i) + 1) + (t i).wp (E.price (z * τ)) (z * τ) f μ)) ∧
        ∀ [DecidableEq Ω] fair D,
          (Displays fair D (ans i) X (t i) (h i) (rans i) (a i) → Performs fair D (ans i) (s.prog xc) (x i) (t i)) ∧
          (∀ bad, Displays fair D (ans i) X (t i) (h i) (rans i) (a i) (fun goal => D.along (ans i) (Toward goal) bad) →
            Obeys fair D (ans i) bad (s.prog xc) (x i) (t i)) ∧
          ∀ E (shows : Displays fair D (ans i) X (t i) (h i) (rans i) (a i) E),
            Traced fair shows.closed (s.loud xc) (x i) (t i) E := by
  obtain ⟨s, c, ready⟩ := ht.exists_loud ha hh sure
  obtain ⟨B, -, fits⟩ := ht.fitAll
  obtain ⟨k, -, pays⟩ := ht.pays
  refine ⟨s, c, fun i Ω ar X xc SA hx R N hN mem => ?_⟩
  obtain ⟨ρ, z, room, one, round, short, event, space, priced⟩ := ready i Ω ar X xc SA hx R N hN
  refine ⟨ρ, z, room, one, round, short, event, space, fun ω V τ E f μ hV W =>
    ((priced ω _ _ τ E f μ (good_deaf hV) keeps_deaf (mem.imp_right fun m => m.2.loud (good_deaf hV) μ) W.loud).priced
      (good_deaf hV)).silence hV, fun fair D => ?_⟩
  let m := 2 * ((B i + k i) * (R + 1))
  have small y (o : (t i).Out (ans i) y) : bitSize y < m := by
    have len : bitSize y + 1 = 2 * leafCount y := length_bitsOf y
    have : leafCount y ≤ B i * (R + 1) ∨ leafCount y ≤ k i * (R + 1) :=
      mem.imp (fun m => Nat.cast_le.1 ((fits i y o).trans (show _ ≤ ((_ : ℕ) : ℕ∞) by push_cast; gcongr)))
        fun m => (pays i).size_le m.1 o
    simp only [m, Nat.add_mul]; omega
  have free {E} (shows : Displays fair D (ans i) X (t i) (h i) (rans i) (a i) E) T goal
      (good : ∀ e ∈ goal, fair e) {u f}
      (same : Mimics (ans i) (t i) u) (zero : @wp _ _ _ _ (shows.closed.marking ⊤) (E goal) 0 _ u f [] = 0) :
      Priced (s.loud xc) [(wordsOf (x i)).length] (wordsOf (x i)) room (logging (Toward goal) T) 0
        (fun l μ => said (f · μ) l) [] 0 := by
    let _ := shows.closed.marking ⊤
    have worth := shows.worth T goal good
    have run := (priced _ ‹_› _ 0 _ f [] good_logging (keeps_logging shows.closed shows.notes)
      (mem.imp_right fun m => m.2.loud good_logging []) (zero_mul (ρ : ℝ≥0∞) ▸ worth)).priced good_logging
    rwa [mul_zero, zero_mul, zero_add, Fn.price_zero, same _ _ _ _ _ worth.good, zero] at run
  refine ⟨fun shows u same => ⟨m, Priced.executes fun T goal good => ⟨_, free shows T goal good same ?_⟩⟩,
    fun bad shows u same => ⟨m, Priced.executes_unless fun T goal good right => ⟨_, free shows T goal good same ?_⟩⟩,
    fun _ shows T goal good _ zero => ⟨_, free shows T goal good .refl zero⟩⟩
  · exact shows.closed.wp_eq_zero (fun _ _ => trivial) fun l y o shown =>
      fine_eq_zero.2 ⟨shown, small y (same.out.2 o)⟩
  · exact shows.closed.wp_along (fun _ v _ now note => toward_note v now (shows.notes ▸ note)) List.nil_prefix
      (fun l strays toward => right ⟨good, l, strays, toward⟩) fun l y shown _ => fine_eq_zero.2
        ⟨shown, small y (same.out.2 (shown.out (Display.answers_within _)))⟩

end QL
