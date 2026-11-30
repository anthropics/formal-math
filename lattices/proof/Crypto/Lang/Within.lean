/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Measured
public import Crypto.Asm.Within

/-! # One statement measured against another -/

public section

namespace Crypto.Lang.Stmt

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {k l o c p s a : ℕ}
  {e : Env → Asm.Code Ω Ξ} {S S' T T' U : Stmt Θ R W Q}

/-- The operations and calls of `S` are at most `k` times those of `T`, its other measures at most those of `T`, each
plus the number given; its code is at most `2 k` times that of `T`, plus `e`. -/
structure Within (k o c p s a : ℕ) (e : Env → Asm.Code Ω Ξ) (S T : Stmt Θ R W Q) : Prop where
  pos : 0 < k
  ops : S.ops ≤ k * T.ops + o
  calls : S.calls 1 ≤ k * T.calls 1 + c
  peak : S.peak ≤ T.peak + p
  stack : S.stack ≤ T.stack + s
  ancillas : S.ancillas ≤ T.ancillas + a
  code : ∀ E, Asm.Code.Within k (e E) (S.code E) (T.code E)

/-- The same with nothing added. -/
abbrev Below (k : ℕ) (S T : Stmt Θ R W Q) : Prop := Within k 0 0 0 0 0 (fun _ => .skip) S T

namespace Within

private theorem le_mul (hk : 0 < k) (x : ℕ∞) : x ≤ k * x := le_mul_of_one_le_left' (by exact_mod_cast hk)

/-- A rule from the bound for the operations and the rule for the code: the rest is arithmetic. -/
local macro "within " ops:term ", " code:term : tactic => `(tactic| (
  refine ⟨?_, $ops, ?_, ?_, ?_, ?_, $code⟩ <;>
  grind [cases eager Within, cases eager Measured, Stmt.calls, Stmt.peak, Stmt.stack, Stmt.ancillas, Nat.mul_add]))

theorem refl (hk : 0 < k) : S.Below k S :=
  ⟨hk, le_add_right (le_mul hk _), Nat.le_mul_of_pos_left _ hk, le_rfl, le_rfl, le_rfl, fun _ => .refl hk⟩

/-- A statement in the place of `skip`. -/
theorem hole (h : Measured S o c p s a) : Within 1 o c p s a S.code S .skip := by
  within le_add_left h.ops, fun _ => .hole

theorem measured {o' c' p' s' a' : ℕ} (h : Within k o c p s a e S T) (h' : Measured T o' c' p' s' a') :
    Measured S (k * o' + o) (k * c' + c) (p' + p) (s' + s) (a' + a) := by
  have calls := Nat.mul_le_mul_left k h'.calls
  refine ⟨by grw [h.ops, h'.ops]; norm_cast, ?_, ?_, ?_, ?_⟩ <;> grind [cases eager Within, cases eager Measured]

private theorem add_ops (h : Within k o c p s a e S T) (x : ℕ∞) : x + S.ops ≤ k * (x + T.ops) + o := by
  grw [mul_add, add_assoc, ← h.ops, ← le_mul h.pos x]

theorem left (h : Within k o c p s a e S T) (h' : S'.Below k T' := by exact .refl (by decide)) :
    Within k o c p s a e (S.seq S') (T.seq T') := by
  within (by simpa [static, mul_add, add_right_comm] using add_le_add h.ops h'.ops),
    fun E => (h.code E).left (h'.code E)

theorem right (h' : Within k o c p s a e S' T') (h : S.Below k T := by exact .refl (by decide)) :
    Within k o c p s a e (S.seq S') (T.seq T') := by
  within (by simpa [static, mul_add, add_assoc] using add_le_add h.ops h'.ops),
    fun E => (h.code E).right (h'.code E)

private theorem max_ops (h : Within k o c p s a e S T) (x y : ℕ∞) : x + max y S.ops ≤ k * (x + max y T.ops) + o := by
  rw [mul_add, add_assoc]
  refine add_le_add (le_mul h.pos x) (max_le (le_add_right ?_) (h.ops.trans (by gcongr; exact le_max_right ..)))
  exact (le_max_left ..).trans (le_mul h.pos _)

theorem ite_left {b} (h : Within k o c p s a e S T) : Within k o c p s a e (ite b S U) (ite b T U) := by
  have calls : U.calls 1 ≤ k * U.calls 1 := Nat.le_mul_of_pos_left _ h.pos
  have branches := Nat.mul_max_mul_left k (T.calls 1) (U.calls 1)
  within (by simpa only [static, max_comm U.ops] using h.max_ops _ U.ops), fun _ => (h.code _).ite_left _

theorem ite_right {b} (h : Within k o c p s a e S T) : Within k o c p s a e (ite b U S) (ite b U T) := by
  have calls : U.calls 1 ≤ k * U.calls 1 := Nat.le_mul_of_pos_left _ h.pos
  have branches := Nat.mul_max_mul_left k (T.calls 1) (U.calls 1)
  within h.max_ops _ _, fun _ => (h.code _).ite_right _

theorem letR {κ} {x : Exp R W κ} {S T : Stmt Θ (κ :: R) W Q} (h : Within k o c p s a e S T) :
    Within k o c p s a (fun E => e (x.envR E)) (letR x S) (letR x T) := by
  within h.add_ops _, fun _ => .right (.refl h.pos) (h.code _)

theorem letW {κ} {x : Exp R W κ} {S T : Stmt Θ R (κ :: W) Q} (h : Within k o c p s a e S T) :
    Within k o c p s a (fun E => e (x.envW E)) (letW x S) (letW x T) := by
  within h.add_ops _, fun _ => .right (.refl h.pos) (h.code _)

theorem invoke {σ : Actuals R W Q R' W' Q'} {b} {S T : Stmt Θ R' W' Q'} (h : Within k o c p s a e S T) :
    Within k o c p s a (fun E => e ((σ.slots E).env E)) (invoke σ b S) (invoke σ b T) := by
  within h.add_ops _, fun _ => (h.code _).andThen _

theorem each {n} {z : Sz R W n} {σ : LoopArgs R W Q n R' W' Q'} {b} {S T : Stmt Θ R' W' Q'}
    (h : Within k o c p s a e S T) : Within k (n * o) (n * c) p s a
      (fun E => e ((σ.slots E (z.e.erase E)).env E)) (each z σ b S) (each z σ b T) := by
  have calls : n * S.calls 1 ≤ k * (n * T.calls 1) + n * c := (Nat.mul_le_mul_left n h.calls).trans_eq (by ring)
  have ops (setup round : ℕ∞) :
      setup + n * (round + S.ops) ≤ k * (setup + n * (round + T.ops)) + (n * o : ℕ) := by
    grw [h.add_ops, mul_add _ setup, ← le_mul h.pos setup, Nat.cast_mul]
    exact le_of_eq (by ring)
  have peak : max (σ.setup z).peak S.peak ≤ max (σ.setup z).peak T.peak + p :=
    max_le (le_add_right (le_max_left ..)) (h.peak.trans (Nat.add_le_add_right (le_max_right ..) p))
  exact ⟨h.pos, ops .., calls, peak, h.stack, h.ancillas, fun _ =>
    ((((h.code _).left (.refl h.pos)).andThen _).loop ..).andThen _⟩

/-- Two parts below the same statement. -/
theorem add (h : S.Below k T) (h' : S'.Below l T) : (S.seq S').Below (k + l) T := by
  within (by simpa [static, add_mul] using add_le_add h.ops h'.ops), fun E => (h.code E).add (h'.code E)

/-- A statement is below a sequence that begins with it. -/
theorem first : S.Below 1 (S.seq T) := by
  within (by simp [static]), fun _ => .first

/-- What is below the end of a sequence is below the sequence. -/
theorem last (h : S.Below 1 T) : S.Below 1 (S'.seq T) := by
  within h.ops.trans (by simp [static]), fun E => (h.code E).last

theorem skip (h : S.Below k T) : (S.seq .skip).Below k T := by
  within (add_zero _).trans_le h.ops, fun E => (h.code E).seq_skip

end Within

theorem Below.measured (h : S.Below k T) (h' : Measured T o c p s a) : Measured S (k * o) (k * c) p s a :=
  Within.measured h h'

end Crypto.Lang.Stmt
