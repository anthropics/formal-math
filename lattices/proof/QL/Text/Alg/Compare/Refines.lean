/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Padding
public import QL.Text.Alg.Cost.Events

/-! # A text that costs at most a multiple of another -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β γ δ σ ω : Type} {ans : AllowedAnswers S} {n m K L : ℕ} {a : α} {t : Alg S α}
  {u : Alg S β}

/-- The algorithm `u` costs at most `K` times as much as `t`, and returns `φ a` where `t` returns `a`. -/
@[expose] def Refines (ans : AllowedAnswers S) (K : ℕ) (u : Alg S β) (t : Alg S α) (φ : α → β) : Prop :=
  ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) (x : ℝ≥0∞) f μ, E.Good ans →
    u.wp (E.price x) x f μ ≤ K * x + t.wp (E.price (K * x)) (K * x) (fun a => f (φ a)) μ

private theorem price_le {_ : Marking (ω → ℝ≥0∞)} {E : FnT S ω} {x y c : ℝ≥0∞} {f g : α → ω → ℝ≥0∞} (hE : E.Good ans)
    (le : x ≤ y) (h : ∀ a, t.Out ans a → ∀ μ, f a μ ≤ c + g a μ) (μ) :
    t.wp (E.price x) x f μ ≤ c + t.wp (E.price y) y g μ :=
  wp_le_apply (hE.price _) le (fun _ _ _ _ => add_le_add_left le _) h μ

private theorem scale {x : ℝ≥0∞} (h : n ≤ m) : n * x ≤ m * x := by gcongr

private theorem scale_succ {x : ℝ≥0∞} (h : n + 1 ≤ (m + 1) * K) : (n + 1) * x ≤ (m + 1) * (K * x) := by
  rw [← mul_assoc]
  gcongr
  exact_mod_cast h

private theorem split (K L : ℕ) (x : ℝ≥0∞) : (K + L : ℕ) * x = K * x + L * x := by rw [Nat.cast_add, add_mul]

namespace Refines

variable {φ : α → β} {ψ : γ → δ}

theorem mono (h : Refines ans K u t φ) (e : K ≤ L) : Refines ans L u t φ := fun ω _ E x f m hE =>
  (h ω _ E x f m hE).trans (add_le_add (by gcongr) (wp_price_mono_apply hE (by gcongr) m))

/-- Equal costs. -/
theorem of_le (h : ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) x f m, E.Good ans →
    u.wp E x f m ≤ t.wp E x (fun a => f (φ a)) m) : Refines ans 1 u t φ := by
  intro ω _ E x f m hE
  rw [Nat.cast_one, one_mul]
  exact (h ω _ _ x f m (hE.price x)).trans le_add_self

theorem refl : Refines ans 1 t t fun a => a := of_le fun _ _ _ _ _ _ _ => le_rfl

theorem trans {v : Alg S γ} {ψ : γ → α} (h : Refines ans K u t φ) (h' : Refines ans L t v ψ) :
    Refines ans (K * (L + 1)) u v fun c => φ (ψ c) := fun ω _ E x f μ hE => by
  have e : ((K * (L + 1) : ℕ) : ℝ≥0∞) * x = K * x + L * (K * x) := by push_cast; ring
  refine (h ω _ E x f μ hE).trans ((add_le_add_right (h' ω _ E _ _ μ hE) _).trans ?_)
  rw [← add_assoc, ← e]
  exact add_le_add_right (wp_price_mono_apply hE (e ▸ le_add_self) μ) _

theorem bind {k : β → Alg S δ} {k' : α → Alg S γ} (h : Refines ans K u t φ)
    (h' : ∀ a, t.Out ans a → Refines ans L (k (φ a)) (k' a) ψ) : Refines ans (K + L) (u.bind k) (t.bind k') ψ := by
  intro ω _ E x f μ hE
  let y := ((K + L : ℕ) : ℝ≥0∞) * x
  have second a (o : t.Out ans a) μ :
      (k (φ a)).wp (E.price x) x f μ ≤ L * x + (k' a).wp (E.price y) y (fun c => f (ψ c)) μ :=
    (h' a o ω _ E x f μ hE).trans (add_le_add_right (wp_price_mono_apply hE (scale (L.le_add_left K)) μ) _)
  refine (h ω _ E x _ μ hE).trans
    ((add_le_add_right (price_le (y := y) hE (scale (K.le_add_right L)) second μ) _).trans_eq ?_)
  rw [← add_assoc, ← split]
  rfl

theorem charge (h : n ≤ K * (m + 1)) : Refines ans (K + 1) (charge n (φ a)) (charge m a) φ := by
  intro _ _ _ _ _ _ _
  rw [wp_charge_apply, wp_charge_apply]
  exact le_add_left (add_le_add_left (scale_succ (by nlinarith)) _)

theorem pure_charge : Refines ans 0 (.pure (φ a)) (.charge m a) φ := by
  intro _ _ _ _ _ _ _
  rw [wp_charge_apply]
  exact le_add_left le_add_self

theorem charge_pure (h : n < K) : Refines ans K (.charge n (φ a)) (.pure a) φ := by
  intro _ _ _ _ _ _ _
  rw [wp_charge_apply, ← Nat.cast_succ]
  exact add_le_add_left (scale h) _

theorem after (le : n ≤ L * (m + 1)) (h : Refines ans K u t φ) :
    Refines ans (K + L + 1) (after n u) (after m t) φ := by
  intro ω _ E x f μ hE
  rw [wp_after_apply, wp_after_apply, add_left_comm]
  exact add_le_add (scale_succ (by nlinarith)) (h.mono (by omega) ω _ E x f μ hE)

/-- `u` takes `c` events more than `t`, for which the cost `n` at the start pays. -/
theorem after_of_store {c : ℕ} (le : c ≤ L * (n + 1))
    (h : ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) (x : ℝ≥0∞) f μ, E.Good ans →
      u.wp (E.price x) x f μ ≤ c * x + t.wp (E.price (K * x)) (K * x) (fun a => f (φ a)) μ) :
    Refines ans (K + L + 1) (.after n u) (.after n t) φ := by
  intro ω _ E x f μ hE
  rw [wp_after_apply, wp_after_apply]
  refine le_add_left ((add_le_add_right (h ω _ E x f μ hE) _).trans ?_)
  have start : (n + 1) * x + c * x ≤ (n + 1) * ((K + L + 1 : ℕ) * x) := by
    rw [← add_mul, ← mul_assoc]
    gcongr
    norm_cast
    nlinarith [Nat.zero_le ((n + 1) * K)]
  rw [← add_assoc]
  exact add_le_add start (wp_price_mono_apply hE (scale (by omega)) μ)

theorem after_left (h : Refines ans K u t φ) : Refines ans (K + n + 1) (.after n u) t φ := fun ω _ E x f μ hE => by
  rw [wp_after_apply]
  refine (add_le_add_right (h ω _ E x f μ hE) _).trans ?_
  rw [← add_assoc]
  exact add_le_add (le_of_eq (by push_cast; ring)) (wp_price_mono_apply hE (scale (by omega)) μ)

theorem charge_bind {k : γ → Alg S α} {c : γ} : Refines ans 1 ((Alg.charge n c).bind k) (.after n (k c)) fun a => a :=
  of_le fun _ _ _ _ _ _ _ => le_rfl

/-- A cost may be paid earlier. -/
theorem early : Refines ans 1 (t.bind fun a => .charge n a) (.after n t) fun a => a := by
  refine of_le fun _ _ _ _ _ μ hE => ?_
  rw [wp_after_apply]
  exact wp_le_add_apply hE (fun _ _ _ => (wp_charge_apply ..).le) μ

/-- One more event at the end. -/
theorem tick : Refines ans 1 (t.bind fun a => .charge 0 (φ a)) t φ := fun _ _ _ x _ μ hE => by
  rw [Nat.cast_one, one_mul]
  exact wp_le_add_apply (hE.price x) (fun a _ μ => (wp_charge_apply ..).trans_le (by simp)) μ

end Refines

/-- Without calls and records, only the output counts. -/
theorem Sure.wp_le_of_quiet (sure : t.Sure ans (· = a)) (quiet : t.Asks ans ⊥) (E : FnT S ω)
    (f : α → ω → ℝ≥0∞) (μ : ω) : t.wp E 0 f μ ≤ f a μ := by
  refine (wp_le_of_states (g := (f · μ)) (· = μ) (good_on ans 0).top (fun q o => (quiet q o).elim)
    (fun _ _ _ e => e ▸ le_rfl) rfl).trans (wp_le_const fun b o => ?_)
  rw [sure b (o.mono fun _ _ => Laws.ans_on.1)]

theorem Sure.refines_charge {t : Alg noInterface α} {b : β} {T : ℕ} (h : t.Sure ⊤ (· = a))
    (e : t.events (.on ⊤) ≤ (K * (T + 1) : ℕ)) (silent : t.Silent ⊤) :
    Alg.Refines ⊤ K t (charge T b) fun _ => a := fun ω _ E x f m hE => by
  have value := h.wp_le_of_quiet nofun E f m
  rw [wp_charge_apply]
  grw [wp_price_le_add hE e, E.price_zero, silent ω _ E f m hE, value]
  push_cast
  exact le_add_left (le_of_eq (by ring))

end QL.Alg
