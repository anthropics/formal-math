/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Credit.Basic

/-! # Further work for which a text has paid -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} [SigBig S] [SigBig S'] {α β σ ρ ω : Type} {ans : AllowedAnswers S} {E : FnT S ω}
  {x y : ℝ≥0∞} {_ : Marking (ω → ℝ≥0∞)} {c n K L : ℕ} {a : α} {s : σ} {t : Alg S α} {k : α → Alg S β}
  {size size' : α → ℕ}

theorem Pays.refines_bind (h : t.Pays ans K size) :
    Refines ans (K + 1) (t.bind fun a => Alg.after (size a) (k a)) (t.bind k) fun b => b := by
  intro ω _ E x f m hE
  let y := ((K + 1 : ℕ) : ℝ≥0∞) * x
  have second a m : (Alg.after (size a) (k a)).wp (E.price x) x f m ≤
      (1 + size a : ℕ) * x + (k a).wp (E.price y) y f m := by
    rw [wp_after_apply, add_comm 1, Nat.cast_succ (size a)]
    exact add_le_add_right (wp_price_mono_apply hE (le_mul_of_one_le_left' (by simp)) m) _
  have first : t.Credit ans (1 + K) K fun a => 1 + size a := h.credit.of_le fun _ _ => le_rfl
  refine (wp_mono_apply (hE.price x) (fun a _ => second a) m).trans ((first.spend hE m).trans_eq ?_)
  rw [add_comm 1 K]
  rfl

theorem Pays.bind_after {size' : β → ℕ} {L : ℕ} (h : t.Pays ans K size)
    (h' : ∀ a, t.Out ans a → (Alg.after (size a) (k a)).Pays ans L size') :
    (t.bind k).Pays ans ((L + 1) * (2 + K)) size' := by
  have first : t.Credit ans (2 + K) K fun a => 2 + size a := h.credit.of_le fun _ _ => le_rfl
  refine ((first.scale (L + 1) (by simp)).mono le_rfl (by gcongr; omega)).bind fun a o => ?_
  refine (h' a o).of_after.mono ?_ (by nlinarith)
  rw [add_comm 2]
  gcongr
  omega

/-- Each round takes the further time `e`, for which the credit `Φ` pays. -/
theorem Credit.refines_loop {b : σ → Alg S (σ ⊕ α)} (e Φ : σ → ℕ) {L : ℕ} (le : Φ s ≤ L * (n + 1))
    (h : ∀ s', Reach ans b s s' → ∃ c, (b s').Credit ans c K (Sum.elim Φ 0) ∧ e s' + 1 + c ≤ Φ s' + K) :
    Refines ans (K + 1 + L + 1) (Alg.after n (.loop (fun s => .after (e s) (b s)) s))
      (.after n (.loop b s)) fun a => a := by
  refine .after_of_store le fun ω _ E x f m hE => ?_
  let y := ((K + 1 : ℕ) : ℝ≥0∞) * x
  let rest (s' : σ) := (Alg.loop b s').wp (E.price y) y f
  refine wp_loop_le_of_inv_apply (b := fun s => Alg.after (e s) (b s)) (hE.price x) (Reach ans b s)
    (fun s' m => Φ s' * x + rest s' m) .refl (fun _ _ r o => r.tail (out_after.1 o)) (fun s' r m => ?_) m
  obtain ⟨c, credit, paid⟩ := h s' r
  have round : (b s').wp (E.price x) x (Sum.elim (fun s' m => Φ s' * x + rest s' m) f) m ≤
      c * x + (b s').wp (E.price y) y (Sum.elim rest f) m := by
    refine (wp_mono_apply (hE.price x) ?_ m).trans (credit.spend (f := Sum.elim rest f) hE m)
    rintro (_ | _) _ _ <;> simp
  have time : x + ((e s' + 1) * x + c * x) ≤ Φ s' * x + y := by
    rw [← add_mul, ← one_add_mul, ← add_mul]
    refine mul_le_mul_left ?_ x
    norm_cast
    omega
  have unfold : rest s' m = y + (b s').wp (E.price y) y (Sum.elim rest f) m := wp_loop_eq_apply (hE.price y) ..
  rw [wp_after_apply, unfold]
  calc _ ≤ x + ((e s' + 1) * x + (c * x + (b s').wp (E.price y) y (Sum.elim rest f) m)) := by gcongr
    _ ≤ _ := by
      rw [← add_assoc _ (c * x), ← add_assoc x, ← add_assoc _ y]
      gcongr

/-- Work after the second part that is proportional to the output of the first is paid by the first. -/
theorem Pays.refines_cleanup (h : t.Pays ans K size) :
    Refines ans (2 * (K + 2)) (t.bind fun a => (k a).bind fun b => .charge (size a) b) (t.bind k) fun b => b :=
  (Refines.refl.bind fun _ _ => .early).trans h.refines_bind

omit [SigBig S] in
/-- A loop on hidden states, with further work after each round, reaches no other states. -/
theorem Reach.of_work {b : σ → Alg S α} {next : σ → α → σ ⊕ ρ} {e : σ → α → ℕ} {p : Hid σ}
    (r : Reach ans (fun p : Hid σ => (b p.val).bind fun r => .charge (e p.val r) ((next p.val r).map Hid.mk Hid.mk))
      ⟨s⟩ p) :
    Reach ans (fun p => (b p).bind fun r => .pure (next p r)) s p.val := by
  refine r.inv (I := fun p => Reach ans (fun p => (b p).bind fun r => .pure (next p r)) s p.val) .refl ?_
  rintro ⟨p⟩ ⟨p'⟩ r ⟨a, o, out⟩
  refine r.tail ⟨a, o, ?_⟩
  have same := out_charge.1 out
  cases h : next p a <;> simp_all

/-- Each round `b p` is followed by the work `e p r` on its output `r`, for which the potential `Φ` pays. -/
theorem Pays.refines_rounds {b : σ → Alg S α} {next : σ → α → σ ⊕ ρ} (e : σ → α → ℕ) (Φ : σ → ℕ)
    (start : Φ s ≤ L * (n + 1))
    (pays : ∀ p, Reach ans (fun p => (b p).bind fun r => .pure (next p r)) s p → (b p).Pays ans K size)
    (work : ∀ p r, e p r + 1 + (next p r).elim Φ 0 ≤ Φ p + (c + 1) * size r) :
    Refines ans ((c + 1) * K + 1 + L + 1)
      (Alg.after n
        (.loop (fun p : Hid σ => (b p.val).bind fun r => .charge (e p.val r) ((next p.val r).map .mk .mk)) ⟨s⟩))
      (.after n (.loop (fun p => (b p).bind fun r => .pure (next p r)) s)) Hid.mk := by
  refine .after_of_store start fun ω _ E x f m hE => ?_
  let y := (((c + 1) * K + 1 : ℕ) : ℝ≥0∞) * x
  let rest (p : σ) := (Alg.loop (fun p => (b p).bind fun r => .pure (next p r)) p).wp (E.price y) y fun a => f ⟨a⟩
  let later (p : σ) (a : α) := Sum.elim rest (fun a => f ⟨a⟩) (next p a)
  refine wp_loop_le_of_inv_apply (hE.price x) (Reach ans _ (Hid.mk s)) (fun p m => Φ p.val * x + rest p.val m) .refl
    (fun _ _ => .tail) ?_ m
  rintro ⟨p⟩ r m
  have scaled := (pays p (Reach.of_work r)).credit.scale (c + 1) (by omega)
  have afterwards a m : (Alg.charge (S := S) (e p a) ((next p a).map Hid.mk Hid.mk)).wp (E.price x) x
      (Sum.elim (fun p m => Φ p.val * x + rest p.val m) f) m ≤
      Φ p * x + (((c + 1) * size a : ℕ) * x + later p a m) := by
    have paid := work p a
    rw [wp_charge_apply, ← add_assoc, ← add_mul]
    unfold later
    cases h : next p a
    · simp only [h, Sum.map_inl, Sum.elim_inl, ← add_assoc, ← add_mul] at paid ⊢
      gcongr ?_ * _ + _
      exact_mod_cast paid
    · simp only [h, Sum.map_inr, Sum.elim_inr, Pi.zero_apply, add_zero] at paid ⊢
      gcongr ?_ * _ + _
      exact_mod_cast paid
  have unfold : rest p m = y + (b p).wp (E.price y) y (later p) m := wp_loop_eq_apply (hE.price y) ..
  refine (add_le_add_right ((wp_le_add_apply (t := b p) (hE.price x) (fun a _ => afterwards a) m).trans
    (add_le_add_right (scaled.spend (f := later p) hE m) _)) _).trans_eq ?_
  rw [unfold, ← add_assoc, ← add_assoc, ← add_assoc]
  congr 1
  simp only [y]
  push_cast; ring

end QL.Alg
