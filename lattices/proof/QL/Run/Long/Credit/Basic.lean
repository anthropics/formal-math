/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Basic
public import QL.Text.Alg.Compare.Alike

/-! # Events that pay for long queries and outputs -/

public section

open scoped ENNReal

namespace QL.Alg

/-- A call costs `y`, and `x` for each symbol of a long query. -/
noncomputable abbrev _root_.QL.FnT.byLength {S : Interface} {ω : Type} [SigBig S] (E : FnT S ω) (x y : ℝ≥0∞) :
    FnT S ω := fun q g m => y + (SigBig.q q).length * x + E q g m

theorem _root_.QL.Fn.Good.byLength {S : Interface} {ω : Type} [SigBig S] {ans : AllowedAnswers S} {E : FnT S ω}
    (hE : E.Good ans) (x y) : (E.byLength x y).Good ans := hE.extra fun q => y + (SigBig.q q).length * x

/-- The amount `c` at the start and `K` for each event pay for the lengths of the long queries of `t` and for the size
of its output. -/
@[expose] def Credit {S : Interface} {α : Type} [SigBig S] (ans : AllowedAnswers S) (c K : ℕ) (t : Alg S α)
    (size : α → ℕ) : Prop :=
  ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) (x y : ℝ≥0∞) f μ, E.Good ans →
    t.wp (E.byLength x y) y (fun a m => size a * x + f a m) μ ≤
      c * x + t.wp (E.price (y + K * x)) (y + K * x) f μ

/-- The amount at the start is that for an event. -/
@[expose] def Pays {S : Interface} {α : Type} [SigBig S] (ans : AllowedAnswers S) (K : ℕ) (t : Alg S α)
    (size : α → ℕ) : Prop := t.Credit ans K K size

variable {S S' : Interface} [SigBig S] [SigBig S'] {α β σ ρ ω : Type} {ans : AllowedAnswers S} {E : FnT S ω}
  {x y : ℝ≥0∞} {_ : Marking (ω → ℝ≥0∞)} {c n K L : ℕ} {a : α} {s : σ} {t : Alg S α} {k : α → Alg S β}
  {size size' : α → ℕ}

private theorem wp_price_le_charged (hE : E.Good ans) {f g : α → ω → ℝ≥0∞} {d : ℝ≥0∞}
    (e : ∀ a, t.Out ans a → ∀ m, f a m ≤ d + g a m) (m) : t.wp (E.price y) y f m ≤ d + t.wp (E.byLength x y) y g m :=
  wp_le_apply (hE.byLength x y) le_rfl (fun _ _ _ _ => add_le_add_left le_self_add _) e m

theorem Same.pays {u : Alg S α} (h : Same ans u t) (hu : u.Pays ans K size) : t.Pays ans K size := by
  intro ω _ E x y f m hE
  rw [← h _ _ _ _ _ _ (hE.byLength x y), ← h _ _ _ _ _ _ (hE.price _)]
  exact hu ω _ E x y f m hE

theorem Pays.credit (h : t.Pays ans K size) : t.Credit ans K K size := h

theorem Credit.mono {c' K' : ℕ} (h : t.Credit ans c K size) (hc : c ≤ c') (hK : K ≤ K') : t.Credit ans c' K' size :=
  fun ω _ E x y f m hE => (h ω _ E x y f m hE).trans (add_le_add (by gcongr) (wp_price_mono_apply hE (by gcongr) m))

theorem Credit.of_le {size' : α → ℕ} {d : ℕ} (h : t.Credit ans c K size) (e : ∀ a, t.Out ans a → size' a ≤ d + size a) :
    t.Credit ans (d + c) K size' := by
  intro ω _ E x y f m hE
  have smaller a (o : t.Out ans a) m : size' a * x + f a m ≤ d * x + (size a * x + f a m) := by
    rw [← add_assoc, ← add_mul, ← Nat.cast_add]
    gcongr
    exact e a o
  refine (wp_le_add_apply (hE.byLength x y) smaller m).trans ?_
  rw [Nat.cast_add, add_mul, add_assoc]
  exact add_le_add_right (h ω _ E x y f m hE) _

theorem Credit.pays (h : t.Credit ans c K size) : t.Pays ans (max c K) size := h.mono (le_max_left ..) (le_max_right ..)

theorem Credit.pure (h : size a ≤ c) : (Alg.pure a : Alg S α).Credit ans c K size := by
  intro _ _ _ _ _ _ _ _
  simp only [wp_pure]
  gcongr

theorem Credit.after (h : t.Credit ans c K size) (le : c ≤ K * (n + 2)) : (Alg.after n t).Pays ans K size := by
  intro ω _ E x y f m hE
  rw [wp_after_apply, wp_after_apply]
  refine (add_le_add_right ((h.mono le le_rfl) ω _ E x y f m hE) _).trans_eq ?_
  push_cast; ring

theorem Credit.scale (h : t.Credit ans c K size) (d : ℕ) (hd : 1 ≤ d) :
    t.Credit ans (d * c) (d * K) fun a => d * size a := by
  intro ω _ E x y f m hE
  have scaled := h ω ‹_› E (d * x) y f m hE
  simp only [← mul_assoc, mul_comm _ (d : ℝ≥0∞), ← Nat.cast_mul] at scaled
  refine le_trans (wp_mono_fn_apply (hE.byLength (d * x) y) le_rfl (fun q _ _ _ => add_le_add_left ?_ _) m) scaled
  gcongr
  exact le_mul_of_one_le_left' (Nat.one_le_cast.2 hd)

/-- What the first part has paid for is the credit of the second. -/
theorem Credit.bind {size' : β → ℕ} (h : t.Credit ans c K size)
    (h' : ∀ a, t.Out ans a → (k a).Credit ans (size a) K size') : (t.bind k).Credit ans c K size' := by
  intro ω _ E x y f m hE
  exact (wp_mono_apply (hE.byLength x y) (fun a o m => h' a o ω _ E x y f m hE) m).trans (h ω _ E x y _ m hE)

/-- Each round has the credit `Φ` and leaves the credit for the next. -/
theorem Credit.loop {b : σ → Alg S (σ ⊕ α)} (Φ : σ → ℕ)
    (h : ∀ s', Reach ans b s s' → (b s').Credit ans (Φ s' + K) K (Sum.elim Φ size)) :
    (Alg.loop b s).Credit ans (Φ s) K size := by
  intro ω _ E x y f m hE
  let rest (s' : σ) := (Alg.loop b s').wp (E.price (y + K * x)) (y + K * x) f
  refine wp_loop_le_of_inv_apply (hE.byLength x y) (Reach ans b s) (fun s' m => Φ s' * x + rest s' m) .refl
    (fun _ _ => .tail) (fun s' r m => ?_) m
  have round := h s' r ω ‹_› E x y (Sum.elim rest f) m hE
  refine (add_le_add_right ((wp_mono_apply (hE.byLength x y) ?_ m).trans round) _).trans_eq ?_
  · rintro (_ | _) _ _ <;> exact le_rfl
  · rw [show rest s' m = _ from wp_loop_eq_apply (hE.price (y + K * x)) b f s' m]
    push_cast; ring

/-- The credit is spent on time: `t` pays for `size a` events after its output `a`. -/
theorem Credit.spend {f} (h : t.Credit ans c K size) (hE : E.Good ans) (m) :
    t.wp (E.price x) x (fun a m => size a * x + f a m) m ≤
      c * x + t.wp (E.price ((K + 1 : ℕ) * x)) ((K + 1 : ℕ) * x) f m := by
  rw [Nat.cast_succ, add_one_mul, add_comm _ x]
  refine (wp_price_le_charged (x := x) (d := 0) hE (fun _ _ _ => le_add_self) m).trans ?_
  rw [zero_add]
  exact h ω _ E x x f m hE

/-- After some records an algorithm returns, or it has an event. -/
private theorem eventless {S : Interface} [Marking (ω → ℝ≥0∞)] (t : Alg S α) : ∃ vs : List BinaryTree,
    (∃ a, ∀ (E : FnT S ω) x f, t.wp E x f = vs.foldr Marking.mark (f a)) ∨
      ∀ (E : FnT S ω) f, t.wp (E.price ⊤) ⊤ f = vs.foldr Marking.mark ⊤ := by
  induction t with
  | pure a => exact ⟨[], .inl ⟨a, fun _ _ _ => rfl⟩⟩
  | note v => exact ⟨[v], .inl ⟨(), fun _ _ _ => rfl⟩⟩
  | ask q => exact ⟨[], .inr fun _ _ => funext fun _ => top_add _⟩
  | bind t k ih ih' =>
    obtain ⟨vs, ⟨a, h⟩ | h⟩ := ih
    · obtain ⟨ws, ⟨b, h'⟩ | h'⟩ := ih' a
      · exact ⟨vs ++ ws, .inl ⟨b, fun _ _ _ => by rw [wp_bind, h, h', List.foldr_append]⟩⟩
      · exact ⟨vs ++ ws, .inr fun _ _ => by rw [wp_bind, h, h', List.foldr_append]⟩
    · exact ⟨vs, .inr fun _ _ => h ..⟩
  | loop b s => exact ⟨[], .inr fun _ _ => funext fun m => top_le_iff.1 (Event.le_wp_apply (t := loop b s) trivial m)⟩

theorem Pays.of_after (h : (Alg.after n t).Pays ans K size) : t.Credit ans (K * (n + 2)) K size := by
  intro ω _ E x y f m hE
  have finite (y) (hy : y ≠ ⊤) : t.wp (E.byLength x y) y (fun a m => size a * x + f a m) m ≤
      (K * (n + 2) : ℕ) * x + t.wp (E.price (y + K * x)) (y + K * x) f m := by
    have paid := h ω ‹_› E x y f m hE
    rw [wp_after_apply, wp_after_apply] at paid
    refine ENNReal.le_of_add_le_add_left (a := (n + 1) * y) (by finiteness) (paid.trans_eq ?_)
    push_cast; ring
  obtain rfl | hy := eq_or_ne y ⊤
  · obtain ⟨vs, ⟨a, returns⟩ | infinite⟩ := eventless (ω := ω) t
    · have free := finite 0 ENNReal.zero_ne_top
      rwa [returns, returns] at free ⊢
    · have same : E.byLength x ⊤ = E.price ⊤ := by funext q g m; simp [Fn.price_apply]
      refine le_add_left (le_of_eq ?_)
      rw [top_add, infinite, ← infinite E fun a m => size a * x + f a m, ← same]
  · exact finite y hy

namespace Pays

theorem mono (h : Pays ans K t size) (e : K ≤ L) : Pays ans L t size := h.credit.mono e e

theorem of_le (h : Pays ans K t size) (e : ∀ a, t.Out ans a → size' a ≤ size a) : Pays ans K t size' :=
  (h.credit.of_le (d := 0) (by simpa using e)).mono (zero_add K).le le_rfl

/-- The use of `Pays`: a multiple of the size of the output is spent afterward. -/
theorem spend (h : Pays ans K t size) (hE : E.Good ans) {f g : α → ω → ℝ≥0∞} {c : ℝ≥0∞}
    (e : ∀ a, t.Out ans a → ∀ m, f a m ≤ c + (size a * x + g a m)) (m) :
    t.wp (E.price y) y f m ≤ c + (K * x + t.wp (E.price (y + K * x)) (y + K * x) g m) :=
  (wp_price_le_charged hE e m).trans (add_le_add_right (h ω _ E x y g m hE) _)

/-- Short queries and outputs. -/
theorem _root_.QL.Alg.Credit.of_bound {c : ℕ} (hq : t.Asks ans fun q => (SigBig.q q).length ≤ K)
    (ho : t.Sure ans (size · ≤ c)) : t.Credit ans c K size := by
  intro _ _ _ _ _ _ m hE
  refine wp_le_apply (hE.price _) le_self_add (fun q o _ _ => ?_) (fun a o _ => ?_) m
  · refine add_le_add_left (add_le_add_right ?_ _) _
    gcongr
    exact hq q o
  · gcongr
    exact ho a o

theorem of_bound (hq : t.Asks ans fun q => (SigBig.q q).length ≤ K) (ho : t.Sure ans (size · ≤ K)) :
    Pays ans K t size := Credit.of_bound hq ho

theorem charge (h : size a ≤ K * (n + 1)) : Pays ans K (charge n a) size := by
  intro _ _ _ x y f m _
  have short : (size a : ℝ≥0∞) ≤ (n + 1) * K := by rw [mul_comm]; exact_mod_cast h
  rw [wp_charge_apply, wp_charge_apply, mul_add, ← mul_assoc, add_assoc]
  exact le_add_left (by gcongr)

theorem size_of_charge (h : Pays ans K (.charge n a) size) : size a ≤ K * (n + 2) := by
  have paid := h Unit .unseen (fun _ _ _ => 0) 1 0 0 () ⟨fun _ _ _ _ _ _ => zero_le⟩
  rw [wp_charge_apply, wp_charge_apply] at paid
  simp only [mul_zero, mul_one, zero_add, Pi.zero_apply, add_zero] at paid
  rw [show K * (n + 2) = K + (n + 1) * K by ring]
  exact_mod_cast paid

theorem bind {size' : β → ℕ} (h : Pays ans K t size) (hk : ∀ a, t.Out ans a → Pays ans L (k a) size') :
    Pays ans (K + L) (t.bind k) size' := by
  have first : t.Credit ans (L + K) K fun _ => L := h.credit.of_le fun _ _ => Nat.le_add_right ..
  exact (first.mono (add_comm ..).le (Nat.le_add_right ..)).bind fun a o => (hk a o).credit.mono le_rfl (by omega)

end Pays

/-- The outputs are not much longer than the longest run. -/
theorem Pays.size_le (p : Pays ans K t size)
    (e : t.events (.on ans) ≤ n) (o : t.Out ans a) : size a ≤ K * (n + 1) := by
  have good := (good_on ans 0).toT
  have paid := (wp_mono_fn_apply (good.byLength ..) le_rfl (fun _ _ _ _ => le_add_self) ()).trans
      (p Unit .unseen _ 1 0 0 () good)
  rw [wp_toT, show Fn.price (Fn.toT _) _ = Fn.toT (Fn.price _ _) from rfl, wp_toT] at paid
  have scaled := wp_mul (t := t) (E := ((Laws.on ans).fn 0).price (0 + K * 1)) (τ := 0 + K * 1) (τ' := 1) (c := K)
    (f := 0) ((good_on ans 0).price _) (good_on ans 1) (by simp) fun q f => by
      simpa [Fn.price, Laws.fn] using Laws.fn_mul (L := .on ans) (p := 1) (q := q) (f := f) K
  rw [smul_zero] at scaled
  have bound := (o.le_wp_on.trans paid).trans (add_le_add_right (scaled.trans (mul_le_mul_right e _)) _)
  simp only [mul_one, Pi.zero_apply, add_zero] at bound
  rw [mul_add, mul_one, add_comm]
  exact_mod_cast bound

end QL.Alg
