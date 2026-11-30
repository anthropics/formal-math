/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Cost.Spends

/-! # Attempts that may return "failure" (`none`) -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β γ : Type} {ans : AllowedAnswers S} {L : Laws S} {E : Fn S} {ok : S.Query → Prop}
  {p : S.Query → ℝ≥0∞} {τ T r r' : ℝ≥0∞}
  {N : ℕ} {t : Alg S (Option α)} {l : List β} {f : β → Alg S (Option γ)} {k : α → Alg S (Option γ)}

section
variable {f : β → Alg S (Option α)}

theorem sure_firstSome {P : α → Prop} (h : ∀ x ∈ l, (f x).Sure ans fun o => ∀ a ∈ o, P a) :
    (firstSome l f).Sure ans fun o => ∀ a ∈ o, P a := by
  rintro _ ⟨r, o, rfl⟩
  have := Sure.forEachUntil (P := P) (fun _ _ => True) trivial ?_ r o
  · cases r <;> simp_all
  · rintro _ x _ _ rfl - _ ⟨_ | a, o, rfl⟩
    exacts [trivial, h x (by simp) _ o a rfl]

theorem Asks.firstSome (h : ∀ x ∈ l, (f x).Asks ans ok) : (firstSome l f).Asks ans ok :=
  .bind (.forEachUntil (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ x _ _ e _ => (h x (by simp [e])).bind fun _ _ => .pure) fun _ _ => .pure

theorem wp_firstSome_cons (hE : E.Good ans) (x : β) (g) : (firstSome (x :: l) f).wp E 0 g =
    (f x).wp E 0 fun o => o.elim ((firstSome l f).wp E 0 g) fun a => g (some a) := by
  rw [firstSome, wp_bind, wp_forEachUntil_cons hE, zero_add, wp_bind]
  congr with o
  cases o <;> rfl

/-- The members before `x` return only good values, and `x` fails rarely. -/
theorem prob_firstSome_good {u v : List β} {x : β} {P : α → Prop}
    (hu : ∀ y ∈ u, ∀ a, (f y).Out L.ans (some a) → P a) (h : ((f x).prob L fun o => ¬∃ a ∈ o, P a) ≤ r) :
    ((firstSome (u ++ x :: v) f).prob L fun o => ¬∃ a ∈ o, P a) ≤ r := by
  induction u with
  | nil =>
    rw [prob_def, List.nil_append, wp_firstSome_cons (L.good 0)]
    refine le_trans (wp_mono (L.good 0) ?_) h
    rintro (_ | a) -
    exacts [(prob_le_one (t := firstSome v f)).trans (by simp), le_rfl]
  | cons y u ih =>
    rw [List.forall_mem_cons] at hu
    rw [prob_def, List.cons_append, wp_firstSome_cons (L.good 0)]
    refine wp_le_const ?_
    rintro (_ | a) o
    exacts [ih hu.2, by simp [hu.1 a o]]

end

theorem out_tries {a} (h : (tries N t).Out ans (some a)) : t.Out ans (some a) :=
  sure_firstSome (P := fun a => t.Out ans (some a)) (fun _ _ _ o _ e => e ▸ o) _ h a rfl

theorem Asks.tries (h : t.Asks ans ok) : (tries N t).Asks ans ok := .firstSome fun _ _ => h

theorem Abides.tries {P : α → Prop} (h : t.Abides ans ok fun o => ∀ a ∈ o, P a) :
    (tries N t).Abides ans ok fun o => ∀ a ∈ o, P a :=
  ⟨fun _ o a e => h.sure _ (out_tries (e ▸ o)) a rfl, h.asks.tries⟩

theorem prob_tries (h : t.prob L (· = none) ≤ r) : (tries N t).prob L (· = none) ≤ r ^ N := by
  have := prob_forEachUntil_le_pow (E := L.fn 0) (l := List.replicate N ()) (s := ()) (r := r)
    (k := fun _ _ => t.bind fun o => pure (o.elim (.inl ()) .inr)) (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => (prob_mono (t := t) (by rintro (_ | _) <;> simp)).trans h
  rw [List.length_replicate] at this
  exact (prob_mono (t := forEachUntil ..) (by simp)).trans this

/-- The first success among `n` attempts. -/
theorem Law.tries {μ : PMF (Option α)} (h : t.Dist L μ) (n : ℕ) :
    (Alg.tries n t).Dist L ((μ.samples n).map fun l => l.findSome? id) := by
  intro f
  rw [Alg.tries, wp_bind]
  induction n with
  | zero => simp [wp_forEachUntil_nil (L.good 0), PMF.samples_zero, PMF.pure_map]
  | succ n ih =>
    rw [List.replicate_succ, wp_forEachUntil_cons (L.good 0), zero_add, wp_bind, h, PMF.samples_succ, PMF.map_bind,
      PMF.tsum_bind_mul]
    refine tsum_congr fun o => congrArg _ ?_
    cases o with
    | none => exact ih.trans (by simp [PMF.map_comp, Function.comp_def])
    | some a => rw [PMF.tsum_map_mul, PMF.tsum_map_mul]; simp [ENNReal.tsum_mul_right]

theorem out_mapTry {y} (h : (mapTry l f).Out ans (some y)) : List.Forall₂ (fun x y => (f x).Out ans (some y)) l y := by
  obtain ⟨r, o, e⟩ := h
  have := Sure.forEachUntil (P := ⊤) (List.Forall₂ fun x y => (f x).Out ans (some y)) .nil ?_ r o
  · cases r <;> simp_all
  · rintro _ _ _ _ - h _ ⟨_ | y, o, rfl⟩
    exacts [trivial, List.rel_append h (.cons o .nil)]

theorem Asks.mapTry (h : ∀ x ∈ l, (f x).Asks ans ok) : (mapTry l f).Asks ans ok :=
  .bind (.forEachUntil (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ x _ _ e _ => (h x (by simp [e])).bind fun _ _ => .pure) fun _ _ => .pure

theorem prob_mapTry (h : ∀ x ∈ l, (f x).prob L (· = none) ≤ r) : (mapTry l f).prob L (· = none) ≤ l.length * r := by
  have := prob_forEachUntil_le (E := L.fn 0) (l := l) (s := []) (P := ⊥) (fun _ _ => True) (fun _ => r) trivial
    (k := fun x acc => (f x).bind fun o => pure (o.elim (.inr ()) fun y => .inl (acc ++ [y])))
    fun _ x _ _ e _ => (prob_bind_pure _).le.trans ((prob_mono (by rintro (_ | _) <;> simp)).trans (h x (by simp [e])))
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at this
  exact (prob_mono (t := forEachUntil ..) (by rintro (_ | _) <;> simp)).trans this

theorem out_andThen {y} : (t.andThen k).Out ans (some y) ↔ ∃ a, t.Out ans (some a) ∧ (k a).Out ans (some y) :=
  ⟨fun | ⟨none, _, h'⟩ => nomatch h' | ⟨some _, h, h'⟩ => ⟨_, h, h'⟩, fun ⟨_, h, h'⟩ => ⟨_, h, h'⟩⟩

theorem Asks.andThen (h : t.Asks ans ok) (h' : ∀ a, t.Out ans (some a) → (k a).Asks ans ok) :
    (t.andThen k).Asks ans ok :=
  h.bind fun | none, _ => .pure | some a, o => h' a o

theorem Abides.andThen {P : α → Prop} {R : γ → Prop} (h : t.Abides ans ok fun o => ∀ a ∈ o, P a)
    (h' : ∀ a, P a → (k a).Abides ans ok fun o => ∀ c ∈ o, R c) : (t.andThen k).Abides ans ok fun o => ∀ c ∈ o, R c :=
  h.bind fun | none, _ => .pure nofun | some a, p => h' a (p a rfl)

theorem prob_andThen (h : t.prob L (· = none) ≤ r) (h' : ∀ a, t.Out L.ans (some a) → (k a).prob L (· = none) ≤ r') :
    (t.andThen k).prob L (· = none) ≤ r + r' :=
  prob_bind_le h fun | none, _, e => (e rfl).elim | some a, o, _ => h' a o

namespace Spends

variable {B : Type} [CommSemiring B] [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B]
  {p : S.Query → B} {τ r M : B}

theorem firstSome {P : γ → Prop} (h : ∀ x ∈ l, Spends ans ok L p τ (f x) r fun o => ∀ a ∈ o, P a)
    (hN : l.length ≤ M := by count_rounds) :
    Spends ans ok L p τ (firstSome l f) (M * (r + τ) + τ) fun o => ∀ a ∈ o, P a :=
  .map (forEachUntil (P := P) ⊤ trivial (hN := hN) fun _ x _ _ e _ => (h x (by simp [e])).map fun
    | none, _ => trivial
    | some a, ha => ha a rfl) fun | .inl _, _ => nofun | .inr _, ha => fun _ e => Option.some.inj e ▸ ha

theorem tries {P : α → Prop} (h : Spends ans ok L p τ t r fun o => ∀ a ∈ o, P a) (hN : N ≤ M := by count_rounds) :
    Spends ans ok L p τ (tries N t) (M * (r + τ) + τ) fun o => ∀ a ∈ o, P a :=
  firstSome (l := .replicate N ()) (fun _ _ => h) (by simpa)

theorem mapTry {P : β → γ → Prop} (h : ∀ x ∈ l, Spends ans ok L p τ (f x) r fun o => ∀ y ∈ o, P x y)
    (hN : l.length ≤ M := by count_rounds) :
    Spends ans ok L p τ (mapTry l f) (M * (r + τ) + τ) fun o => ∀ y ∈ o, List.Forall₂ P l y :=
  .map (forEachUntil (P := ⊤) (List.Forall₂ P) .nil (hN := hN) fun _ x _ _ e hu => (h x (by simp [e])).map fun
    | none, _ => trivial
    | some y, hy => List.rel_append hu (.cons (hy y rfl) .nil))
    fun | .inl _, hl => fun _ e => Option.some.inj e ▸ hl | .inr _, _ => nofun

end Spends

theorem wp_tries (h : t.wp (L.fn p) τ 0 ≤ T) : (tries N t).wp (L.fn p) τ 0 ≤ N * (T + τ) + τ :=
  (((Spends.of_cost (ans := ⊤) h).imp fun _ _ _ _ => trivial).tries (P := ⊤)).cost

end QL.Alg
