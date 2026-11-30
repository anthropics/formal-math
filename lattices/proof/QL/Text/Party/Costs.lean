/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Outputs

/-! # The number and the prices of the queries -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α β σ : Type} {ans ans₁ : AllowedAnswers S} {t u : Process S α} {p p' : S.Query → ℕ}
  {m n : ℕ}

/-- In every execution with answers in `ans` the prices `p q` of the queries add up to at most `n`. -/
@[expose] def CostsOn (ans : AllowedAnswers S) (p : S.Query → ℕ) : Process S α → ℕ → Prop
  | ret _, _ => True
  | ask q k, n => p q ≤ n ∧ ∀ a, ans q a → (k a).CostsOn ans p (n - p q)
  | draw μ k, n => ∀ a ∈ μ.support, (k a).CostsOn ans p n

/-- At most `n` queries in every execution with answers in `ans`. -/
abbrev CallsOn (ans : AllowedAnswers S) (t : Process S α) (n : ℕ) : Prop := t.CostsOn ans (fun _ => 1) n

theorem costs_iff_costsOn_top : t.Costs p n ↔ t.CostsOn ⊤ p n := by
  induction t generalizing n with
  | ret => rfl
  | ask q k ih => simp [Costs, CostsOn, ih]
  | draw μ k ih => simp only [Costs, CostsOn, ih]

theorem costsOn_iff_next :
    t.CostsOn ans p n ↔ ∀ l q, t.Next ans l (.inl q) → (l.map fun e => p e.1).sum + p q ≤ n := by
  induction t generalizing n with
  | ret => simp [CostsOn, Next]
  | draw μ k ih =>
    simp only [CostsOn, Next, ih]
    exact ⟨fun h l q ⟨b, hb, next⟩ => h b hb l q next, fun h b hb l q next => h l q ⟨b, hb, next⟩⟩
  | ask q k ih =>
    simp only [CostsOn, Next, ih]
    refine ⟨?_, fun h => ⟨by simpa using h [] q (.inl ⟨rfl, rfl⟩), fun a ha l q' next => ?_⟩⟩
    · rintro ⟨first, later⟩ l q' (⟨rfl, ⟨⟩⟩ | ⟨a, l, ha, rfl, next⟩)
      · simpa using first
      · grind [later a ha l q' next]
    · grind [h _ q' (.inr ⟨a, l, ha, rfl, next⟩)]

theorem costs_iff_next :
    t.Costs p n ↔ ∀ l q, t.Next ⊤ l (.inl q) → (l.map fun e => p e.1).sum + p q ≤ n :=
  costs_iff_costsOn_top.trans costsOn_iff_next

/-- Fewer answers, lower prices, a larger budget. -/
theorem CostsOn.weaken (h : t.CostsOn ans₁ p m) (sub : ∀ q a, ans q a → ans₁ q a) (hp : ∀ q, p' q ≤ p q) (e : m ≤ n) :
    t.CostsOn ans p' n := by
  induction t generalizing m n with
  | ret => trivial
  | ask q k ih => exact ⟨(hp q).trans (h.1.trans e), fun a ha => ih a (h.2 a (sub q a ha)) (by have := hp q; omega)⟩
  | draw μ k ih => exact fun a ha => ih a (h a ha) e

theorem CostsOn.mono (h : t.CostsOn ans p m) (hp : ∀ q, p' q ≤ p q) (e : m ≤ n) : t.CostsOn ans p' n :=
  h.weaken (fun _ _ => id) hp e

theorem CostsOn.le (h : t.CostsOn ans p m) (e : m ≤ n) : t.CostsOn ans p n := h.mono (fun _ => le_rfl) e

theorem CostsOn.costs (h : t.CostsOn ⊤ p n) : t.Costs p n := costs_iff_costsOn_top.2 h

theorem Costs.costsOn (h : t.Costs p n) : t.CostsOn ans p n :=
  (costs_iff_costsOn_top.1 h).weaken (fun _ _ _ => trivial) (fun _ => le_rfl) le_rfl

theorem Near.costsOn {ε} (H : Near ans ε u t) (h : t.CostsOn ans p n) : u.CostsOn ans p n :=
  costsOn_iff_next.2 fun l q next => costsOn_iff_next.1 h l q (H.next _ _ next)

theorem CallsOn.length_le (ht : t.CallsOn ans n) {l x} (hl : t.Next ans l x) : l.length ≤ n := by
  induction t generalizing l n with
  | ret => simp [hl.1]
  | ask q k ih =>
    obtain ⟨rfl, -⟩ | ⟨a, l, ha, rfl, hl⟩ := hl
    · simp
    · exact Nat.add_le_of_le_sub ht.1 (ih a (ht.2 a ha) hl)
  | draw μ k ih => obtain ⟨b, hb, hl⟩ := hl; exact ih b (ht b hb) hl

/-! ## Whatever the answers are -/

theorem Costs.mono (h : t.Costs p m) (hp : ∀ q, p' q ≤ p q) (e : m ≤ n) : t.Costs p' n := (h.costsOn.mono hp e).costs

theorem Costs.le (h : t.Costs p m) (e : m ≤ n) : t.Costs p n := h.mono (fun _ => le_rfl) e

theorem Costs.ret {a : α} : (ret a : Process S α).Costs p n := trivial
theorem Costs.lift {μ : PMF α} : (lift μ : Process S α).Costs p n := fun _ _ => trivial
theorem Costs.query {q : S.Query} (h : p q ≤ n) : (query q).Costs p n := ⟨h, fun _ => trivial⟩

theorem Costs.bind {k : α → Process S β} (h : t.Costs p m) (hk : ∀ a, t.CanReturn ⊤ a → (k a).Costs p n) :
    (t.bind k).Costs p (m + n) := by
  induction t generalizing m with
  | ret a => exact (hk a rfl).le (by omega)
  | ask q k ih =>
    refine ⟨h.1.trans (by omega), fun a => (ih a (h.2 a) fun b hb => hk b ⟨a, trivial, hb⟩).le ?_⟩
    have := h.1
    omega
  | draw μ k ih => exact fun a ha => ih a (h a ha) fun b hb => hk b ⟨a, ha, hb⟩

/-- A party that asks nothing costs nothing. -/
theorem costs_of_not_asked (h : ∀ y, ¬t.Asked ⊤ y) : t.Costs p 0 :=
  costs_iff_next.2 fun l q next => (h q (asked_iff_next.2 ⟨l, next⟩)).elim

theorem costs_zero (t : Process S α) : t.Costs (fun _ => 0) n := costs_iff_next.2 (by simp)

theorem costs_foldlM {f : σ → α → Process S σ} {l : List α} (hf : ∀ s, ∀ a ∈ l, (f s a).Costs p m) (s : σ) :
    (l.foldlM f s).Costs p (l.length * m) := by
  induction l generalizing s with
  | nil => exact .ret
  | cons a l ih =>
    exact ((hf s a (.head _)).bind fun s _ => ih (fun s a ha => hf s a (.tail _ ha)) s).le (by simp [add_mul, add_comm])

theorem costs_iter {f : ℕ → σ → Process S σ} {s} (hf : ∀ j < n, ∀ x, (f j x).Costs p m) :
    (iter f s n).Costs p (n * m) :=
  iter_eq_foldlM ▸ (costs_foldlM (fun x j hj => hf j (List.mem_range.1 hj) x) s).le (by simp)

theorem costs_mapM {f : α → Process S β} {l : List α} (hf : ∀ x ∈ l, (f x).Costs p m) :
    (l.mapM f).Costs p (l.length * m) :=
  mapM_eq_foldlM f l ▸ costs_foldlM (fun _ x hx => (hf x hx).bind (n := 0) fun _ _ => .ret) _

theorem Costs.times (h : t.Costs p m) (n : ℕ) : (times n t).Costs p (n * m) := by
  simpa [Process.times] using costs_mapM (l := .replicate n ()) fun _ _ => h

end QL.Cryptography.Process
