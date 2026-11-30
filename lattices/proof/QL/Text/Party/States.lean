/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Costs
import QL.Prob.Distance.Rules

/-! # The states of a challenger or of a reduction along an execution -/

public section

namespace QL.Cryptography.Process

variable {S S' : Interface} {α β σ τ : Type} {ans ans₁ : AllowedAnswers S} {ans' : AllowedAnswers S'}
  {t u : Process S α} {ε : ℝ}

/-- `move q s r`: in the state `s` the query `q` may be answered by `r.1`, and `r.2` is the next state. -/
abbrev Responses (S : Interface) (σ : Type) : Type := ∀ q, σ → S.Answer q × σ → Prop

/-- The responses of a challenger. -/
abbrev Responses.drawn (h : ∀ q, σ → PMF (S.Answer q × σ)) : Responses S σ := fun q s r => r ∈ (h q s).support

/-- The responses of a reduction whose own queries have answers in `ans'`. -/
abbrev Responses.returned (ans' : AllowedAnswers S') (h : ∀ q, σ → Process S' (S.Answer q × σ)) : Responses S σ :=
  fun q s => (h q s).CanReturn ans'

/-- The other side starts in the state `s` and responds as `move` allows: the party may put the query or return the
output `x` when the state is `s'`. -/
@[expose] def Arrives (move : Responses S σ) : Process S α → σ → S.Query ⊕ α → σ → Prop
  | ret a, s, x, s' => x = .inr a ∧ s' = s
  | ask q k, s, x, s' => x = .inl q ∧ s' = s ∨ ∃ r, move q s r ∧ (k r.1).Arrives move r.2 x s'
  | draw μ k, s, x, s' => ∃ b ∈ μ.support, (k b).Arrives move s x s'

section
variable {move move' : Responses S σ} {s s' : σ} {x : S.Query ⊕ α} {p : S.Query → ℕ} {n : ℕ}

theorem mem_support_run {h : ∀ q, σ → PMF (S.Answer q × σ)} {r} :
    r ∈ (t.run h s).support ↔ t.Arrives (.drawn h) s (.inr r.1) r.2 := by
  induction t generalizing s <;> simp [*, Arrives, Prod.ext_iff]

theorem Arrives.mono (H : t.Arrives move s x s') (e : ∀ q s r, move q s r → move' q s r) : t.Arrives move' s x s' := by
  induction t generalizing s <;> simp only [Arrives] at * <;> grind

/-- The answers in `l` may be given one after the other, and the state goes to `s'`. -/
private def Leads (move : Responses S σ) (s' : σ) : History S → σ → Prop
  | [], s => s' = s
  | e :: l, s => ∃ s₁, move e.1 s (e.2, s₁) ∧ Leads move s' l s₁

private theorem arrives_iff (sure : ∀ q s r, move q s r → ans q r.1) :
    t.Arrives move s x s' ↔ ∃ l, t.Next ans l x ∧ Leads move s' l s := by
  induction t generalizing s with
  | ret a => simp [Arrives, Next, Leads, and_assoc]
  | ask q k ih =>
    simp only [Arrives, Next, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨e, rfl⟩ | ⟨r, moved, l, next, leads⟩)
      exacts [⟨[], .inl ⟨rfl, e⟩, rfl⟩, ⟨⟨q, r.1⟩ :: l, .inr ⟨_, l, sure q s r moved, rfl, next⟩, r.2, moved, leads⟩]
    · rintro ⟨_, ⟨rfl, e⟩ | ⟨a, l, -, rfl, next⟩, leads⟩
      exacts [.inl ⟨e, leads⟩, .inr (leads.elim fun s₁ h => ⟨(a, s₁), h.1, l, next, h.2⟩)]
  | draw μ k ih => simp only [Arrives, Next, ih]; grind

/-- If `t` may send `y` wherever `u` may send `x`, it may do so in the same states. -/
theorem Arrives.of_next {u : Process S β} {x y} (H : u.Arrives move s x s') (sure : ∀ q s r, move q s r → ans q r.1)
    (next : ∀ l, u.Next ans l x → t.Next ans l y) : t.Arrives move s y s' :=
  (arrives_iff sure).2 (((arrives_iff sure).1 H).imp fun l h => ⟨next l h.1, h.2⟩)

/-- The invariant rule: `I m s` holds of the state `s` when `m` units of the budget are left. -/
theorem Arrives.inv (H : t.Arrives move s x s') (ht : t.CostsOn ans p n) (I : ℕ → σ → Prop) (hs : I n s)
    (keeps : ∀ q m s, t.Asked ans q → p q ≤ m → I m s → ∀ r, move q s r → ans q r.1 ∧ I (m - p q) r.2) :
    ∃ m, I m s' ∧ x.elim (fun q => t.Asked ans q ∧ p q ≤ m) (t.CanReturn ans) := by
  induction t generalizing n s with
  | ret a => obtain ⟨rfl, rfl⟩ := H; exact ⟨n, hs, rfl⟩
  | ask q k ih =>
    obtain ⟨rfl, rfl⟩ | ⟨r, moved, H⟩ := H
    · exact ⟨n, hs, .inl rfl, ht.1⟩
    obtain ⟨allowed, kept⟩ := keeps q n s (.inl rfl) ht.1 hs r moved
    obtain ⟨m, last, sent⟩ := ih _ H (ht.2 _ allowed) kept fun q m s h => keeps q m s (.inr ⟨_, allowed, h⟩)
    refine ⟨m, last, ?_⟩
    cases x
    exacts [⟨.inr ⟨_, allowed, sent.1⟩, sent.2⟩, ⟨_, allowed, sent⟩]
  | draw μ k ih =>
    obtain ⟨b, hb, H⟩ := H
    obtain ⟨m, last, sent⟩ := ih _ H (ht b hb) hs fun q m s h => keeps q m s ⟨b, hb, h⟩
    refine ⟨m, last, ?_⟩
    cases x
    exacts [⟨⟨b, hb, sent.1⟩, sent.2⟩, ⟨b, hb, sent⟩]

/-- An invariant that does not read the budget. -/
theorem Arrives.keeps (H : t.Arrives move s x s') {I : σ → Prop} (hs : I s)
    (keeps : ∀ q s, t.Asked ans q → I s → ∀ r, move q s r → ans q r.1 ∧ I r.2) :
    I s' ∧ x.elim (t.Asked ans) (t.CanReturn ans) := by
  obtain ⟨_, last, sent⟩ := H.inv (t.costs_zero (n := 0)).costsOn (fun _ => I) hs fun q _ s hq _ => keeps q s hq
  cases x
  exacts [⟨last, sent.1⟩, ⟨last, sent⟩]

end

/-- On queries in `ok` and states in `I`, the answers lie in `ans` and the states stay in `I`. -/
@[expose] def Responses.Serve (move : Responses S σ) (ans : AllowedAnswers S) (ok : S.Query → Prop) (I : σ → Prop) :
    Prop := ∀ q s, ok q → I s → ∀ r, move q s r → ans q r.1 ∧ I r.2

theorem Responses.Serve.mono {move : Responses S σ} {ok ok' I} (H : move.Serve ans ok I) (e : ∀ q, ok' q → ok q) :
    move.Serve ans ok' I := fun q s hq => H q s (e q hq)

/-- The case of a challenger. -/
abbrev Serves (ans : AllowedAnswers S) (ok : S.Query → Prop) (h : ∀ q, σ → PMF (S.Answer q × σ)) (I : σ → Prop) :
    Prop := (Responses.drawn h).Serve ans ok I

/-- The case of a reduction whose own queries have answers in `ans'`. -/
abbrev ServesI (ans : AllowedAnswers S) (ok : S.Query → Prop) (ans' : AllowedAnswers S')
    (h : ∀ q, σ → Process S' (S.Answer q × σ)) (I : σ → Prop) : Prop := (Responses.returned ans' h).Serve ans ok I

/-! ## Against a challenger -/

section
variable {h g : ∀ q, σ → PMF (S.Answer q × σ)} {s : σ} {p : S.Query → ℕ} {n : ℕ}

theorem within_top : t.Within ⊤ h s := by induction t generalizing s <;> simp [*, Within]

theorem within_bind {k : α → Process S β} :
    (t.bind k).Within ans h s ↔ t.Within ans h s ∧ ∀ r ∈ (t.run h s).support, (k r.1).Within ans h r.2 := by
  induction t generalizing s <;> simp [*, Within] <;> grind

theorem Within.mono_asked (H : t.Within ans₁ h s) (e : ∀ q, t.Asked ans₁ q → ∀ a, ans₁ q a → ans q a) :
    t.Within ans h s := by
  induction t generalizing s <;> simp only [Within, Asked] at * <;> grind

theorem Within.out (H : t.Within ans h s) {r} (hr : r ∈ (t.run h s).support) : t.CanReturn ans r.1 := by
  induction t generalizing s <;> simp [Within, CanReturn] at * <;> grind

theorem Within.answer (H : t.Within ans h s) {q s'} (arrives : t.Arrives (.drawn h) s (.inl q) s') :
    ∀ r ∈ (h q s').support, ans q r.1 := by
  induction t generalizing s <;> simp only [Within, Arrives] at * <;> grind

/-- It is enough to look at the queries that follow answers in `ans`. -/
theorem Within.of_arrives (H : ∀ q s', t.Arrives (fun q s r => r ∈ (h q s).support ∧ ans q r.1) s (.inl q) s' →
    ∀ r ∈ (h q s').support, ans q r.1) : t.Within ans h s := by
  induction t generalizing s <;> simp only [Within, Arrives] at * <;> grind

theorem Within.of_next (H : t.Within ans h s) (e : ∀ l x, u.Next ans l x → t.Next ans l x) : u.Within ans h s :=
  .of_arrives fun _ _ arrives =>
    H.answer ((arrives.of_next (fun _ _ _ => And.right) (e · _)).mono fun _ _ _ => And.left)

theorem Responses.Serve.within {I} (H : Serves ans (t.Asked ans) h I) (hs : I s) : t.Within ans h s :=
  .of_arrives fun q s' arrives r hr =>
    have ⟨kept, asked⟩ := arrives.keeps hs fun q s hq hs r moved => H q s hq hs r moved.1
    (H q s' asked kept r hr).1

theorem Responses.Serve.out_run {I} (H : Serves ans (t.Asked ans) h I) (hs : I s) {r} (hr : r ∈ (t.run h s).support) :
    t.CanReturn ans r.1 ∧ I r.2 := ((mem_support_run.1 hr).keeps hs H).symm

/-- An invariant of the challenger holds at the end. -/
theorem run_inv {I : σ → Prop} (hI : ∀ q s, I s → ∀ r ∈ (h q s).support, I r.2) (hs : I s) :
    ∀ r ∈ (t.run h s).support, I r.2 :=
  fun _ hr => (Responses.Serve.out_run (ans := ⊤) (fun q s _ hs r hr => ⟨trivial, hI q s hs r hr⟩) hs hr).2

/-- The hybrid argument. The states of `g` are functions of those of `h`. If the answers (with the next states) are
within `p q * ε` of each other in the states that occur, the executions are within `n * ε`. -/
theorem tv_run_map_le {g : ∀ q, τ → PMF (S.Answer q × τ)} (φ : σ → τ) (ht : t.CostsOn ans p n) (w : t.Within ans h s)
    (hε : 0 ≤ ε) (e : ∀ q s', t.Arrives (.drawn h) s (.inl q) s' →
      ((h q s').map fun r => (r.1, φ r.2)).totalVariation (g q (φ s')) ≤ p q * ε) :
    ((t.run h s).map fun r => (r.1, φ r.2)).totalVariation (t.run g (φ s)) ≤ n * ε := by
  induction t generalizing n s with
  | ret => simpa [PMF.pure_map] using by positivity
  | ask q k ih =>
    have later : ((h q s).bind fun r => ((k r.1).run h r.2).map fun r => (r.1, φ r.2)).totalVariation
        (((h q s).map fun r => (r.1, φ r.2)).bind fun r => (k r.1).run g r.2) ≤ (n - p q : ℕ) * ε :=
      PMF.bind_map .. ▸ PMF.tv_bind_le_of_forall fun r hr =>
        ih _ (ht.2 _ (w r hr).1) (w r hr).2 fun q s' arrives => e q s' (.inr ⟨r, hr, arrives⟩)
    have first := (PMF.tv_bind_left _ _ fun r => (k r.1).run g r.2).trans (e q s (.inl ⟨rfl, rfl⟩))
    rw [Nat.cast_sub ht.1] at later
    rw [run_ask, PMF.map_bind]
    exact (PMF.tv_triangle ..).trans ((add_le_add later first).trans_eq (by ring))
  | draw μ k ih =>
    rw [run_draw, PMF.map_bind]
    exact PMF.tv_bind_le_of_forall fun b hb => ih _ (ht b hb) (w b hb) fun q s' arrives => e q s' ⟨b, hb, arrives⟩

private theorem tv_run_le_costsOn {I} (H : Serves ans (t.Asked ans) h I) (ht : t.CostsOn ans p n) (hε : 0 ≤ ε)
    (e : ∀ q s, t.Asked ans q → I s → (h q s).totalVariation (g q s) ≤ p q * ε) (hs : I s) :
    (t.run h s).totalVariation (t.run g s) ≤ n * ε := by
  simpa only [PMF.map_id'] using tv_run_map_le (fun s => s) ht (H.within hs) hε fun q s' arrives => by
    simpa only [PMF.map_id'] using e q s' (arrives.keeps hs H).2 (arrives.keeps hs H).1

theorem tv_run_le_costs (ht : t.Costs p n) (hε : 0 ≤ ε) (e : ∀ q s, (h q s).totalVariation (g q s) ≤ p q * ε) (s) :
    (t.run h s).totalVariation (t.run g s) ≤ n * ε :=
  tv_run_le_costsOn (ans := ⊤) (I := ⊤) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) ht.costsOn hε (fun q s _ _ => e q s)
    trivial

theorem tv_call_le_costs {K K' : ∀ q, PMF (S.Answer q)} (hε : 0 ≤ ε) (ht : t.Costs p n)
    (e : ∀ q, t.Asked ⊤ q → (K q).totalVariation (K' q) ≤ p q * ε) : (t.call K).totalVariation (t.call K') ≤ n * ε := by
  rw [call_eq_run, call_eq_run]
  exact (PMF.tv_map_le ..).trans (tv_run_le_costsOn (I := ⊤) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) ht.costsOn hε
    (fun q _ hq _ => (PMF.tv_map_le ..).trans (e q hq)) trivial)

/-- The hybrid argument for answers that depend on the query only; only the queries that occur count. -/
theorem tv_call_le_of_asked {K K' : ∀ q, PMF (S.Answer q)} (ht : t.Calls n) (hε : 0 ≤ ε)
    (e : ∀ q, t.Asked ⊤ q → (K q).totalVariation (K' q) ≤ ε) : (t.call K).totalVariation (t.call K') ≤ n * ε :=
  tv_call_le_costs hε ht (by simpa using e)

/-- The states of `g` are functions of those of `h`, and in the states that occur the answers are the same. -/
theorem run_map_state_of_arrives {g : ∀ q, τ → PMF (S.Answer q × τ)} (φ : σ → τ)
    (e : ∀ q s', t.Arrives (.drawn h) s (.inl q) s' → ((h q s').map fun r => (r.1, φ r.2)) = g q (φ s')) :
    ((t.run h s).map fun r => (r.1, φ r.2)) = t.run g (φ s) :=
  PMF.eq_of_tv_le_zero ((tv_run_map_le φ (t.costs_zero (n := 0)).costsOn within_top le_rfl fun q s' arrives => by
    simp [e q s' arrives]).trans_eq (mul_zero _))

theorem run_map_state {g : ∀ q, τ → PMF (S.Answer q × τ)} (φ : σ → τ)
    (e : ∀ q s, ((h q s).map fun r => (r.1, φ r.2)) = g q (φ s)) (t : Process S α) (s : σ) :
    ((t.run h s).map fun r => (r.1, φ r.2)) = t.run g (φ s) := run_map_state_of_arrives φ fun q s _ => e q s

/-- The challengers agree in the states that occur. -/
theorem run_congr_of_arrives (e : ∀ q s', t.Arrives (.drawn h) s (.inl q) s' → h q s' = g q s') :
    t.run h s = t.run g s := by
  simpa only [PMF.map_id'] using run_map_state_of_arrives (fun s => s) (by simpa only [PMF.map_id'] using e)

end

/-! ## Inside a reduction -/

section
variable {h : ∀ q, σ → Process S' (S.Answer q × σ)} {s : σ} {p : S.Query → ℕ} {p' : S'.Query → ℕ} {c n : ℕ}

/-- In the states that occur, the treatment of a query costs at most `c` times its price. -/
theorem Costs.sim_mul (ht : t.Costs p n)
    (hh : ∀ q s', t.Arrives (.returned ⊤ h) s (.inl q) s' → (h q s').Costs p' (p q * c)) :
    (t.simulate h s).Costs p' (n * c) := by
  induction t generalizing n s with
  | ret => trivial
  | ask q k ih =>
    refine ((hh q s (.inl ⟨rfl, rfl⟩)).bind fun r o => ih _ (ht.2 r.1) fun q s' arrives =>
      hh q s' (.inr ⟨r, o, arrives⟩)).le ?_
    rw [← add_mul, Nat.add_sub_cancel' ht.1]
  | draw μ k ih => exact fun b hb => ih b (ht b hb) fun q s' arrives => hh q s' ⟨b, hb, arrives⟩

end

variable {h : ∀ q, Process S' (S.Answer q)} {p : S.Query → ℕ} {p' : S'.Query → ℕ} {m n : ℕ}

theorem costs_subst_mul (ht : t.Costs p n) (hh : ∀ q, (h q).Costs p' (p q * m)) : (t.subst h).Costs p' (n * m) :=
  subst_eq_sim h t ▸ (ht.sim_mul fun q _ _ => (hh q).bind (n := 0) fun _ _ => .ret).bind (n := 0) fun _ _ => .ret

theorem costs_subst (ht : t.Costs p n) (hh : ∀ q, (h q).Costs p' (p q)) : (t.subst h).Costs p' n := by
  simpa using costs_subst_mul (m := 1) ht (by simpa using hh)

theorem calls_subst (ht : t.Calls n) (hh : ∀ q, (h q).Costs p' m) : (t.subst h).Costs p' (n * m) :=
  costs_subst_mul ht (by simpa using hh)

end QL.Cryptography.Process
