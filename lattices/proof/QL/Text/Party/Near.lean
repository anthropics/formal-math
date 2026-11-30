/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.States
import QL.Prob.Distance.Rules

/-! # Parties that behave alike -/

public section

namespace QL.Cryptography.Process

variable {S S' : Interface} {α β σ τ : Type} {ans ans₁ : AllowedAnswers S} {ans' : AllowedAnswers S'}
  {t t' u : Process S α} {ε ε' : ℝ}

section
variable {h : ∀ q, σ → Process S' (S.Answer q × σ)} {s : σ}

/-- The reduction may give the answers in `l`, treat `y`, and act as `x` after its own exchanges `l'`. -/
private def Feeds (ans' : AllowedAnswers S') (h : ∀ q, σ → Process S' (S.Answer q × σ)) (x : S'.Query ⊕ α × σ) :
    S.Query ⊕ α → History S → σ → History S' → Prop
  | .inr a, [], s, l' => l' = [] ∧ x = .inr (a, s)
  | .inl q, [], s, l' => ∃ q', x = .inl q' ∧ (h q s).Next ans' l' (.inl q')
  | y, e :: l, s, l' => ∃ l₁ l₂ s₁, l' = l₁ ++ l₂ ∧ (h e.1 s).Next ans' l₁ (.inr (e.2, s₁)) ∧ Feeds ans' h x y l s₁ l₂

private theorem next_sim_of_feeds {l y l' x} (H : t.Next ans l y) (hf : Feeds ans' h x y l s l') :
    (t.simulate h s).Next ans' l' x := by
  induction t generalizing l s l' with
  | ret a => obtain ⟨rfl, rfl⟩ := H; exact hf
  | ask q k ih =>
    obtain ⟨rfl, rfl⟩ | ⟨a, l, ha, rfl, H⟩ := H
    · exact next_bind.2 (.inl hf)
    · rw [Feeds] at hf
      obtain ⟨l₁, l₂, s₁, e, h₁, hf⟩ := hf
      exact next_bind.2 (.inr ⟨_, _, _, e, h₁, ih _ H hf⟩)
  | draw μ k ih => exact H.imp fun b hb => ⟨hb.1, ih _ hb.2 hf⟩

variable (sure : ∀ q s', t.Arrives (.returned ans' h) s (.inl q) s' → ∀ r, (h q s').CanReturn ans' r → ans q r.1)
include sure

private theorem feeds_of_next_sim {l' x} (hn : (t.simulate h s).Next ans' l' x) :
    ∃ l y, t.Next ans l y ∧ Feeds ans' h x y l s l' := by
  induction t generalizing s l' with
  | ret a => exact ⟨[], _, ⟨rfl, rfl⟩, hn⟩
  | ask q k ih =>
    obtain ⟨q', hx, hn⟩ | ⟨l₁, l₂, r, rfl, served, hn⟩ := next_bind.1 hn
    · exact ⟨[], _, .inl ⟨rfl, rfl⟩, _, hx, hn⟩
    · have out := out_iff_next.2 ⟨_, served⟩
      obtain ⟨l, y, hy, hf⟩ := ih _ (fun q s' arrives => sure q s' (.inr ⟨r, out, arrives⟩)) hn
      refine ⟨⟨q, r.1⟩ :: l, y, .inr ⟨_, _, sure q s (.inl ⟨rfl, rfl⟩) r out, rfl, hy⟩, ?_⟩
      rw [Feeds]
      exact ⟨_, _, _, rfl, served, hf⟩
  | draw μ k ih =>
    obtain ⟨b, hb, hn⟩ := hn
    obtain ⟨l, y, hy, hf⟩ := ih _ (fun q s' arrives => sure q s' ⟨b, hb, arrives⟩) hn
    exact ⟨l, y, ⟨b, hb, hy⟩, hf⟩

private theorem within_under {g : ∀ q, τ → PMF (S'.Answer q × τ)} {s'} (w : (t.simulate h s).Within ans' g s') :
    t.Within ans (under h g) (s, s') := by
  induction t generalizing s s' with
  | ret => trivial
  | ask q k ih =>
    intro r hr'
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
    have w := within_bind.1 w
    exact ⟨sure q s (.inl ⟨rfl, rfl⟩) _ (w.1.out hr),
      ih _ (fun q s' arrives => sure q s' (.inr ⟨_, w.1.out hr, arrives⟩)) (w.2 r hr)⟩
  | draw μ k ih => exact fun b hb => ih _ (fun q s' arrives => sure q s' ⟨b, hb, arrives⟩) (w b hb)

end

open Classical in
/-- The challenger that gives the answers in a list, and notes the query that comes after them. -/
private noncomputable def replay (d : ∀ q, S.Answer q) (q : S.Query) :
    History S ⊕ Option S.Query → PMF (S.Answer q × (History S ⊕ Option S.Query))
  | .inl [] => .pure (d q, .inr (some q))
  | .inl (e :: l) => if h : e.1 = q then .pure (h ▸ e.2, .inl l) else .pure (d q, .inr none)
  | .inr z => .pure (d q, .inr z)

private theorem run_replay_inr (d : ∀ q, S.Answer q) (z) : t.run (replay d) (.inr z) = (t.eval d).map (·, .inr z) := by
  induction t <;> simp [*, eval, replay, PMF.map_bind, PMF.pure_map]

private theorem next_iff_replay (d : ∀ q, S.Answer q) {l x} : t.Next ⊤ l x ↔ ∃ r ∈ (t.run (replay d) (.inl l)).support,
    (r.2 = .inl [] ∧ x = .inr r.1) ∨ ∃ q, r.2 = .inr (some q) ∧ x = .inl q := by
  induction t generalizing l with
  | ret a => simp [Next]
  | ask q k ih =>
    rcases l with _ | ⟨⟨q', a⟩, l⟩
    · simp [Next, replay, run_replay_inr]
      exact fun _ => ((k (d q)).eval d).support_nonempty
    by_cases e : q' = q
    · subst e; simp [Next, replay, ih]
    · simp [Next, replay, run_replay_inr, e]
  | draw μ k ih => simp only [Next, ih, run_draw, PMF.mem_support_bind_iff]; grind

namespace Same

theorem symm (h : t.Same t') : t'.Same t := fun _ _ _ => (h ..).symm
theorem call (e : t.Same t') (K) : t.call K = t'.call K := by rw [call_eq_run, call_eq_run, e]
theorem close (e : t.Same t') : t.Close 0 t' := fun _ g s => by simp [e _ g s]
theorem lift_map (μ : PMF α) (f : α → β) : (lift (μ.map f) : Process S β).Same ((lift μ).bind fun a => ret (f a)) :=
  fun _ _ _ => by simp [Function.comp_def, PMF.map]
theorem next (e : t.Same t') (ne : ∀ q, Nonempty (S.Answer q)) {l x} : t.Next ans l x ↔ t'.Next ans l x := by
  rw [next_iff_top, t'.next_iff_top, next_iff_replay fun q => (ne q).some, next_iff_replay fun q => (ne q).some, e]
/-- If every query has an answer, the outputs and the queries are the same. -/
theorem out (e : t.Same t') (ne : ∀ q, Nonempty (S.Answer q)) {a} : t.CanReturn ans a ↔ t'.CanReturn ans a := by
  simp only [out_iff_next, e.next ne]
theorem silent (t : Process silent α) : t.Same (lift (t.call fun q : Empty => q.elim)) := fun _ h s => by
  induction t with
  | ask q => exact q.elim
  | _ => simp_all [PMF.map_bind, PMF.pure_map]

end Same

namespace Near

theorem out (H : Near ans ε u t) (a) (h : u.CanReturn ans a) : t.CanReturn ans a :=
  out_iff_next.2 ((out_iff_next.1 h).imp (H.next · _))
theorem asked (H : Near ans ε u t) (q) (h : u.Asked ans q) : t.Asked ans q :=
  asked_iff_next.2 ((asked_iff_next.1 h).imp (H.next · _))
theorem tv (H : Near ans ε u t) (σ : Type) (h : ∀ q, σ → PMF (S.Answer q × σ)) (I : σ → Prop) (s : σ)
    (hh : Serves ans (t.Asked ans) h I) (hs : I s) : (u.run h s).totalVariation (t.run h s) ≤ ε :=
  H.tv_le _ h s (hh.within hs)
theorem refl (hε : 0 ≤ ε) : Near ans ε t t := ⟨fun _ _ => id, fun _ _ _ _ => by simpa⟩
theorem mono (h : Near ans ε u t) (e : ε ≤ ε') : Near ans ε' u t := ⟨h.next, fun _ g s w => (h.tv_le _ g s w).trans e⟩
theorem trans (h : Near ans ε u t) (h' : Near ans ε' t t') : Near ans (ε + ε') u t' :=
  ⟨fun _ _ e => h'.next _ _ (h.next _ _ e), fun _ g s w =>
    (PMF.tv_triangle ..).trans (add_le_add (h.tv_le _ g s (w.of_next h'.next)) (h'.tv_le _ g s w))⟩
theorem anti_asked (h : Near ans ε u t) (e : ∀ q, t.Asked ans₁ q → ∀ a, ans₁ q a → ans q a) : Near ans₁ ε u t := by
  refine ⟨fun l x hn => ?_, fun _ g s w => h.tv_le _ g s (w.mono_asked e)⟩
  have key {l x} (hn : u.Next ans₁ l x) (hl : ∀ e ∈ l, ans e.1 e.2) : t.Next ans₁ l x :=
    next_iff_top.2 ⟨(next_iff_top.1 (h.next _ _ (next_iff_top.2 ⟨(next_iff_top.1 hn).1, hl⟩))).1, (next_iff_top.1 hn).2⟩
  refine key hn ?_
  induction l using List.reverseRecOn generalizing x with
  | nil => nofun
  | append_singleton l a ih =>
    have earlier := ih _ hn.prefix
    simpa [or_imp, forall_and] using ⟨by simpa using earlier,
      e _ (asked_iff_next.2 ⟨_, key hn.prefix earlier⟩) _ ((next_iff_top.1 hn).2 a (by simp))⟩
theorem anti (h : Near ans ε u t) (e : ∀ q a, ans₁ q a → ans q a) : Near ans₁ ε u t := h.anti_asked fun q _ => e q
theorem of_same' (e : u.Same t) (next : ∀ l x, u.Next ans l x → t.Next ans l x) : Near ans 0 u t :=
  ⟨next, fun _ g s _ => e.close _ g s⟩
theorem of_same (e : u.Same t) (ne : ∀ q, Nonempty (S.Answer q)) : Near ans 0 u t := of_same' e fun _ _ => (e.next ne).1
theorem lift {μ ν : PMF α} (h : μ.support ⊆ ν.support) (e : μ.totalVariation ν ≤ ε) :
    Near ans ε (lift μ : Process S α) (lift ν) :=
  ⟨fun _ _ => Exists.imp fun _ hb => ⟨h hb.1, hb.2⟩, fun _ _ _ _ => (PMF.tv_map_le ..).trans e⟩
theorem bind {v k : α → Process S β} (h : Near ans ε u t) (hk : ∀ a, u.CanReturn ans a → Near ans ε' (v a) (k a)) :
    Near ans (ε + ε') (u.bind v) (t.bind k) := by
  refine ⟨fun l x hn => ?_, fun _ g s w => ?_⟩
  · obtain ⟨q, e, hn⟩ | ⟨l₁, l₂, a, e, h₁, h₂⟩ := next_bind.1 hn
    · exact next_bind.2 (.inl ⟨q, e, h.next _ _ hn⟩)
    · exact next_bind.2 (.inr ⟨_, _, a, e, h.next _ _ h₁, (hk a (out_iff_next.2 ⟨_, h₁⟩)).next _ _ h₂⟩)
  · have w' : (u.bind k).Within ans g s := w.of_next fun l x hn => next_bind.2 <|
      (next_bind.1 hn).imp (Exists.imp fun _ e => ⟨e.1, h.next _ _ e.2⟩) fun ⟨_, _, a, e, h₁, h₂⟩ =>
        ⟨_, _, a, e, h.next _ _ h₁, h₂⟩
    rw [within_bind] at w w'
    rw [run_bind, run_bind]
    exact PMF.tv_bind_bind_le (h.tv_le _ g s w.1) fun r hr => (hk _ (w'.1.out hr)).tv_le _ g _ (w'.2 r hr)
theorem same_bind {v k : α → Process S β} (h : ∀ a, t.CanReturn ans a → Near ans ε (v a) (k a)) :
    Near ans ε (t.bind v) (t.bind k) := ((refl le_rfl).bind h).mono (zero_add _).le
theorem bind_same {k : α → Process S β} (h : Near ans ε u t) : Near ans ε (u.bind k) (t.bind k) :=
  (h.bind fun _ _ => refl le_rfl).mono (add_zero _).le
protected theorem draw {μ : PMF β} {v k : β → Process S α} (h : ∀ b ∈ μ.support, Near ans ε (v b) (k b)) :
    Near ans ε (.draw μ v) (.draw μ k) := same_bind (t := .lift μ) fun b o => h b (out_lift.1 o)
protected theorem ask {q} {v k : S.Answer q → Process S α} (h : ∀ a, ans q a → Near ans ε (v a) (k a)) :
    Near ans ε (.ask q v) (.ask q k) := same_bind (t := query q) fun a o => h a (out_query.1 o)
theorem iter {n : ℕ} {f g : ℕ → σ → Process S σ} {s : σ} (I : ℕ → σ → Prop) (h₀ : I 0 s)
    (hI : ∀ j x, j < n → I j x → ∀ y, (f j x).CanReturn ans y → I (j + 1) y)
    (h : ∀ j x, j < n → I j x → Near ans ε (g j x) (f j x)) : Near ans (n * ε) (iter g s n) (iter f s n) := by
  induction n with
  | zero => exact refl (by simp)
  | succ n ih =>
    have earlier j x (hj : j < n) := hI j x (hj.trans n.lt_succ_self)
    have first := ih earlier fun j x hj => h j x (hj.trans n.lt_succ_self)
    exact (first.bind fun x o => h n x n.lt_succ_self (out_iter I h₀ earlier (first.out x o))).mono
      (by push_cast; linarith)
theorem foldlM {l : List α} {f g : σ → α → Process S σ} {s : σ} (I : List α → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u a v x, l = u ++ a :: v → I u x → ∀ y, (f x a).CanReturn ans y → I (u ++ [a]) y)
    (h : ∀ u a v x, l = u ++ a :: v → I u x → Near ans ε (g x a) (f x a)) :
    Near ans (l.length * ε) (l.foldlM g s) (l.foldlM f s) := by
  induction l generalizing s I with
  | nil => exact refl (by simp)
  | cons a l ih =>
    have first := h [] a l s rfl h₀
    exact (first.bind fun y o => ih (fun u => I (a :: u)) (hI [] a l s rfl h₀ y (first.out y o))
      (fun u b v x e => hI (a :: u) b v x (congrArg _ e)) fun u b v x e => h (a :: u) b v x (congrArg _ e)).mono
      (by simp [add_mul, add_comm])
theorem mapM {l : List α} {f g : α → Process S β} (h : ∀ x ∈ l, Near ans ε (g x) (f x)) :
    Near ans (l.length * ε) (l.mapM g) (l.mapM f) := by
  induction l with
  | nil => exact refl (by simp)
  | cons a l ih =>
    simp only [List.mapM_cons, bind_eq, pure_eq]
    exact ((h a (by simp)).bind fun _ _ => (ih fun x hx => h x (by simp [hx])).bind_same).mono
      (by simp [add_mul, add_comm])

/-- The same handlers on both sides. -/
theorem sim_same {h : ∀ q, σ → Process S' (S.Answer q × σ)} {I : σ → Prop} {s : σ} (H : Near ans ε u t)
    (serves : ServesI ans (t.Asked ans) ans' h I) (hs : I s) : Near ans' ε (u.simulate h s) (t.simulate h s) := by
  have sure {v : Process S α} (asked : ∀ q, v.Asked ans q → t.Asked ans q) q s'
      (arrives : v.Arrives (.returned ans' h) s (.inl q) s') r o :=
    have ⟨kept, hq⟩ := arrives.keeps hs (serves.mono asked)
    (serves q s' (asked q hq) kept r o).1
  refine ⟨fun l x hx => ?_, fun _ g' s' w => ?_⟩
  · have ⟨_, _, hy, hf⟩ := feeds_of_next_sim (sure H.asked) hx
    exact next_sim_of_feeds (H.next _ _ hy) hf
  · rw [run_sim, run_sim]
    exact (PMF.tv_map_le ..).trans (H.tv_le _ _ _ (within_under (sure fun _ => id) w))

/-- The same party on both sides: in the states that occur, the handlers are within `p q * ε` of each other. -/
theorem same_sim {p : S.Query → ℕ} {n : ℕ} {g h : ∀ q, σ → Process S' (S.Answer q × σ)} {s : σ}
    (ht : t.CostsOn ans p n) (hε : 0 ≤ ε) (e : ∀ q s', t.Arrives (.returned ans' h) s (.inl q) s' →
      Near ans' (p q * ε) (g q s') (h q s') ∧ ∀ r, (h q s').CanReturn ans' r → ans q r.1) :
    Near ans' (n * ε) (t.simulate g s) (t.simulate h s) := by
  induction t generalizing n s with
  | ret => exact refl (by positivity)
  | ask q k ih =>
    obtain ⟨first, sure⟩ := e q s (.inl ⟨rfl, rfl⟩)
    refine (first.bind (ε' := (n - p q : ℕ) * ε) fun r o => ih _ (ht.2 _ (sure r (first.out r o)))
      fun q s' arrives => e q s' (.inr ⟨r, first.out r o, arrives⟩)).mono (le_of_eq ?_)
    rw [Nat.cast_sub ht.1]
    ring
  | draw μ k ih => exact .draw fun b hb => ih b (ht b hb) fun q s' arrives => e q s' ⟨b, hb, arrives⟩

theorem sim {n : ℕ} {g h : ∀ q, σ → Process S' (S.Answer q × σ)} {I : σ → Prop} {s : σ} (H : Near ans ε u t)
    (hn : u.CallsOn ans n) (serves : ServesI ans (t.Asked ans) ans' h I) (hs : I s) (hε : 0 ≤ ε')
    (hh : ∀ q s, t.Asked ans q → I s → Near ans' ε' (g q s) (h q s)) :
    Near ans' (ε + n * ε') (u.simulate g s) (t.simulate h s) := by
  refine ((same_sim hn hε fun q s' arrives => ?_).trans (H.sim_same serves hs)).mono (add_comm ..).le
  obtain ⟨kept, asked⟩ := arrives.keeps hs (serves.mono H.asked)
  exact ⟨by simpa using hh q s' (H.asked q asked) kept, fun r o => (serves q s' (H.asked q asked) kept r o).1⟩

private theorem servesI_stateless {h : ∀ q, Process S' (S.Answer q)} {ok}
    (sure : ∀ q, ok q → ∀ a, (h q).CanReturn ans' a → ans q a) :
    ServesI ans ok ans' (fun q (s : Unit) => (h q).bind fun a => ret (a, s)) ⊤ := fun q _ hq _ r hr => by
  obtain ⟨a, ha, rfl⟩ := out_bind.1 hr
  exact ⟨sure q hq a ha, trivial⟩

theorem subst {n : ℕ} {g h : ∀ q, Process S' (S.Answer q)} (H : Near ans ε u t) (hn : u.CallsOn ans n)
    (sure : ∀ q, t.Asked ans q → ∀ a, (h q).CanReturn ans' a → ans q a) (hε : 0 ≤ ε')
    (hh : ∀ q, t.Asked ans q → Near ans' ε' (g q) (h q)) : Near ans' (ε + n * ε') (u.subst g) (t.subst h) := by
  rw [subst_eq_sim, subst_eq_sim]
  exact (H.sim hn (servesI_stateless sure) trivial hε fun q _ hq _ => (hh q hq).bind_same).bind_same

/-- The same handlers on both sides. -/
theorem subst_same {h : ∀ q, Process S' (S.Answer q)} (H : Near ans ε u t)
    (sure : ∀ q a, (h q).CanReturn ans' a → ans q a) : Near ans' ε (u.subst h) (t.subst h) := by
  rw [subst_eq_sim, subst_eq_sim]
  exact (H.sim_same (servesI_stateless fun q _ => sure q) trivial).bind_same

/-- A sampler inside a party with queries. -/
theorem silent {u : Process silent α} {μ : PMF α} (H : Near ⊤ ε u (Process.lift μ)) :
    Near ans ε (u.subst fun q : Empty => q.elim : Process S α) (Process.lift μ) := by
  have hn : u.CallsOn ⊤ 0 := costsOn_iff_next.2 fun _ q => q.elim
  exact (H.subst (g := fun q : Empty => q.elim) (h := fun q : Empty => q.elim) hn nofun le_rfl nofun).mono (by simp)
theorem call (H : Near ans ε u t) {K : ∀ q, PMF (S.Answer q)} (hK : ∀ q, t.Asked ans q → ∀ a ∈ (K q).support, ans q a) :
    (u.call K).totalVariation (t.call K) ≤ ε := by
  rw [call_eq_run, call_eq_run]
  refine (PMF.tv_map_le ..).trans (H.tv _ _ (fun _ => True) _ (fun q _ hq _ r hr => ?_) trivial)
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨hK q hq a ha, trivial⟩

theorem close (H : Near ⊤ ε u t) : u.Close ε t := fun _ h s => H.tv_le _ h s within_top

end Near

end QL.Cryptography.Process
