/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Events

/-! # Calls that are answered by an algorithm with a memory, which may give up -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {σ α β : Type}

/-- On the calls that `t` makes and memories in `I`, the host returns answers in `ans` and memories in `I`. -/
@[expose] def Alg.Serves (ans : AllowedAnswers S) (t : Alg S α) (ans' : AllowedAnswers S') (h : Host S S' σ)
    (I : σ → Prop) : Prop :=
  ∀ q s, t.Asked ans q → I s → (h q s).Sure ans' fun o => ∀ r ∈ o, ans q r.1 ∧ I r.2

namespace Alg.Serves

variable {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {h : Host S S' σ} {I : σ → Prop}

theorem left {t : Alg S α} {k : α → Alg S β} (hh : Serves ans (t.bind k) ans' h I) : Serves ans t ans' h I :=
  fun q s o => hh q s o.left

theorem right {t : Alg S α} {k : α → Alg S β} (hh : Serves ans (t.bind k) ans' h I) {a} (out : t.Out ans a) :
    Serves ans (k a) ans' h I := fun q s o => hh q s (o.right out)

theorem body {b : α → Alg S (α ⊕ β)} {x y} (hh : Serves ans (.loop b x) ans' h I) (r : Alg.Reach ans b x y) :
    Serves ans (b y) ans' h I := fun q s o => hh q s (o.body r)

end Alg.Serves

namespace Alg

variable {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Alg S α} {h : Host S S' σ} {I : σ → Prop} {s : σ}

private theorem abides_hosted {ok} (hh : Serves ans t ans' h I) (hs : I s)
    (ha : ∀ q s, t.Asked ans q → I s → (h q s).Asks ans' ok) :
    (t.hosted h s).Abides ans' ok fun o => ∀ r ∈ o, t.Out ans r.1 ∧ I r.2 := by
  induction t generalizing s with
  | pure a => exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, hs⟩)
  | note => exact .bind (.of_asks fun _ => False.elim) fun _ _ => .pure (by rintro _ ⟨⟩; exact ⟨rfl, hs⟩)
  | ask q => exact ⟨hh q s rfl hs, ha q s rfl hs⟩
  | bind t k ih ih' =>
    refine (ih hh.left hs fun q s o => ha q s o.left).bind ?_
    rintro (_ | r) hr
    · exact .pure nofun
    · obtain ⟨o, hs⟩ := hr r rfl
      exact (ih' _ (hh.right o) hs fun q s o' => ha q s (o'.right o)).imp fun _ h r e => (h r e).imp_left (⟨_, o, ·⟩)
  | loop b x ih =>
    refine .loop (fun p => Reach ans b x p.1 ∧ I p.2) ⟨.refl, hs⟩ fun p ⟨r, hs⟩ =>
      (ih _ (hh.body r) hs fun q s o => ha q s (o.body r)).bind ?_
    rintro (_ | ⟨y | a, s⟩) hr
    · exact .pure nofun
    · exact .pure ((hr _ rfl).imp_left r.tail)
    · exact .pure (by rintro _ ⟨⟩; exact (hr _ rfl).imp_left (⟨_, r, ·⟩))

/-- Every output other than «failure» is an output of `t`. -/
theorem sure_hosted (hh : Serves ans t ans' h I) (hs : I s) :
    (t.hosted h s).Sure ans' fun o => ∀ r ∈ o, t.Out ans r.1 ∧ I r.2 :=
  (abides_hosted (ok := ⊤) hh hs fun _ _ _ _ _ _ => trivial).sure

theorem asks_hosted {ok} (hh : Serves ans t ans' h I) (hs : I s)
    (ha : ∀ q s, t.Asked ans q → I s → (h q s).Asks ans' ok) : (t.hosted h s).Asks ans' ok :=
  (abides_hosted hh hs ha).asks

variable {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] {E : Fn S V} {E' : Fn S' V} {τ : ℝ≥0∞}
  {g : Option (α × σ) → V} {f : α → V}

/-- The host as an oracle whose state is the memory; giving up is worth `z`. -/
@[expose] noncomputable def _root_.QL.Host.fn (h : Host S S' σ) [Marking V] (E : Fn S' V) (τ : ℝ≥0∞) (z : V) :
    Fn S (σ → V) := fun q f s => (h q s).wp E τ fun o => o.elim z fun r => f r.1 r.2

theorem _root_.QL.Host.good_fn [Payoff V] {_ : Marking V} {z} (hE' : E'.Good ans') : (h.fn E' τ z).Good ⊤ :=
  ⟨fun _ _ _ c le _ => wp_le_add hE' fun | none, _ => Payoff.le_add_self c z | some r, _ => le r.1 trivial r.2⟩

/-- A call is worth what the answer of the host is worth. -/
theorem wp_hosted {m : Marking V} {z} (e : g none = z) : (t.hosted h s).wp E' τ g =
    @wp _ _ _ _ (m.pi σ) (h.fn E' τ z) τ _ t (fun a s => g (some (a, s))) s := by
  induction t generalizing s with
  | pure | note => rfl
  | ask q => exact congrArg _ (funext fun | none => e | some _ => rfl)
  | bind t k ih ih' => exact (ih e).trans (congrFun (congrArg _ (funext₂ fun a s => ih' a e)) s)
  | @loop γ _ b x ih =>
    have round (X : γ × σ → V) (y s) := (ih y (s := s) (g := fun o => Sum.elim X g (o.elim (.inr none) fun r =>
      r.1.elim (fun y => .inl (y, r.2)) fun a => .inr (some (a, r.2)))) e).trans
        (congrArg (@wp _ _ _ _ (m.pi σ) _ τ _ (b y) · s)
          (funext (g := Sum.elim (fun y s => X (y, s)) fun a s => g (some (a, s))) fun | .inl _ | .inr _ => rfl))
    refine le_antisymm (le_trans (le_iInf₂ fun X hX => ?_) (wp_loop_apply s).ge) (le_iInf₂ fun X hX => ?_)
    · refine wp_loop_le (fun p : γ × σ => X p.1 p.2) (fun p => ?_) (x, s)
      exact le_of_eq_of_le (congrArg (HAdd.hAdd τ) (round (fun p => X p.1 p.2) p.1 p.2)) (hX p.1 p.2)
    · refine @wp_loop_le _ _ _ _ _ _ _ _ _ _ (m.pi σ) (fun y s => X (y, s)) (fun y s => ?_) x s
      exact le_of_eq_of_le (congrArg (HAdd.hAdd τ) (round X y s)).symm (hX (y, s))

/-- The value is at most that of `t` with oracles `E` that bound the host. -/
theorem wp_hosted_le [Payoff V] (hh : Serves ans t ans' h I) (hs : I s) (hE' : E'.Good ans') (hE : E.Good ⊤)
    (hg : ∀ a s, t.Out ans a → I s → g (some (a, s)) ≤ f a)
    (hq : ∀ q s u, t.Asked ans q → I s → (h q s).wp E' τ (fun o => o.elim (g none) fun r => u r.1) ≤ E q u) :
    (t.hosted h s).wp E' τ g ≤ t.wp E τ f := by
  refine (wp_hosted rfl).trans_le (wp_le_of_states I hE
    (fun q o u v le s hs => (wp_mono hE' ?_).trans (hq q s v o hs)) (fun a o s => hg a s o) hs)
  rintro (_ | r) o'
  exacts [le_rfl, le _ (hh q s o hs _ o' r rfl).1 r.2 (hh q s o hs _ o' r rfl).2]

/-- If the host gives up with probability at most `ε` on each of at most `Q` calls. -/
theorem prob_hosted_le {L' : Laws S'} {ε Q : ℝ≥0∞} (hh : Serves ans t L'.ans h I) (hs : I s)
    (hq : ∀ q s, t.Asked ans q → I s → (h q s).prob L' (· = none) ≤ ε) (count : t.callCount ans ≤ Q) :
    (t.hosted h s).prob L' (· = none) ≤ ε * Q := by
  refine (wp_hosted_le (E := (Laws.on ans).fn fun _ => ε) (f := 0) hh hs (L'.good 0) (good_on ..).top (by simp)
    fun q s u o hs => ?_).trans (le_trans ?_ (mul_le_mul_right count ε))
  · refine (wp_le_prob (P := (· = none)) (x := 1) (y := (Laws.on ans).fn 0 q u) ?_ ?_).trans ?_
    · rintro _ - rfl; simp
    · rintro (_ | r) o' e
      exacts [(e rfl).elim, (zero_add _).ge.trans (Laws.le_fn_on (p := 0) (hh q s o hs _ o' r rfl).1)]
    · rw [mul_one, Laws.fn, Pi.zero_apply, zero_add]
      exact add_le_add_left (hq q s o hs) _
  · exact wp_price_le_mul zero_le fun _ _ => (mul_one ε).ge

/-- The cost, if a call of the host costs at most `T`. -/
theorem wp_hosted_le_cost {E' : Fn S'} {T : ℝ≥0∞} (hh : Serves ans t ans' h I) (hs : I s) (hE' : E'.Good ans')
    (hT : ∀ q s, t.Asked ans q → I s → (h q s).wp E' τ 0 ≤ T) :
    (t.hosted h s).wp E' τ 0 ≤ t.wp ((Laws.on ans).fn fun _ => T) τ 0 := by
  refine wp_hosted_le hh hs hE' (good_on ..).top (fun _ _ _ _ => le_rfl) fun q s u o hs => ?_
  refine (wp_le_add (c := (Laws.on ans).fn 0 q u) (g := 0) hE' ?_).trans ?_
  · rintro (_ | r) o'
    exacts [zero_le, le_add_right ((zero_add _).ge.trans (Laws.le_fn_on (p := 0) (hh q s o hs _ o' r rfl).1))]
  · rw [Laws.fn, Pi.zero_apply, zero_add, add_comm]
    exact add_le_add_left (hT q s o hs) _

/-- The execution is repeated with a host `h'` that gives the same answers from memories that are related by `T`, if
the last memory is in `R`. -/
theorem replay_hosted {S'' : Interface} {ans'' : AllowedAnswers S''} {σ' : Type} {h' : Host S S'' σ'} {R : σ → Prop}
    {T : σ → σ' → Prop} (hh : Serves ans t ans' h I) (hs : I s)
    (hR : ∀ q s r, t.Asked ans q → I s → (h q s).Out ans' (some r) → R r.2 →
      R s ∧ ∀ l, T s l → ∃ l', (h' q l).Out ans'' (some (r.1, l')) ∧ T r.2 l')
    {r : α × σ} (o : (t.hosted h s).Out ans' (some r)) (hr : R r.2) :
    R s ∧ ∀ l, T s l → ∃ l', (t.hosted h' l).Out ans'' (some (r.1, l')) ∧ T r.2 l' := by
  induction t generalizing s with
  | pure a => cases o; exact ⟨hr, fun l hl => ⟨l, rfl, hl⟩⟩
  | note => obtain ⟨_, -, ⟨⟩⟩ := o; exact ⟨hr, fun l hl => ⟨l, ⟨(), rfl, rfl⟩, hl⟩⟩
  | ask q => exact hR q s r rfl hs o hr
  | bind t k ih ih' =>
    obtain ⟨_ | p, o, o'⟩ := o
    · cases o'
    obtain ⟨out, hp⟩ := sure_hosted hh.left hs _ o p rfl
    obtain ⟨hp', rest⟩ := ih' _ (hh.right out) hp (fun q s r o' => hR q s r (o'.right out)) o' hr
    refine (ih hh.left hs (fun q s r o => hR q s r o.left) o hp').imp_right fun first l hl => ?_
    obtain ⟨l', o, hl'⟩ := first l hl
    exact (rest l' hl').imp fun _ => .imp_left (⟨some (p.1, l'), o, ·⟩)
  | loop b x ih =>
    have round y s r (reach : Reach ans b x y) (hs : I s) :=
      ih y (r := r) (hh.body reach) hs fun q s r o => hR q s r (o.body reach)
    obtain ⟨p, reach, _ | ⟨y | a, s'⟩, o, ⟨⟩⟩ := o
    suffices Reach ans b x (x, s).1 → I (x, s).2 → R (x, s).2 ∧ ∀ l, T (x, s).2 l →
        ∃ l', ((loop b (x, s).1).hosted h' l).Out ans'' (some (a, l')) ∧ T s' l' from this .refl hs
    generalize (x, s) = p₀ at reach
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine fun r hs => (round _ _ _ r hs o hr).imp_right fun last l hl => (last l hl).imp fun l' => ?_
      exact .imp_left fun o => .stop ⟨some (.inr a, l'), o, rfl⟩
    | head o' _ ih =>
      obtain ⟨_ | ⟨y | a, s⟩, o', ⟨⟩⟩ := o'
      intro r hs
      obtain ⟨out, hs'⟩ := sure_hosted (hh.body r) hs _ o' _ rfl
      obtain ⟨hR', rest⟩ := ih (r.tail out) hs'
      refine (round _ _ _ r hs o' hR').imp_right fun first l hl => ?_
      obtain ⟨l', o, hl'⟩ := first l hl
      exact (rest l' hl').imp fun _ => .imp_left (.more ⟨some (.inl y, l'), o, rfl⟩)

end Alg

end QL
