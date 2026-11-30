/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops

/-! # Substitutions move inward -/

public section

namespace QL.Alg

variable {S S' S'' R : Interface} {α β σ : Type}

theorem subst_ask (t : Alg S α) : t.subst ask = t := by induction t <;> simp [subst, *]

theorem subst_subst (t : Alg S α) (h : ∀ q, Alg S' (S.Answer q)) {S'' : Interface} (h' : ∀ q, Alg S'' (S'.Answer q)) :
    (t.subst h).subst h' = t.subst fun q => (h q).subst h' := by
  induction t <;> simp [subst, *]

@[simp] theorem subst_step [Enc α] {l} {a : α} {h : ∀ q, Alg S' (S.Answer q)} :
    (Alg.step l a : Alg S α).subst h = Alg.step l a := rfl

section
variable (h : ∀ q, Alg S' (S.Answer q))

theorem subst_andThen (t : Alg S (Option α)) (k : α → Alg S (Option β)) :
    (andThen t k).subst h = andThen (t.subst h) fun a => (k a).subst h :=
  congrArg (Alg.bind _) (funext fun o => by cases o <;> rfl)

theorem subst_forEach (l : List β) (s : σ) (f : β → σ → Alg S σ) :
    (forEach l s f).subst h = forEach l s fun x s => (f x s).subst h :=
  congrArg (loop · _) (funext fun | ([], _) | (_ :: _, _) => rfl)

theorem subst_forEachUntil (l : List β) (s : σ) (f : β → σ → Alg S (σ ⊕ α)) :
    (forEachUntil l s f).subst h = forEachUntil l s fun x s => (f x s).subst h :=
  congrArg (loop · _) (funext fun | ([], _) | (_ :: _, _) => rfl)

theorem subst_mapA (l : List α) (f : α → Alg S β) : (mapA l f).subst h = mapA l fun x => (f x).subst h :=
  subst_forEach ..

theorem subst_mapTry (l : List α) (f : α → Alg S (Option β)) :
    (mapTry l f).subst h = mapTry l fun a => (f a).subst h := congrArg (bind · _) (subst_forEachUntil ..)

theorem subst_tries (N : ℕ) (t : Alg S (Option α)) : (tries N t).subst h = tries N (t.subst h) :=
  congrArg (bind · _) (subst_forEachUntil ..)

theorem subst_tab [Enumeration α] [DecidableEq α] (f : α → Alg S β) :
    (tab f).subst h = tab fun i => (f i).subst h := by
  rw [tab, tab, subst, subst_mapA]
  congr 1
  funext l
  split <;> rfl

theorem subst_either_inl (h' : ∀ q, Alg S' (R.Answer q)) (t : Alg S α) : t.inl.subst (either h h') = t.subst h :=
  subst_subst ..

theorem subst_either_inr (h' : ∀ q, Alg S' (R.Answer q)) (t : Alg R α) : t.inr.subst (either h h') = t.subst h' :=
  subst_subst ..

end

theorem subst_compute {t : Alg noInterface α} (h : ∀ q, Alg S' (S.Answer q)) : (compute t).subst h = compute t :=
  (subst_subst ..).trans (congrArg t.subst (funext fun q : Empty => q.elim))

theorem subst_firstSome {l : List β} {f : β → Alg S (Option α)} (h : ∀ q, Alg S' (S.Answer q)) :
    (firstSome l f).subst h = firstSome l fun x => (f x).subst h := congrArg (bind · _) (subst_forEachUntil ..)

theorem subst_collect {n : ℕ} {f : ℕ → Alg S β} (h : ∀ q, Alg S' (S.Answer q)) :
    (collect n f).subst h = collect n fun c => (f c).subst h := by
  simp only [collect, subst]
  congr! 2
  split <;> rfl

theorem hosted_subst (t : Alg S α) (h : Host S S' σ) (g : ∀ q, Alg S'' (S'.Answer q)) (s : σ) :
    (t.hosted h s).subst g = t.hosted (fun q s => (h q s).subst g) s := by
  induction t generalizing s with
  | pure | ask | note => rfl
  | bind t k ih ih' =>
    refine congr (congrArg Alg.bind (ih s)) (funext fun o => ?_)
    cases o
    exacts [rfl, ih' ..]
  | loop b x ih => exact congrArg (Alg.loop · _) (funext fun p => congrArg (Alg.bind · _) (ih ..))

theorem subst_hosted (t : Alg S α) (g : ∀ q, Alg S' (S.Answer q)) (h : Host S' S'' σ) (s : σ) :
    (t.subst g).hosted h s = t.hosted (fun q => (g q).hosted h) s := by
  induction t generalizing s with
  | pure | ask | note => rfl
  | bind t k ih ih' => simp only [subst, hosted, ih, ih']
  | loop b x ih => exact congrArg (Alg.loop · _) (funext fun p => congrArg (Alg.bind · _) (ih ..))

end QL.Alg
