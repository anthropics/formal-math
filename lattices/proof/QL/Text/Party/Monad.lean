/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Crypto
import QL.Prob.Pmf.Monad

/-! # Parties form a monad; loops, morphisms, executions and simulations -/

public section

namespace QL.Cryptography.Process

variable {S S' T : Interface} {α β γ σ τ : Type}

@[simp] theorem pure_eq (a : α) : (pure a : Process S α) = ret a := rfl
@[simp] theorem bind_eq (t : Process S α) (k : α → Process S β) : t >>= k = t.bind k := rfl
@[simp] theorem map_eq (f : α → β) (t : Process S α) : f <$> t = t.bind fun a => ret (f a) := rfl
@[simp] theorem ret_bind (a : α) (k : α → Process S β) : (ret a).bind k = k a := rfl
@[simp] theorem ask_bind (q : S.Query) (k : S.Answer q → Process S α) (f : α → Process S β) :
    (ask q k).bind f = ask q fun a => (k a).bind f := rfl
@[simp] theorem draw_bind (μ : PMF γ) (k : γ → Process S α) (f : α → Process S β) :
    (draw μ k).bind f = draw μ fun a => (k a).bind f := rfl
@[simp] theorem bind_ret (t : Process S α) : t.bind ret = t := by induction t <;> simp [*]
@[simp] theorem bind_assoc' (t : Process S α) (k : α → Process S β) (k' : β → Process S γ) :
    (t.bind k).bind k' = t.bind fun a => (k a).bind k' := by induction t <;> simp [*]

instance : LawfulMonad (Process S) := LawfulMonad.mk' _ bind_ret (fun _ _ => rfl) bind_assoc'

/-! ## Loops -/

/-- A loop with one body, unrolled at its first round. -/
theorem iter_succ' (f : σ → Process S σ) (s : σ) (n : ℕ) :
    iter (fun _ => f) s (n + 1) = (f s).bind fun s => iter (fun _ => f) s n := by
  induction n with
  | zero => exact (bind_ret _).symm
  | succ n ih => rw [iter, ih, bind_assoc']; rfl

theorem iter_eq_foldlM {n} {f : ℕ → σ → Process S σ} {s : σ} :
    iter f s n = (List.range n).foldlM (fun x j => f j x) s := by
  induction n <;> simp [iter, List.range_succ, *]

theorem mapM_eq_foldlM (f : α → Process S β) (l : List α) :
    l.mapM f = l.foldlM (fun u a => (f a).bind fun b => ret (u ++ [b])) [] := by
  suffices ∀ u, ((l.mapM f).bind fun v => ret (u ++ v)) = l.foldlM (fun u a => (f a).bind fun b => ret (u ++ [b])) u by
    simpa using this []
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih, bind_assoc']

theorem iter_congr {f g : ℕ → σ → Process S σ} {s n} (same : ∀ j < n, f j = g j) :
    iter f s n = iter g s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, iter, ih fun j hj => same j (by omega), same n (by omega)]

/-- A function of each result is a function of the list of results. -/
theorem mapM_map (f : α → Process S β) (g : β → γ) (l : List α) :
    (l.mapM fun x => (f x).bind fun y => ret (g y)) = (l.mapM f).bind fun r => ret (r.map g) := by
  induction l <;> simp [*]

/-- A loop without calls and draws. -/
theorem foldlM_ret (f : σ → α → σ) (l : List α) (s : σ) :
    (l.foldlM (fun x a => ret (f x a)) s : Process S σ) = ret (l.foldl f s) := by
  induction l generalizing s <;> simp [*]

/-- A map from parties to a monad that respects `ret` and `bind`; it then respects the loops. -/
structure Hom {M : Type → Type _} [Monad M] (m : ∀ {α}, Process S α → M α) : Prop where
  ret : ∀ {α} (a : α), m (ret a) = pure a
  bind : ∀ {α β} (t : Process S α) (k : α → Process S β), m (t.bind k) = m t >>= fun a => m (k a)

namespace Hom

variable {M : Type → Type _} [Monad M] {m : ∀ {α}, Process S α → M α} (h : Hom @m)
include h

theorem foldlM (f : σ → α → Process S σ) (s) (l : List α) : m (l.foldlM f s) = l.foldlM (fun x a => m (f x a)) s := by
  induction l generalizing s <;> simp [h.ret, h.bind, *]

theorem mapM [LawfulMonad M] (f : α → Process S β) (l : List α) : m (l.mapM f) = l.mapM fun a => m (f a) := by
  induction l <;> simp [h.ret, h.bind, *]

theorem iter (f : ℕ → σ → Process S σ) (s n) :
    m (iter f s n) = (List.range n).foldlM (fun x j => m (f j x)) s := iter_eq_foldlM ▸ h.foldlM ..

end Hom

/-- Between parties, `iter` goes to `iter`. -/
theorem Hom.iter_iter {m : ∀ {α}, Process S α → Process S' α} (h : Hom @m) (f : ℕ → σ → Process S σ) (s n) :
    m (Process.iter f s n) = Process.iter (fun j x => m (f j x)) s n := (h.iter ..).trans iter_eq_foldlM.symm

/-! ## Executions -/

section
variable (h : ∀ q, σ → PMF (S.Answer q × σ)) (K : ∀ q, PMF (S.Answer q)) (s : σ)

@[simp] theorem run_ret (a : α) : (ret a : Process S α).run h s = .pure (a, s) := rfl
@[simp] theorem run_ask (q : S.Query) (k : S.Answer q → Process S α) :
    (ask q k).run h s = (h q s).bind fun r => (k r.1).run h r.2 := rfl
@[simp] theorem run_draw (μ : PMF β) (k : β → Process S α) : (draw μ k).run h s = μ.bind fun b => (k b).run h s := rfl
@[simp] theorem call_ask (q : S.Query) (k : S.Answer q → Process S α) :
    (ask q k).call K = (K q).bind fun a => (k a).call K :=
  rfl
@[simp] theorem call_draw (μ : PMF β) (k : β → Process S α) : (draw μ k).call K = μ.bind fun b => (k b).call K := rfl
@[simp] theorem run_bind (t : Process S α) (k : α → Process S β) :
    (t.bind k).run h s = (t.run h s).bind fun r => (k r.1).run h r.2 := by
  induction t generalizing s <;> simp [*, run]
@[simp] theorem run_lift (μ : PMF α) : (lift μ : Process S α).run h s = μ.map (·, s) := rfl
@[simp] theorem run_query (q : S.Query) : (query q).run h s = h q s := PMF.bind_pure _
@[simp] theorem call_ret (a : α) : (ret a : Process S α).call K = .pure a := rfl
@[simp] theorem call_bind (t : Process S α) (k : α → Process S β) :
    (t.bind k).call K = (t.call K).bind fun a => (k a).call K := by induction t <;> simp [*]
@[simp] theorem call_lift (μ : PMF α) : (lift μ : Process S α).call K = μ := PMF.bind_pure _
@[simp] theorem call_query (q : S.Query) : (query q).call K = K q := PMF.bind_pure _

theorem hom_call : Hom (call (S := S) K) := ⟨call_ret K, call_bind K⟩

@[simp] theorem call_mapM (f : α → Process S β) (l : List α) : (l.mapM f).call K = l.mapM fun a => (f a).call K :=
  (hom_call K).mapM ..
theorem call_iter (f : ℕ → σ → Process S σ) (n : ℕ) :
    (iter f s n).call K = (List.range n).foldlM (fun x j => (f j x).call K) s := (hom_call K).iter ..

/-- A challenger that keeps its state is a stateless oracle. -/
theorem run_const (K : σ → ∀ q, PMF (S.Answer q)) (t : Process S α) :
    t.run (fun q s => (K s q).map (·, s)) s = (t.call (K s)).map (·, s) := by
  induction t <;> simp [*, PMF.map_bind, PMF.pure_map, Function.comp_def]

theorem call_eq_run (t : Process S α) : t.call K = (t.run (fun q (u : Unit) => (K q).map (·, u)) ()).map Prod.fst := by
  rw [run_const () fun _ => K, PMF.map_comp]; exact (PMF.map_id _).symm

end

/-- A reduction `h` against the challenger `g` is a challenger. -/
@[expose] noncomputable def under (h : ∀ q, σ → Process S' (S.Answer q × σ)) (g : ∀ q, τ → PMF (S'.Answer q × τ))
    (q : S.Query) (p : σ × τ) :
    PMF (S.Answer q × σ × τ) := ((h q p.1).run g p.2).map fun r => (r.1.1, r.1.2, r.2)

theorem run_sim (h : ∀ q, σ → Process S' (S.Answer q × σ)) (g : ∀ q, τ → PMF (S'.Answer q × τ))
    (t : Process S α) (s : σ) (s' : τ) :
    (t.simulate h s).run g s' = (t.run (under h g) (s, s')).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction t generalizing s s' <;> simp [*, simulate, under, PMF.map_bind, PMF.pure_map, Function.comp_def]

theorem call_sim (h : ∀ q, σ → Process S' (S.Answer q × σ)) (K : ∀ q, PMF (S'.Answer q)) (t : Process S α) (s : σ) :
    (t.simulate h s).call K = t.run (fun q s => (h q s).call K) s := by
  induction t generalizing s <;> simp [*, simulate]

theorem subst_bind (h : ∀ q, Process S' (S.Answer q)) (t : Process S α) (k : α → Process S β) :
    (t.bind k).subst h = (t.subst h).bind fun a => (k a).subst h := by induction t <;> simp [*, subst]

theorem hom_subst (h : ∀ q, Process S' (S.Answer q)) : Hom (subst h) := ⟨fun _ => rfl, subst_bind h⟩

theorem subst_eq_sim (h : ∀ q, Process S' (S.Answer q)) (t : Process S α) :
    t.subst h = (t.simulate (fun q (u : Unit) => (h q).bind fun a => ret (a, u)) ()).bind fun r => ret r.1 := by
  induction t <;> simp [*, subst, simulate]

theorem run_subst (h : ∀ q, Process S' (S.Answer q)) (g : ∀ q, τ → PMF (S'.Answer q × τ)) (t : Process S α) (s : τ) :
    (t.subst h).run g s = t.run (fun q s => (h q).run g s) s := by induction t generalizing s <;> simp [*, subst]

theorem call_subst (h : ∀ q, Process S' (S.Answer q)) (K : ∀ q, PMF (S'.Answer q)) (t : Process S α) :
    (t.subst h).call K = t.call fun q => (h q).call K := by induction t <;> simp [*, subst]

theorem subst_subst (φ : ∀ q, Process S' (S.Answer q)) (ψ : ∀ q, Process T (S'.Answer q)) (t : Process S α) :
    (t.subst φ).subst ψ = t.subst fun q => (φ q).subst ψ := by induction t <;> simp [*, subst, subst_bind]

end QL.Cryptography.Process
