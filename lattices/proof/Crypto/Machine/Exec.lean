/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Answers
public import Crypto.Machine.Step
import Crypto.Machine.Paths
import Crypto.Util.List

/-! # The machine runs the computation of its program

The branches of `exec` are the branches of `Control.cut`, the halted ones those of `Control.tree`; each reports the
charges of a path, and each path is realized against some oracle. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ χ : Type} {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar} {p : Prop} {base : ℕ} {c : Control Ω Ξ Unit}
  {K : QBank} {x : Transcript ar}

public theorem Control.final_cfg {x : χ} : (⟨c.a, c.stack, c.stores, x⟩ : Control Ω Ξ χ).Final ↔ c.Final := .rfl

public theorem Control.C_cfg {x : χ} : (⟨c.a, c.stack, c.stores, x⟩ : Control Ω Ξ χ).C = c.C := rfl

variable [DecidableEq Ω] [DecidableEq Ξ]

/-- A run that has ended rests. -/
public theorem exec_final (h : c.Final) (fuel : ℕ) :
    exec ar O R fuel (c.cfg K x) = [(c.cfg K x, { space := c.fp })] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have : step ar O R (c.cfg K x) = [(c.cfg K x, {})] := by
      simp only [step, at?_eq_none_iff.2 h.2, ret, h.1]
    simp only [exec, this, ih, List.flatMap_singleton, List.map_singleton]
    exact congrArg (fun n => [(c.cfg K x, ({ space := n } : Tally Ω Ξ))]) (show max (max c.fp 0) c.fp = c.fp by simp)

/-- More fuel changes nothing once all branches have halted. -/
public theorem exec_add_of_final (k T : ℕ) (c : Cfg Ω Ξ (Transcript ar)) (h : ∀ r ∈ exec ar O R T c, r.1.Final) :
    exec ar O R (T + k) c = exec ar O R T c := by
  induction T generalizing c with
  | zero =>
    obtain ⟨⟨a, st, l, x⟩, K⟩ := c
    exact exec_final (c := ⟨a, st, l, ()⟩) (Control.final_cfg.1 (h _ (List.mem_singleton_self _))) _
  | succ T ih =>
    rw [Nat.add_right_comm, exec, exec]
    refine List.flatMap_congr fun r hr => congrArg _ (ih _ fun r' hr' => ?_)
    exact h (r'.1, { space := c.fp } + r.2 + r'.2) (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨r', hr', rfl⟩⟩)

/-- A branch of a run begins with a result `b` of the transition. -/
public theorem mem_exec_succ (h : c.WellFormed p base K.W) {fuel : ℕ} {r}
    (hr : r ∈ exec ar O R (fuel + 1) (c.cfg K x)) :
    ∃ b ∈ (c.next ar.qsig base).branches O R K x, ∃ τ, Charges p K.W b.bank.W b.events b.steps τ ∧
      ∃ r' ∈ exec ar O R fuel (b.control.cfg b.bank b.side), r = (r'.1, { space := c.fp } + τ + r'.2) := by
  obtain ⟨first, stepped, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨r', rest, rfl⟩ := List.mem_map.1 hr
  obtain ⟨b, hb, e, charges⟩ := forall₂_mem_left (matches_step h) stepped
  exact ⟨b, hb, _, charges, r', e ▸ rest, rfl⟩

/-- The halted branches of the machine are the branches of its computation; they are charged its steps and the prices
of its calls. -/
public theorem exec_eq_weigh (h : c.WellFormed p base K.W) (fuel n : ℕ) :
    (((exec ar O R fuel (c.cfg K x)).filter fun r => decide r.1.Final).map fun r =>
        (r.1.C, n + r.2.own, r.1.bank, r.1.side)) =
      (branches O R (weigh (Eff.charge ar.prices) n (c.tree ar.qsig base fuel)) K x).map fun b =>
        (b.1.1.1, b.1.1.2.steps + b.1.2, b.2) := by
  induction fuel generalizing c K x n with
  | zero => unfold Control.tree; split <;> simp [exec, branches, Control.final_cfg, Control.C_cfg, *]
  | succ fuel ih =>
    unfold Control.tree; split
    · simp [exec_final ‹_›, branches, Control.final_cfg, Control.C_cfg, *]
    · have steps := matches_step (O := O) (R := R) (x := x) h
      have laid := fun b => (h.next (Θ := ar.qsig)).of_mem_branches (O := O) (R := R) (x := x) (b := b)
      simp only [exec, h.next.branches_weigh, weigh_map, branches_map, List.filter_flatMap,
        List.map_flatMap, List.filter_map, List.map_map, Function.comp_def]
      generalize step ar O R _ = l, Transition.branches O R K x _ = l' at steps laid
      -- Result by result: the transition has the events `es`, takes `m` steps and leads to `c'`, `K'`, `x'`.
      induction steps with
      | nil => rfl
      | @cons r b _ _ first _ others =>
        obtain ⟨es, c', m, K', x'⟩ := b
        obtain ⟨cfg, charges⟩ := first
        have rest := congrArg (List.map fun a => (a.1, m + a.2.1, a.2.2))
          (ih (x := x') (laid _ List.mem_cons_self).2 (n + Trace.weight (Eff.charge ar.prices) es))
        simp only [List.map_map, Function.comp_def] at rest
        rw [List.flatMap_cons, List.flatMap_cons, others fun b hm => laid b (List.mem_cons_of_mem _ hm), cfg]
        simp only [Cost.add_steps, Nat.add_assoc, ← rest]
        refine congrArg (· ++ _) (List.map_congr_left fun r' _ => ?_)
        refine congrArg (_, ·, _) (show n + (0 + r.2.own + r'.2.own) = _ from ?_)
        rw [charges.own]; dsimp only; omega

/-- The same without the charge. -/
public theorem exec_eq (h : c.WellFormed p base K.W) (fuel : ℕ) :
    (((exec ar O R fuel (c.cfg K x)).filter fun r => decide r.1.Final).map fun r => (r.1.C, r.1.bank, r.1.side)) =
      (branches O R (c.tree ar.qsig base fuel) K x).map fun b => (b.1.1, b.2) := by
  have := congrArg (List.map fun r => (r.1, r.2.2)) (exec_eq_weigh (O := O) (R := R) (x := x) h fuel 0)
  rw [← map_fst_weigh (p := Eff.charge ar.prices) 0 (c.tree ..), branches_map]
  simpa only [List.map_map, Function.comp_def] using this

/-- The branch `r` has halted with the store and the charges of the path `es` to `l`. -/
public structure Reports (p : Prop) (top : ℕ) (es : Trace ar.qsig) (l : Store × Cost)
    (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) : Prop where
  final : r.1.Final
  store : r.1.C = l.1
  own : r.2.own = l.2.steps + Trace.weight (Eff.charge ar.prices) es
  calls : r.2.calls = Trace.counts es
  space : r.2.space = l.2.space
  depth : p → SameDepth top r.2.events (Trace.qevents ar.qdepth top es)

/-- The branch `r` from the transcript `x`, halted or not, has the state, the exchanges and the charges of the path `es`
to `l`. -/
public structure Reached (p : Prop) (top : ℕ) (x : Transcript ar) (es : Trace ar.qsig) (l : Control Ω Ξ Unit × Cost)
    (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) : Prop where
  state : r.1 = l.1.cfg r.1.bank ((Trace.exchanges es).reverse ++ x)
  own : r.2.own = l.2.steps + Trace.weight (Eff.charge ar.prices) es
  calls : r.2.calls = Trace.counts es
  space : r.2.space = l.2.space
  depth : p → SameDepth top r.2.events (Trace.qevents ar.qdepth top es)

section
variable {top : ℕ} {es : Trace ar.qsig} {l : Control Ω Ξ Unit × Cost} {r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ}

public theorem Reached.final (h : Reached p top x es l r) : r.1.Final ↔ l.1.Final := h.state ▸ .rfl

public theorem Reached.store (h : Reached p top x es l r) : r.1.C = l.1.C := h.state ▸ rfl

public theorem Reached.side (h : Reached p top x es l r) : r.1.side = (Trace.exchanges es).reverse ++ x :=
  congrArg (·.side) h.state

theorem Reached.reports (h : Reached p top x es l r) (final : l.1.Final) : Reports p top es (l.1.C, l.2) r :=
  { h with final := h.final.2 final, store := h.store }

theorem Reached.rest : Reached (ar := ar) p top x [] (c, ⟨0, c.fp⟩) (c.cfg K x, { space := c.fp }) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => .refl _ _⟩

theorem Reached.step {top' n m : ℕ} {es' : Trace ar.qsig} {τ : Tally Ω Ξ} (h : Charges p top top' es n τ)
    (h' : Reached p top' ((Trace.exchanges es).reverse ++ x) es' l r) :
    Reached p top x (es ++ es') (l.1, ⟨n, m⟩ + l.2) (r.1, { space := m } + τ + r.2) where
  state := h'.state.trans (by simp)
  own := show 0 + τ.own + r.2.own = _ by simp [h.own, h'.own]; omega
  calls := show 0 + τ.calls + r.2.calls = _ by funext x; simp [h.calls, h'.calls, Trace.counts]
  space := show max (max m τ.space) r.2.space = _ by simp [h.space, h'.space]
  depth hp := h.depth hp _ _ (h'.depth hp)

end

/-- The branches of the machine, halted or not, are those of the run that is cut off. -/
public theorem exec_matches_cut (h : c.WellFormed p base K.W) (fuel : ℕ) :
    List.Forall₂ (fun r b => (r.1.bank, r.1.side) = b.2 ∧
        ∃ es, (c.cut ar.qsig base fuel).Path es b.1 ∧ Reached p K.W x es b.1 r)
      (exec ar O R fuel (c.cfg K x)) (branches O R (c.cut ar.qsig base fuel) K x) := by
  induction fuel generalizing c K x with
  | zero => exact .cons ⟨rfl, _, .done _, .rest⟩ .nil
  | succ fuel ih =>
    rw [Control.cut, branches_bind, ← h.next.map_branches, List.flatMap_map]
    refine List.rel_flatMap ((List.forall₂_and_left _ _).2 ⟨fun _ => id, (matches_step h).flip⟩).flip ?_
    rintro ⟨_, τ⟩ b ⟨hb, rfl, charges⟩
    obtain ⟨first, formed⟩ := h.next.of_mem_branches hb
    simp only [branches_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (ih formed).imp fun r b' ⟨same, es, path, reached⟩ => ⟨same, _, path_bind.2
      ⟨_, _, _, first, path_map.2 ⟨_, path, rfl⟩, rfl⟩, .step charges (h.next.side_of_mem_branches hb ▸ reached)⟩

/-- A branch is a path of the run that is cut off. -/
public theorem cut_of_mem_exec (h : c.WellFormed p base K.W) {fuel : ℕ} {r} (hr : r ∈ exec ar O R fuel (c.cfg K x)) :
    ∃ es l, (c.cut ar.qsig base fuel).Path es l ∧ Reached p K.W x es l r :=
  have ⟨_, _, _, es, path, reached⟩ := forall₂_mem_left (exec_matches_cut h fuel) hr
  ⟨es, _, path, reached⟩

/-- A halted branch is a path of the computation; one that has not halted makes it partial. -/
public theorem path_of_mem_exec (h : c.WellFormed p base K.W) {fuel : ℕ} {r}
    (hr : r ∈ exec ar O R fuel (c.cfg K x)) :
    (∃ es l, (c.tree ar.qsig base fuel).Path es l ∧ Reports p K.W es l r) ∨
      ¬r.1.Final ∧ ¬(c.tree ar.qsig base fuel).Total :=
  have ⟨es, l, path, reached⟩ := cut_of_mem_exec h hr
  (em l.1.Final).imp (fun final => ⟨es, _, Control.path_tree_iff_cut.2 ⟨_, path, final, rfl⟩, reached.reports final⟩)
    fun going => ⟨mt reached.final.1 going, fun total => going ((Control.total_tree_iff.1 total).path path)⟩

/-- The machine holds no more qubits than the computation uses. -/
public theorem width_le_of_mem_exec (h : c.WellFormed p base K.W) {N : ℕ∞}
    {fuel fuel' : ℕ} (hf : fuel ≤ fuel') (hN : Comp.QubitsWithin N K.W (c.tree ar.qsig base fuel')) {r}
    (hr : r ∈ exec ar O R fuel (c.cfg K x)) : r.1.bank.W ≤ N := by
  induction fuel generalizing c K x r fuel' with
  | zero => cases List.mem_singleton.1 hr; exact hN.le
  | succ fuel ih =>
    by_cases hc : c.Final
    · rw [exec_final hc] at hr; cases List.mem_singleton.1 hr; exact hN.le
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := fuel') (by omega)
    obtain ⟨b, hb, τ, -, r', rest, rfl⟩ := mem_exec_succ h hr
    rw [Control.tree_succ hc] at hN
    exact ih (r := r') (h.next.of_mem_branches hb).2 (Nat.le_of_succ_le_succ hf)
      (qubitsWithin_map.1 (h.next.qubitsWithin hb hN)) rest

/-- Each path of the run that is cut off is realized against some oracle. -/
public theorem mem_exec_of_cut {fuel : ℕ} (h : c.WellFormed True base K.W) (O₀ : Oracle ar) {es l}
    (path : (c.cut ar.qsig base fuel).Path es l) :
    ∃ O, AgreeBelow x.length O O₀ ∧ ∃ r ∈ exec ar O R fuel (c.cfg K x), Reached True K.W x es l r := by
  induction fuel generalizing c K x O₀ es l with
  | zero => cases path; exact ⟨O₀, fun _ _ _ _ => rfl, _, List.mem_singleton_self _, .rest⟩
  | succ fuel ih =>
    obtain ⟨es, r, es', first, shifted, rfl⟩ := path_bind.1 path
    obtain ⟨l, rest, rfl⟩ := path_map.1 shifted
    obtain ⟨O₁, x', K', le, agree, branch⟩ := h.next.mem_branches (R := R) (x := x) first O₀
    obtain ⟨O, agree', r', later, reached⟩ :=
      ih (x := x') (h.next.of_mem_branches (branch O₁ fun _ _ _ _ => rfl)).2 O₁ rest
    obtain ⟨⟨_, τ⟩, stepped, rfl, charges⟩ := forall₂_mem_right (matches_step h) (branch O agree')
    exact ⟨O, agree'.trans le agree, _, List.mem_flatMap.2 ⟨_, stepped, List.mem_map_of_mem later⟩,
      .step charges (h.next.side_of_mem_branches (branch O agree') ▸ reached)⟩

/-- Each path is realized against some oracle; if all runs halt, the computation is total. -/
public theorem exists_oracle {fuel : ℕ} (h : c.WellFormed True base K.W) :
    (∀ es l, (c.tree ar.qsig base fuel).Path es l →
      ∃ O, ∃ r ∈ exec ar O R fuel (c.cfg K x), Reports True K.W es l r) ∧
    ((∀ O, ∀ r ∈ exec ar O R fuel (c.cfg K x), r.1.Final) → (c.tree ar.qsig base fuel).Total) := by
  refine ⟨fun es (_, κ) path => ?_, fun halts =>
    Control.total_tree_iff.2 (Control.total_cut.of_path fun _ _ path => ?_)⟩
  · obtain ⟨d, path, final, rfl⟩ := Control.path_tree_iff_cut.1 path
    obtain ⟨O, -, r, hr, reached⟩ := mem_exec_of_cut (R := R) (x := x) h (fun _ _ _ => 0) path
    exact ⟨O, r, hr, reached.reports final⟩
  · obtain ⟨O, -, r, hr, reached⟩ := mem_exec_of_cut (R := R) (x := x) h (fun _ _ _ => 0) path
    exact reached.final.1 (halts O r hr)

/-- A run of a classical state has one branch and keeps the bank, whatever the coherent oracle. -/
public theorem exec_classical (O : Oracle ar) (h : c.WellFormed p base K.W) (hc : c.Classical) (x : Transcript ar)
    (fuel : ℕ) : ∃ r, r.1.bank = K ∧ ∀ J, exec ar O J fuel (c.cfg K x) = [r] := by
  induction fuel generalizing c x with
  | zero => exact ⟨_, rfl, fun _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨c', x', h', hc', τ, hs⟩ := step_classical O h hc x
    obtain ⟨r, hr, he⟩ := ih h' hc' x'
    exact ⟨(r.1, { space := c.fp } + τ + r.2), hr, fun J => by
      simp only [exec, hs, he, List.flatMap_singleton, List.map_singleton]; rfl⟩

/-- A halted run of a classical state reports the store and the space that `eval` finds, and at least its steps. -/
public theorem eval_of_mem_exec {F} (hO : ∀ o t q, O o t q = F o q) (h : c.WellFormed False 0 K.W)
    (cl : c.Classical) {f r} (hr : r ∈ exec ar O R f (c.cfg K x)) (fin : r.1.Final) :
    ∃ l, eval F (c.tree ar.qsig 0 f) = some l ∧ r.1.C = l.1 ∧ r.2.space = l.2.space ∧ l.2.steps ≤ r.2.own := by
  induction f generalizing c K x r with
  | zero =>
    cases List.mem_singleton.1 hr
    exact ⟨_, by rw [Control.tree_final (Control.final_cfg.1 fin)]; rfl, rfl, rfl, Nat.zero_le _⟩
  | succ f ih =>
    by_cases hc : c.Final
    · rw [exec_final hc] at hr; cases List.mem_singleton.1 hr
      exact ⟨_, by rw [Control.tree_final hc]; rfl, rfl, rfl, Nat.zero_le _⟩
    obtain ⟨b, hb, τ, charges, r', rest, rfl⟩ := mem_exec_succ h hr
    have formed := (h.next.of_mem_branches hb).2
    have next : eval F (c.next ar.qsig 0) = some (b.control, b.steps) ∧ b.control.Classical := by
      obtain ⟨_, e, cl⟩ | ⟨o, q, k, e, cl⟩ := cl.next (Θ := ar.qsig) (base := 0) <;> rw [e] at hb ⊢ <;>
        obtain rfl := List.mem_singleton.1 hb
      exacts [⟨rfl, cl⟩, ⟨by rw [eval_call, hO]; rfl, cl _⟩]
    obtain ⟨l, hl, store, space, steps⟩ := ih (r := r') formed next.2 rest fin
    refine ⟨(l.1, ⟨b.steps, c.fp⟩ + l.2), by simp [Control.tree_succ hc, next.1, hl], store, ?_, ?_⟩
    · show max (max c.fp τ.space) r'.2.space = _
      simp [charges.space, space]
    · show b.steps + l.2.steps ≤ 0 + τ.own + r'.2.own
      have := charges.own
      omega

end Crypto.Prog
