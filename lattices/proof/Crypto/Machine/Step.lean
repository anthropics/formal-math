/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Depth
public import Crypto.Comp.Qubits
public import Crypto.Comp.Weight
public import Crypto.Machine.Branches
public import Crypto.Machine.WellFormed
import Crypto.Quantum.Bank.Kron
import Crypto.Util.List
public import Crypto.Machine.Classical

/-! # A step of the machine is a transition of its control

The results of `step` are the branches of `Control.next`, with the charges of their events. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ χ : Type} {α : Type*} {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}

/-- The configuration of a control state, a bank and a transcript. -/
public abbrev Control.cfg (c : Control Ω Ξ Unit) (K : QBank) (x : χ) : Cfg Ω Ξ χ := ⟨⟨c.a, c.stack, c.stores, x⟩, K⟩

/-- A result of a transition: the events that lead to it, the next control state, the steps, the bank and the
transcript. -/
public structure Transition.Branch (ar : Arity Ω Ξ) : Type 1 where
  events : Trace ar.qsig
  control : Control Ω Ξ Unit
  steps : ℕ
  bank : QBank
  side : Transcript ar

/-- The results of a transition. -/
@[expose] public noncomputable def Transition.branches (O : Oracle ar) (R : QOracle ar) (K : QBank)
    (x : Transcript ar) : Transition ar.qsig → List (Transition.Branch ar)
  | .done r => [⟨[], r.1, r.2, K, x⟩]
  | .ask e q k => (Comp.branches O R (perform e q) K x).flatMap fun b =>
      match k b.1 with
      | .done r => [⟨[⟨e, q, b.1⟩], r.1, r.2, b.2.1, b.2.2⟩]
      | .ask .. => []

variable [DecidableEq Ω] [DecidableEq Ξ] {p : Prop} {base : ℕ} {c : Control Ω Ξ Unit} {K : QBank}
  {x : Transcript ar}

/-- The charge `τ` of a transition from `top` to `top'` qubits: `n` steps and the events `es`. -/
public structure Charges (p : Prop) (top top' : ℕ) (es : Trace ar.qsig) (n : ℕ) (τ : Tally Ω Ξ) : Prop where
  own : τ.own = n + Trace.weight (Eff.charge ar.prices) es
  calls : τ.calls = Trace.counts es
  space : τ.space = 0
  depth : p → ∀ evs rest, SameDepth top' evs (Trace.qevents (Θ := ar.qsig) ar.qdepth top' rest) →
    SameDepth top (τ.events ++ evs) (Trace.qevents ar.qdepth top (es ++ rest))

theorem Charges.silent {top n : ℕ} : Charges (ar := ar) p top top [] n { own := n } := ⟨rfl, rfl, rfl, fun _ _ _ => id⟩

theorem measureEffect_eq (win : ℕ → ℕ) (w d r : ℕ) (C : Store) : measureEffect win w d r C K =
    if C.aregs r < w then
      ⟨1, (K.measure (win (C.aregs r))).map fun b => (C.setBit d b.1, b.2), [.read (win (C.aregs r))]⟩
    else ⟨1, [(C.setBit d false, K)], []⟩ := by
  by_cases h : C.aregs r < w <;> by_cases h' : win (C.aregs r) < K.W <;>
    simp [measureEffect, qubits, QBank.measure, h, h', Function.injective_of_subsingleton]

public theorem counts_call (o : Ω) (q r) : Trace.counts ([⟨.call o, q, r⟩] : Trace ar.qsig) = Counts.once (.inl o) := by
  funext x; simp [Trace.counts, Trace.calls, Counts.once, List.countP_cons, eq_comm]

public theorem counts_qcall (o : Ξ) (q r) :
    Trace.counts ([⟨.qcall o, q, r⟩] : Trace ar.qsig) = Counts.once (.inr o) := by
  funext x; simp [Trace.counts, Trace.calls, Counts.once, List.countP_cons, eq_comm]

/-- The steps `l` from a bank of `top` qubits are the results `bs` of a transition. -/
public abbrev Matches (p : Prop) (top : ℕ) (l : List (Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ))
    (bs : List (Transition.Branch ar)) : Prop :=
  List.Forall₂ (fun r b => r.1 = b.control.cfg b.bank b.side ∧ Charges p top b.bank.W b.events b.steps r.2) l bs

theorem matches_ret (h : c.WellFormed p base K.W) :
    Matches p K.W [ret (c.cfg K x)] ((nextRet ar.qsig c).branches O R K x) := by
  obtain ⟨a, st, l, ⟨⟩⟩ := c
  obtain ⟨W, ρ⟩ := K
  have hs := h.stacked
  dsimp only at hs
  generalize l.length = n at hs
  cases hs with
  | root => exact .cons ⟨rfl, .silent⟩ .nil
  | code => exact .cons ⟨by simp [ret, traceTo_self]; rfl, .silent⟩ .nil
  | @guest _ _ _ _ k =>
    simp only [nextRet, Comp.free]
    split
    · subst k
      exact .cons ⟨by simp [ret, traceTo_self]; rfl, rfl, rfl, rfl, fun _ _ _ => .gone_top⟩ .nil
    · refine .cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ h => ?_⟩ .nil
      simpa [ret, QBank.free, Trace.qevents] using SameDepth.gone (by simpa [QBank.free] using h)

theorem matches_qcall (ha : p → c.a.Between 0 K.W) (v : ℕ) (e : Import Ω Ξ Ξ) :
    Matches p K.W [qcall ar R (c.cfg K x) v e] ((nextQCall ar.qsig c v e).branches O R K x) := by
  rcases e with o | ⟨h, _, m, n⟩ <;> simp only [nextQCall, qcall]
  · by_cases hq : 0 < ar.blockWidth o ∧ v + ar.blockWidth o ≤ c.a.w
    · simp only [hq, and_self, ite_true, Transition.branches, branches, List.flatMap_singleton]
      refine .cons ⟨?_, rfl, (counts_qcall ..).symm, rfl, fun hp _ _ h => ?_⟩ .nil
      · exact congrArg _ (QBank.oracle_congr_blk _ _ fun i hi => by simp [blockPos, QSig.block, hi])
      rw [QBank.oracle_W] at h
      rw [show List.map _ (List.range _) = List.ofFn fun j : Fin (ar.qsig.block o) => c.a.win (v + j) from
        List.ext_getElem (by simp) (by simp)]
      exact h.act _ (List.forall_mem_ofFn_iff.2 fun j => (ha hp).lt _ ((Nat.add_lt_add_left j.2 _).trans_le hq.2))
    · simp only [hq, ite_false]; exact .cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ => id⟩ .nil
  · split <;> exact .cons ⟨rfl, .silent⟩ .nil

public theorem matches_step (h : c.WellFormed p base K.W) :
    Matches p K.W (step ar O R (c.cfg K x)) ((c.next ar.qsig base).branches O R K x) := by
  have ha := h.within
  have hC : (c.cfg K x).C = c.C := rfl
  unfold Control.next step
  rw [← h.top_eq]
  dsimp only
  cases c.a.prog.at? c.a.pc with
  | none => exact matches_ret h
  | some i =>
    obtain ⟨W, ρ⟩ := K
    cases i with
    | atom | aje | jmp | jz => exact .cons ⟨rfl, .silent⟩ .nil
    | qgate g rs =>
      simp only [nextInstr, qgateEffect, qubits_eq c.a.win, hC]
      by_cases hq : (∀ j, c.C.aregs (rs j) < c.a.w) ∧ Function.Injective fun j => c.C.aregs (rs j)
      · have wf (hp : p) := qubits_id (fun j => (ha hp).lt _ (hq.1 j)) fun i j e =>
          hq.2 ((ha hp).inj _ (hq.1 i) _ (hq.1 j) e)
        simp only [ite_eq_left hq, Transition.branches, branches, QBank.applyGate]
        generalize qubits id W W _ _ = u at wf
        cases u <;> refine .cons ⟨rfl, rfl, rfl, rfl, fun hp _ _ h => ?_⟩ .nil <;> cases wf hp
        exact h.act 1 (List.forall_mem_ofFn_iff.2 fun j => (ha hp).lt _ (hq.1 j))
      · simp only [ite_eq_right hq]; exact .cons ⟨rfl, .silent⟩ .nil
    | measure d r =>
      simp only [nextInstr, measureEffect_eq, hC]
      split
      · simp only [Transition.branches, branches,
          ← List.map_eq_flatMap, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun b hb => ⟨rfl, rfl, rfl, rfl, fun _ _ _ h => (QBank.measure_W hb ▸ h :).read _⟩
      · exact .cons ⟨rfl, .silent⟩ .nil
    | qcall o r => exact matches_qcall (K := ⟨W, ρ⟩) ha _ _
    | call cl r =>
      cases cl with
      | name o =>
        simp only [nextInstr]
        cases c.a.names o with
        | oracle => exact .cons ⟨rfl, rfl, (counts_call ..).symm, rfl, fun _ _ _ => id⟩ .nil
        | code => exact .cons ⟨rfl, .silent⟩ .nil
      | text wid emb A h hq fr =>
        simp only [nextInstr, Comp.alloc, hC]
        generalize fr.k.elim 0 c.C.aregs = k
        split
        · subst k; rw [QBank.extend, extend_zero]; exact .cons ⟨rfl, .silent⟩ .nil
        · exact .cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ h => h.anti (Nat.le_add_right ..)⟩ .nil

/-! ## The results of a transition -/

section
omit [DecidableEq Ω] [DecidableEq Ξ]
variable {t : Transition ar.qsig} {top : ℕ}

public theorem Transition.Shape.map_branches (h : t.Shape p base top) :
    ((t.branches O R K x).map fun b => ((b.control, b.steps), b.bank, b.side)) = Comp.branches O R t K x := by
  cases h <;> simp [Transition.branches, Comp.branches, List.flatMap_assoc, List.map_flatMap]

public theorem Transition.Shape.branches_weigh (h : t.Shape p base top) (n : ℕ) {γ : Type} (k : _ → Comp ar.qsig γ) :
    Comp.branches O R (weigh (Eff.charge ar.prices) n (t.bind k)) K x = (t.branches O R K x).flatMap fun b =>
      Comp.branches O R (weigh (Eff.charge ar.prices) (n + Trace.weight (Eff.charge ar.prices) b.events)
        (k (b.control, b.steps))) b.bank b.side := by
  cases h <;> simp [Transition.branches, Comp.branches, List.flatMap_assoc, Trace.weight]

public theorem Transition.Shape.of_mem_branches (h : t.Shape p base K.W) {b}
    (hb : b ∈ t.branches O R K x) : t.Path b.events (b.control, b.steps) ∧ b.control.WellFormed p base b.bank.W := by
  cases h <;> simp only [Transition.branches, Comp.branches, List.mem_flatMap, List.mem_singleton] at hb
  case silent h => subst hb; exact ⟨.done _, h⟩
  case call h => obtain ⟨_, rfl, rfl⟩ := hb; exact ⟨.ask _ (.done _), h _⟩
  case qcall h => obtain ⟨_, rfl, rfl⟩ := hb; exact ⟨.ask _ (.done _), (QBank.oracle_W .. ▸ h :)⟩
  case measure h => obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hb; exact ⟨.ask _ (.done _), (QBank.measure_W hr ▸ h _ :)⟩
  case gate h => obtain ⟨_, rfl, rfl⟩ := hb; exact ⟨.ask _ (.done _), (QBank.applyGate_W .. ▸ h :)⟩
  case idle h | alloc h | free h => obtain ⟨_, rfl, rfl⟩ := hb; exact ⟨.ask _ (.done _), h⟩

public theorem Transition.Shape.side_of_mem_branches (h : t.Shape p base top) {b} (hb : b ∈ t.branches O R K x) :
    b.side = (Trace.exchanges b.events).reverse ++ x := by
  cases h <;> simp only [Transition.branches, Comp.branches, List.mem_flatMap, List.mem_singleton] at hb
  case silent => subst hb; rfl
  case measure => obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hb; rfl
  all_goals obtain ⟨_, rfl, rfl⟩ := hb; rfl

public theorem Transition.Shape.qubitsWithin (h : t.Shape p base K.W) {b}
    (hb : b ∈ t.branches O R K x) {N : ℕ∞} {k : _ → Comp ar.qsig α} (hN : Comp.QubitsWithin N K.W (t.bind k)) :
    Comp.QubitsWithin N b.bank.W (k (b.control, b.steps)) := by
  cases h <;> simp only [Transition.branches, Comp.branches, List.mem_flatMap, List.mem_singleton] at hb
  case silent => subst hb; exact hN
  case call => obtain ⟨_, rfl, rfl⟩ := hb; exact hN.2 _
  case qcall => obtain ⟨_, rfl, rfl⟩ := hb; exact (QBank.oracle_W .. ▸ hN.2 () :)
  case measure => obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hb; exact (QBank.measure_W hr ▸ hN.2 _ :)
  case gate => obtain ⟨_, rfl, rfl⟩ := hb; exact (QBank.applyGate_W .. ▸ hN.2 () :)
  case idle | alloc | free => obtain ⟨_, rfl, rfl⟩ := hb; exact hN.2 ()

/-- The oracles answer alike on transcripts shorter than `n`. -/
@[expose] public def AgreeBelow (n : ℕ) (O O' : Oracle ar) : Prop := ∀ o t q, t.length < n → O o t q = O' o t q

public theorem AgreeBelow.trans {m n : ℕ} {O O₁ O₀ : Oracle ar} (h : AgreeBelow n O O₁) (le : m ≤ n)
    (h' : AgreeBelow m O₁ O₀) : AgreeBelow m O O₀ :=
  fun o t q lt => (h o t q (lt.trans_le le)).trans (h' o t q lt)

/-- Each result of a transition is a branch against the oracles that give the answer on its path. -/
public theorem Transition.Shape.mem_branches (h : t.Shape True base K.W) {es r} (hp : t.Path es r) (O₀ : Oracle ar) :
    ∃ O₁ x' K', x.length ≤ x'.length ∧ AgreeBelow x.length O₁ O₀ ∧
      ∀ O, AgreeBelow x'.length O O₁ → ⟨es, r.1, r.2, K', x'⟩ ∈ t.branches O R K x := by
  classical
  cases h <;> cases hp <;> try cases ‹Path (.done _) _ _›
  case call o q _ _ a =>
    let zero (o) : BitVec (ar.outLen o) := 0
    refine ⟨fun o' t q' => if t.length = x.length then Function.update zero o a o' else O₀ o' t q',
      ⟨o, q, a⟩ :: x, K, Nat.le_succ _, fun _ _ _ h => ite_eq_right h.ne, fun O hO => ?_⟩
    simp [Transition.branches, Comp.branches, hO o x q (Nat.lt_succ_self _)]
  case measure q _ hq _ m =>
    refine ⟨O₀, x, ⟨K.W, K.qs.measured ⟨q, hq trivial⟩ m⟩, le_rfl, fun _ _ _ _ => rfl, fun O _ => ?_⟩
    cases m <;> simp [Transition.branches, Comp.branches, QBank.measure, hq trivial]
  all_goals exact ⟨O₀, x, _, le_rfl, fun _ _ _ _ => rfl, fun O _ => List.mem_singleton_self _⟩

end

/-- A step is a path of the transition; it charges at least the transition's steps, and no space. -/
public theorem path_of_mem_step (h : c.WellFormed p base K.W) {r} (hr : r ∈ step ar O R (c.cfg K x)) :
    ∃ es c' n K' x', (c.next ar.qsig base).Path es (c', n) ∧ r.1 = c'.cfg K' x' ∧ c'.WellFormed p base K'.W ∧
      n ≤ r.2.own ∧ r.2.space = 0 :=
  have ⟨_, hb, e, hc⟩ := forall₂_mem_left (matches_step h) hr
  have ⟨path, formed⟩ := h.next.of_mem_branches hb
  ⟨_, _, _, _, _, path, e, formed, hc.own ▸ Nat.le_add_right .., hc.space⟩

/-- Each result of a transition is that of a step against oracles that answer as on its path. -/
public theorem exists_step (h : c.WellFormed True base K.W) {es r} (hp : (c.next ar.qsig base).Path es r)
    (O₀ : Oracle ar) :
    ∃ O₁ x' K', x.length ≤ x'.length ∧ AgreeBelow x.length O₁ O₀ ∧ r.1.WellFormed True base K'.W ∧
      ∀ O, AgreeBelow x'.length O O₁ →
        ∃ τ, (r.1.cfg K' x', τ) ∈ step ar O R (c.cfg K x) ∧ Charges True K.W K'.W es r.2 τ := by
  obtain ⟨O₁, x', K', le, agree, hb⟩ := h.next.mem_branches (R := R) (x := x) hp O₀
  refine ⟨O₁, x', K', le, agree, (h.next.of_mem_branches (hb O₁ fun _ _ _ _ => rfl)).2, fun O hO => ?_⟩
  obtain ⟨⟨_, τ⟩, hm, rfl, hc⟩ := forall₂_mem_right (matches_step h) (hb O hO)
  exact ⟨τ, hm, hc⟩

/-- A step of a classical state has one branch, whatever the coherent oracle. -/
public theorem step_classical (O : Oracle ar) (h : c.WellFormed p base K.W) (hc : c.Classical) (x : Transcript ar) :
    ∃ (c' : Control Ω Ξ Unit) (x' : Transcript ar), c'.WellFormed p base K.W ∧ c'.Classical ∧
      ∃ τ : Tally Ω Ξ, ∀ J, step ar O J (c.cfg K x) = [(c'.cfg K x', τ)] := by
  let J₀ : QOracle ar := fun _ _ => 0
  have indep (J) : step ar O J (c.cfg K x) = step ar O J₀ (c.cfg K x) := by
    have hi := fun i => hc.1.prog.at? (i := i) (pc := c.a.pc)
    unfold step; dsimp only at *
    generalize c.a.prog.at? c.a.pc = i at hi
    rcases i with _ | _ | _ | ⟨_ | _⟩ | _ | _ | ⟨o, r⟩ | _ | _
    case qgate | qcall => cases hi _ rfl
    all_goals rfl
  have hs := matches_step (O := O) (R := J₀) (x := x) h
  have hl := fun b => (h.next (Θ := ar.qsig)).of_mem_branches (O := O) (R := J₀) (x := x) (b := b)
  simp only [indep]
  generalize step ar O J₀ (c.cfg K x) = l at hs
  obtain ⟨r, e, h'⟩ | ⟨o, q, k, e, h'⟩ := hc.next (Θ := ar.qsig) (base := base) <;> rw [e] at hs hl <;>
    obtain _ | ⟨⟨e, -⟩, ⟨⟩⟩ := hs
  exacts [⟨_, _, (hl _ (.head _)).2, h', _, fun _ => congrArg (fun c => [(c, _)]) e⟩,
    ⟨_, _, (hl _ (.head _)).2, h' _, _, fun _ => congrArg (fun c => [(c, _)]) e⟩]

end Crypto.Prog
