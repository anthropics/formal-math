/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Ops.Calls.FillPoly
public import QL.Quantum.Uniform.Template.Numbered
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
import QL.Run.Short.Lists
public import QL.Quantum.Ops.Calls.Fill
import QL.Text.Alg.Law.Weights

/-! # Quantum algorithms with coherent calls: bounds that hold in every run and for every box -/

public section

namespace QL

open Alg Common
open scoped ENNReal

/-- One program carries out the algorithms `t i`; in every run and for every box with `a` controls and `o` output qubits
it takes polynomially many classical steps, makes at most `c` coherent calls, and its templates take `N · poly`
steps. -/
structure HFast (Γ : Ctx) [mode : HMode] [ph : Phase] (a o N c : Γ.ι → ℕ) {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    (t : ∀ i, Alg holeSig (γ i)) : Prop where
  brisk : Brisk Γ (fun _ => holeAns) t
  wf : ∀ i, (t i).Asks holeAns (HJob.WF (a i) (o i))
  calls : ∀ i, (t i).total holeAns HJob.calls ≤ c i
  cost : Γ.Bdd fun i m => (t i).total holeAns HJob.cost ≤ (N i * m : ℕ)

namespace HFast

theorem sure_fill {a' o' : ℕ} (T : HUnit a' o') (J : HJob) : (Hole.fill T J).Sure holeAns (holeAns J) := by
  rintro _ ⟨l, o, rfl⟩
  exact List.length_take_of_le (HJob.le_w_fill.trans_eq (Eq.symm o))

variable [HMode] [Phase] {Γ : Ctx} {a o N N' c c' a' o' : Γ.ι → ℕ} {γ δ : Γ.ι → Type} [∀ i, Enc (γ i)]
  [∀ i, Enc (δ i)] {t : ∀ i, Alg holeSig (γ i)}

theorem feas (h : HFast Γ a o N c t) : Feas Γ (fun _ => holeAns) t := h.brisk.feas

theorem events (h : HFast Γ a o N c t) : Γ.Bdd fun i E => (t i).events (.on holeAns) ≤ E := h.brisk.events

theorem mono (h : HFast Γ a o N c t) {m : Γ.ι → ℕ} (hm : PBd Γ m) (hN : ∀ i, N i ≤ N' i * m i) (hc : ∀ i, c i ≤ c' i) :
    HFast Γ a o N' c' t :=
  have ⟨_, hk, e⟩ := h.cost
  ⟨h.brisk, h.wf, fun i => (h.calls i).trans (Nat.cast_le.2 (hc i)), _, hm.mul hk, fun i =>
    (e i).trans (Nat.cast_le.2 ((Nat.mul_le_mul_right _ (hN i)).trans_eq (mul_assoc ..)))⟩

local_rules [le, cond] HFast

local_rules HFast

theorem pure {y : ∀ i, γ i} (h : Poly Γ y) : HFast Γ a o (fun _ => 0) (fun _ => 0) fun i => .pure (y i) :=
  ⟨.pure h, fun _ => .pure, fun _ => zero_le, _, .const 0, fun _ => zero_le⟩

/-- A computation without calls meets any bounds. -/
theorem free {y : ∀ i, γ i} (h : Poly Γ y) : HFast Γ a o N c fun i => .pure (y i) :=
  (pure h).mono (.const 0) (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _

theorem step {y : ∀ i, γ i} (line : List ℕ) (h : Poly Γ y) :
    HFast Γ a o (fun _ => 0) (fun _ => 0) fun i => .step line (y i) :=
  ⟨.step line h, fun _ => .step, fun _ => zero_le, _, .const 0, fun _ => zero_le⟩

theorem bind {k : ∀ i, γ i → Alg holeSig (δ i)} (h : HFast Γ a o N c t)
    (hk : HFast (Γ.ext γ fun i => (t i).Out holeAns) (fun p => a p.1) (fun p => o p.1) (fun p => N' p.1)
      (fun p => c' p.1)
      fun p => k p.1 p.2.1) : HFast Γ a o (fun i => N i + N' i) (fun i => c i + c' i) fun i => (t i).bind (k i) := by
  obtain ⟨_, hm, d⟩ := h.cost
  obtain ⟨_, hm', d'⟩ := hk.cost
  obtain ⟨m', hm', le⟩ := hm'.of_ext h.feas.small
  refine ⟨h.brisk.bind hk.brisk, fun i => (h.wf i).bind fun u o => hk.wf ⟨i, u, o⟩,
    fun i => (total_bind_le (h.calls i) fun u o => hk.calls ⟨i, u, o⟩).trans_eq (Nat.cast_add ..).symm,
    _, hm.max hm', fun i => ?_⟩
  have later u (o : (t i).Out holeAns u) : (k i u).total holeAns HJob.cost ≤ (N' i * m' i : ℕ) :=
    (d' ⟨i, u, o⟩).trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le i u o)))
  refine (total_bind_le (d i) later).trans ?_
  rw [← Nat.cast_add, Nat.cast_le, add_mul]
  gcongr <;> simp

theorem map {f : ∀ i, γ i → δ i} (h : HFast Γ a o N c t)
    (hf : Poly (Γ.ext γ fun i => (t i).Out holeAns) fun p => f p.1 p.2.1) :
    HFast Γ a o N c fun i => (t i).bind fun y => .pure (f i y) :=
  h.bind (N' := fun _ => 0) (c' := fun _ => 0) (pure hf)

/-- A value is recorded and kept for the rest. -/
theorem step_let {line} {y : ∀ i, δ i} {k : ∀ i, δ i → Alg holeSig (γ i)} (hy : Poly Γ y)
    (h : HFast (Γ.ext δ fun i x => x = y i) (fun p => a p.1) (fun p => o p.1) (fun p => N p.1) (fun p => c p.1)
      fun p => k p.1 p.2.1) : HFast Γ a o N c fun i => (Alg.step line (y i)).bind (k i) :=
  (bind (N' := N) (c' := c) (step line hy) (h.le (.extMono fun _ _ => out_step.1))).mono (.const 1) (by simp) (by simp)

local_rules HFast

/-- The calls of a text over any oracles are answered by algorithms with coherent calls. -/
theorem subst {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (γ i)} {h : ∀ i q, Alg holeSig ((S i).Answer q)} {p : ∀ i, (S i).Query → ℕ} (ht : Brisk Γ ans t)
    (hh : HFast (Γ.query S fun i q => (t i).Asked (ans i) q) (fun x => a x.1) (fun x => o x.1) (fun x => N x.1)
      (fun x => p x.1 x.2.1) fun x => h x.1 x.2.1)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure holeAns (ans i q)) (event : ∀ i q, (h i q).Event)
    (calls : ∀ i, (t i).total (ans i) (p i) ≤ c i) : HFast Γ a o N c fun i => (t i).subst (h i) := by
  obtain ⟨E, hE, events⟩ := ht.events
  obtain ⟨_, hm, d⟩ := hh.cost
  obtain ⟨m, hm, le'⟩ := hm.of_ext ht.asks
  refine ⟨ht.subst hh.brisk sure event, fun i => .subst_asked (sure i) fun q o => hh.wf ⟨i, q, o⟩,
    fun i => (total_subst_le (sure i) fun q o => hh.calls ⟨i, q, o⟩).trans (calls i), _, hm.mul hE, fun i => ?_⟩
  rw [← mul_assoc]
  exact (total_subst_le (p := fun _ => N i * m i) (sure i) fun q o => (d ⟨i, q, o⟩).trans
    (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le' i q o)))).trans (total_le_of_events (fun _ _ => le_rfl) (events i))

/-- The queries to two oracles are treated separately. -/
theorem query_add {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
    {P : ∀ i, (S i ⊞ S' i).Query → Prop} {h : ∀ i, ∀ q : (S i ⊞ S' i).Query, Alg holeSig ((S i ⊞ S' i).Answer q)}
    {p : ∀ i, (S i ⊞ S' i).Query → ℕ}
    (hl : HFast (Γ.query S fun i q => P i (.inl q)) (fun x => a x.1) (fun x => o x.1) (fun x => N x.1)
      (fun x => p x.1 (.inl x.2.1)) fun x => h x.1 (.inl x.2.1))
    (hr : HFast (Γ.query S' fun i q => P i (.inr q)) (fun x => a x.1) (fun x => o x.1) (fun x => N x.1)
      (fun x => p x.1 (.inr x.2.1)) fun x => h x.1 (.inr x.2.1)) :
    HFast (Γ.query (fun i => S i ⊞ S' i) P) (fun x => a x.1) (fun x => o x.1) (fun x => N x.1) (fun x => p x.1 x.2.1)
      fun x => h x.1 x.2.1 :=
  reply_cases hl hr

/-- A job is run. -/
theorem run {J : Γ.ι → HJob} {out : ∀ i, List Bool → γ i} (hJ : Poly Γ J)
    (ho : Poly (Γ.ext (fun _ => List Bool) fun i l => l.length = (J i).w) fun p => out p.1 p.2.1)
    (wf : ∀ i, (J i).WF (a i) (o i)) {m : Γ.ι → ℕ} (hm : PBd Γ m) (cost : ∀ i, (J i).cost ≤ N i * m i)
    (calls : ∀ i, (J i).calls ≤ c i) : HFast Γ a o N c fun i => (J i).run (out i) :=
  ⟨.hrun hJ ho, fun i => HJob.asks_run (wf i),
    fun i => (HJob.total_run ..).trans (Nat.cast_le.2 (calls i)), _, hm,
    fun i => (HJob.total_run ..).trans (Nat.cast_le.2 (cost i))⟩

omit [HMode] [Phase] in
theorem _root_.QL.Poly.cost_ofJob {J : Γ.ι → Job} (h : Poly Γ J) : PBd Γ fun i => (HJob.ofJob (J i)).cost :=
  have h : Poly Γ fun i => (UnaryNumber.mk (J i).w, Circ.on (J i).gates fun k => UnaryNumber.mk k) :=
    h.of_enc fun _ => Job.raw_eq _
  (((PBd.const 2).mul (PolyU.bd h.fst)).add (Poly.cost_small (ρ := fun _ => Fin 0) h.snd)).of_le fun i => by
    refine Nat.add_le_add_left (le_of_eq ?_) _
    refine (HCirc.cost_on (C := (HJob.ofJob (J i)).gates) (fun k => UnaryNumber.mk k) id).symm.trans (congrArg _ ?_)
    simp [HCirc.on, HCirc.small, HCirc.of, HJob.ofJob, Circ.on, HGate.map]

private theorem ofJob {J : Γ.ι → Job} (h : Poly Γ J) (wf : ∀ i, Circ.WF (J i).gates) :
    HFast Γ a o (fun _ => 1) (fun _ => 0) fun i => Hole.circ (J i) :=
  ⟨.hole_circ h, fun i => .ask (HJob.wf_ofJob (wf i)),
    fun _ => (total_ask_le _).trans_eq (by simp), _, h.cost_ofJob,
    fun _ => (total_ask_le _).trans_eq (by rw [one_mul])⟩

/-- A quantum algorithm without calls. -/
theorem circ {t : ∀ i, Alg circSig (γ i)} (h : Brisk Γ (fun _ => circAns) t)
    (wf : ∀ i, (t i).Asks circAns fun J => Circ.WF J.gates) :
    HFast Γ a o (fun _ => 1) (fun _ => 0) fun i => (t i).subst Hole.circ :=
  subst (p := fun _ => 0) h (ofJob .var fun x => wf _ _ x.2.2) (fun _ _ _ _ o => Eq.le o) (fun _ _ => trivial)
    fun _ => total_zero

private theorem of_empty {γ : Γ.ι → Type} {_ : ∀ i, Enc (γ i)} {t : ∀ i, Alg holeSig (γ i)} (h : Γ.ι → False) :
    HFast Γ a o (fun _ => 0) (fun _ => 0) t :=
  (pure (y := fun i => (h i).elim) ((Poly.const ()).of_enc fun i => (h i).elim)).congr fun i => (h i).elim

/-- A deterministic algorithm. -/
theorem silent {t : ∀ i, Alg noInterface (γ i)} (h : Brisk Γ (fun _ => ⊤) t) :
    HFast Γ a o (fun _ => 0) (fun _ => 0) fun i => (t i).subst fun q : Empty => q.elim :=
  subst (p := fun _ => 0) h (of_empty fun x => x.2.1.elim) (fun _ q => q.elim) (fun _ q => q.elim) fun _ => total_zero

theorem toss {n : Γ.ι → ℕ} (hn : PolyU Γ n) : HFast Γ a o (fun _ => 1) (fun _ => 0) fun i => Hole.toss (n i) :=
  circ (.toss hn) fun _ => Job.asks_run (wf_coinJob _)

/-- A probabilistic algorithm. -/
theorem coins {t : ∀ i, Alg coinSig (γ i)} (h : Brisk Γ (fun _ => ⊤) t) :
    HFast Γ a o (fun _ => 1) (fun _ => 0) fun i => (t i).subst (S := coinSig) Hole.toss :=
  subst (S := fun _ => coinSig) (p := fun _ => 0) h
    (toss (@Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _)) (fun _ _ _ _ _ => trivial)
      (fun _ _ => trivial)
    fun _ => total_zero

theorem once {x : Γ.ι → List Bool} (ho : PolyU Γ o) (hx : Poly Γ x) (len : ∀ i, (x i).length = a i) :
    HFast Γ a o (fun _ => 1) (fun _ => 1) fun i => Hole.once (o i) (x i) :=
  run (ho.hjob_once hx) (Poly.list_take_un ho.weaken .var) (fun i => len i ▸ HJob.wf_once _ _)
    (((PBd.const 4).mul ((PolyU.bd hx.un_length).add ho.bd)).add (.const 2))
    (fun _ => (HJob.cost_once_le ..).trans_eq (one_mul _).symm) fun _ => (HJob.calls_once ..).le

/-- An algorithm that runs the box on classical inputs. -/
theorem runs {t : ∀ i, Alg runsSig (γ i)} (ho : PolyU Γ o) (h : Brisk Γ (fun i => runsAns (o i)) t)
    (asks : ∀ i, (t i).Asks (runsAns (o i)) (·.length = a i)) (calls : ∀ i, (t i).total (runsAns (o i)) 1 ≤ c i) :
    HFast Γ a o (fun _ => 1) c fun i => (t i).subst (S := runsSig) (Hole.once (o i)) := by
  refine subst (S := fun _ => runsSig) (p := fun _ => 1) h
    (once ho.weaken (@Poly.var _ (fun _ => List Bool) _ _) fun x => asks _ _ x.2.2) ?_ (fun _ _ => trivial) calls
  rintro i y - _ ⟨l, e, rfl⟩
  exact List.length_take_of_le ((Nat.le_add_right ..).trans_eq (Eq.symm e))

omit [HMode] [Phase] in
private theorem take_w {J : Γ.ι → HJob} (h : Poly Γ J) {P} :
    Poly (Γ.ext (fun _ => List Bool) P) fun p => p.2.1.take (J p.1).w := Poly.list_take_un (HJob.polyU_w h).weaken .var

theorem cost_le (h : HFast Γ a o N c t) : Γ.Bdd fun i m => ∀ J, (t i).Asked holeAns J → J.cost ≤ N i * m :=
  have ⟨m, hm, e⟩ := h.cost
  ⟨m, hm, fun i _ o => Nat.cast_le.1 ((Alg.Asked.le_total o).trans (e i))⟩

/-- The wires and registers of the jobs are bounded by the size of the jobs. -/
theorem wires_le (h : HFast Γ a o N c t) : Γ.Bdd fun i k => ∀ J, (t i).Asked holeAns J → J.w + J.r ≤ k :=
  have ⟨k, hk, le⟩ := h.feas.asks
  ⟨k, hk, fun i J asked =>
    le_trans (by simp only [InterfaceCode.q, enc, BinaryTree.size_cons, BinaryTree.size_ofUnary]; omega) (le i J asked)⟩

/-- They are also bounded by the number of steps. -/
theorem wires_le_cost (h : HFast Γ a o (fun _ => 1) c t) :
    Γ.Bdd fun i k => ∀ J, (t i).Asked holeAns J → J.w + J.r ≤ k :=
  have ⟨_, size, le⟩ := h.wires_le
  have ⟨_, steps, le'⟩ := h.cost_le
  ⟨_, size.min steps, fun i J asked =>
    le_min (le i J asked) (le_trans (by unfold HJob.cost; omega) ((le' i J asked).trans_eq (one_mul _)))⟩

/-- The box is a unit of polynomial size. -/
theorem fill (h : HFast Γ a' o' N c t) {T : ∀ i, HUnit (a' i) (o' i)} (hT : Poly Γ T) (hc : PBd Γ fun i => (T i).cost)
    (wf : ∀ i, (T i).WF (a i) (o i))
    (wires : Γ.Bdd fun i k => ∀ J, (t i).Asked holeAns J → J.w + J.r ≤ k := h.wires_le) :
    HFast Γ a o N (fun i => c i * (T i).calls) fun i => (t i).subst (Hole.fill (T i)) := by
  obtain ⟨k, hk, wires⟩ := wires
  refine share hT ?_
  keep hT
  obtain ⟨m, hm, d⟩ := h.cost_le
  refine subst (S := fun _ => holeSig) (p := fun i J => J.calls * (T i).calls) h.brisk
    (run (Poly.hjob_fill .var hT.weaken hc.weaken (wires := hk.weaken.of_le fun x => wires _ _ x.2.2))
      (take_w (Γ := Γ.query (fun _ => holeSig) _) (J := fun x => x.2.1) .var)
      (fun x => (h.wf _ _ x.2.2).fill (wf _)) ((((PBd.const 16).mul hm).mul ((PBd.const 1).add hc)).weaken)
      (fun x => HJob.cost_fill_le.trans ?_) fun _ => HJob.calls_fill.le)
    (fun _ _ _ => sure_fill _ _) (fun _ _ => trivial) fun i => (total_mul_le _).trans ?_
  · grw [d _ _ x.2.2]; exact le_of_eq (by ring)
  · grw [h.calls i, Nat.cast_mul]

/-- The box is a unit with repeated blocks; the jobs have polynomial size. -/
theorem fill_flat (h : HFast Γ a' o' (fun _ => 1) c t) {T : ∀ i, HUnit (a' i) (o' i)} (hT : Poly Γ T) {m : Γ.ι → ℕ}
    (hm : PBd Γ m) (hc : ∀ i, (T i).cost ≤ N i * m i) (wf : ∀ i, (T i).WF (a i) (o i)) :
    HFast Γ a o (fun i => N i + 1) (fun i => c i * (T i).calls) fun i =>
      (t i).subst fun J : HJob => Hole.fill (T i) J.flat := by
  refine share hT ?_
  keep hT
  obtain ⟨k, hk, d⟩ := h.cost_le
  let Δ := Γ.query (fun _ => holeSig) fun i J => (t i).Asked holeAns J
  have job : Poly Δ fun x => (x.2.1 : HJob) := .var
  have steps : PBd Δ fun x => HJob.cost x.2.1 := hk.weaken.of_le fun x => (d _ _ x.2.2).trans_eq (one_mul _)
  have filled := (job.hjob_flat steps).hjob_fill_loose hT.weaken (fun _ => HJob.loose_flat)
    (steps.of_le fun x => by simp only [HJob.cost, HJob.flat]; omega)
  refine subst (S := fun _ => holeSig) (p := fun i J => J.calls * (T i).calls) h.brisk
    (run filled (take_w job) (fun x => (h.wf _ _ x.2.2).flat.fill (wf _))
      ((((PBd.const 16).mul hk).mul ((PBd.const 1).add hm)).weaken)
      (fun x => HJob.cost_fill_le.trans ?_) fun _ => HJob.calls_fill.le.trans_eq (by rw [HJob.calls_flat]))
    (fun _ _ _ => sure_fill _ _) (fun _ _ => trivial) fun i => (total_mul_le _).trans ?_
  · grw [HJob.cost_flat, d _ _ x.2.2, hc, one_mul, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (N x.1), Nat.zero_le (m x.1)])
  · grw [h.calls i, Nat.cast_mul]

end HFast

theorem Alg.Law.hole_once {a o : ℕ} {β : HBox a o} {γ : Type} {t : Alg runsSig γ} {μ} (h : t.Dist (runsLaws β) μ)
    (asks : t.Asks (runsLaws β).ans (·.length = a)) : (t.subst (S := runsSig) (Hole.once o)).Dist (holeLaws β) μ := by
  refine Law.subst (S := runsSig) h fun x hx f => (HJob.wp_run ..).trans ?_
  obtain ⟨x, rfl⟩ := List.exists_ofFn (asks x hx)
  rw [HJob.law_once]
  simp

/-- An algorithm with finitely many events for answers in `ans` has a distribution if the oracle answers in `ans`. -/
theorem Alg.exists_dist_on {S : Interface} {α : Type} {t : Alg S α} {ans : AllowedAnswers S} {O : ∀ q, PMF (S.Answer q)}
    (hO : ∀ q a, O q a ≠ 0 → ans q a) (fin : t.events (.on ans) ≠ ⊤) : ∃ μ, t.Dist (.one O) μ :=
  exists_dist (ne_top_of_le_ne_top fin (wp_mono_laws (by rintro q _ rfl; exact hO q) (fun _ => zero_le) le_rfl))

/-- An algorithm whose bounds hold in every run has a distribution. -/
theorem HFast.exists_dist [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) (i) (β : HBox (a i) (o i)) :
    ∃ μ, (t i).Dist (holeLaws β) μ :=
  exists_dist_on (fun _ _ => HJob.length_of_law) (h.brisk.events_ne_top i)

/-! ## A classical algorithm whose queries are answered by algorithms with coherent calls -/

instance : HasCoins holeSig where
  tosses := Hole.toss
  event _ := trivial
  events n L := (Laws.fn_le_const (L := L) (q := .ofJob (coinJob n)) (f := 0) fun _ _ => le_rfl).trans (add_zero _).le

theorem fair_hole {a o : ℕ} (β : HBox a o) : Fair (holeLaws β) := fun n f =>
  (HJob.wp_run (.ofJob (coinJob n)) (fun l (i : Fin n) => l.getD i false) 0 0 f).trans
    (by rw [HJob.law_ofJob (wf_coinJob n), law_coinJob]; exact zero_add _)

namespace HFast

variable [HMode] [Phase]
  {Γ : Ctx} {a o N c c' Q : Γ.ι → ℕ} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ}

theorem tick : HFast Γ a o (fun _ => 0) (fun _ => 0) fun _ => Alg.tick :=
  ⟨.tick, fun _ _ h => (not_asked_tick h).elim,
    fun _ => wp_tick_le.trans_eq (by simp), _, .const 0, fun _ => wp_tick_le.trans_eq (by simp)⟩

theorem ticked {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) :
    HFast Γ a o N c fun i => Alg.tick.bind fun _ => t i :=
  (tick.bind (N' := N) (c' := c) h.weaken).mono (.const 1) (by simp) (by simp)

variable [∀ i x, Dec (O i x)] {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} {s : ∀ i x, Alg holeSig (Option (O i x))}

/-- The query `x` is answered with at most `p i x` coherent calls. -/
theorem via_price {p : ∀ i, I i → ℕ} (ht : Fast Γ bd t)
    (hs : HFast (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun x => a x.1) (fun x => o x.1)
      (fun x => N x.1) (fun x => p x.1 x.2.1) fun x => s x.1 x.2.1)
    (calls : ∀ i, (t i).total (askAns (bd i)) (Sum.elim 0 (p i)) ≤ c i) :
    HFast Γ a o (fun i => N i + 1) c fun i => (t i).via (bd i) (s i) :=
  subst (p := fun i => Sum.elim 0 (p i)) ht.brisk
    (query_add (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i))
    (N := fun i => N i + 1) (p := fun i => Sum.elim 0 (p i)) (h := fun i => serve (bd i) (s i))
    ((toss (@Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _)).mono (.const 1)
      (by simp) fun _ => le_rfl)
    ((map (Γ := Γ.ext I _) hs (f := fun x => clip (bd x.1 x.2.1)) (poly_clip ht.bound.weaken .var)).ticked.mono
      (.const 1) (by simp) fun _ => le_rfl))
    (fun _ q _ => sure_serve q) (fun _ => event_serve) calls

/-- At most `Q` queries, each answered with at most `c'` coherent calls. -/
theorem via (ht : Fast Γ bd t)
    (hs : HFast (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun x => a x.1) (fun x => o x.1)
      (fun x => N x.1) (fun x => c' x.1) fun x => s x.1 x.2.1)
    (queries : ∀ i, (t i).total (askAns (bd i)) (Sum.elim 0 1) ≤ Q i) :
    HFast Γ a o (fun i => N i + 1) (fun i => Q i * c' i) fun i => (t i).via (bd i) (s i) :=
  via_price (p := fun i _ => c' i) ht hs fun i => by
    rw [show (Sum.elim 0 fun _ => c' i : ℕ ⊕ I i → ℕ) = fun q => (Sum.elim 0 1 : ℕ ⊕ I i → ℕ) q * c' i from
      funext fun q => by cases q <;> simp, Nat.cast_mul]
    exact (total_mul_le _).trans (mul_le_mul_left (queries i) _)

end HFast

variable {Γ : Ctx} {a o N c : Γ.ι → ℕ}

/-! ## Texts that are tried in turn until one of them does not fail -/

private theorem total_firstSome {S : Interface} {α β : Type} {l : List β} {f : β → Alg S (Option α)}
    {ans : AllowedAnswers S} {p : S.Query → ℕ} {T : β → ℕ} (h : ∀ x ∈ l, (f x).total ans p ≤ T x) :
    (firstSome l f).total ans p ≤ ((l.map T).sum : ℕ) := by
  have rounds := wp_forEachUntil_le_sum (Φ := 0) (ψ := 0) (s := ()) (Laws.good ..)
    (f := fun x _ => (f x).bind fun o => .pure (o.elim (.inl ()) .inr)) fun x hx _ => by simpa using! h x hx
  simpa [Function.comp_def] using! rounds

theorem HFast.tries [HMode] [Phase] {k : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {t : ∀ i, Alg holeSig (Option (α i))} (hk : PolyU Γ k) (h : HFast Γ a o N c t) :
    HFast Γ a o N (fun i => k i * c i) fun i => tries (k i) (t i) :=
  have ⟨_, hm, e⟩ := h.cost
  ⟨.tries hk h.brisk, fun i => (h.wf i).tries, fun i => (wp_tries (h.calls i)).trans_eq (by simp), _, hk.bd.mul hm,
    fun i => (wp_tries (e i)).trans_eq (by simp [mul_left_comm])⟩

theorem HFast.firstSome [HMode] [Phase] {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {l : ∀ i, List (β i)}
    {f : ∀ i, β i → Alg holeSig (Option (α i))} {c : ∀ i, β i → ℕ} (hl : Poly Γ l)
    (h : HFast (Γ.ext β fun i x => x ∈ l i) (fun p => a p.1) (fun p => o p.1) (fun p => N p.1) (fun p => c p.1 p.2.1)
      fun p => f p.1 p.2.1) : HFast Γ a o N (fun i => ((l i).map (c i)).sum) fun i => firstSome (l i) (f i) := by
  obtain ⟨_, hm, e⟩ := h.cost
  obtain ⟨m, hm, le⟩ := hm.of_ext (.mem hl)
  have b : Brisk Γ (fun _ => holeAns) fun i => Alg.firstSome (l i) (f i) := by
    refine .bind (.forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
      .unit hl .unit (.bind ?_ (.pure ?_))) (.pure ?_)
    · exact Feas.le h.brisk (Ctx.Le.refl.ext.cut (.fst .var) fun ⟨_, _, _, _, e, _⟩ => by simp [e])
    · exact .option_elim .var (.inl .unit) (.inr .var)
    · exact (Poly.sumCases (f := fun _ _ => none) (g := fun _ => some) .var .none (.some .var)).congr
        fun ⟨_, r, _⟩ => by cases r <;> rfl
  refine ⟨b, fun i => ?_, fun i => ?_, _, (PBd.length hl).mul hm, fun i => ?_⟩
  · exact .firstSome fun x hx => h.wf ⟨i, x, hx⟩
  · exact total_firstSome fun x hx => h.calls ⟨i, x, hx⟩
  · exact (total_firstSome (T := fun _ => N i * m i) fun x hx => (e ⟨i, x, hx⟩).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le ..)))).trans_eq (by simp [mul_left_comm])

end QL
