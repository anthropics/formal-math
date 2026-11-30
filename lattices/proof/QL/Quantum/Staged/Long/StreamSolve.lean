/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Carrying.Frames
public import QL.Quantum.Player.Runs
import QL.Quantum.Staged.Long.Spell
public import QL.Quantum.Ops.Jobs
public import QL.Run.Texts.Sampling
public import QL.Quantum.Stream.Term.Timed

/-! # Uniform circuits answer queries; short jobs as long circuits -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree Ins

/-! ## A short job as a long circuit -/

/-- A job carries out the one step that is the product of its gates. -/
theorem Job.runs_whole {J : Job} (wf : Circ.WF J.gates) :
    J.Runs id (.born (.step (replicateCol Unit (gatesOp J.gates *ᵥ Ket.ket fun _ => false))) List.ofFn) := by
  have applies : (Gate.ops (Fin J.w) (watch := false)).Applies J.gates
      (fun _ : Unit => replicateCol Unit (gatesOp J.gates *ᵥ Ket.ket fun _ => false))
      (fun _ => some ((), fun _ => false)) fun b => some ((), b.2) := by
    refine ⟨by rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨⟩ ⟨⟩; rfl, ?_, by unmeasured⟩
    rintro _ _ _ ⟨⟩
    refine ⟨.univ, id, fun _ _ => Finset.mem_univ _, fun _ _ => rfl, funext fun u => ?_⟩
    simp [Gate.run_ops, ← wf.gatesOp_mulVec, Amp.ket_eq, Pi.single_apply]
  have whole := Compiles.step (H := (Gate.ops _ (watch := false)).hardware Unit False) ⟨applies, nofun⟩
  exact ⟨_, whole.settled not_false (fun _ => .inl rfl) (fun _ => .inl rfl) fun _ _ _ _ _ => rfl,
    by rintro _ _ ⟨⟩; rfl⟩

private theorem Stream.Spells.runs_single {J : Job} {K : Stream} {b : ℕ}
    (h : K.Spells b ([gates []] ++ single (Circ.on J.gates fun i => ⟨1, i⟩)))
    (keeps : Keeps 0 ([gates []] ++ single (Circ.on J.gates fun i => ⟨1, i⟩)) 0) (hb : J.w ≤ b) {Y : Type}
    {out : List Bool → Y} {R : Trial Y} (runs : J.Runs out R) :
    K.Runs (fun l => out (((l.drop b).take b).take J.w)) R := by
  obtain ⟨lay, compiles, reads⟩ := runs
  have inj : Function.Injective fun i : Fin J.w => Wire.mk 1 i := fun _ _ e => Fin.ext (congrArg Wire.pos e)
  have main := (compiles.on (κ := Wire) inj (Γ := Unit) (out := fun _ _ => false) (tag := id) (fun _ _ _ _ => rfl)
    (.of fun _ _ _ h => And.intro rfl h)).hom Op.moved_loc.hom (fun _ _ => trivial) (fun _ _ => false) id
      fun _ _ _ _ => rfl
  simp only [Option.map_some, Ops.Place.among, Function.extend_const, ← List.map_eq_flatMap, ← trace_single _ 0] at main
  have idle := Acts.applies_nil (O := Op.ops True false) ((), fun _ => false)
  rw [← Site.word_nil (t := 0) (a := 0) (d := 1)] at main
  nth_rw 2 [← Site.word_nil (t := 0) (a := 0) (d := 1)] at idle
  refine h.runsOn (F := R.closed) keeps (dec := fun l => out (l.take J.w)) ⟨one_pos, nofun⟩
    ⟨idle.apart, idle.run, nofun⟩ main ⟨nofun, fun s => .inr fun t t' _ y hy y' hy' => ?_⟩
    (fun _ _ _ => nofun) fun t y hy => ?_
  · have off : ¬∃ w : Wire, w.loc = ((.trash, s.1), s.2) := by simp [Wire.loc]
    simp only [Option.mem_def, Option.map_eq_some_iff, exists_exists_and_eq_and] at hy hy'
    obtain ⟨_, -, rfl⟩ := hy
    obtain ⟨_, -, rfl⟩ := hy'
    simp only [Site.trashed, Ops.Place.among, Function.extend_apply' _ _ _ off]
  simp only [Option.mem_def, Option.map_eq_some_iff, exists_exists_and_eq_and] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  refine (congrArg out (List.ext_getElem (by simpa using hb) fun k _ hk => ?_)).trans (reads t u hu)
  simpa [Ops.Place.among, Wire.loc] using (Wire.loc_injective.extend_apply _ _ ⟨1, k⟩).trans
    (inj.extend_apply u.2 (fun _ => false) ⟨k, by simpa using hk⟩)

/-- The gates of the job on the local wires, one by one. -/
abbrev Job.steps (J : Job) : List Ins := [.gates []] ++ single (Circ.on J.gates fun i => ⟨1, i⟩)

/-- A job whose gates are computed one after the other from `x` as a long circuit: the same stages, hence the same
law. -/
theorem exists_embed_of {X : Type} [Enc X] {job : X → Job} {N q : X → ℕ} (hw : PolyU (.of X) fun x => (job x).w)
    (hq : PBd (.of X) q) (steps : Unfolds (.of X) (fun _ => 0) (fun _ => 0) N q fun x => (job x).steps) :
    ∃ (f : X → Stream) (out : X → List Bool → List Bool),
    (∀ {Γ : Ctx} {x : Γ.ι → X}, Poly Γ x → Feas Γ (fun _ => runAns) (fun i => (f (x i)).run (out (x i))) ∧
      ((∀ i, ∀ g ∈ (job (x i)).gates, g.WF) →
        Sized Γ (fun i => N (x i)) (fun _ => 0) fun i => (f (x i)).run (out (x i)))) ∧
    ∀ x, (∀ l, (out x l).length ≤ (job x).w) ∧ ((∀ g ∈ (job x).gates, g.WF) → (f x).law.map (out x) = (job x).law ∧
      ∀ ⦃Y : Type⦄ ⦃o : List Bool → Y⦄ ⦃R⦄, (job x).Runs o R → (f x).Runs (fun l => o (out x l)) R) := by
  obtain ⟨f, b, p, s, hf, hb, hp, hs, H⟩ :=
    steps.exists_spells (fun _ hn => hn.exists_polyU Poly.self.un_leafCount) hw.bd
  have keeps (J : Job) (wf : Circ.WF J.gates) : Keeps 0 J.steps 0 :=
    ⟨Circ.wf_nil, keeps_single (wf.on fun _ _ e => Fin.ext (congrArg Wire.pos e))⟩
  have key (x : X) (wf : Circ.WF (job x).gates) := (H x).2 0 0 (keeps _ wf)
    (.of_forall (List.forall_mem_cons.2 ⟨nofun, List.forall_mem_map.2 fun _ _ => nofun⟩))
  refine ⟨f, fun x l => ((l.drop (b x)).take (b x)).take (job x).w, fun {Γ x} h => ⟨?_, fun wf => ?_⟩,
    fun x => ⟨fun _ => List.length_take_le .., fun wf => ?_⟩⟩
  · exact (Feas.stream (out := fun (x : X) l => ((l.drop (b x)).take (b x)).take (job x).w) hf (by poly)).le
      (Δ := Γ) (.of_sz h.1 h.2)
  · exact ⟨_, hp.via x h.2, _, (((hq.add (.const 1)).mul hs).add (.const 2)).via x h.2, fun i => Stream.asks_run
      ((key _ (wf i)).1.mono le_rfl ((mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (by nlinarith)))
        (by simp only [add_mul]; omega))⟩
  · have runs ⦃Y⦄ ⦃o : List Bool → Y⦄ ⦃R⦄ (runs : (job x).Runs o R) :=
      (key x wf).2.runs_single (keeps _ wf) (H x).1 runs
    exact ⟨((runs (Job.runs_whole wf)).hasLaw.unique ((Job.runs_whole wf).hasLaw wf)).trans (PMF.map_id _), runs⟩

/-- Gates on the first `w` places of the second local tape. -/
theorem Wired.row {Γ : Ctx} {w : Γ.ι → ℕ} {D : Γ.ι → Circ UnaryNumber} (hD : Poly Γ D) (hw : PBd Γ w)
    (lt : ∀ i, ∀ k ∈ (D i).wires, k.n < w i) : Wired Γ fun i => (D i).on fun k => Wire.mk 1 k.n :=
  have on := hD.circ_on (e := fun _ k => Wire.mk 1 k.n) (by poly)
  ⟨on, _, _, _, .const 2, hw, on.leafCount, fun i => ⟨fun _ hk => by
    simp only [Circ.wires_on, List.mem_map] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact ⟨Nat.one_lt_two, lt i k hk⟩, Circ.length_wires_le _⟩⟩

/-- A short job as a long one, gate by gate. -/
theorem exists_embed : ∃ (f : Job → Stream) (out : Job → List Bool → List Bool),
    (∀ {Γ : Ctx} {J : Γ.ι → Job}, PolyT Γ (fun i => (J i).raw) →
      Feas Γ (fun _ => runAns) (fun i => (f (J i)).run (out (J i))) ∧
      ((∀ i, ∀ g ∈ (J i).gates, g.WF) → Sized Γ (fun _ => 0) (fun _ => 0) fun i => (f (J i)).run (out (J i)))) ∧
    ∀ J, (∀ l, (out J l).length ≤ J.w) ∧ ((∀ g ∈ J.gates, g.WF) → (f J).law.map (out J) = J.law ∧
      ∀ ⦃Y : Type⦄ ⦃o : List Bool → Y⦄ ⦃R⦄, J.Runs o R → (f J).Runs (fun l => o (out J l)) R) := by
  have hJ : Poly (.of Job) fun J => (UnaryNumber.mk J.w, Circ.on J.gates fun i => UnaryNumber.mk i) :=
    Poly.self.of_enc Job.raw_eq
  have wired := Wired.row hJ.snd hJ.fst.un_n.bd fun J k hk => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (Circ.wires_on .. ▸ hk)
    exact i.2
  exact exists_embed_of (job := id) hJ.fst (by poly)
    (((Unfolds.skip (N := fun _ => 0)).single wired).congr fun _ => by rw [Circ.on_on]; rfl)

/-! ## Uniform circuits answer queries -/

open Alg
open scoped ENNReal

theorem runAns_of_laws (J l) (h : runLaws.ans J l) : runAns J l :=
  have ⟨_, e, h⟩ := h; (Stream.length_of_law (e ▸ h)).le

theorem Stream.sure_run {Y : Type} (J : Stream) (out : List Bool → Y) :
    (J.run out).Sure runLaws.ans (· ∈ (J.law.map out).support) :=
  fun _ ⟨l, ⟨_, e, h⟩, e'⟩ => (PMF.mem_support_map_iff ..).2 ⟨l, e ▸ h, e'.symm⟩

/-- One circuit is executed. -/
theorem Timed.run {Γ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {J : Γ.ι → Stream} {out : ∀ i, List Bool → Y i}
    {M W : Γ.ι → ℕ} (h : Feas Γ (fun _ => runAns) fun i => (J i).run (out i))
    (hs : Sized Γ M W fun i => (J i).run (out i)) (small : Small Γ Y fun i y => y ∈ ((J i).law.map (out i)).support) :
    Timed Γ runAll (fun i => (J i).run (out i)) (fun i => M i + 1) fun i => W i + 1 :=
  have ⟨B, hB, p, hp, fits⟩ := hs
  have le (i) (x : ℕ) : ((x + 1) * p i : ℕ) ≤ p i * max (x + 1 : ℝ) 0 := by
    rw [max_eq_left (by positivity)]
    push_cast
    exact (mul_comm ..).le
  ⟨(h.mono fun _ => runAns_of_laws).resize_sure small fun i => Stream.sure_run (J i) (out i), ⟨_, .const 1, fun _ =>
      (Laws.fn_le_const (L := runAll) (p := 1) (x := 0) fun _ _ => le_rfl).trans (by simp)⟩,
    B, hB, p, hp, fun i => Stream.asks_run ⟨_, _, le i _, le i _, fits i _ (.inl rfl)⟩⟩

/-- The output of `t`, which begins with an event, has the law `μ`. -/
structure Alg.OutLaw {Y : Type} (t : Alg runSig Y) (μ : PMF Y) : Prop where
  event : t.Event
  wp : ∀ f, t.wp (runLaws.fn 0) 0 f = ∑' y, μ y * f y
  sure : t.Sure runLaws.ans (· ∈ μ.support)

theorem Stream.outLaw_run {Y : Type} (J : Stream) (out : List Bool → Y) : (J.run out).OutLaw (J.law.map out) :=
  ⟨trivial, fun _ => (J.wp_run ..).trans (zero_add _), J.sure_run out⟩

theorem Alg.OutLaw.prob {Y : Type} {s : Alg runSig Y} {μ : PMF Y} (h : s.OutLaw μ) (P : Y → Prop) :
    s.prob runLaws P = μ.toOuterMeasure {y | P y} := by
  classical
  rw [Alg.prob_def, h.wp, PMF.toOuterMeasure_apply]
  exact tsum_congr fun y => by simp [Set.indicator_apply]

theorem Alg.OutLaw.step_bind {Y α : Type} [Enc α] {line} {a : α} {k : α → Alg runSig Y} {μ : PMF Y}
    (h : (k a).OutLaw μ) : ((Alg.step line a).bind k).OutLaw μ := ⟨h.event, h.wp, .step_bind h.sure⟩

theorem Alg.OutLaw.map {Y Z : Type} {t : Alg runSig Y} {μ : PMF Y} (h : t.OutLaw μ) (f : Y → Z) :
    (t.bind fun y => .pure (f y)).OutLaw (μ.map f) :=
  ⟨h.event, fun g => (h.wp fun y => g (f y)).trans (PMF.tsum_map_mul ..).symm,
    fun _ ⟨y, o, e⟩ => (PMF.mem_support_map_iff ..).2 ⟨y, h.sure y o, e.symm⟩⟩

/-- Algorithms for the valid queries whose outputs have laws that the task allows. -/
theorem Task.Solves.of_outLaw {S : Interface} [InterfaceCode S] {T : Task S}
    {K : ∀ q : (Ctx.asked S T.Valid).ι, PMF (S.Answer q.1)}
    {t : ∀ q : (Ctx.asked S T.Valid).ι, Alg runSig (S.Answer q.1)} {M W : S.Query → ℝ}
    (h : Timed (.asked S T.Valid) runAll t (fun q => M q.1) fun q => W q.1)
    (law : ∀ q, (t q).OutLaw (K q)) (mem : ∀ q, K q ∈ T.laws q.1) (eps : ∀ q, T.Valid q → T.eps q < 1) :
    ∃ t', T.Solves t' M W ∧ (∀ q, t' q.1 = t q) ∧ ∀ q, ¬T.Valid q → t' q = .stuck := by
  classical
  refine ⟨fun q => if v : T.Valid q then t ⟨q, v⟩ else .stuck,
    ⟨⟨fun q v => ?_, fun q v => ?_⟩, h.congr fun q => by rw [dite_eq_left q.2], fun q => ?_, fun q v => ⟨?_, eps q v⟩⟩,
    fun q => dite_eq_left q.2, fun _ v => dite_eq_right v⟩
  · rw [dite_eq_left v]; exact (law ⟨q, v⟩).sure.mono (mem ⟨q, v⟩ v).1
  · rw [dite_eq_left v]
    exact ((law ⟨q, v⟩).wp _).trans_le (le_add_self.trans ((Laws.le_fn (p := 0) (mem ⟨q, v⟩)).trans (prob_ask v)))
  · split; exacts [(law _).event, trivial]
  · exact_mod_cast (PMF.pr_nonneg ..).trans (mem ⟨q, v⟩ v).2

theorem Task.Solves.absorb {S : Interface} [InterfaceCode S] {T : Task S} {t M W M' W'}
    {p : (Ctx.asked S T.Valid).ι → ℕ} (h : T.Solves t M W) (hp : PBd _ p)
    (hM : ∀ q, M q.1 ≤ p q * M' q.1) (hW : ∀ q, W q.1 ≤ p q * W' q.1) : T.Solves t M' W' :=
  ⟨h.implements, h.timed.absorb hp hM hW, h.event, h.eps⟩

/-- Streams that are computed from the query make an oracle. -/
theorem exists_served {S : Interface} [InterfaceCode S] {ok : S.Query → Prop} {parts}
    {N W : (Ctx.asked S ok parts).ι → ℕ} {M W' : S.Query → ℝ} {ans : ℕ → AllowedAnswers S} {ans₀ : AllowedAnswers S}
    {L : Laws S} {J : (Ctx.asked S ok parts).ι → Stream}
    {out : ∀ q : (Ctx.asked S ok parts).ι, List Bool → S.Answer q.1}
    (f : Feas (.asked S ok parts) (fun _ => runAns) fun q => (J q).run (out q))
    (s : Sized (.asked S ok parts) N W fun q => (J q).run (out q))
    (short : Small (.asked S ok parts) (fun q => S.Answer q.1) fun q y => y ∈ ((J q).law.map (out q)).support)
    (hM : ∀ q, N q + 1 ≤ M q.1) (hW : ∀ q, W q + 1 ≤ W' q.1) (c : ℕ)
    (small : ∀ q, ∀ y ∈ ((J q).law.map (out q)).support, ans c q.1 y) (laws : ∀ q a, L.ans q a → ans₀ q a)
    (mem : ∀ q, (J q).law.map (out q) ∈ L q.1) :
    ∃ t, Served ok ans t M W' parts ∧ StandsFor runLaws.ans runLaws t ans₀ L ok ∧
      (∀ q : (Ctx.asked S ok parts).ι, t q.1 = (J q).run (out q)) ∧ ∀ q, ¬ok q → t q = .stuck := by
  classical
  let t q : Alg runSig (S.Answer q) :=
    if h : ok q then (J ⟨q, h⟩).run (out ⟨q, h⟩) else .stuck
  have eq q (h : ok q) : t q = (J ⟨q, h⟩).run (out ⟨q, h⟩) := dite_eq_left h
  have sure q (h : ok q) : (t q).Sure runLaws.ans (ans c q) :=
    eq q h ▸ Sure.mono (Stream.sure_run _ _) fun y hy => small ⟨q, h⟩ y hy
  have timed := Timed.run f s short
  refine ⟨t, ⟨(timed.congr fun q => (eq q.1 q.2).symm).mono hM hW, ⟨c, sure⟩, fun q => ?_⟩,
    ⟨laws, fun q => ?_, fun q h f => ?_⟩, fun q => eq q.1 q.2, fun _ v => dite_eq_right v⟩
  · unfold t; split <;> trivial
  · by_cases h : ok q
    · rw [eq q h]
      exact Sure.mono (Stream.sure_run _ _) fun y hy => laws q y ⟨_, mem ⟨q, h⟩, hy⟩
    · rw [show t q = _ from dite_eq_right h]
      rintro _ ⟨_, -, ⟨⟩⟩
  · rw [eq q h, Stream.wp_run]
    exact Laws.le_fn (p := 0) (mem ⟨q, h⟩)

/-- Short jobs are carried out as long circuits. -/
theorem Served.circ : ∃ t, Served (S := circSig) (fun J => Circ.WF J.gates) (fun _ => circAns) t 1 1 ∧
    StandsFor runLaws.ans runLaws t circAns circLaws (fun J => Circ.WF J.gates) ∧ ∀ J, Circ.WF J.gates →
      ∃ K read, t J = Stream.run K read ∧
        ∀ ⦃Y : Type⦄ ⦃out : List Bool → Y⦄ ⦃R⦄, J.Runs out R → K.Runs (fun l => out (read l)) R := by
  obtain ⟨f, out, h, law⟩ := exists_embed
  obtain ⟨feas, fits⟩ := h (Γ := .asked circSig fun J => Circ.WF J.gates) (J := fun J => J.1) ⟨.inp, .sz⟩
  have sure J : ((f J).run (out J)).Sure runLaws.ans (circAns J) := fun _ ⟨l, _, e⟩ => e ▸ (law J).1 l
  have wires : PolyU (.asked circSig fun J => Circ.WF J.gates) fun J => J.1.w := PolyT.hd ⟨.inp, .sz⟩
  have small : Small (.asked circSig fun J => Circ.WF J.gates) (fun _ => List Bool)
      fun J l => l ∈ ((f J.1).law.map (out J.1)).support :=
    (Small.length_le wires.bd).mono fun J _ hl => have ⟨y, _, e⟩ := (PMF.mem_support_map_iff ..).1 hl; e ▸ (law J.1).1 y
  exact ⟨fun J => (f J).run (out J), ⟨(Timed.run feas (fits fun J => J.2) small).mono (by simp) (by simp),
    ⟨0, fun J _ => sure J⟩, fun _ => trivial⟩, ⟨circAns_of_laws, sure,
    fun J v _ => (Stream.wp_run ..).trans_le (((law J).2 v).1 ▸ Laws.le_fn (L := circLaws) (p := 0) rfl)⟩,
    fun J v => ⟨_, _, rfl, ((law J).2 v).2⟩⟩

/-! ### Random bits -/

/-- The algorithms `t n` return `n` fair bits, by small circuits. -/
structure Coins (t : ∀ n, Alg runSig (coinSig.Answer n)) : Prop where
  served : Served (S := coinSig) ⊤ (fun _ => ⊤) t 1 1
  refines : StandsFor runLaws.ans runLaws t ⊤ Laws.fair ⊤
  follows : ∀ n, ∃ K read, t n = (Stream.run K read).bind (fun l => .pure fun i => l.getD i false) ∧
    ∀ ⦃Y : Type⦄ ⦃out : List Bool → Y⦄ ⦃R⦄, (coinJob n).Runs out R → K.Runs (fun l => out (read l)) R

/-- Hadamard gates and measurements. -/
theorem exists_coins : ∃ t, Coins t := by
  obtain ⟨t, h, ref, runs⟩ := Served.circ
  have wf n : (toss n).Asks circAns fun J => Circ.WF J.gates := Job.asks_run (wf_coinJob n)
  refine ⟨fun n => (toss n).subst t, ⟨?_, ⟨0, fun _ _ _ _ => trivial⟩, fun n => h.event (coinJob n)⟩,
    ref.trans .toss fun n _ => wf n, fun n => (runs _ (wf_coinJob n)).imp fun _ => .imp fun _ h =>
      ⟨congrArg (Alg.bind · _) h.1, h.2⟩⟩
  exact h.subst (Γ := .asked coinSig ⊤) (fun _ _ _ => id) (fun _ => .toss ⟨.inp, .sz⟩) (.const 1)
    (fun _ => (Laws.fn_le_const (L := .on circAns) (p := 1) (x := 0) fun _ _ => le_rfl).trans (by simp)) (.const 1)
    fun n => (wf n.1).mono fun _ o => ⟨o, by simp, by simp⟩

end QL
