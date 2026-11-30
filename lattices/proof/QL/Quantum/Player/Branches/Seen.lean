/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Branches.GateHost
import QL.Text.Alg.Records.Shown
public import QL.Host.Device.Views
public import QL.Host.Device.Formats
public import QL.Quantum.Ops.Jobs

/-! # What quantum programs show whose calls are runs of circuits -/

public section

namespace QL

open Crypto Crypto.Lang Crypto.Comp ITree Machine

variable {Ω β : Type} {ar : Arity Ω Empty}

theorem Machine.path_sent {xs : List Word} {b c : β} {p} (path : (sent (ar := ar) xs (.done b)).Path p c) :
    c = b ∧ ∀ ρ top, eventsOf top (Trace.rename ρ p) = xs.map .note := by
  induction xs generalizing p with
  | nil => cases path; exact ⟨rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨_, p, rfl, rest⟩ := path_ask.1 path
    exact (ih rest).imp_right fun h ρ top => congrArg (_ :: ·) (h ρ top)

/-- The procedure `d`, which answers at most `L` bits, shows `B` if its answer is recorded. -/
@[expose] def Machine.Echoed {M : ℕ} (d : Comp noOracle (Ctx.Val (.vec M :: Mem M))) (g : Heap) (k L : ℕ)
    (B : Behavior (Sight .empty) (List Bool)) : Prop :=
  ∀ ⦃γ : Type⦄ ⦃record : Ctx.Val (.vec M :: Mem M) → Comp (Rec .empty) γ⦄,
    (∀ y g' o, Good y.2 g' → g'.Pts y.1 (BinaryTree.bits o) → o.length ≤ L → ∀ p c, (record y).Path p c → ∀ ρ top,
      eventsOf top (Trace.rename ρ p) = (toWords (BitVec.ofFnLE fun i : Fin o.length => o[i])).map .note) →
    Traced ⊤ 0 ((mapNames (beside .empty) d).bind record) fun l c => ∃ y g' o p, (record y).Path p c ∧
      Good y.2 g' ∧ g.Ext k g' ∧ g'.Pts y.1 (BinaryTree.bits o) ∧ B l (some o)

/-- The handler, then the record of its answer, then anything. -/
theorem Machine.Echoed.traced {L M R T K k b : ℕ} {H : MainHandler noOracle 0 L M R T K} {w : Slots.Val M} {d g B}
    (den : ⟦H⟧ ((), (), (), (), (), ()) w = d.map fun y => answered w y.1 y.2) (h : Echoed d g k b B) (hb : b ≤ 64 * R)
    {F : Slots.Val M → Comp (Rec .empty) β} {X : List Bool → List (Sight .empty) → β → Prop}
    (next : ∀ o m g' s, Good m g' → g.Ext k g' → g'.Pts o (BinaryTree.bits s) → Traced ⊤ 0 (F (answered w o m)) (X s)) :
    Traced ⊤ 0 ((⟦(H.mapNames (beside .empty)).seq (Record.echo .empty 0 L M R T K)⟧ ((), (), (), (), (), ()) w).bind F)
      fun l c => ∃ s l₁ l₂, B l₁ (some s) ∧ X s l₂ c ∧ l = l₁ ++ l₂ := by
  have echo {y : Ctx.Val (.vec M :: Mem M)} {g' v} (good : Good y.2 g') (points : g'.Pts y.1 v) :=
    Record.den_echo (ar := .empty) (w := 0) (L := L) (R := R) (T := T) (K := K) (z := answered w y.1 y.2) good points
  have first := h (record := fun y => ⟦Record.echo .empty 0 L M R T K⟧ ((), (), (), (), (), ()) (answered w y.1 y.2))
    fun y g' o good points short p c path => by
      rw [echo good points, spoken_bits (short.trans hb)] at path
      exact (path_sent path).2
  have scope := ((H.mapNames (beside .empty)).seq (Record.echo .empty 0 L M R T K)).isScoped ((), (), (), (), (), ()) w
  rw [Stmt.den_seq, Stmt.den_mapNames, den, mapNames_map, ITree.bind_map] at scope ⊢
  refine (first.bind scope (Z := fun z l c => ∀ o m g' s, z = answered w o m → Good m g' → g.Ext k g' →
    g'.Pts o (BinaryTree.bits s) → X s l c) fun _ z _ top ρ hρ T hT p c path live o m g' s e good ext points => ?_).mono
      ?_
  · subst e
    exact next o m g' s good ext points top ρ hρ T hT p c path live
  · rintro _ c ⟨l₁, z, l₂, ⟨y, g', s, p, path, good, ext, points, shown⟩, rest, rfl⟩
    rw [echo good points] at path
    exact ⟨s, l₁, l₂, shown, rest _ _ g' s (path_sent path).1 good ext points, rfl⟩

/-! ## Calls that are answered by circuits -/

/-- A run of `R` whose output lies in `A`. -/
@[expose] def InputTrial.within {Y : Type} (R : InputTrial Y) {m : ℕ} (read : BitVec m → Y) (A : Y → Prop)
    (plans : Set QAct.Plan := .univ) : Behavior (Sight ar) Y :=
  fun l o => R.following plans read l o ∧ ∀ y ∈ o, A y

/-- A call whose answer `s` shows a run with the output `out s`. -/
theorem InputTrial.shown_run {S : Interface} {D : Display S (Sight ar)} {q : S.Query} {Y : Type}
    {R : InputTrial Y} {m : ℕ} {read : BitVec m → Y} {out : S.Answer q → Y} {A : Y → Prop}
    {B : S.Answer q → List (Sight ar) → Prop} {plans} (call : D.call q = (Behavior.once B).framed)
    (hB : ∀ s l, B s l → A (out s) ∧ R.following plans read l (some (out s))) {l o}
    (h : ((Alg.ask q).bind fun s => .pure (out s)).Shown D l o) : (R.within read A plans).framed l o := by
  have partly {l y} (h : R.following plans read l (some y)) : R.following (ar := ar) plans read l none :=
    h.elim (fun h => nomatch h.2) fun ⟨a, h, _⟩ => .inr ⟨a, h, nofun⟩
  simp only [Alg.Shown, call] at h
  obtain ⟨⟨first, l, rfl, idle, run⟩, rfl⟩ | ⟨_, s, _, ⟨first, l, rfl, idle, run⟩, ⟨rfl, result⟩, rfl⟩ := h
  · refine ⟨first, l, rfl, idle, ?_, nofun⟩
    obtain ⟨rfl, -⟩ | ⟨s, run, -⟩ := run
    exacts [.inl ⟨rfl, rfl⟩, partly (hB s l run).2]
  · obtain ⟨-, ⟨⟩⟩ | ⟨s', run, same⟩ := run
    obtain rfl := same s rfl
    refine ⟨first, l, by simp, idle, ?_, fun y hy => result y hy ▸ (hB s l run).1⟩
    obtain _ | y := o
    exacts [partly (hB s l run).2, result y rfl ▸ (hB s l run).2]

theorem Job.Runs.shown {Y : Type} {J : Job} {out : List Bool → Y} {R : Trial Y} (h : J.Runs out R)
    {D : Display circSig (Sight ar)} (call : D.call J = J.behavior.framed) {l o} (run : (J.run out).Shown D l o) :
    (R.closed.within (fun x : BitVec J.w => out (bitList x)) (· ∈ (J.law.map out).support)).framed l o :=
  InputTrial.shown_run call (fun s _ shown => ⟨(PMF.mem_support_map_iff ..).2 ⟨s, shown.1, rfl⟩, shown.2 h⟩) run

theorem Job.echoed {J : Job} {L M : ℕ} {m g} {s : Fin M → Word} (hJ : J.Fits L) (h : Good m g) (hs : g.Pts s J.raw)
    (room : g.top + hostRows L ≤ M + 1) (out) : Echoed (runJob M L s (out, m)) g (hostRows L) L J.behavior :=
  fun _ _ => traced_runJob hJ h hs room out _

end QL

/-! ## A quantum program executes a text whose calls are printed circuits -/

namespace QL

open Crypto Crypto.Lang Machine

variable {α β : Type}

/-- A handler that answers with bits, and records them, shows the calls. -/
theorem Machine.View.shownBy_echo {Q : Type} [InterfaceCode ⟨Q, fun _ => List Bool⟩]
    {V : View .empty ⟨Q, fun _ => List Bool⟩} {L M n T K k k' : ℕ} {H : MainHandler noOracle 0 L M n T K}
    {B : Q → Behavior (Sight .empty) (List Bool)}
    {d : (Fin M → Word) → Ctx.Val (.vec M :: Mem M) → Comp noOracle (Ctx.Val (.vec M :: Mem M))}
    (inj : Function.Injective (InterfaceCode.q (S := ⟨Q, fun _ => List Bool⟩)))
    (bits : ∀ q s, (InterfaceCode.a (S := ⟨Q, fun _ => List Bool⟩) q).enc s = BinaryTree.bits s) (fair : V.fair = ⊤)
    (hk : k' ≤ k) (den : ∀ w : Slots.Val M, ⟦H⟧ ((), (), (), (), (), ()) w =
      (d w.query (w.out, heap w)).map fun y => answered w y.1 y.2)
    (echoed : ∀ q p o m g, V.ok q → Good m g → g.Pts p (InterfaceCode.q (S := ⟨Q, fun _ => List Bool⟩) q) →
      g.top + k' ≤ M + 1 → Echoed (d p (o, m)) g k' n (B q))
    (shows : ∀ q l s, B q l (some s) → V.ans q s ∧ V.call q l (some s)) :
    V.ShownBy ((H.mapNames (beside .empty)).seq (Record.echo .empty 0 L M n T K)) ((), (), (), (), ()) 0 k := by
  refine fun β out total => Handles.mono (fun v w g F f hm hv room next => ?_) hk
  by_cases asked : ∃ q, v = InterfaceCode.q (S := ⟨Q, fun _ => List Bool⟩) q ∧ V.ok q; swap
  · exact .top total fun _ _ q e ok => (asked ⟨q, e, ok⟩).elim
  obtain ⟨q, rfl, ok⟩ := asked
  rw [View.Matches, fair]
  refine ((echoed q _ _ _ g ok hm hv room).traced (den w) (by omega)
    (X := fun s l c => ∃ o, f (BinaryTree.bits s) l o ∧ out c o) fun o m g' s good ext points =>
      fair ▸ next o m g' _ good ext points).mono ?_
  rintro _ c ⟨s, l₁, l₂, shown, ⟨o, run, result⟩, rfl⟩
  refine ⟨o, fun q' e _ => ?_, result⟩
  obtain rfl := inj e
  exact ⟨s, l₁, l₂, (shows q l₁ s shown).1, (shows q l₁ s shown).2, (bits q s).symm ▸ run, rfl⟩

/-- How the run of a job is seen. -/
abbrev jobCall (J : Job) : Behavior (Sight .empty) (List Bool) := J.behavior.framed

theorem closed_jobCall (J : Job) : (jobCall J).Closed := closed_framed (closed_once _)

/-- Circuits of size at most `B` are seen as runs of jobs. -/
@[expose] noncomputable def jobView (B : ℕ) : View .empty circSig := ⟨jobCall, ⊤, circLaws.ans, Job.Fits B⟩

/-- The calls and the records of a quantum program. -/
abbrev jobDisplay : Display circSig (Sight .empty) := Display.plain.withCalls jobCall

/-- Calls that are runs of jobs are runs of the circuits that the jobs carry out. -/
theorem Alg.Shown.trials_of_jobs {S : Interface} {R : ∀ q, Trial (S.Answer q)} {J : S.Query → Job}
    {out : ∀ q, List Bool → S.Answer q} {t : Alg S α} {l o} (h : t.Shown (jobDisplay.withCalls fun q l y =>
      (J q).Runs (out q) (R q) ∧ ((J q).run (out q)).Shown jobDisplay l y) l o) :
    t.Shown (.trials R fun q (x : BitVec (J q).w) => out q (bitList x)) l o := by
  refine mono ?_ ?_ h; swap
  · exact fun _ _ _ => id
  intro _ _ _ shown
  obtain ⟨first, l, e, idle, run⟩ := shown.1.shown rfl shown.2
  exact ⟨first, l, e, idle, run.1⟩

theorem Common.PolyQuantumProgram.Behaves.mono [Enc α] [Enc β] {P : PolyQuantumProgram} {u : ℕ} {x : α}
    {B B' : Behavior (Sight .empty) (Option β)} (h : P.Behaves u x B) (le : ∀ l o, B l (some o) → B' l (some o)) :
    P.Behaves u x B' := fun κ input given =>
  (h κ input given).mono fun l o _ run result => ⟨o, Behavior.to_loose (le l o run), result⟩

end QL
