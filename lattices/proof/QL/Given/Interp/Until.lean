/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Proc
import Crypto.Machine.Sober
import QL.Run.Party.Texts.Tape
public import QL.Run.Party.Runs.Until
import Crypto.Machine.Paths
import QL.Host.Stacks.Given
import QL.Close.Short.ToPoly
import QL.Given.Interp.Coin

/-! # A given program is run until it halts: the bound for its time is proved, not computed -/

namespace QL.ProgramTable

open Crypto Prog ITree Cryptography Tape Machine
open scoped ENNReal

section
variable {Ω α β : Type} {Θ : QSig Ω Empty} {S : Interface} {ans : AllowedAnswers S}
  {h : ∀ o, BitVec (Θ.inW o) → Process S (BitVec (Θ.outW o))}

variable (h) in
/-- The party that carries out `t` and returns `F` of its result; it gives up where `t` breaks off. -/
@[expose] public def ending (t : Comp Θ β) (F : β → Option α) : Process S (Option α) :=
  (toProc h t).bind fun o => .ret (o.bind F)

theorem path_of_out {t : Comp Θ β} {b} (out : (toProc h t).CanReturn ans (some b)) : ∃ es, t.Path es b := by
  induction t with
  | done => exact Option.some.inj out ▸ ⟨_, .done _⟩
  | ask e q k ih =>
    cases e <;> try cases out
    obtain ⟨r, -, out⟩ := Process.out_bind.1 out
    exact (ih r out).elim fun _ path => ⟨_, .ask r path⟩

theorem path_of_out_tape {t : Comp Θ β} {F : β → Option α} {r y}
    (out : ((ending h t F).tape r).CanReturn ans (some y)) :
    ∃ es b, t.Path es b ∧ F b = some y := by
  induction t generalizing r with
  | done b => exact ⟨_, b, .done _, out.symm⟩
  | ask e q k ih =>
    cases e <;> try cases out
    rw [ending, toProc, Process.bind_assoc'] at out
    obtain ⟨a, _, out⟩ := Process.out_tape_bind out
    obtain ⟨_, b, path, value⟩ := ih a out
    exact ⟨_, b, .ask a path, value⟩

/-- A classical computation all of whose paths end well does not give up. -/
public theorem not_out_ending {t : Comp Θ β} {F : β → Option α} (classical : t.Classical)
    (all : t.All fun _ b => F b ≠ none) : ¬(ending h t F).CanReturn ans none := by
  induction t, classical using Comp.Classical.effect_induction with
  | done => exact fun out => all.path (.done _) out.symm
  | abort => exact (Comp.not_all_abort _ all).elim
  | call _ _ _ _ ih =>
    intro out
    obtain ⟨o, first, last⟩ := Process.out_bind.1 out
    obtain ⟨r, -, rest⟩ := Process.out_bind.1 first
    cases all with | ask _ all => exact ih r (all r) (Process.out_bind.2 ⟨o, rest, last⟩)

/-- The same on every tape. -/
public theorem not_out_ending_tape {t : Comp Θ β} {F : β → Option α} (classical : t.Classical)
    (all : t.All fun _ b => F b ≠ none) (r : List Bool) : ¬((ending h t F).tape r).CanReturn ans none := by
  induction t, classical using Comp.Classical.effect_induction generalizing r with
  | done => exact fun out => all.path (.done _) out.symm
  | abort => exact (Comp.not_all_abort _ all).elim
  | call _ _ _ _ ih =>
    intro out
    rw [ending, toProc, Process.bind_assoc'] at out
    obtain ⟨a, r', rest⟩ := Process.out_tape_bind out
    cases all with | ask _ all => exact ih a (all a) r' rest

variable {name : ℕ → Ω} {read : Memory → α} {T : Table} {A M j k : ℕ} {s : Config}

open Classical in
variable (h name read T) in
/-- Round `j`: the result, if the program has halted; or else one transition, unless it names a length above `j`. -/
noncomputable def watch (j : ℕ) (s : Config) : Process S (Config ⊕ α) :=
  if s.Fin T then .ret (.inr (read s.S)) else
    (if s.need T ≤ j then transit h name T j s else .ret s).bind fun s => .ret (.inl s)

/-- One transition of the program and of the interpreter. An operation on qubits ends the party. -/
theorem Sim.outlasts_next {num base plan} {c : Control Ω Empty Unit} (hd : ∀ o, name (num o) = o)
    (sim : Sim T num base c s plan) (due : s.due ≤ j) (need : s.need T ≤ j) {rest : _ → Comp Θ β} {F}
    {u : Config → Process S (Option α)} (later : ∀ es r s', (c.next Θ base).Path es r → Sim T num base r.1 s' plan →
      s'.due ≤ j → (u s').Chases ans (ending h (rest r) F)) :
    ((transit h name T j s).bind u).Chases ans (ending h ((c.next Θ base).bind rest) F) := by
  have next := (sim.next (Θ := Θ) (dec := fun j => some (name j)) (fun o => congrArg some (hd o)) due need).of_path
    (R' := fun r s' => (u s').Chases ans (ending h (rest r) F))
    fun es r s' p p' sim => later es r s' p sim ((qnext_due due need).path p')
  clear later
  generalize c.next Θ base = t at next
  unfold qnext at next
  split at next
  · unfold inext at next
    unfold transit
    rcases pending : s.pending T with _ | q <;> simp only [pending, Option.bind, Option.map] at next
    · cases next
      assumption
    · cases next with | @ask _ _ k _ answered =>
      simp only [transitAt, answer, ending, ITree.bind, toProc, Process.bind_assoc', Process.ret_bind]
      refine .bind _ fun r => ?_
      have answered := answered r
      generalize k r = t at answered
      cases answered
      assumption
  all_goals
    cases next
    exact .gives_up

/-- The rounds follow the program along the paths on which no length above `A` is paid for. -/
theorem Sim.outlasts {num base plan} {c : Control Ω Empty Unit} (total : ∀ q, ∃ a, ans q a)
    (hd : ∀ o, name (num o) = o) (sim : Sim T num base c s plan) (due : s.due ≤ j) {left}
    (enough : k + (A - j) < left) {F} (good : ∀ es l y, (c.tree Θ base k).Path es l → F l = some y →
      64 * l.2.steps ≤ A ∧ ∀ C : Memory, C.Is l.1 → read C = y) :
    (Process.attempt (watch h name read T) left j s).Chases ans (ending h (c.tree Θ base k) F) := by
  induction left generalizing j s c k F with
  | zero => exact absurd enough (Nat.not_lt_zero _)
  | succ left ih =>
    by_cases wins : ∃ es l y, (c.tree Θ base k).Path es l ∧ F l = some y
    swap
    · refine .lost total (fun y out => ?_) fun r y out =>
        have ⟨es, l, path, value⟩ := path_of_out_tape out
        wins ⟨es, l, y, path, value⟩
      obtain ⟨_ | l, first, last⟩ := Process.out_bind.1 out
      · cases last
      · exact (path_of_out first).elim fun es path => wins ⟨es, l, y, path, last.symm⟩
    obtain ⟨es, l, y, path, value⟩ := wins
    obtain ⟨paid, shown⟩ := good es l y path value
    rw [Process.attempt, watch]
    by_cases hc : c.Final
    · rw [Control.tree_final hc] at path ⊢
      obtain ⟨-, rfl⟩ := path_done.1 path
      obtain ⟨_, -, -, store, -⟩ := id sim
      rw [ite_eq_left (sim.final.1 hc), shown _ store]
      exact (value ▸ .refl : (Process.ret (some y)).Chases ans (.ret (F (c.C, ⟨0, c.fp⟩))))
    rw [ite_eq_right (mt sim.final.2 hc), Process.bind_assoc']
    obtain _ | k := k
    · exact Control.tree_zero hc ▸ .gives_up
    split
    · next need =>
      rw [Control.tree_succ hc] at good ⊢
      refine sim.outlasts_next hd due need fun es r s' first sim' due' => ?_
      rw [ending, toProc_map, Process.bind_assoc']
      simp only [Process.ret_bind, Option.bind_map]
      refine ih sim' (due'.trans j.le_succ) (by omega) fun _ l y rest value => ?_
      exact (good _ _ y (path_bind.2 ⟨_, r, _, first, path_map.2 ⟨l, rest, rfl⟩, rfl⟩) value).imp_left
        (le_trans (by simp))
    · next long =>
      have idle (early : j < A) := ih (j := j + 1) sim (due.trans j.le_succ) (by omega) good
      rw [Control.tree_succ hc] at path
      obtain ⟨_, r, _, first, rest, -⟩ := path_bind.1 path
      obtain ⟨_, -, rfl⟩ := path_map.1 rest
      have need : s.need T ≤ A := (sim.need_le first).trans (le_trans (by simp) paid)
      exact idle (by omega)

theorem transit_congr (due : s.due ≤ j) (need : s.need T ≤ j) (room : j ≤ M) :
    transit h name T j s = transit h name T M s := by
  have same (a) : step T j a s = step T M a s := step_congr due need le_rfl room
  unfold transit
  cases s.pending T <;> simp only [transitAt, same]

/-- A round makes the configuration grow as a transition does. -/
theorem grown_watch {N s₀ s'} (room : s₀.peak + N * 128 ≤ M) (hΘ : ∀ o, Θ.inW o ≤ M ∧ Θ.outW o ≤ M) (early : j < N)
    (due : s.due ≤ j) (grown : Grown T M s₀ j s) (out : (watch h name read T j s).CanReturn ans (.inl s')) :
    s'.due ≤ j + 1 ∧ Grown T M s₀ (j + 1) s' := by
  classical
  unfold watch at out
  split at out
  · cases out
  obtain ⟨_, moved, ⟨⟩⟩ := Process.out_bind.1 out
  split at moved
  · next need =>
    obtain ⟨a, first, second, rfl⟩ := out_transit hΘ (transit_congr (M := M) due need (by omega) ▸ moved)
    exact ⟨(due_step due need).trans j.le_succ, grown.step early room first second⟩
  · cases moved
    exact ⟨due.trans j.le_succ, grown.peak.trans (by omega), grown.size.trans (by gcongr; omega)⟩

end

section
variable {Ω : Type} {name : ℕ → Ω} {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {Θ : Γ.ι → QSig Ω Empty}
  {h : ∀ i o, BitVec ((Θ i).inW o) → Process (S i) (BitVec ((Θ i).outW o))}
  {α : Γ.ι → Type} [∀ i, Enc (α i)] {read : ∀ i, Memory → α i}

theorem runs_watch {T : Table} {j : Γ.ι → ℕ} {s : Γ.ι → Config} (hT : Poly Γ fun _ => T) (hj : PolyU Γ j)
    (hs : Poly Γ s) (hh : Answered name Γ ans h) (shown : Poly Γ fun i => read i (s i).S) :
    Cryptography.Runs Γ ans fun i => watch (h i) name (read i) T (j i) (s i) := by
  classical
  have moves : Cryptography.Runs Γ ans fun i => transit (h i) name T (j i) (s i) :=
    runs_transit hT hj.toPoly hj.bd hs hh
  have next : Cryptography.Runs Γ ans fun i => if (s i).need T ≤ j i then transit (h i) name T (j i) (s i)
      else .ret (s i) :=
    .ite ((Config.need.poly hT hs).nat_le hj.toPoly) (moves.le Ctx.Le.refl.sub) (.ret hs.weakenSub)
  refine .ite (Config.Fin.poly hT hs) (.ret (shown.inr (α := fun _ => Config)).weakenSub) ?_
  exact (next.map (f := fun i s => (Sum.inl s : Config ⊕ α i))
    (Poly.inl (β := fun p : (Γ.ext _ _).ι => α p.1) .var)).le Ctx.Le.refl.sub

/-- Any program is pursued along the paths that end within `n` steps. The number `n` is bounded, not computed. -/
public theorem pursues_ending [∀ i, Nonempty (α i)] (P : Prog Ω Empty) (num : Ω → ℕ) [Tabled num P]
    (hd : ∀ o, name (num o) = o) {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} {W n : Γ.ι → ℕ}
    (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input) (hW : PBd Γ W) (hn : PBd Γ n)
    (hΘ : ∀ i o, (Θ i).inW o ≤ W i ∧ (Θ i).outW o ≤ W i) (hh : Answered name Γ ans h) (total : ∀ i q, ∃ a, ans i q a)
    (shown : Poly (Γ.ext (fun _ => Memory) ⊤) fun p => read p.1 p.2.1) {F : ∀ i, Store × Cost → Option (α i)}
    (good : ∀ i es l y, (P.tree (Θ i) 0 0 (.start (ps i) (input i)) (n i)).Path es l → F i l = some y →
      l.2.steps ≤ n i ∧ ∀ C : Memory, C.Is l.1 → read i C = y) :
    Pursues Γ ans fun i => ending (h i) (P.tree (Θ i) 0 0 (.start (ps i) (input i)) (n i)) (F i) := by
  have tabled : Poly Γ fun _ => table num P := Tabled.poly Γ
  let T := (table num P).1
  let s i : Config := .start (table num P).2 (ps i) (input i)
  let N i := n i + 64 * n i + 1
  let M i := (ps i).sum + N i * 128 + W i
  have hT : Poly Γ fun _ => T := tabled.fst
  have hs : Poly Γ s := Config.start.poly tabled.snd hps hi
  have hN : PBd Γ N := (hn.add ((PBd.const 64).mul hn)).add (.const 1)
  have hM : PBd Γ M := (le.add (hN.mul (.const _))).add hW
  have room i : (s i).peak + N i * 128 ≤ M i := le_add_right (Nat.add_le_add_right (peak_start ..) _)
  have rounds : Pursues Γ ans fun i => Process.attempt (watch (h i) name (read i) T) (N i) 0 (s i) :=
    .attempt (fun i j x => x.due ≤ j ∧ Grown T (M i) (s i) j x) hN hs (fun _ => ⟨le_rfl, .refl⟩)
      (fun i j x early inv _ => grown_watch (room i) (fun o => (hΘ i o).imp le_add_left le_add_left) early inv.1 inv.2)
      ((small_grown hT hM hN hs).mono fun _ _ ⟨j, hj, inv⟩ => ⟨j, hj, inv.2⟩)
      (runs_watch hT.weaken Poly.var.fst Poly.var.snd (hh.at Ctx.Le.refl.ext.ext .var fun _ => trivial)
        (shown.at Ctx.Le.refl.ext (by poly) fun _ => trivial))
  exact rounds.mono fun i => (sim_start (at_table num P) ..).outlasts (total i) hd le_rfl
    (Nat.lt_succ_self _) fun es l y path value => (good i es l y path value).imp_left (Nat.mul_le_mul_left 64)

end

/-- The runs that halt within `n` steps are executions of the party. -/
public theorem mean_le_ending {Ω α σ : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {S : Interface} {K : OracleLaw ar}
    {h : ∀ o, BitVec (ar.inLen o) → Process S (BitVec (ar.outLen o))} {H : ∀ q, σ → PMF (S.Answer q × σ)}
    {φ : Transcript ar → σ} (answers : ∀ x o q, (h o q).run H (φ x) = (K x o q).map fun a => (a, φ (⟨o, q, a⟩ :: x)))
    {P : Prog Ω Empty} {ps input} {n m : ℕ} {f : BitVec m → σ → ℝ≥0∞} {out : Store → α} {g : α → σ → ℝ≥0∞}
    (le : ∀ C s, f (C.result m) s ≤ g (out C) s) : K.mean P ps n input (fun r => f r.out (φ r.side)) ≤
      ∑' z, (ending (Θ := ar.qsig) h (P.tree ar.qsig 0 0 (.start ps input) n) fun l =>
        if l.2.steps ≤ n then some (out l.1) else none).run H (φ []) z * z.1.elim 0 (g · z.2) := by
  by_cases hP : P.Classical
  swap
  · exact (ite_eq_right hP).trans_le zero_le
  rw [ending, Process.run_bind, run_toProc answers, PMF.bind_map, PMF.tsum_bind_mul, OracleLaw.mean_eq_avg hP,
    avg_eq_timely fun r _ _ x => f r (φ x), worth_eq_lawOf (hP.tree n)]
  refine ENNReal.tsum_le_tsum fun ⟨o, x⟩ => mul_le_mul_right ?_ _
  obtain _ | l := o
  · exact zero_le
  simp only [Function.comp, Process.run_ret, PMF.tsum_pure_mul, Option.elim_some, Option.bind_some]
  split
  exacts [(le ..).trans_eq (by rw [ite_eq_left (by omega)]; rfl), zero_le]

/-! ## A coin alone -/

/-- The coin is drawn bit by bit. -/
noncomputable def flip : ∀ o, BitVec (coinQ.inW o) → Process silent (BitVec (coinQ.outW o))
  | none, _ => flipBits 64

/-- The law of what `n` bits hold after the run is that of the output of the program. -/
theorem call_ending {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {P : CoinProgram} {x : α} {n : ℕ} {K : PMF β}
    (hP : P.Classical) (shown : (treeOn coinQ P x n).All fun _ l => ∃ y : β, Says (l.1.result n) y)
    (law : ∀ good, chance P x good = K.prob {y | good y}) :
    (ending flip (treeOn coinQ P x n) fun l => Common.said (l.1.result n)).call (fun q : Empty => q.elim) =
      (K.map enc).map some := by
  classical
  let out (l : Store × Cost) : β := if h : ∃ y : β, Says (l.1.result n) y then h.choose else K.support_nonempty.some
  have spelt : (treeOn coinQ P x n).All fun _ l => Says (l.1.result n) (out l) :=
    shown.mono fun _ l h => by simpa only [out, h, dite_true] using h.choose_spec
  obtain ⟨_, l₀, -⟩ := spelt.exists_path
  have outputs : K = (lawOf fairCoin (treeOn coinQ P x n) []).map fun z => out (z.1.getD l₀) := by
    refine PMF.ext fun y => ?_
    have single : K y = .ofReal (chance P x (· = y)) := by simp [law, PMF.real, K.apply_ne_top]
    rw [single, ofReal_chance_eq hP spelt, worth_eq_lawOf (hP.tree n), PMF.map_apply]
    refine tsum_congr fun ⟨o, z⟩ => ?_
    cases o <;> simp [lawOf_none spelt.total (hP.tree n), eq_comm]
  have coins (e o q) : (flip o q).call (fun q : Empty => q.elim) = fairCoin e o q := by
    obtain _ | ⟨⟨⟩⟩ := o
    exact call_flipBits ..
  same_draws [ending, Process.call_bind, call_toProc (S := silent) (K := fairCoin) coins, outputs] with z
  obtain ⟨_, l, ended, path⟩ := exists_path_of_lawOf spelt.total (hP.tree n) hz
  have value : Common.said (l.1.result n) = some (enc (out l)) := Common.said_eq_some.2 (spelt.path path)
  simp [ended, value]

/-- More bits say the same. -/
public theorem says_result {γ : Type} [Enc γ] {C : Store} {j j' : ℕ} {y : γ} (wider : j ≤ j')
    (h : Says (C.result j) y) :
    Says (C.result j') y :=
  have ⟨short, shown⟩ := says_iff_shows.1 h
  shown.says (short.trans_le wider)

end QL.ProgramTable

namespace QL

open Crypto ProgramTable Cryptography Tape

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- Parties without queries that never give up are samplers. -/
private theorem Cryptography.Pursues.eff {t : ∀ i, Process silent (Option (β i))} {K : ∀ i, PMF (β i)}
    (h : Pursues Γ (S := fun _ => silent) (fun _ => ⊤) t)
    (law : ∀ i, (t i).call (fun q : Empty => q.elim) = (K i).map some) : Eff Γ exact K := by
  obtain ⟨w, runs, near⟩ := h.exists_runs fun i out => by
    simpa [law] using (Process.mem_support_call (K := fun q : Empty => q.elim)).2 (out.mono fun q : Empty => q.elim)
  refine (EffI.law (.of_runs runs)).congr fun i => PMF.ext fun y => ?_
  have same : ((w i).party.call fun q : Empty => q.elim).map some = (K i).map some :=
    (Process.call_bind ..).symm.trans ((PMF.eq_of_tv_le_zero ((near i).call fun q : Empty => q.elim)).trans (law i))
  rw [Process.law_eq_call, ← PMF.map_apply_of_injective _ (Option.some_injective _), same,
    PMF.map_apply_of_injective _ (Option.some_injective _)]

/-- A program with a coin whose time is polynomially bounded is run until it halts. -/
public theorem RandomizedTime.eff [∀ i, Enc.Injective (β i)] {x : ∀ i, α i} {P : CoinProgram} [Tabled (fun _ => 0) P]
    {T : Γ.ι → ℕ} {S : Γ.ι → ℝ} {ok : ∀ i, β i → Prop} {K : ∀ i, PMF (β i)}
    (h : ∀ i, RandomizedTime P (x i) (T i) (space := S i) (ok i))
      (law : ∀ i good, chance P (x i) good = (K i).prob {y | good y})
    (hx : Poly Γ x) (hT : PBd Γ T) :
    Eff Γ exact K := by
  classical
  have input : Poly Γ fun i => wordsOf (x i) := hx.wordsOf
  have hκ : PBd Γ fun i => (wordsOf (x i)).length := .length input
  obtain ⟨n, long⟩ : ∃ n : Γ.ι → ℕ, ∀ i, n i = 128 * (T i + (wordsOf (x i)).length) + 1 := ⟨_, fun _ => rfl⟩
  have hn : PBd Γ n := (((PBd.const 128).mul (hT.add hκ)).add (.const 1)).of_le fun i => (long i).le
  have timely (i) : (T i : ℝ) ≤ n i := by exact_mod_cast (by have := long i; omega : T i ≤ n i)
  have : Nonempty BinaryTree := ⟨.nil⟩
  have shown (i) := (h i).bitSize_le_time.all_tree (timely i) fun _ hy => long i ▸ Nat.lt_succ_of_le hy.2
  have pursued : Pursues Γ (S := fun _ => silent) (fun _ => ⊤) fun i =>
      ending flip (treeOn coinQ P (x i) (n i)) fun l => (Common.said (l.1.result (n i)) : Option BinaryTree) := by
    refine pursues_ending (name := fun _ => none) (read := fun _ => Memory.output) (W := fun _ => 64) P (fun _ => 0)
      (by rintro (_ | ⟨⟨⟩⟩); rfl) (input.list_length.cons .nil) (hκ.of_le fun _ => by simp) input (.const _) hn
      (by rintro _ (_ | ⟨⟨⟩⟩); simp [wordBits]) runs_coin (fun _ (q : Empty) => q.elim) (Memory.output.poly .var)
      fun i _ _ _ path value => ⟨?_, fun C store => C.output_eq (m := n i) ?_⟩
    · have := ((h i).halts (timely i)).path path
      omega
    · exact store.a ▸ store.m ▸ Common.said_eq_some.1 value
  have trees := pursued.eff fun i => call_ending (h i).1 ((shown i).mono fun _ _ ⟨y, hy⟩ => ⟨y, hy.2⟩) (law i)
  let read i (v : BinaryTree) : β i := if h : ∃ y : β i, enc y = v then h.choose else (K i).support_nonempty.some
  have back i y : read i (enc y) = y := by
    have written : ∃ y' : β i, enc y' = enc y := ⟨y, rfl⟩
    exact (dite_eq_left written).trans (Enc.Injective.inj written.choose_spec)
  refine ((trees.map (f := read) (Poly.var.of_enc ?_)).congr fun i => ?_)
  · rintro ⟨i, _, hv⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    exact (congrArg enc (back i y)).symm
  · rw [PMF.map_comp, show read i ∘ enc = id from funext (back i), PMF.map_id]

end QL
