/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Uniform
public import QL.Close.Format.Reading
public import QL.Machine.Runs.Priced
import Crypto.Comp.Refines
import Crypto.Words.Memory
import QL.Text.Party.Laws
public import QL.Machine.Table.Tabled

/-! # Programs of the trusted machine with names, as parties

`toProc h t` carries out the computation `t` of a program and answers its calls by `h`. The interpreter plays it in
polynomial time (`runs_played`), and the trusted means are means under its law (`mean_eq_toProc`). -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree Cryptography Machine
open scoped ENNReal

section
variable {Ω α β : Type} {Θ : QSig Ω Empty} {S : Interface}

/-- The party that carries out a computation, the calls being answered by `h`; `none`: the computation breaks off. -/
@[expose] def toProc (h : ∀ o, BitVec (Θ.inW o) → Process S (BitVec (Θ.outW o))) : Comp Θ α → Process S (Option α)
  | .done a => .ret (some a)
  | .ask (.call o) q k => (h o q).bind fun r => toProc h (k r)
  | .ask .. => .ret none

variable {h : ∀ o, BitVec (Θ.inW o) → Process S (BitVec (Θ.outW o))}

theorem exists_fair_toProc {ans : AllowedAnswers S} (hh : ∀ o q, ∃ n, (h o q).Fair ans n) (t : Comp Θ α) :
    ∃ n, (toProc h t).Fair ans n := by
  induction t with
  | done => exact ⟨0, .ret⟩
  | ask e q k ih =>
    cases e <;> try exact ⟨0, .ret⟩
    obtain ⟨_, first⟩ := hh _ q
    choose n rest using ih
    exact ⟨_, first.bind fun a _ => (rest a).mono (Finset.le_sup (f := n) (Finset.mem_univ a))⟩

theorem fair_toProc {ans : AllowedAnswers S} {c n : ℕ} (hh : ∀ o q, (h o q).Fair ans c) {t : Comp Θ α}
    (few : t.CallsWithin (fun _ => 1) n) : (toProc h t).Fair ans (c * n) := by
  induction t generalizing n with
  | done => exact .ret
  | ask e q k ih =>
    cases e <;> try exact .ret
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 few.1
    exact ((hh _ q).bind fun a _ => ih a (few.2 a)).mono (Nat.add_comm ..).le

theorem toProc_map (f : α → β) (t : Comp Θ α) : toProc h (t.map f) = (toProc h t).bind fun o => .ret (o.map f) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [toProc, ih]

variable (h) in
/-- The answer to the call of `o` with the query at `v`, as `step` takes it. -/
@[expose] def answer (o : Ω) (C : Memory) (v : ℕ) : Process S (ℕ × List Crypto.Word) :=
  (h o (readBits C.word v _)).bind fun r => .ret (words (Θ.inW o), toWords r)

variable {name : ℕ → Ω} {T : Table} {M : ℕ} {s : Config}

variable (h name T M s) in
/-- The transition, given the call that is pending. -/
@[expose] def transitAt : Option (ℕ × ℕ) → Process S Config
  | none => .ret (step T M (0, []) s)
  | some p => (answer h (name p.1) s.S p.2).bind fun a => .ret (step T M a s)

variable (h name T M s) in
/-- One transition of the interpreter; `name` finds the name from its number. -/
@[expose] def transit : Process S Config := transitAt h name T M s (s.pending T)

private theorem toProc_inext (k : Config → Comp Θ α) : toProc h ((inext Θ (fun j => some (name j)) T M s).bind k) =
    (transit h name T M s).bind fun s => toProc h (k s) := by
  unfold inext transit
  cases s.pending T <;> simp [transitAt, answer, toProc]

theorem transit_fin (hs : s.Fin T) : transit h name T M s = .ret s := by
  simp [transit, transitAt, Config.pending, hs.1, step_fin hs]

variable (h name T M) in
open Classical in
/-- `n` transitions, `see` being carried out before each of them and at the end; `none`: the program has not halted. -/
@[expose] noncomputable def rounds (see : Config → Process S Unit) (m n : ℕ) (s : Config) :
    Process S (Option (BitVec m)) :=
  (Process.iter (fun _ s => (see s).bind fun _ => transit h name T M s) s n).bind fun s =>
    (see s).bind fun _ => .ret (if s.Fin T then some (s.out T m) else none)

theorem toProc_itree (m n : ℕ) : toProc h ((itree Θ (fun j => some (name j)) T M n s).map (·.out T m)) =
    rounds h name T M (fun _ => .ret ()) m n s := by
  unfold itree rounds
  induction n generalizing s with
  | zero => by_cases hs : s.Fin T <;> simp [treeBy, hs, toProc, Process.iter]
  | succ n ih =>
    rw [Process.iter_succ', Process.bind_assoc', ← funext @ih]
    by_cases hs : s.Fin T
    · cases n <;> simp [transit_fin hs, treeBy, hs]
    · rw [treeBy, ite_eq_right hs, map_bind, toProc_inext, Process.ret_bind]

theorem out_transit {ans : AllowedAnswers S} {s'} (hΘ : ∀ o, Θ.inW o ≤ M ∧ Θ.outW o ≤ M)
    (o : (transit h name T M s).CanReturn ans s') : ∃ a, a.1 ≤ M ∧ a.2.length ≤ M ∧ s' = step T M a s := by
  unfold transit at o
  rcases hp : s.pending T with _ | p <;> rw [hp] at o
  · exact ⟨(0, []), M.zero_le, M.zero_le, o⟩
  · obtain ⟨_, o', rfl⟩ := Process.out_bind.1 o
    obtain ⟨r, -, rfl⟩ := Process.out_bind.1 o'
    exact ⟨_, (words_le _).trans (hΘ _).1, (length_toWords r).trans_le ((words_le _).trans (hΘ _).2), rfl⟩

end

section
variable {Ω : Type} {name : ℕ → Ω} {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {Θ : Γ.ι → QSig Ω Empty}
  {h : ∀ i o, BitVec ((Θ i).inW o) → Process (S i) (BitVec ((Θ i).outW o))}

variable (Γ ans h name) in
/-- The calls are answered in polynomial time, given the number of the name, the store and the place of the query. -/
abbrev Answered : Prop := Cryptography.Runs (Γ.ext (fun _ => ℕ × Memory × ℕ) fun _ _ => True) (fun p => ans p.1)
  fun p => answer (h p.1) (name p.2.1.1) p.2.1.2.1 p.2.1.2.2

theorem runs_transit {T : Γ.ι → Table} {M : Γ.ι → ℕ} {s : Γ.ι → Config} (hT : Poly Γ T) (hM : Poly Γ M)
    (hM' : PBd Γ M) (hs : Poly Γ s) (hh : Answered name Γ ans h) :
    Cryptography.Runs Γ ans fun i => transit (h i) name (T i) (M i) (s i) := by
  have call (Q) : Cryptography.Runs (Γ.ext (fun _ => ℕ × ℕ) Q) (fun p => ans p.1)
      fun p => transitAt (h p.1) name (T p.1) (M p.1) (s p.1) (some p.2.1) := by
    have query : Poly (Γ.ext (fun _ => ℕ × ℕ) Q) fun p => (p.2.1.1, (s p.1).S, p.2.1.2) := by poly
    have next : Poly ((Γ.ext (fun _ => ℕ × ℕ) Q).ext (fun _ => ℕ × List Crypto.Word) fun _ _ => True)
        fun p => step (T p.1.1) (M p.1.1) p.2.1 (s p.1.1) := by poly
    exact (hh.at Ctx.Le.refl.ext query fun _ => trivial).bind (fun _ _ _ => trivial) (.ret next) fun _ _ _ => rfl
  exact .optionSplit (F := fun i => transitAt (h i) name (T i) (M i) (s i)) (by poly) (.ret (by poly)) (call _)

variable {T : Γ.ι → Table} {k m n W : Γ.ι → ℕ} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word}

/-- The text `k` of the table is run; `W` bounds the widths of the calls. -/
theorem runs_rounds {see : ∀ i, Config → Process (S i) Unit} (hT : Poly Γ T) (hk : Poly Γ k) (hps : Poly Γ ps)
    (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input) (hm : PolyU Γ m) (hn : PolyU Γ n) (hW : PolyU Γ W)
    (hΘ : ∀ i o, (Θ i).inW o ≤ W i ∧ (Θ i).outW o ≤ W i) (hh : Answered name Γ ans h)
    (seen : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : Δ.ι → Config}, Poly Δ x →
      Cryptography.Runs Δ (fun p => ans (φ p)) fun p => see (φ p) (x p)) :
    Cryptography.Runs Γ ans fun i => rounds (h i) name (T i) ((ps i).sum + n i * 128 + W i) (see i) (m i) (n i)
      (.start (k i) (ps i) (input i)) := by
  classical
  have hM : Poly Γ fun i => (ps i).sum + n i * 128 + W i := by poly
  let M i := (ps i).sum + n i * 128 + W i
  let s i := Config.start (k i) (ps i) (input i)
  have hM' : PBd Γ M := by poly
  have hs : Poly Γ s := Config.start.poly hk hps hi
  have after {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x} {β : Δ.ι → Type} [∀ p, Enc (β p)] {t : ∀ p, Process (S (φ p)) (β p)}
      (hx : Poly Δ x) (ht : Cryptography.Runs Δ (fun p => ans (φ p)) t) :
      Cryptography.Runs Δ (fun p => ans (φ p)) fun p => (see (φ p) (x p)).bind fun _ => t p :=
    (seen hx).bind (fun _ _ _ => trivial) (ht.le Ctx.Le.refl.ext) fun _ _ _ => rfl
  have loop : Cryptography.Runs Γ ans fun i =>
      Process.iter (fun _ x => (see i x).bind fun _ => transit (h i) name (T i) (M i) x) (s i) (n i) := by
    refine .iter (fun i => Grown (T i) (M i) (s i)) hn hs (fun _ => .refl) (fun i j x hj hx y o => ?_)
      (small_grown hT hM' hn.bd hs) (after Poly.var.snd (by poly [runs_transit]))
    obtain ⟨_, -, o⟩ := Process.out_bind.1 o
    obtain ⟨a, h₁, h₂, rfl⟩ := out_transit (fun o => (hΘ i o).imp le_add_left le_add_left) o
    exact hx.step hj (le_add_right (Nat.add_le_add_right (peak_start ..) _)) h₁ h₂
  have read : Poly (Γ.ext (fun _ => Config) fun _ _ => True) fun p =>
      if p.2.1.Fin (T p.1) then some (p.2.1.out (T p.1) (m p.1)) else none := by poly
  exact loop.bind (fun _ _ _ => trivial) (after .var (.ret read)) fun _ _ _ => rfl

variable (name) in
/-- What the interpreter plays of the text `k` of the table in `n` transitions; `W` bounds the widths of the calls. -/
@[expose]
noncomputable def played (Θ : QSig Ω Empty) (T : Table) (k : ℕ) (ps : List ℕ) (input : List Crypto.Word)
    (W n m : ℕ) : Comp Θ (BitVec m) :=
  (itree Θ (fun j => some (name j)) T (ps.sum + n * 128 + W) n (.start k ps input)).map (·.out T m)

/-- It is the program, if that halts within `n` steps. -/
theorem DescribesAt.played_eq {ar : Arity Ω Empty} [DecidableEq Ω] {num : Ω → ℕ} {T k} {P : Prog Ω Empty}
    (h : DescribesAt T num P k) (hd : ∀ o, name (num o) = o) {ps input} {W n m : ℕ}
    (halts : HaltsWith ar P ps n input) :
    played name ar.qsig T k ps input W n m = P.output ar.qsig ps 0 n input m :=
  (h.tree_result (fun o => congrArg some (hd o)) halts.1
    ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => by omega) m).symm

/-- The interpreter as a party: `h` answers the calls. -/
theorem runs_played (hT : Poly Γ T) (hk : Poly Γ k) (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum)
    (hi : Poly Γ input) (hm : PolyU Γ m) (hn : PolyU Γ n) (hW : PolyU Γ W)
    (hΘ : ∀ i o, (Θ i).inW o ≤ W i ∧ (Θ i).outW o ≤ W i) (hh : Answered name Γ ans h) :
    Cryptography.Runs Γ ans fun i => toProc (h i) (played name (Θ i) (T i) (k i) (ps i) (input i) (W i) (n i) (m i)) :=
  (runs_rounds hT hk hps le hi hm hn hW hΘ hh fun _ => .ret (.const ())).congr fun _ => (toProc_itree ..).symm

end

/-! ## The law -/

section
variable {Ω α σ : Type} {ar : Arity Ω Empty} {S : Interface} {K : OracleLaw ar}
  {h : ∀ o, BitVec (ar.inLen o) → Process S (BitVec (ar.outLen o))} {H : ∀ q, σ → PMF (S.Answer q × σ)}
  {φ : Transcript ar → σ} (answers : ∀ x o q, (h o q).run H (φ x) = (K x o q).map fun a => (a, φ (⟨o, q, a⟩ :: x)))
include answers

/-- Let `h` answer the calls against a challenger `H` with the laws `K`, the state of `H` being a function `φ` of the
exchanges. Then the party of a computation has the law of the computation. -/
theorem run_toProc (t : Comp ar.qsig α) (x) :
    (toProc (Θ := ar.qsig) h t).run H (φ x) = (Tape.lawOf K t x).map fun z => (z.1, φ z.2) := by
  induction t generalizing x with
  | done => simp only [toProc, Tape.lawOf, Process.run_ret, PMF.pure_map]
  | ask e q k ih =>
    cases e
    case call o => simp only [toProc, Tape.lawOf, Process.run_bind, answers, PMF.bind_map, PMF.map_bind, ← ih]; rfl
    all_goals simp only [toProc, Tape.lawOf, Process.run_ret, PMF.pure_map]

/-- The means over the runs of a program are means over the executions of its party. -/
theorem mean_eq_toProc [DecidableEq Ω] {P : Prog Ω Empty} {ps input} {n m : ℕ}
    (halts : HaltsWith ar P ps n input) (g : BitVec m → σ → ℝ≥0∞) :
    K.mean P ps n input (fun r => g r.out (φ r.side)) =
      ∑' z, (toProc (Θ := ar.qsig) h (P.output ar.qsig ps 0 n input m)).run H (φ []) z * z.1.elim 0 (g · z.2) := by
  rw [run_toProc answers, PMF.tsum_map_mul, Tape.mean_output halts.1 halts.timely fun r x => g r (φ x),
    Tape.worth_eq_lawOf (Prog.Classical.output halts.1 ..)]

omit answers in
/-- A refinement is worth at least as much. -/
private theorem mean_le_of_refines {t s : Comp ar.qsig α} (h : Comp.Refines Eq t s) (f : α → Transcript ar → ℝ≥0∞) (x) :
    ∑' z, Tape.lawOf K t x z * z.1.elim 0 (f · z.2) ≤ ∑' z, Tape.lawOf K s x z * z.1.elim 0 (f · z.2) := by
  induction t generalizing s x with
  | done a => obtain ⟨_, p, rfl⟩ := h _ _ (.done a); cases p; rfl
  | ask e q k ih =>
    obtain dead | ⟨l, rfl, next⟩ := h.of_ask
    · refine (ENNReal.tsum_eq_zero.2 ?_).trans_le zero_le
      rintro ⟨_ | a, y⟩
      exacts [mul_zero _, mul_eq_zero_of_left (by_contra fun ne => (Tape.path_of_lawOf ne).elim (dead · a)) _]
    · cases e <;> simp only [Tape.lawOf, PMF.tsum_bind_mul, le_refl]
      exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a (next a) _) _

/-- For any program, the interpreter plays at least the runs that halt in time. -/
theorem mean_le_played [DecidableEq Ω] {name : ℕ → Ω} {num : Ω → ℕ} (hd : ∀ o, name (num o) = o) {P : Prog Ω Empty}
    {ps input} {W n m : ℕ} (g : BitVec m → σ → ℝ≥0∞) : K.mean P ps n input (fun r => g r.out (φ r.side)) ≤
      ∑' z, (toProc (Θ := ar.qsig) h (played name ar.qsig (table num P).1 (table num P).2 ps input W n m)).run H
        (φ []) z * z.1.elim 0 (g · z.2) := by
  by_cases hP : P.Classical
  swap
  · exact (ite_eq_right hP).trans_le zero_le
  -- The paths of at most `n` steps.
  let brief : Comp ar.qsig (BitVec m) := (P.tree ar.qsig 0 0 (.start ps input) n).bind fun l =>
    if l.2.steps ≤ n then .done (l.1.result m) else Comp.abort
  have plays : Comp.Refines Eq brief (played name ar.qsig (table num P).1 (table num P).2 ps input W n m) := by
    intro es _ p
    obtain ⟨l, run, few, rfl⟩ := Comp.path_guard.1 p
    obtain ⟨s, followed, store, fin⟩ := (sim_start (at_table num P) ps input).path (M := ps.sum + n * 128 + W)
      (dec := fun j => some (name j)) (fun o => congrArg some (hd o)) (Nat.zero_le _) (hP.tree n) run (by omega)
    exact ⟨_, path_map.2 ⟨s, followed, rfl⟩, by simp only [Config.out, fin, ite_true, Store.result, store.a, store.m]⟩
  rw [run_toProc answers, PMF.tsum_map_mul, OracleLaw.mean_eq_avg hP, Tape.avg_eq_timely fun r _ _ x => g r (φ x)]
  refine le_trans ?_ (mean_le_of_refines plays (fun r x => g r (φ x)) [])
  have classical : brief.Classical := (hP.tree n).bind fun _ => by split <;> trivial
  rw [← Tape.worth_eq_lawOf classical (fun r x => g r (φ x)) [] (Quantum.Ket.zero 0), Tape.worth, Tape.worth,
    Tape.val_bind]
  refine Tape.val_mono Tape.good_drawn (fun _ l _ _ => ?_) _
  split
  · rw [ite_eq_left (by omega)]; rfl
  · exact zero_le

omit answers in
/-- The law against a stateless oracle. -/
theorem call_toProc {O : ∀ q, PMF (S.Answer q)} (answers : ∀ x o q, (h o q).call O = K x o q) (t : Comp ar.qsig α) :
    (toProc (Θ := ar.qsig) h t).call O = (Tape.lawOf K t []).map (·.1) := by
  rw [Process.call_eq_run, run_toProc (φ := fun _ => ()) fun x o q => by rw [Process.run_const, answers], PMF.map_comp]
  rfl

end

/-! ## A coin and one oracle -/

section
variable {S : Interface} {α β σ : Type} (H : ∀ q, σ → PMF (S.Answer q × σ)) (s : σ)

/-- A uniform word of `n` bits is drawn bit by bit. -/
@[expose] noncomputable def flipBits (n : ℕ) : Process S (BitVec n) :=
  ((unary n).mapM fun _ => Process.lift fair).bind fun l => .ret (Common.word n l)

private theorem run_mapM_lift (μ : α → PMF β) (l : List α) :
    (l.mapM fun a => Process.lift (μ a)).run H s = (l.mapM μ).map (·, s) := by
  induction l with
  | nil => exact (PMF.pure_map (·, s) []).symm
  | cons a l ih =>
    have step : (a :: l).mapM μ = (μ a).bind fun b => (l.mapM μ).map (b :: ·) := List.mapM_cons ..
    simp [step, List.mapM_cons, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]; rfl

theorem map_ofFnLE (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → Bool)).map BitVec.ofFnLE = PMF.uniformOfFintype (BitVec n) :=
  PMF.map_uniform_of_bijective (bitsEquiv n).symm.bijective

theorem word_ofFn {n : ℕ} (y : Fin n → Bool) : Common.word n (.ofFn y) = .ofFnLE y :=
  congrArg BitVec.ofFnLE (funext fun i => by simp)

theorem run_flipBits (n : ℕ) : (flipBits n).run H s = (PMF.uniformOfFintype (BitVec n)).map (·, s) := by
  rw [flipBits, Process.run_bind, run_mapM_lift, unary, ← List.ofFn_const, PMF.mapM_ofFn, fair, PMF.pi_uniform,
    ← map_ofFnLE]
  same_draws [Process.run_ret, word_ofFn]

theorem call_flipBits (K : ∀ q, PMF (S.Answer q)) (n : ℕ) : (flipBits n).call K = PMF.uniformOfFintype (BitVec n) := by
  rw [Process.call_eq_run, run_flipBits, PMF.map_comp]
  exact PMF.map_id _

theorem fair_flipBits {ans : AllowedAnswers S} {n : ℕ} : (flipBits n).Fair ans n := by
  have bits : ((unary n).mapM fun _ => (Process.lift fair : Process S Bool)).Fair ans _ :=
    .mapM (m := 1) fun _ _ => .coin fun _ => .ret
  simpa [flipBits, unary] using bits.bind (m := 0) fun _ _ => .ret

open Process in
private theorem tape_bits (n : ℕ) (k : List Bool → Process S β) (r : List Bool) :
    (((List.replicate n ()).mapM fun _ => Process.lift fair).bind k).tape r =
      (k (List.ofFn fun i : Fin n => r.getD i false)).tape (r.drop n) := by
  induction n generalizing k r with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons, Process.bind_eq, Process.pure_eq, bind_assoc', ret_bind, lift,
      draw_bind, tape_bool]
    refine (ih ..).trans ?_
    cases r <;> simp [List.ofFn_succ]

theorem tape_flipBits {n : ℕ} (k : BitVec n → Process S β) (r : List Bool) :
    ((flipBits n).bind k).tape r = (k (Common.word n r)).tape (r.drop n) := by
  have same : Common.word n (List.ofFn fun i : Fin n => r.getD i false) = Common.word n r :=
    congrArg BitVec.ofFnLE (funext fun i => by simp)
  rw [flipBits, Process.bind_assoc', unary, tape_bits, Process.ret_bind, same]

end

/-- The answer of the coin, as `step` takes it. -/
theorem runs_coin {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} :
    Cryptography.Runs Γ ans fun _ => (flipBits 64).bind fun w => .ret (words 0, toWords w) := by
  have word : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => (words 0, toWords (Common.word 64 p.2.1)) := by
    poly [word]
  refine ((Cryptography.Runs.mapM (f := fun _ _ => .lift fair) (.const (unary 64)) .fair).bind
    (k' := fun _ l => .ret (words 0, toWords (Common.word 64 l))) (fun _ _ _ => trivial) (.ret word)
    fun _ _ _ => rfl).congr fun _ => ?_
  simp [flipBits]

/-- An oracle that answers `W` bits by `W` bits. -/
abbrev wordSig (W : ℕ) : Interface := functionInterface (BitVec W) (BitVec W)

/-- The coin is drawn, `f` answers the queries. -/
@[expose] noncomputable def withCoin {S : Interface} {W : ℕ} (f : BitVec W → Process S (BitVec W)) :
    ∀ o, BitVec ((askSig W).inW o) → Process S (BitVec ((askSig W).outW o))
  | none, _ => flipBits 64
  | some none, q => f q

theorem exists_fair_withCoin {S : Interface} {α : Type} {W : ℕ} {ans : AllowedAnswers S}
    {f : BitVec W → Process S (BitVec W)} (hf : ∀ q, ∃ n, (f q).Fair ans n) (t : Comp (askSig W) α) :
    ∃ n, (toProc (withCoin f) t).Fair ans n := by
  refine exists_fair_toProc ?_ t
  rintro (_ | _ | ⟨⟨⟩⟩) q
  exacts [⟨_, fair_flipBits⟩, hf q]

/-- The coin has the number `0`, the oracle the number `1`. -/
abbrev askName (k : ℕ) : Names := if k = 0 then none else some none

@[inherit_doc askName] abbrev askNumber (o : Names) : ℕ := o.elim 0 fun _ => 1

theorem askName_askNumber : ∀ o, askName (askNumber o) = o
  | none | some none => rfl

/-- Queries and answers have at most `W + 64` bits. -/
theorem askSig_le (W : ℕ) : ∀ o, (askSig W).inW o ≤ W + 64 ∧ (askSig W).outW o ≤ W + 64
  | none => ⟨Nat.zero_le _, Nat.le_add_left ..⟩
  | some none => ⟨Nat.le_add_right .., Nat.le_add_right ..⟩

/-- What the interpreter plays of a program with coin and oracle. -/
@[expose] noncomputable def askPlayed (P : Prog Names Empty) (ps : List ℕ) (input : List Crypto.Word) (W n m : ℕ) :
    Comp (askSig W) (BitVec m) :=
  played askName (askSig W) (table askNumber P).1 (table askNumber P).2 ps input (W + 64) n m

theorem askPlayed_eq {P : Prog Names Empty} {ps input} {W n : ℕ} (halts : HaltsWith (oracleAndCoin W) P ps n input)
    (m : ℕ) :
    askPlayed P ps input W n m = P.output (askSig W) ps 0 n input m :=
  (at_table _ P).played_eq askName_askNumber halts

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {W m n : Γ.ι → ℕ}
  {f : ∀ i, BitVec (W i) → Process (S i) (BitVec (W i))}

theorem answered_withCoin (hW : PolyU Γ W)
    (hf : Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Answered (Θ := fun i => askSig (W i)) askName Γ ans fun i => withCoin (f i) := by
  let Δ := Γ.ext (fun _ => ℕ × Memory × ℕ) fun _ _ => True
  have query :
      Cryptography.Runs Δ (fun p => ans p.1) fun p => answer (withCoin (f p.1)) (some none) p.2.1.2.1 p.2.1.2.2 :=
    (hf.at Ctx.Le.refl.ext (poly_readBits Poly.var.snd.fst Poly.var.snd.snd hW.weaken) fun _ => trivial).bind
      (fun _ _ _ => trivial) (.ret (hW.toPoly.weaken.weaken.words.mk (.toWords hW.weaken⁺ .var))) fun _ _ _ => rfl
  refine (Cryptography.Runs.ite (t := fun _ => (flipBits 64).bind fun w => .ret (words 0, toWords w))
    (t' := fun p : Δ.ι => answer (withCoin (f p.1)) (some none) p.2.1.2.1 p.2.1.2.2)
    Poly.var.fst.nat_eq_zero runs_coin query.weakenSub).congr fun p => ?_
  dsimp only [askName]
  split <;> rfl

theorem runs_withCoin (P : Prog Names Empty) [Tabled askNumber P] {ps : Γ.ι → List ℕ}
    {input : Γ.ι → List Crypto.Word} (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input)
    (hW : PolyU Γ W) (hm : PolyU Γ m) (hn : PolyU Γ n)
    (hf : Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Cryptography.Runs Γ ans fun i => toProc (withCoin (f i)) (askPlayed P (ps i) (input i) (W i) (n i) (m i)) := by
  have tabled : Poly Γ fun _ => table askNumber P := Tabled.poly Γ
  exact runs_played tabled.fst tabled.snd hps le hi hm hn (hW.un_add (.un_const 64))
    (fun _ => askSig_le _) (answered_withCoin hW hf)

end

/-- `n` transitions of a program with coin and oracle; the output has `m` bits; `none`: it has not halted. -/
@[expose] noncomputable def oracleProc (P : Prog Names Empty) (ps : List ℕ) (input : List Crypto.Word) (W n m : ℕ) :
    Process (wordSig W) (Option (BitVec m)) :=
  toProc (withCoin (Process.query (S := wordSig W))) (askPlayed P ps input W n m)

theorem effI_oracleProc (P : Prog Names Empty) [Tabled askNumber P] {Γ : Ctx} {ex : Γ.ι → Bool} {ps : Γ.ι → List ℕ}
    {input : Γ.ι → List Crypto.Word} {W m n : Γ.ι → ℕ} {ans : ∀ i, AllowedAnswers (wordSig (W i))} (hps : Poly Γ ps)
    (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input) (hW : PolyU Γ W) (hm : PolyU Γ m) (hn : PolyU Γ n) :
    EffI Γ ex ans fun i => oracleProc P (ps i) (input i) (W i) (n i) (m i) :=
  .of_runs (runs_withCoin P hps le hi hW hm hn (.query Poly.var
    (.of_le (by poly) fun _ a _ => leafCount_bitVec a)))

section
variable {P : Prog Names Empty} {ps : List ℕ} {input : List Crypto.Word} {W n m : ℕ}

/-- The exchanges with the oracle, the latest first. -/
abbrev Log (W : ℕ) : Type := List (BitVec W × BitVec W)

variable {S : Interface} {σ : Type} {κ : AnswerLaw W} {f : BitVec W → Process S (BitVec W)}
  {H : ∀ q, σ → PMF (S.Answer q × σ)} {φ : Log W → σ} (answers : ∀ (x : Transcript (oracleAndCoin W)) q,
    (f q).run H (φ x.base.log) = (κ x q).map fun a => (a, φ ((q, a) :: x.base.log)))

include answers in
theorem run_withCoin (x : Transcript (oracleAndCoin W)) : ∀ o q, (withCoin f o q).run H (φ x.base.log) =
    (κ.law x o q).map fun a => (a, φ (Transcript.base (⟨o, q, a⟩ :: x :)).log)
  | none, _ => run_flipBits ..
  | some none, q => answers x q

include answers in
/-- For any program, the interpreter plays at least the runs that halt in time. -/
theorem kernel_mean_le (g : BitVec m → σ → ℝ≥0∞) : κ.law.mean P ps n input (fun r => g r.out (φ r.side.base.log)) ≤
    ∑' z, (toProc (withCoin f) (askPlayed P ps input W n m)).run H (φ []) z * z.1.elim 0 (g · z.2) :=
  mean_le_played (φ := fun x : Transcript (oracleAndCoin W) => φ x.base.log) (run_withCoin answers)
    askName_askNumber g

theorem mean_le_call_toProc {K : ∀ q : S.Query, PMF (S.Answer q)} (g : BitVec m → ℝ≥0∞) :
    (AnswerLaw.law fun (_ : Transcript (oracleAndCoin W)) q => (f q).call K).mean P ps n input (fun r => g r.out) ≤
      ∑' o, (toProc (withCoin f) (askPlayed P ps input W n m)).call K o * o.elim 0 g := by
  rw [Process.call_eq_run, PMF.tsum_map_mul]
  exact kernel_mean_le (φ := fun _ => ()) (fun _ q => Process.run_const () (fun _ => K) (f q)) fun r _ => g r

variable (halts : HaltsWith (oracleAndCoin W) P ps n input)

include halts answers in
/-- The party `f` answers the queries against `H` as the oracle `κ` does. -/
theorem kernel_mean_eq (g : BitVec m → σ → ℝ≥0∞) : κ.law.mean P ps n input (fun r => g r.out (φ r.side.base.log)) =
    ∑' z, (toProc (withCoin f) (P.output (askSig W) ps 0 n input m)).run H (φ []) z * z.1.elim 0 (g · z.2) :=
  mean_eq_toProc (φ := fun x : Transcript (oracleAndCoin W) => φ x.base.log) (run_withCoin answers) halts g

include halts in
/-- The law with a stateless oracle. -/
theorem mean_eq_call_toProc {K : ∀ q : S.Query, PMF (S.Answer q)} (g : BitVec m → ℝ≥0∞) :
    (AnswerLaw.law fun (_ : Transcript (oracleAndCoin W)) q => (f q).call K).mean P ps n input (fun r => g r.out) =
      ∑' o, (toProc (withCoin f) (P.output (askSig W) ps 0 n input m)).call K o * o.elim 0 g := by
  rw [Process.call_eq_run, PMF.tsum_map_mul]
  exact kernel_mean_eq (φ := fun _ => ()) (fun _ q => Process.run_const () (fun _ => K) (f q)) halts fun r _ => g r

/-- The challenger that answers by `K` and keeps the log. -/
@[expose]
noncomputable def logger (K : Log W → BitVec W → PMF (BitVec W)) (q : BitVec W) (l : Log W) : PMF (BitVec W × Log W) :=
  (K l q).map fun a => (a, (q, a) :: l)

end

/-! ## Reading the output -/

theorem _root_.PMF.eq_one_of_one_le_tsum {α : Type} {ν : PMF α} {g : α → ℝ≥0∞} (h : 1 ≤ ∑' a, ν a * g a)
    (le : ∀ a, g a ≤ 1) {a} (ha : a ∈ ν.support) : g a = 1 := by
  by_contra ne
  have lt : ν a * g a < ν a * 1 := ENNReal.mul_lt_mul_right ha (ν.apply_ne_top a) ((le a).lt_of_ne ne)
  have le' (b) : ν b * g b ≤ ν b := mul_le_of_le_one_right' (le b)
  have fin : ∑' b, ν b * g b ≠ ⊤ := ne_top_of_le_ne_top ν.tsum_coe_ne_top (ENNReal.tsum_le_tsum le')
  exact (ENNReal.tsum_lt_tsum fin le' (mul_one (ν a) ▸ lt)).not_ge (ν.tsum_coe.trans_le h)

/-- What is sure of the result and the state holds of all that are possible. -/
theorem _root_.PMF.exists_of_one_le_tsum {α σ : Type} {ν : PMF (Option α × σ)} {E : α → Option α × σ → Prop}
    {_ : ∀ a z, Decidable (E a z)} (h : 1 ≤ ∑' z, ν z * z.1.elim 0 fun a => if E a z then 1 else 0) {z}
    (hz : z ∈ ν.support) : ∃ a ∈ z.1, E a z := by
  have one := PMF.eq_one_of_one_le_tsum h (by rintro ⟨_ | _, _⟩ <;> simp [ite_le_one]) hz
  obtain ⟨_ | _, _⟩ := z <;> simp_all

open Classical in
theorem map_said {γ : Type} [Enc γ] [Enc.Injective γ] {m : ℕ} (ν : PMF (Option (BitVec m)))
    (y : γ) : ν.map (·.bind Common.said) (some y) = ∑' o, ν o * o.elim 0 fun r => if Says r y then 1 else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun o => ?_
  cases o <;> simp [eq_comm (a := some y), Common.said_eq_some]

theorem poly_said {Γ : Ctx} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Dec (γ i)]
    {m : Γ.ι → ℕ} {r : ∀ i, BitVec (m i)} (hd : PolyDec Γ γ) (hm : PolyU Γ m)
    (hr : Poly Γ r) : Poly Γ fun i => (Common.said (r i) : Option (γ i)) := by poly [Poly.reading, Common.said]

end QL.ProgramTable
