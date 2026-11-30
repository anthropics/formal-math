/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Rounds.Marked
public import QL.Machine.Events.Frames
import QL.Host.Rounds.Trace
import QL.Machine.Events.Occurs
public import QL.Machine.Recorded.Louder
public import QL.Machine.Runs.Weight
public import Crypto.Spec.Respelling
public import Crypto.Machine.Sober
public import Mathlib.Data.List.SplitLengths

/-! # Rounds `j = 0, 1, 2, …` until one of them has a result

The program need not halt. With the probability that one of the first rounds has a result, it has halted when the time
for these rounds is over. -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto Crypto.Comp Crypto.Quantum ITree Tape
open Prog (Store awt)

/-! ## Values up to the moment at which a computation has failed -/

section Watched

variable {Ω Ξ ω α β : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {x c : ℝ≥0∞} {μ : ω}

/-- The paths on which `t` fails. -/
private def failing (t : Comp Θ (Option β)) : Set (Trace Θ) := {p | t.Path p none}

open Classical in
/-- The state holds a set of paths, of which the events so far are taken away; what follows the end of such a path is
worth `x`. -/
private noncomputable def watched (V : FnT (effSig Θ) ω) (x : ℝ≥0∞) : FnT (effSig Θ) (ω × Set (Trace Θ)) :=
  fun q f s => V q (fun a μ =>
    let L := {p | ⟨q.1, q.2, a⟩ :: p ∈ s.2}
    if [] ∈ L then x else f a (μ, L)) s.1

private theorem good_watched (hV : V.Good ⊤) : (watched V x).Good ⊤ := ⟨fun q f g c le s =>
  hV.le q _ _ c (fun a _ μ => by
    dsimp only [Pi.add_apply]
    split
    exacts [le_add_self, le a trivial _]) s.1⟩

private theorem failing_ask {e q} {k : _ → Comp Θ (Option β)} (a) :
    {p | ⟨e, q, a⟩ :: p ∈ failing (.ask e q k)} = failing (k a) :=
  Set.ext fun _ => ⟨fun path => by cases path with | ask _ path => exact path, .ask a⟩

private theorem eq_of_nil_mem {t : Comp Θ (Option β)} (h : [] ∈ failing t) : t = .done none := by
  cases h
  rfl

open Classical in
/-- A part `t` of the computation that is watched, and what follows it. -/
private theorem val_watched_le (hV : V.Good ⊤) {h : Option β → ω → ℝ≥0∞} (hx : ∀ μ, x ≤ h none μ) {t : Comp Θ α}
    {k : α → Comp Θ (Option β)} {f : α → ω × Set (Trace Θ) → ℝ≥0∞} (going : [] ∉ failing (t.bind k))
    (next : ∀ a μ, [] ∉ failing (k a) → f a (μ, failing (k a)) ≤ c + val V (k a) h μ) :
    val (watched V x) t f (μ, failing (t.bind k)) ≤ c + val V (t.bind k) h μ := by
  induction t generalizing μ with
  | done a => exact next a μ going
  | ask e q r ih =>
    refine hV.le ⟨e, q⟩ _ _ c (fun a _ μ => ?_) μ
    have rest : {p | ⟨e, q, a⟩ :: p ∈ failing ((ask e q r).bind k)} = failing ((r a).bind k) := failing_ask a
    refine (congrArg (fun L => if [] ∈ L then x else val _ (r a) f (μ, L)) rest).trans_le ?_
    by_cases failed : [] ∈ failing ((r a).bind k)
    · exact (ite_eq_left failed).trans_le ((hx μ).trans
        (le_add_left (congrArg (val V · h μ) (eq_of_nil_mem failed)).ge))
    · exact (ite_eq_right failed).trans_le (ih a failed)

/-- A mean of numbers at most one, from the worst case and the mean up to the moment of failure. -/
private theorem val_drawn_le_watched {ar : Arity Ω Empty} {K : OracleLaw ar} {t : Comp ar.qsig α} {B : ℝ≥0∞}
    {P : α → Prop} {f : α → Seen ar → ℝ≥0∞} {g₀ g₁} (one : ∀ a μ, f a μ ≤ 1) (all : t.All fun _ => P)
    (leaf : ∀ a μ L, P a → g₀ a ((), L) ≤ B → f a μ ≤ g₁ a (μ, L)) {μ L}
    (worstCase : val (watched (worst _) 0) t g₀ ((), L) ≤ B) :
    val (drawn K) t f μ ≤ val (watched (drawn K) 1) t g₁ (μ, L) := by
  induction t generalizing μ L with
  | done a => exact leaf a μ L all.result worstCase
  | ask e q r ih =>
    refine good_drawn.mono_apply ⟨e, q⟩ (fun a _ μ => ?_) μ
    have branch := (le_iSup _ a).trans worstCase
    dsimp only at branch ⊢
    split
    · exact averages_drawn.val_le_const fun _ a _ => one a
    · rw [ite_eq_right ‹_›] at branch
      exact ih a ((all.next a).mono fun _ _ => id) branch

end Watched

/-! ## Rounds with numbers -/

section Rounds

variable {Ω : Type} {ar : Arity Ω Empty} (g : ℕ → Comp ar.qsig (Option (List Bool)))

/-- After a round without result the next one follows. -/
@[expose] def orNext (j : ℕ) : Comp ar.qsig (ℕ ⊕ List Bool) := (g j).map fun o => o.elim (.inl (j + 1)) .inr

/-- The first result of the `n` rounds from `j` on. -/
private def firstOf : ℕ → ℕ → Comp ar.qsig (Option (List Bool))
  | 0, _ => .done none
  | n + 1, j => (g j).bind fun o => o.elim (firstOf n (j + 1)) fun l => .done (some l)

variable (ar) in
/-- The program `Q` makes the computations `g 0, g 1, …` until one of them has a result; `g j` takes `c j` steps. -/
structure Sweeps (Q : Prog Ω Empty) (ps : List ℕ) (l : List Word) (c : ℕ → ℕ)
    (g : ℕ → Comp ar.qsig (Option (List Bool))) : Prop where
  scope : ∀ j, (g j).Scoped 0
  short : Q.length + (ps.map Prog.wt).sum < c 0
  priced : ∀ {ω : Type} {V : FnT (effSig ar.qsig) ω} {τ B : ℝ≥0∞} {F : List Bool → ω → ℝ≥0∞} {μ}, V.Good ⊤ →
    (∀ n, Sys.T ⟨orNext g, ⊤, c⟩ V (τ * 11) F n 0 μ ≤ B) → Priced Q ps l ⊤ V τ F μ B 0

variable {g} {c : ℕ → ℕ}

private theorem T_watched_le {ω : Type} {V : FnT (effSig ar.qsig) ω} (hV : V.Good ⊤) {x τ : ℝ≥0∞}
    {h : Option (List Bool) → ω → ℝ≥0∞} (hx : ∀ μ, x ≤ h none μ) (m : ℕ) {n j : ℕ} {μ : ω}
    (going : [] ∉ failing (firstOf g n j)) :
    Sys.T ⟨orNext g, ⊤, c⟩ (watched V x) τ (fun o s => h (some o) s.1) m j (μ, failing (firstOf g n j)) ≤
      τ * (∑ i ∈ Finset.range n, c (j + i) : ℕ) + val V (firstOf g n j) h μ := by
  induction m generalizing n j μ with
  | zero => exact zero_le
  | succ m ih =>
    obtain _ | n := n
    · exact (going (.done _)).elim
    refine (iInf_le _ trivial).trans ?_
    rw [Finset.sum_range_succ', Nat.cast_add, mul_add, add_comm (τ * _) (τ * _), add_assoc]
    refine add_le_add_right ((congrFun (val_map ..) _).trans_le (val_watched_le hV hx going ?_)) _
    rintro (_ | o) μ going
    · simpa only [add_assoc, add_comm 1, Option.elim, Sum.elim_inl] using ih going
    · exact le_add_self

private theorem T_le_val_firstOf {ω : Type} {V : FnT (effSig ar.qsig) ω} (hV : V.Good ⊤) {F : List Bool → ω → ℝ≥0∞}
    (n j : ℕ) (μ : ω) :
    Sys.T ⟨orNext g, ⊤, c⟩ V 0 F n j μ ≤ val V (firstOf g n j) (fun o μ => o.elim 0 (F · μ)) μ := by
  induction n generalizing j μ with
  | zero => exact zero_le
  | succ n ih =>
    refine (iInf_le _ trivial).trans ?_
    rw [zero_mul, zero_add, firstOf, val_bind]
    refine (congrFun (val_map ..) _).trans_le (val_mono hV ?_ _)
    rintro _ (_ | o) - μ
    exacts [ih .., le_rfl]

variable {Q : Prog Empty Empty} {ps : List ℕ} {l : List Word} {g : ℕ → Comp noOracle (Option (List Bool))}

/-- The number `r j` bounds the value of the rounds from `j` on, if a result `o` is worth `bad o` and none is worth
`z`. -/
private theorem val_firstOf_le (scope : ∀ j, (g j).Scoped 0) {bad : List Bool → ℝ≥0∞} {r : ℕ → ℝ≥0∞} {z} {n j : ℕ}
    (round : ∀ i < n, worth emptyLaw (g (j + i)) (fun o _ => o.elim (r (j + i + 1)) bad) [] (Ket.zero 0) ≤ r (j + i))
    (last : z ≤ r (j + n)) {μ} (hμ : μ.2.1 = 0) :
    val (drawn emptyLaw) (firstOf g n j) (fun o _ => o.elim z bad) μ ≤ r j := by
  have fresh j (f : Option (List Bool) → ℝ≥0∞) {μ : Seen .empty} (hμ : μ.2.1 = 0) :
      val (drawn emptyLaw) (g j) (fun o _ => f o) μ = worth emptyLaw (g j) (fun o _ => f o) [] (Ket.zero 0) := by
    obtain ⟨x, _, ψ⟩ := μ
    obtain rfl := transcript_empty x
    cases hμ
    exact (congrArg (worth emptyLaw · (fun o _ => f o) [] ψ) (fresh_zero _)).symm.trans (worth_fresh (scope j))
  induction n generalizing j μ with
  | zero => exact last
  | succ n ih =>
    rw [firstOf, val_bind]
    refine (averages_drawn.level.val_le (c := 0) (w := 0) (g := fun o _ =>
      o.elim (r (j + 1)) bad) (hμ ▸ scope j) ?_).trans
      ((zero_add _).trans_le ((fresh j _ hμ).trans_le (round 0 n.succ_pos)))
    rintro _ (_ | o) - μ hμ
    · exact le_add_left (ih (fun i hi => by simpa only [add_assoc, add_comm 1] using round (i + 1) (by omega))
        (by simpa only [add_assoc, add_comm 1] using last) hμ)
    · exact le_add_self

open Classical in
/-- When the time for the rounds up to `J` is over, the program has halted with a good output, except with the
probability `r 0`, where `r j` bounds the probability that the rounds `j, …, J` have a bad result or none. -/
theorem Sweeps.one_le (h : Sweeps .empty Q ps l c g) {m J T : ℕ} {good : BitVec m → Prop} {r : ℕ → ℝ≥0∞}
    {bad : List Bool → ℝ≥0∞} (sound : ∀ o r, bad o < 1 → Agrees o r → good r)
    (round : ∀ j ≤ J, worth emptyLaw (g j) (fun o _ => o.elim (r (j + 1)) bad) [] (Ket.zero 0) ≤ r j)
    (last : 1 ≤ r (J + 1)) (time : 12 * ∑ j ∈ Finset.range (J + 1), c j ≤ T) :
    1 ≤ .ofReal (outputWeight Q ps T l good) + r 0 := by
  have errors := val_firstOf_le h.scope (j := 0) (n := J + 1)
    (fun j hj => by simpa only [zero_add] using round j (Nat.le_of_lt_succ hj)) (by simpa only [zero_add] using last)
    (μ := Seen.start .empty 0) rfl
  refine le_trans ?_ (add_le_add_right errors _)
  by_cases going : [] ∈ failing (firstOf g (J + 1) 0)
  · rw [eq_of_nil_mem going]
    exact le_add_self
  have steps := h.priced (τ := 1) (μ := ((), _)) (good_watched good_worst) fun n =>
    T_watched_le (x := 0) (h := fun _ _ => 0) good_worst (fun _ => le_rfl) n going
  have mean := h.priced (τ := 0) (μ := (Seen.start .empty 0, _)) (good_watched (good_drawn (K := emptyLaw))) fun n =>
    T_watched_le (x := 1) (h := fun o _ => o.elim 1 bad) good_drawn (fun _ => le_rfl) n going
  have nothing : val (worst _) (firstOf g (J + 1) 0) (fun _ _ => 0) () = 0 :=
    le_zero_iff.1 (val_worst_le fun _ _ _ => le_rfl)
  simp only [zero_add, zero_mul, one_mul, nothing, add_zero] at steps mean
  have all := all_ptree (Θ := noOracle) (w := 0) (.root Q 0 id 0 (.start ps l)) T
  let won (e : Option Store × Cost) : Prop :=
    ∃ D ∈ e.1, Q.length + (ps.map Prog.wt).sum + e.2.steps ≤ T ∧ good (D.result m)
  refine le_trans ?_ (add_le_add_right ((val_drawn_le_watched (f := fun e _ => if won e then 0 else 1)
    (fun _ _ => by split <;> simp) all ?_ (steps T)).trans (mean T)) _)
  · rw [← emptyLaw_avg_ite, avg_eq_val_cutRun fun r _ _ _ => if good r then 1 else 0, ← averages_drawn.val_add]
    refine (val_drawn_one all.total).ge.trans (val_mono good_drawn ?_ _)
    rintro _ ⟨e, κ⟩ - ⟨x, ψ⟩
    obtain rfl := transcript_empty x
    by_cases wins : won (e, κ)
    · obtain ⟨D, rfl, timely, isGood⟩ := wins
      simp [timely, isGood]
    · exact (ite_eq_right wins).ge.trans le_add_self
  rintro ⟨e, κ⟩ μ L unfinished paid
  have few : κ.steps ≤ 11 * ∑ j ∈ Finset.range (J + 1), c j := by
    exact_mod_cast ((one_mul _).ge.trans (le_self_add.trans le_pay)).trans paid
  have first : c 0 ≤ ∑ j ∈ Finset.range (J + 1), c j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
  have short := h.short
  obtain _ | D := e
  · exact absurd (unfinished rfl) (by dsimp only; omega)
  refine le_trans (le_iInf₂ fun o shows => ?_) (le_add_self.trans (le_pay (l := (some D, κ))))
  obtain isBad | fine := le_or_gt 1 (bad o)
  · exact le_trans (by split <;> simp) isBad
  · exact (ite_eq_left ⟨D, rfl, by dsimp only; omega, sound o _ fine fun _ => shows.getLsbD_eq⟩).trans_le zero_le

open Classical in
/-- At no time has the program halted, with any kind of output, with a probability above `B`, if for every `n` a number
`r 0 ≤ B` bounds the probability that one of the first `n` rounds has a result. -/
theorem Sweeps.halts_le (h : Sweeps .empty Q ps l c g) {B : ℝ≥0∞} (rounds : ∀ n, ∃ r : ℕ → ℝ≥0∞, r 0 ≤ B ∧
      ∀ j < n, worth emptyLaw (g j) (fun o _ => o.elim (r (j + 1)) 1) [] (Ket.zero 0) ≤ r j)
    {m : ℕ} (T : ℕ) (good : BitVec m → Prop) : .ofReal (outputWeight Q ps T l good) ≤ B := by
  have mean := h.priced (τ := 0) (F := fun _ _ => 1) (μ := Seen.start .empty 0) (B := B)
    (good_drawn (K := emptyLaw)) fun n => by
      obtain ⟨r, first, round⟩ := rounds n
      rw [zero_mul]
      exact (T_le_val_firstOf good_drawn ..).trans ((val_firstOf_le h.scope (j := 0) (bad := 1)
        (fun j hj => by simpa only [zero_add] using round j hj) zero_le rfl).trans first)
  rw [← emptyLaw_avg_ite, avg_eq_val_cutRun fun r _ _ _ => if good r then 1 else 0]
  refine le_trans (val_mono good_drawn ?_ _) (mean T)
  rintro _ ⟨_ | D, κ⟩ - μ
  · exact zero_le
  · exact le_trans (le_iInf₂ fun _ _ => by dsimp only [Option.elim]; split_ifs <;> simp)
      (le_add_self.trans (le_pay (l := (some D, κ))))

variable [DecidableEq Ω] {P : Prog (Adjoin Ω) Empty} {g : ℕ → Comp (Rec ar) (Option (List Bool))}

omit [DecidableEq Ω] in
private theorem mute_orNext (j) : mute (orNext g j) = orNext (fun j => mute (g j)) j := mute_map _

omit [DecidableEq Ω] in
/-- The calls of the recorder are left out. -/
theorem Sweeps.silence (h : Sweeps (recording ar) P ps l c g) : Sweeps ar (silence P) ps l c fun j => mute (g j) :=
  ⟨fun j => scoped_mute (h.scope j), length_silence ▸ h.short, fun hV bound =>
    (h.priced (good_deaf hV) fun n => by simpa only [T_mute, mute_orNext] using bound n).silence hV⟩

/-- A program whose rounds show the body of a loop executes the loop. -/
theorem Sweeps.executes [Withheld none P] {α : Type} {B : ℕ → Behavior (Sight ar) (ℕ ⊕ α)} {fair} {m : ℕ}
    {spells : BitVec m → α → Prop} (h : Sweeps (recording ar) P ps l c g) (hB : ∀ j, (B j).Absorbs)
    (shown : ∀ j, Exhibits fair 0 (g j).Path fun l o =>
      o.elim ((B j).loose l (some (.inl (j + 1)))) fun o =>
        ∃ a, (B j).loose l (some (.inr a)) ∧ ∀ r, Agrees o r → spells r a) :
    Executes ar fair ps l (QL.silence P) (Behavior.Rounds B 0) spells := by
  classical
  refine executes_of_turns (turn := orNext g) (R := Eq) (s := 0) (M := ⊤) (fun j => scopedFrom_map.2 (h.scope j)) hB
    ?_ rfl ?_
  · rintro j _ rfl
    refine (Exhibits.map ((shown j).mono ?_)).anti fun _ _ => path_map.1
    rintro l (_ | o) shown
    exacts [⟨_, shown, .inl rfl⟩, shown.elim fun _ ⟨run, out⟩ => ⟨_, run, .inr out⟩]
  · exact h.priced good_logging T_logging

end Rounds

/-! ## A round that is the run of a program -/

section Run

open scoped ComplexOrder

variable {Ω α : Type} {ar : Arity Ω Empty} {p : Trace (Rec ar)}

private theorem posSemidef_bankAfter {K : QBank} (h : K.qs.PosSemidef) : (bankAfter K p).qs.PosSemidef := by
  induction p generalizing K with
  | nil => exact h
  | cons e p ih =>
    refine ih ?_
    obtain ⟨e, q, a⟩ := e
    cases e
    case gate => rw [bankStep, QBank.applyGate]; split; exacts [h.mul_mul_conjTranspose_same _, h]
    case measure =>
      by_cases lt : (q : ℕ) < K.W
      · rw [bankStep, dite_eq_left lt, measured_eq_conj]
        exact h.mul_mul_conjTranspose_same _
      · rwa [bankStep, dite_eq_right lt]
    case alloc => rw [bankStep, QBank.extend, extend_eq_conj]; exact h.mul_mul_conjTranspose_same _
    case free =>
      rw [bankStep, QBank.free, traceTo_eq_sum_conj]
      exact Matrix.posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _
    all_goals exact h

/-- The bank with the state multiplied by `c`. -/
private noncomputable def scaled (c : ℂ) (K : QBank) : QBank := ⟨K.W, c • K.qs⟩

private theorem bankAfter_scaled (c : ℂ) (K : QBank) : bankAfter (scaled c K) p = scaled c (bankAfter K p) := by
  induction p generalizing K with
  | nil => rfl
  | cons e p ih =>
    refine .trans (congrArg (bankAfter · p) ?_) (ih _)
    obtain ⟨W, σ⟩ := K
    obtain ⟨e, q, a⟩ := e
    cases e
    case gate =>
      rw [scaled, bankStep, bankStep, QBank.applyGate, QBank.applyGate]
      cases qubits .. <;> simp [scaled, QState.conj]
    case measure =>
      by_cases lt : (q : ℕ) < W
      · rw [scaled, bankStep, bankStep, dite_eq_left lt, dite_eq_left lt, scaled]
        simp [measured_eq_conj]
      · rw [scaled, bankStep, bankStep, dite_eq_right lt, dite_eq_right lt, scaled]
    case alloc => exact congrArg (QBank.mk _) (show (c • σ).extend q = c • σ.extend q by simp [extend_eq_conj])
    case free =>
      exact congrArg (QBank.mk _) (show (c • σ).traceTo (W - q) = c • σ.traceTo (W - q) by
        simp [traceTo_eq_sum_conj, Finset.smul_sum])
    all_goals rfl

/-- A live path that starts on no qubit has positive weight. -/
private theorem Live.trace_ne_zero {fair} (h : Live fair 0 p) : (bankAfter ⟨0, .basis 0⟩ p).qs.trace ≠ 0 := by
  have multiple (σ : QState 0) : σ = σ 0 0 • QState.basis 0 := by
    ext x y
    simp [QState.basis, Subsingleton.elim x 0, Subsingleton.elim y 0]
  have start : (QState.basis 0 : QState 0).PosSemidef := by
    rw [← one_smul ℂ (QState.basis 0), ← Matrix.one_apply_eq (0 : BitVec 0), ← multiple]
    exact .one
  refine fun zero => h.possible fun σ => ?_
  have none := (posSemidef_bankAfter (K := ⟨0, .basis 0⟩) start).trace_eq_zero_iff.1 zero
  rw [show (⟨0, σ⟩ : QBank) = scaled (σ 0 0) ⟨0, .basis 0⟩ from congrArg _ (multiple σ), bankAfter_scaled, scaled,
    none, smul_zero]

/-- If `B` looks at the events only, the computation of a program that executes `B` shows it among any runs. -/
theorem exhibits_of_executes {A : Prog Empty Empty} {ps input} {N m : ℕ} {B : Behavior (Sight .empty) α}
    {spells : BitVec m → α → Prop} (h : Executes .empty ⊤ ps input A B spells)
    (blind : ∀ l l' o, l.map (·.1) = l'.map (·.1) → B l o → B l' o) :
    Exhibits ⊤ 0 ((louder A).output (Rec .empty) ps 0 N input m).Path fun l r =>
      ∃ a, B.loose l (some a) ∧ spells r a := by
  obtain ⟨P, ⟨rfl, own⟩, h⟩ := h
  intro T _ p r path live
  obtain ⟨l, last, a, seen, idle, shown, out⟩ := h nofun _ _
    (occurs_empty_iff.2 ⟨N, p, output_louder_silence own.withheld ▸ path, rfl, live.trace_ne_zero⟩)
  have events : (annotate T (eventsOf 0 p)).map (·.1) = l.map (·.1) ++ last.map (·.1) := by
    rw [← List.map_append, ← seen, map_fst_annotate, map_fst_annotate]
  obtain ⟨l', last', split, first, rest⟩ := List.map_eq_append_iff.1 events
  refine ⟨a, ⟨l', last', split, fun e he => ?_, blind _ _ _ first.symm shown⟩, out⟩
  obtain ⟨e', mem, same⟩ := exists_of_map_eq rest he
  exact same ▸ idle e' mem

end Run

end QL.Machine
