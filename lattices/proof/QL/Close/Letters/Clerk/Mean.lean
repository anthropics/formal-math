/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Spent
public import QL.Close.Letters.Clerk.Asked
import QL.Machine.Runs.Markov
import QL.Machine.Runs.Terminating
import QL.Machine.Runs.Oracles
import QL.Machine.Recorded.Both
import QL.Data.Basic.Prefix
import QL.Machine.Compose.Deferred

/-! # A Las Vegas program on letters whose queries are answered by a text: the expected total number of steps -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto ITree Prog Alg Tape

variable {Ω ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {S S' : Interface} {host : Host S S' ω}
  {h : ∀ o, BitVec (ar.inLen o) → ℕ → Alg S (Option (BitVec (ar.outLen o) × ℕ))} {m N : ℕ}
  {E : Fn S'} {E₀ : FnT (callSig ar.qsig) ω} {x τ : ℝ≥0∞}

/-- The steps that an answer has taken, and `g` at the answer and the memory of the host. -/
private noncomputable def takenAt {α : Type} (left : ℕ) (g : α → ω → ℝ≥0∞) (o : Option (Option (α × ℕ) × ω)) : ℝ≥0∞ :=
  o.elim (left + 1) fun r => r.1.elim (left + 1) fun a => a.2 + g a.1 r.2

/-- A step of the program is worth `τ`, which pays for the price of the oracle and for `x` if the step is a call. -/
private theorem wp_hosted_carriedOn_le (hE : E.Good ⊤)
    (answers : ∀ o q left g μ, ((h o q left).hosted host μ).wp E 0 (takenAt left g) ≤ x + E₀ ⟨o, q⟩ g μ)
    (step : 1 ≤ τ) (call : ∀ o, callCost ar o + x ≤ τ * ar.qsig.callSteps (.inl o)) {fuel left : ℕ}
    {c : Control (Adjoin Ω) Empty Unit} (sober : Sober c) {d} (hushed : Silenced c d) (enough : left < fuel)
    (le : left ≤ N) (μ : ω) :
    ((carriedOn h m fuel left c).hosted host μ).wp E 0 (fun o => spent 1 N 0 (o.bind Prod.fst)) ≤ (N - left : ℕ) +
      runValue (byCalls E₀) τ (fun _ _ => 0) ⊤ 0 fuel d μ := by
  induction fuel generalizing left c d μ with
  | zero => omega
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [carriedOn_final final]
      exact le_add_right (le_of_eq ((add_zero _).trans (one_mul _)))
    have paid {k : ℕ} {y : ℝ≥0∞} (le' : k ≤ left) : (N - (left - k) : ℕ) + y = (N - left : ℕ) + (k + y) := by
      rw [show N - (left - k) = N - left + k by omega, Nat.cast_add, add_assoc]
    have stop {k : ℕ} (lt : left < k) : (1 : ℝ≥0∞) * (N + 1) ≤ (N - left : ℕ) + k := by
      exact_mod_cast (by omega)
    have pos := Control.steps_next (Θ := ar.qsig) (base := 0) (mt hushed.final.1 final)
    rw [runValue_succ (mt hushed.final.1 final), iInf_pos le_top, iSup_pos watched_idle, iInf_pos allowed_idle,
      ENNReal.add_iInf]
    refine le_iInf fun n => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun bound => ?_
    have quiet {c' d' k v} (next : Sober c') (later : Silenced c' d') (one : 1 ≤ k) (short : k ≤ n) :
        ((if left < k then .pure none else (note v).bind fun _ => carriedOn h m fuel (left - k) c' : Alg S _).hosted
          host μ).wp E 0 (fun o => spent 1 N 0 (o.bind Prod.fst)) ≤ (N - left : ℕ) + (τ * n +
            runValue (byCalls E₀) τ (fun _ _ => 0) ⊤ 0 fuel d' μ) := by
      have cost : (k : ℝ≥0∞) ≤ τ * n := (one_mul _).ge.trans (by gcongr)
      split
      · exact (stop ‹_›).trans (add_le_add_right (le_add_right cost) _)
      · exact (ih next later (by omega) (by omega) μ).trans ((paid (by omega)).trans_le (by gcongr))
    obtain ⟨r, _, e, next, tied, silent⟩ | ⟨y, k, _, e, next, tied, silent⟩ | ⟨o, q, k, d', e, next, tied, silent⟩ :=
      sober.both (ar := ar) hushed <;> rw [silent] at bound pos ⊢
    · rw [carriedOn_silent sober final e]
      exact quiet next tied (pos.path (.done _)).1 (bound.path (.done _))
    · rw [carriedOn_record sober final e next]
      exact quiet (next _) tied le_rfl (bound.path (.done _))
    have cost : callCost ar o + x ≤ τ * n :=
      (call o).trans (mul_le_mul_right (Nat.cast_le.2 (bound.path (.ask (0 : BitVec (ar.outLen o)) (.done _)))) τ)
    have one : 0 < callCost ar o := ar.askCost_pos (.inl o)
    rw [carriedOn_call sober final e next]
    split
    · exact (stop ‹_›).trans (add_le_add_right (le_add_right (le_self_add.trans cost)) _)
    rw [andThen, Alg.hosted, andThen, wp_bind]
    let later (a) := runValue (byCalls E₀) τ (fun _ _ => 0) ⊤ 0 fuel (d' a)
    have failed : (1 : ℝ≥0∞) * (N + 1) ≤ (N - (left - callCost ar o) : ℕ) + ((left - callCost ar o : ℕ) + 1) := by
      exact_mod_cast (by omega)
    calc _ ≤ (N - (left - callCost ar o) : ℕ) +
          ((h o q (left - callCost ar o)).hosted host μ).wp E 0 (takenAt (left - callCost ar o) later) := by
          refine wp_le_add hE ?_
          rintro (_ | ⟨_ | ⟨a, j⟩, μ'⟩) -
          iterate 2 exact failed
          dsimp only [Option.elim]
          split
          · refine le_trans ?_ (add_le_add_right le_self_add _)
            change (1 : ℝ≥0∞) * (N + 1) ≤ _
            exact_mod_cast (by omega)
          refine (ih (next a) (tied a) (by omega) (by omega) μ').trans ?_
          rw [takenAt, Option.elim, Option.elim, ← add_assoc]
          exact add_le_add_left (mod_cast (by omega)) _
      _ ≤ (N - left : ℕ) + (callCost ar o + (x + E₀ ⟨o, q⟩ later μ)) :=
          (add_le_add_right (answers ..) _).trans_eq (paid (by omega))
      _ ≤ _ := add_le_add_right ((add_assoc ..).ge.trans (add_le_add_left cost _)) _

end QL.Machine

namespace QL.Common.Letter

open Crypto ITree Alg Tape Machine
open Crypto.Comp hiding val val_done

variable {I α β : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] {L L' : OracleClass I O} {u : I → ℕ}
  {ok : I → Prop}

/-! ## The value of a run with a tray -/

/-- The next bit of the message `l` is handed out. -/
@[expose] noncomputable def hand (g : BitVec (64 * 1) → Tray → ℝ≥0∞) (sent l : List Bool) : ℝ≥0∞ :=
  g (wordOf l.head?) (l.casesOn ([], none) fun _ l => (sent, some l))

variable (L' u) in
/-- What a call is worth; a message that answers bits outside `fine` is worth `∞`. -/
@[expose] noncomputable def trayFn (fine : List Bool → Prop) : FnT (callSig ar.qsig) Tray
  | ⟨none, _⟩, g, tray => ∑' a, PMF.uniformOfFintype Word a * g a tray
  | ⟨some none, q⟩, g, (sent, rest) => (bit q).elim
      (rest.elim (⨅ _ : fine sent, ⨆ ρ ∈ messages L' u sent, ∑' l, ρ l * hand g sent l) (hand g sent))
      fun b => g (fetch (64 * 1)) (sent ++ [b], none)

private theorem hand_le {f g : BitVec (64 * 1) → Tray → ℝ≥0∞} {c} (le : ∀ a tray, f a tray ≤ c + g a tray) (sent l) :
    hand f sent l ≤ c + hand g sent l := le ..

theorem good_trayFn {fine} : (trayFn L' u fine).Good ⊤ := .of_apply (by
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q⟩ f g c le ⟨sent, rest⟩
  · exact PMF.tsum_mul_le_add fun a _ => le a trivial _
  replace le a := le a trivial
  simp only [trayFn]
  cases bit q
  swap
  · exact le ..
  cases rest
  swap
  · exact hand_le le ..
  simp only [Option.elim, ENNReal.add_iInf]
  exact iInf_mono fun _ => iSup₂_le fun ρ mem => (PMF.tsum_mul_le_add fun l _ => hand_le le ..).trans
    (add_le_add_right (le_biSup (fun ρ : PMF _ => ∑' l, ρ l * hand g sent l) mem) c))

theorem defers_trayFn {fine} (ne : ∀ s, (messages L' u s).Nonempty) : Defers 1 (trayFn L' u fine) := by
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q⟩ c f ⟨sent, rest⟩
  · simp only [trayFn, PMF.tsum_mul_add, PMF.tsum_mul_const, le_refl]
  simp only [trayFn]
  cases bit q
  swap
  · exact le_rfl
  cases rest
  swap
  · exact le_rfl
  have := (ne sent).to_subtype
  refine le_iInf fun known => (add_le_add_right (iInf_le _ known) _).trans ?_
  simp only [iSup_subtype', ENNReal.add_iSup, hand, PMF.tsum_mul_add, PMF.tsum_mul_const, le_refl]

/-- A tree of calls has a finite value, whatever the tray holds. -/
private theorem exists_bound {t : Comp ar.qsig β} (ht : t.Classical) (total : t.Total) {f : β → ℝ≥0∞}
    (finite : ∀ b, f b ≠ ⊤) : ∃ c ≠ ⊤, ∀ tray, val (byCalls (trayFn L' u ⊤)) t (fun b _ => f b) tray ≤ c := by
  induction t, ht, total using Classical.total_induction with
  | done b => exact ⟨_, finite b, fun _ => le_rfl⟩
  | call o q k _ _ ih =>
    choose c bounded le using ih
    have each (a tray) := (le a tray).trans (Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ a))
    refine ⟨∑ a, c a, ENNReal.sum_ne_top.2 fun a _ => bounded a, fun ⟨sent, rest⟩ => ?_⟩
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · exact PMF.tsum_mul_le fun a _ => each a _
    simp only [Tape.val, byCalls, trayFn]
    cases bit q
    swap
    · exact each ..
    cases rest
    swap
    · exact each ..
    exact iInf_le_of_le trivial (iSup₂_le fun _ _ => PMF.tsum_mul_le fun _ _ => each ..)

variable [∀ x, Enc.Injective (O x)]

/-! ## The value is attained by oracles that speak -/

section Attained

variable {f : β → ℝ≥0∞}

variable (L' u f) in
/-- The value of the tree with the tray. -/
noncomputable abbrev trayVal (t : Comp ar.qsig β) : Tray → ℝ≥0∞ :=
  val (byCalls (trayFn L' u ⊤)) t fun b _ => f b

variable (L' u f) in
/-- After the exchanges `x` the oracle that speaks by `ν` attains the value up to `δ`: between two messages, and, on
average over the rest of the message, while one is fetched. -/
private structure Near (ν : Transcript ar → PMF (List Bool)) (t : Comp ar.qsig β) (x : Transcript ar) (δ : ℝ≥0∞) :
    Prop where
  between : (pending x.base.log).2 = [] → trayVal L' u f t ((pending x.base.log).1, none) ≤
    val (logged (speaking ν).law) t (fun b _ => f b) x + δ
  within : (pending x.base.log).2 ≠ [] →
    ∑' l, ν (opened x) ((pending x.base.log).2 ++ l) * trayVal L' u f t ((pending x.base.log).1, some l) ≤
      (ν (opened x)).toOuterMeasure {l | (pending x.base.log).2 <+: l} *
        (val (logged (speaking ν).law) t (fun b _ => f b) x + δ)

private theorem tsum_append_le (ρ : PMF (List Bool)) (p : List Bool) :
    ∑' l, ρ (p ++ l) ≤ ρ.toOuterMeasure {l | p <+: l} := by
  rw [PMF.toOuterMeasure_apply]
  refine le_trans (le_of_eq (tsum_congr fun l => ?_))
    (ENNReal.tsum_comp_le_tsum_of_injective (List.append_right_injective p) _)
  exact (Set.indicator_of_mem (s := {l | p <+: l}) (List.prefix_append p l) ρ).symm

private theorem tsum_comm_mul {ι κ : Type} (a : ι → ℝ≥0∞) (b : κ → ℝ≥0∞) (g : ι → κ → ℝ≥0∞) :
    ∑' i, a i * ∑' j, b j * g i j = ∑' j, b j * ∑' i, a i * g i j := by
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (a _)]
  exact ENNReal.tsum_comm

omit [∀ x, Enc.Injective (O x)] in
/-- A bit is fetched. -/
private theorem handed_le {ν δ} {x : Transcript ar} {q : BitVec (64 * 1)} (fetches : bit q = none)
    {k : _ → Comp ar.qsig β} (near : ∀ a, Near L' u f ν (k a) (⟨some none, q, a⟩ :: x) δ) :
    ∑' l, ν (opened x) ((pending x.base.log).2 ++ l) * hand (fun a => trayVal L' u f (k a)) (pending x.base.log).1 l ≤
      (ν (opened x)).toOuterMeasure {l | (pending x.base.log).2 <+: l} *
        (val (logged (speaking ν).law) (.ask (.call (some none)) q k) (fun b _ => f b) x + δ) := by
  have mean : val (logged (speaking ν).law) (.ask (.call (some none)) q k) (fun b _ => f b) x =
      ∑' c, next (ν (opened x)) (pending x.base.log).2 c *
        val (logged (speaking ν).law) (k (wordOf c)) (fun b _ => f b) (⟨some none, q, wordOf c⟩ :: x) := by
    change ∑' a, speaking ν x q a * _ = _
    rw [speaking, fetches, Option.elim, PMF.tsum_map_mul]
  rw [mean, ← (next (ν (opened x)) (pending x.base.log).2).tsum_mul_const δ, ← PMF.tsum_mul_add,
    ← ENNReal.tsum_mul_left, tsum_bits, tsum_option]
  simp only [← mul_assoc, mul_next, prefix_and_none, prefix_and_some, Set.ofPred_eq_eq_singleton,
    PMF.toOuterMeasure_apply_singleton, List.append_nil]
  refine add_le_add (mul_le_mul_right ?_ _) (ENNReal.tsum_le_tsum fun b => ?_)
  · simpa only [hand, desk_fetch fetches, Option.elim, List.head?_nil] using
      (near (wordOf none)).between (by rw [desk_fetch fetches]; rfl)
  · simpa only [hand, desk_fetch fetches, opened_fetch fetches, Option.elim, List.append_assoc, List.singleton_append,
      List.head?_cons] using (near (wordOf (some b))).within (by rw [desk_fetch fetches]; simp)

omit [∀ x, Enc.Injective (O x)] in
/-- One call, if the law of a message that begins now is nearly the worst one. -/
private theorem Near.call {ν δ ε o q} {x : Transcript ar} {k : _ → Comp ar.qsig β}
    (near : ∀ a, Near L' u f ν (k a) (⟨o, q, a⟩ :: x) δ)
    (worst : ∀ (e : o = some none), ⨆ ρ ∈ messages L' u (pending x.base.log).1,
      ∑' l, ρ l * hand (fun a => trayVal L' u f (k (e ▸ a))) (pending x.base.log).1 l ≤
        ∑' l, ν x l * hand (fun a => trayVal L' u f (k (e ▸ a))) (pending x.base.log).1 l + ε) :
    Near L' u f ν (.ask (.call o) q k) x (δ + ε) := by
  obtain _ | _ | ⟨⟨⟩⟩ := o
  · have mean : val (logged (speaking ν).law) (.ask (.call none) q k) (fun b _ => f b) x + (δ + ε) =
        ε + ∑' a, PMF.uniformOfFintype Word a *
          (val (logged (speaking ν).law) (k a) (fun b _ => f b) (⟨none, q, a⟩ :: x) + δ) := by
      rw [PMF.tsum_mul_add, PMF.tsum_mul_const, add_comm ε, add_assoc]
      rfl
    refine ⟨fun fresh => mean ▸ PMF.tsum_mul_le_add fun a _ => le_add_left ((near a).between fresh), fun going => ?_⟩
    rw [mean, mul_add, ← ENNReal.tsum_mul_left]
    refine le_add_left (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum fun a => (mul_le_mul_right
      (opened_coin q a going ▸ (near a).within going) (PMF.uniformOfFintype Word a)).trans_eq (mul_left_comm ..)))
    exact tsum_comm_mul ..
  obtain fetches | ⟨b, sends⟩ := Option.eq_none_or_eq_some (bit q)
  · have handed := handed_le fetches near
    refine ⟨fun fresh => ?_, fun _ => le_trans (le_of_eq ?_) (handed.trans (by gcongr; exact le_self_add))⟩
    · have all : (ν x).toOuterMeasure {l | [] <+: l} = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => List.nil_prefix
      simp only [opened_eq fresh, fresh, all, one_mul, List.nil_append] at handed
      simp only [trayVal, Tape.val, byCalls, trayFn, fetches, Option.elim] at handed ⊢
      exact (iInf_le _ trivial).trans ((worst rfl).trans ((add_le_add_left handed ε).trans_eq (add_assoc ..)))
    · simp only [trayVal, Tape.val, byCalls, trayFn, fetches, Option.elim]
  have sent (rest) : trayVal L' u f (.ask (.call (some none)) q k) ((pending x.base.log).1, rest) ≤
      val (logged (speaking ν).law) (.ask (.call (some none)) q k) (fun b _ => f b) x + (δ + ε) := by
    have mean : val (logged (speaking ν).law) (.ask (.call (some none)) q k) (fun b _ => f b) x =
        val (logged (speaking ν).law) (k (fetch _)) (fun b _ => f b) (⟨some none, q, fetch _⟩ :: x) := by
      change ∑' a, speaking ν x q a * _ = _
      rw [speaking, sends, Option.elim, PMF.tsum_pure_mul]
    have later := (near (fetch _)).between (by rw [desk_send sends])
    rw [desk_send sends] at later
    simp only [trayVal, Tape.val, byCalls, trayFn, sends, Option.elim] at mean ⊢
    exact later.trans (mean ▸ add_le_add_right le_self_add _)
  refine ⟨fun _ => sent none, fun _ => (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (sent (some l)) _).trans ?_⟩
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_append_le ..) _

omit [∀ x, Enc.Injective (O x)] in
/-- The laws are chosen message by message. -/
private theorem exists_near (ne : ∀ s, (messages L' u s).Nonempty) (finite : ∀ b, f b ≠ ⊤) {t : Comp ar.qsig β}
    (ht : t.Classical) (total : t.Total) :
    ∃ n : ℕ, ∀ ε ≠ 0, ∀ x : Transcript ar, ∃ ν₀ : Transcript ar → PMF (List Bool),
      (∀ z, ν₀ z ∈ messages L' u (pending z.base.log).1) ∧
        ∀ ν, (∀ z, x <:+ z → ν z = ν₀ z) → Near L' u f ν t x (n * ε) := by
  classical
  choose some lawful using fun z : Transcript ar => ne (pending z.base.log).1
  induction t, ht, total using Classical.total_induction with
  | done b =>
    refine ⟨0, fun ε _ x => ⟨some, lawful, fun ν _ => ⟨fun _ => le_self_add, fun _ => ?_⟩⟩⟩
    refine le_trans (le_of_eq ENNReal.tsum_mul_right) (mul_le_mul (tsum_append_le ..) le_self_add zero_le zero_le)
  | call o q k ht total ih =>
    choose n ih using ih
    refine ⟨∑ a, n a + 1, fun ε pos x => ?_⟩
    choose later allowed near using fun a => ih a ε pos (⟨o, q, a⟩ :: x)
    obtain ⟨now, mem, worst⟩ : ∃ ρ₀ ∈ messages L' u (pending x.base.log).1, ∀ (e : o = .some none),
        ⨆ ρ ∈ messages L' u (pending x.base.log).1,
          ∑' l, ρ l * hand (fun a => trayVal L' u f (k (e ▸ a))) (pending x.base.log).1 l ≤
            ∑' l, ρ₀ l * hand (fun a => trayVal L' u f (k (e ▸ a))) (pending x.base.log).1 l + ε := by
      by_cases e : o = .some none
      swap
      · exact ⟨_, lawful x, (e · |>.elim)⟩
      subst e
      choose c bounded le using fun a => exists_bound (L' := L') (u := u) (ht a) (total.next a) finite
      have fin : ⨆ ρ ∈ messages L' u (pending x.base.log).1,
          ∑' l, ρ l * hand (fun a => trayVal L' u f (k a)) (pending x.base.log).1 l ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun a _ => bounded a) (iSup₂_le fun _ _ => PMF.tsum_mul_le fun _ _ =>
          (le ..).trans (Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ _)))
      by_contra! never
      have := (ne (pending x.base.log).1).to_subtype
      refine (ENNReal.lt_add_right fin pos).not_ge ?_
      conv_lhs => rw [iSup_subtype', ENNReal.iSup_add]
      exact iSup_le fun ρ => (never ρ.1 ρ.2).elim fun _ lt => lt.le
    let ν₀ (z) := if h : ∃ a, (⟨o, q, a⟩ :: x : Transcript ar) <:+ z then later h.choose z else
      if z = x then now else some z
    have branch (a z) (h : (⟨o, q, a⟩ :: x : Transcript ar) <:+ z) : ν₀ z = later a z := by
      have found : ∃ a, (⟨o, q, a⟩ :: x : Transcript ar) <:+ z := ⟨a, h⟩
      have same := (List.suffix_of_suffix_length_le found.choose_spec h (by simp)).eq_of_length (by simp)
      rw [show ν₀ z = _ from dite_eq_left found]
      congr
      simpa using (List.cons.inj same).1
    have here : ν₀ x = now :=
      (dite_eq_right fun ⟨_, h⟩ => by simpa using h.length_le).trans (ite_eq_left rfl)
    refine ⟨ν₀, fun z => ?_, fun ν agree => ?_⟩
    · simp only [ν₀]
      split_ifs with _ same
      exacts [allowed _ z, same ▸ mem, lawful z]
    rw [Nat.cast_succ, add_one_mul]
    refine .call (fun a => ?_) fun e => (agree x List.suffix_rfl).trans here ▸ worst e
    have close := near a ν fun z h => (agree z ((List.suffix_cons ..).trans h)).trans (branch a z h)
    have more : (n a : ℝ≥0∞) * ε ≤ (∑ a, n a : ℕ) * ε :=
      mul_le_mul_left (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))) ε
    exact ⟨fun fresh => (close.between fresh).trans (by gcongr), fun going => (close.within going).trans (by gcongr)⟩

/-- What bounds the means for all oracles that speak bounds the value. -/
theorem trayVal_le (ne : ∀ s, (messages L' u s).Nonempty) (finite : ∀ b, f b ≠ ⊤) {t : Comp ar.qsig β}
    (ht : t.Classical) (total : t.Total) {B : ℝ≥0∞} (h : ∀ K : AnswerLaw (64 * 1), AnswersByLetters K L' →
      (∀ x, K.law.chance x ≠ 0 → AnswersFit L' u x.base.log) → val (logged K.law) t (fun b _ => f b) [] ≤ B) :
    trayVal L' u f t ([], none) ≤ B := by
  obtain ⟨n, near⟩ := exists_near ne finite ht total
  refine ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_
  obtain ⟨ν, lawful, near⟩ := near (ε / (n + 1)) (by simpa using pos.ne') []
  refine ((near ν fun _ _ => rfl).between rfl).trans
    (add_le_add (h _ (speaks_speaking lawful) fun _ => kept_speaking lawful) ?_)
  exact (mul_le_mul_left le_self_add _).trans ENNReal.mul_div_le

end Attained

/-! ## Only queries that are `ok` are answered -/

section Fine

variable (L) in
/-- The messages that have ended are possible, and the tray holds what has been sent and the rest of a possible
message. -/
structure Lawful (tray : Tray) (x : Transcript ar) : Prop where
  ended : Ended L x.base.log
  sent : (pending x.base.log).1 = tray.1
  rest : tray.2.elim ((pending x.base.log).2 = []) fun l => Answers L tray.1 ((pending x.base.log).2 ++ l)

variable {x : Transcript ar} {q : BitVec (64 * 1)} {sent : List Bool} {rest : Option (List Bool)}
  (h : Lawful L (sent, rest) x)
include h
omit [∀ x, Enc.Injective (O x)]

theorem Lawful.send {b} (sends : bit q = some b) : Lawful L (sent ++ [b], none) (⟨some none, q, fetch _⟩ :: x) :=
  ⟨h.ended.cons fun fetches => by simp [sends] at fetches, by rw [desk_send sends, h.sent],
    by rw [desk_send sends]; rfl⟩

theorem Lawful.fetch (fetches : bit q = none) {l} (fits : Answers L sent ((pending x.base.log).2 ++ l)) :
    Lawful L (l.casesOn ([], none) fun _ l => (sent, some l)) (⟨some none, q, wordOf l.head?⟩ :: x) := by
  obtain _ | ⟨b, l⟩ := l
  · exact ⟨h.ended.cons fun _ _ => by simpa [h.sent] using fits, by rw [desk_fetch fetches]; rfl,
      by rw [desk_fetch fetches]; rfl⟩
  · exact ⟨h.ended.cons fun _ ends => by simp [bit_wordOf] at ends, by rw [desk_fetch fetches]; exact h.sent,
      by rw [desk_fetch fetches]; simpa using fits⟩

omit h in
theorem Lawful.fresh (h : Lawful L (sent, none) x) {l} (fits : Answers L sent l) :
    Answers L sent ((pending x.base.log).2 ++ l) := (show (pending x.base.log).2 = [] from h.rest).symm ▸ fits

end Fine

/-- A branch after the answer `a` continues this exchange, and it is a branch for an oracle that gives this answer. -/
theorem branch_call {𝒪 : Crypto.Oracle ar} {R : QOracle ar} {o q a} {k : _ → Comp ar.qsig β}
    (ht : (k a).Classical) {B x b} (mem : b ∈ branches 𝒪 R (k a) B (⟨o, q, a⟩ :: x)) :
    ⟨o, q, a⟩ :: x <:+ b.2.2 ∧
      ∃ 𝒪' : Crypto.Oracle ar, b ∈ branches 𝒪' R (.ask (.call o) q k) B x :=
  ⟨suffix_of_mem_branches mem, (exists_mem_branches_call ht mem).imp fun _ => And.left⟩

variable (sub : ∀ y, ∀ μ ∈ L' y, ∀ o ∈ μ.support, possible L (.inr y) o) (ne : ∀ s, (messages L' u s).Nonempty)

include sub in
private theorem answers_of_mem {s ρ l} (mem : ρ ∈ messages L' u s) (occurs : l ∈ ρ.support) :
    Answers L s l := fun y spelt => by
  obtain ⟨μ, law, -, rfl⟩ := mem y spelt
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
  exact (read_message o).symm ▸ sub y μ law o ho

include sub ne

/-- Every call has a possible answer. -/
private theorem Lawful.exists_next {tray x} (h : Lawful L tray x) (o q) :
    ∃ a tray', Lawful L tray' (⟨o, q, a⟩ :: x) := by
  obtain ⟨sent, rest⟩ := tray
  obtain _ | _ | ⟨⟨⟩⟩ := o
  · exact ⟨0, _, h.ended, h.sent, h.rest⟩
  obtain fetches | ⟨b, sends⟩ := Option.eq_none_or_eq_some (bit q)
  swap
  · exact ⟨_, _, h.send sends⟩
  obtain _ | l := rest
  · obtain ⟨ρ, mem⟩ := ne sent
    obtain ⟨l, occurs⟩ := ρ.support_nonempty
    exact ⟨_, _, h.fetch fetches (h.fresh (answers_of_mem sub mem occurs))⟩
  · exact ⟨_, _, h.fetch fetches h.rest⟩

/-- A run goes on to its end with possible answers. -/
private theorem Lawful.exists_branch {t : Comp ar.qsig β} (ht : t.Classical) (total : t.Total) {tray x B R}
    (h : Lawful L tray x) : ∃ 𝒪 : Crypto.Oracle ar, ∃ b ∈ branches 𝒪 R t B x, Ended L b.2.2.base.log := by
  induction t, ht, total using Classical.total_induction generalizing tray x with
  | done => exact ⟨fun _ _ _ => 0, _, List.mem_singleton.2 rfl, h.ended⟩
  | call o q k ht _ ih =>
    obtain ⟨a, _, later⟩ := h.exists_next sub ne o q
    obtain ⟨_, b, mem, ended⟩ := ih a later
    obtain ⟨-, _, found⟩ := branch_call (ht a) mem
    exact ⟨_, b, found, ended⟩

/-- If the runs with possible answers fetch answers to queries in `ok` only, no other query bears on the value. -/
theorem val_fine_le {t : Comp ar.qsig β} (ht : t.Classical) (total : t.Total) {f : β → ℝ≥0∞} {tray x B R}
    (h : Lawful L tray x) (spelled : ∀ 𝒪 : Crypto.Oracle ar, ∀ b ∈ branches 𝒪 R t B x,
      Ended L b.2.2.base.log → QueriesSpelled ok b.2.2.base.log) :
    val (byCalls (trayFn L' u fun s => ∃ y, ok y ∧ s = bitsOf y)) t (fun b _ => f b) tray ≤ trayVal L' u f t tray := by
  induction t, ht, total using Classical.total_induction generalizing tray x with
  | done => exact le_rfl
  | call o q k ht total ih =>
    have later {a tray'} (h : Lawful L tray' (⟨o, q, a⟩ :: x)) := ih a h fun _ b mem => by
      obtain ⟨-, _, found⟩ := branch_call (ht a) mem
      exact spelled _ b found
    obtain ⟨sent, rest⟩ := tray
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · exact PMF.tsum_mul_mono fun a _ => later ⟨h.ended, h.sent, h.rest⟩
    simp only [trayVal, Tape.val, byCalls, trayFn]
    obtain fetches | ⟨b, sends⟩ := Option.eq_none_or_eq_some (bit q) <;> rw [‹bit q = _›]
    swap
    · exact later (h.send sends)
    obtain _ | l := rest
    swap
    · exact later (h.fetch fetches h.rest)
    have fine : ∃ y, ok y ∧ sent = bitsOf y := by
      obtain ⟨a, _, next⟩ := h.exists_next sub ne (some none) q
      obtain ⟨_, b, mem, ended⟩ := next.exists_branch sub ne (ht a) (total.next a) (B := B) (R := R)
      obtain ⟨⟨z, whole⟩, _, found⟩ := branch_call (ht a) mem
      refine (show _ = sent from h.sent) ▸ spelled _ b found ended (q, a) _ ?_ fetches
      rw [← whole, ← log_cons]
      exact ⟨(Transcript.base z).log, by simp only [Transcript.base, Transcript.log, List.filterMap_append]⟩
    exact le_iInf fun _ => (iInf_le _ fine).trans (iSup₂_mono fun ρ mem => PMF.tsum_mul_mono fun l occurs =>
      later (h.fetch fetches (h.fresh (answers_of_mem sub mem occurs))))

omit sub ne

/-! ## The run with a clerk -/

variable [Enc.Injective I] {S : Interface} [Coins S] {s : ∀ y, ℕ → Alg S (Option (O y × ℕ))} {E : Fn S} {X : ℝ≥0∞}

omit [∀ x, Enc.Injective (O x)] in
/-- A call with its steps is worth at most `X` more than the tray says. -/
private theorem wp_clerk_le (short : ∀ y, ok y → ∀ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y)
    (coin : ∀ g, (tosses 64 : Alg S _).wp E 0 g ≤ ∑' ω, PMF.uniformOfFintype (Fin 64 → Bool) ω * g ω)
    (call : ∀ y, ok y → ∀ left g, (s y left).wp E 0 (taken 1 left g) ≤ X + ⨆ μ ∈ L' y, ∑' o, μ o * o.elim 0 g)
    (o q left g tray) : ((pass o q left).hosted (clerk s) tray).wp E 0 (takenAt left g) ≤
      X + trayFn L' u (fun s => ∃ y, ok y ∧ s = bitsOf y) ⟨o, q⟩ g tray := by
  obtain ⟨sent, rest⟩ := tray
  obtain _ | _ | ⟨⟨⟩⟩ := o
  · let bits := (bitsEquiv 64).symm
    have fair (b) : PMF.uniformOfFintype (Fin 64 → Bool) b = PMF.uniformOfFintype (BitVec 64) (bits b) := by
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr bits]
    refine (coin _).trans (le_add_left ?_)
    rw [trayFn, ← bits.tsum_eq]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul (fair b).le
      (le_of_eq ((congrArg (· + _) Nat.cast_zero).trans (zero_add _))) zero_le zero_le
  simp only [pass, Alg.hosted, clerk, trayFn]
  cases bit q
  swap
  · exact le_add_left (le_of_eq ((congrArg (· + _) Nat.cast_zero).trans (zero_add _)))
  cases rest
  swap
  · exact le_add_left (le_of_eq ((congrArg (· + _) Nat.cast_zero).trans (zero_add _)))
  simp only [Option.elim, ENNReal.add_iInf]
  refine le_iInf ?_
  rintro ⟨y, fine, rfl⟩
  rw [read_bitsOf]
  refine le_trans (le_of_eq ?_) ((call y fine left fun a => hand g (bitsOf y) (bitsOf a)).trans
    (add_le_add_right (iSup₂_le fun μ law => le_iSup₂_of_le (μ.map message) (fun y' same => ?_) ?_) X))
  · simp only [andThen, wp_bind]
    refine congrArg _ (funext ?_)
    rintro (_ | a)
    exacts [(one_mul _).symm, congrArg (· + _) (one_mul _).symm]
  · obtain rfl := bitsOf_injective same
    exact ⟨μ, law, short y fine μ law, rfl⟩
  · rw [PMF.tsum_map_mul]
    exact PMF.tsum_mul_mono (by rintro (_ | a) - <;> simp [message])

/-- Wald's inequality, as after P01 Definition 9.7, for programs on letters. If an answer takes at most `X` steps on
average, conditionally on its history, the expected total number of steps is at most `(3 + X) n`: the expected numbers
of calls and of other steps are at most `n`. -/
theorem wp_served {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {m n N : ℕ} (asks : AsksOnly L ok P x)
    (vegas : VegasByLetters P x L' u n) (sub : ∀ y, ∀ μ ∈ L' y, ∀ o ∈ μ.support, possible L (.inr y) o)
    (short : ∀ y, ok y → ∀ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y)
    (total : ∀ y, ∃ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y) (hE : E.Good ⊤) (finite : X ≠ ⊤)
    (coin : ∀ g, (tosses 64 : Alg S _).wp E 0 g ≤ ∑' ω, PMF.uniformOfFintype (Fin 64 → Bool) ω * g ω)
    (call : ∀ y, ok y → ∀ left g, (s y left).wp E 0 (taken 1 left g) ≤ X + ⨆ μ ∈ L' y, ∑' o, μ o * o.elim 0 g) :
    (served s m P x N).wp E 0 (spent 1 N 0) ≤ (3 + X) * n := by
  have ne (l) : (messages L' u l).Nonempty := by
    by_cases spelt : ∃ y : I, l = bitsOf y
    · obtain ⟨y, rfl⟩ := spelt
      obtain ⟨μ, law, brief⟩ := total y
      refine ⟨μ.map message, fun y' same => ?_⟩
      obtain rfl := bitsOf_injective same
      exact ⟨μ, law, brief, rfl⟩
    · exact ⟨.pure [], fun y same => (spelt ⟨y, same⟩).elim⟩
  choose ν lawful using fun z : Transcript ar => ne (pending z.base.log).1
  have some := vegas _ (speaks_speaking lawful) fun _ => kept_speaking lawful
  have classical := some.terminates.classical
  have told := told_le some
  have priced (o) : callCost ar o + X ≤ (2 + X) * ar.qsig.callSteps (.inl o) := by
    have one : 1 ≤ ar.qsig.callSteps (.inl o) := Nat.le_add_left ..
    have price : ar.price o ≤ 1 := by obtain _ | _ | ⟨⟨⟩⟩ := o <;> rfl
    rw [add_mul]
    exact add_le_add (mod_cast (by omega : ar.qsig.callSteps (.inl o) + ar.price o ≤ _))
      (le_mul_of_one_le_right' (mod_cast one))
  let tree := cutRun ar P [(wordsOf x).length] 0 (N + 1) (wordsOf x)
  have steps : trayVal L' u (fun l => (2 + X) * l.2.steps) tree ([], none) ≤ (2 + X) * n :=
    trayVal_le ne (fun _ => by finiteness) (classical_cutRun classical) (all_ptree ..).total fun K speaks kept =>
      (averages_lin.val_mul _).trans_le (mul_le_mul_right (val_le_of_mean (g := fun k _ => k)
        (fun _ _ _ _ le _ => Nat.cast_le.2 le) classical (vegas K speaks kept).terminates
        (vegas K speaks kept).steps _) _)
  have fine := val_fine_le (ok := ok) sub ne (t := tree) (classical_cutRun classical) (all_ptree ..).total
    (f := fun l => (2 + X) * l.2.steps) (tray := ([], none)) (x := []) (B := ⟨0, .basis 0⟩) (R := nofun)
    ⟨by simp [Ended, Transcript.base, Transcript.log], rfl, rfl⟩ fun 𝒪 b mem ended => by
      obtain ⟨r, run, tells⟩ := forall₂_mem_right (reports_runsWith (m := 0) 𝒪 nofun) mem
      exact tells.side ▸ asks 𝒪 _ r run ⟨_, tells.side ▸ ended.kept⟩
  have value := (defers_trayFn (fine := fun s => ∃ y, ok y ∧ s = bitsOf y) ne).byCalls.runValue_le (w := 0)
    (post := fun _ _ => 0) (μ := ([], none)) (good_byCalls good_trayFn) (2 + X) (N + 1)
        (.root P 0 id 0 (.start [(wordsOf x).length] (wordsOf x)))
  rw [one_mul] at value
  conv at value => lhs; rw [← silence_louder P]
  rw [served, wp_bind, forTotal_eq, show (3 + X) * n = n + (2 + X) * n by ring]
  split
  · exact le_add_right ((one_mul _).trans_le (mod_cast (by omega)))
  refine (wp_hosted_carriedOn_le (N := N) hE (wp_clerk_le short coin call) (le_add_right one_le_two) priced
    (.root (classical_louder classical) _) (.root ..) (Nat.lt_succ_of_le (Nat.sub_le ..)) (Nat.sub_le ..) _).trans
    (add_le_add (mod_cast (by omega)) (value.trans (le_trans (le_of_eq ?_) (fine.trans steps))))
  refine congrArg (val _ _ · _) (funext₂ ?_)
  rintro ⟨_ | _, _⟩ _ <;> simp [payOn]

end QL.Common.Letter
