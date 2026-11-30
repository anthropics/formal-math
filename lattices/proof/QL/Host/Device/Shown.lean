/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Rounds
public import QL.Text.Alg.Records.Events
import QL.Poly.Machine.Interpreter

/-! # The rounds of a program show an execution of its text -/

public section

open scoped ENNReal

namespace QL.Machine

open QL.BinaryTree Alg Tape

variable {S : Interface} [InterfaceCode S] {E α : Type} (D : Display S E) (ans : AllowedAnswers S)
  (ok : S.Query → Prop) (m : ℕ)

/-- A query that is `ok` is shown as a call with an answer in `ans`. -/
@[expose] def calling (v : BinaryTree) (g : BinaryTree → Behavior E BinaryTree) : Behavior E BinaryTree := fun l o =>
  ∀ q, v = InterfaceCode.q q → ok q → ∃ a l₁ l₂, ans q a ∧ D.call q l₁ (some a) ∧ g (enc a) l₂ o ∧ l = l₁ ++ l₂

/-- The bits of a value that costs at most `m` are shown as its record. -/
@[expose] def noting (v : BinaryTree) (B : Behavior E BinaryTree) : Behavior E BinaryTree := fun l o =>
  ∀ x : BinaryTree, v = enc x.prefixCode → noteCost x ≤ m → ∃ l₁ l₂, D.note x l₁ (some ()) ∧ B l₂ o ∧ l = l₁ ++ l₂

/-- What at most `n` rounds from `(v, k)` show, with the result, or `none` if the rounds are used up. -/
@[expose] def played : ℕ → BinaryTree → BinaryTree → Behavior E BinaryTree :=
  recorded (fun y l o => l = [] ∧ o = some y) (fun l o => l = [] ∧ o = none) (calling D ans ok) (noting D m)

/-- An execution of `t` with the output `y`, or an initial part of one. -/
@[expose] def Ending [Enc α] (t : Alg S α) : Behavior E BinaryTree := fun l o =>
  o.elim (t.Shown D l none) fun y => ∃ a, y = enc a ∧ t.Out ans a ∧ t.Shown D l (some a)

variable {D ans ok m} [Enc α] {t : Alg S α} {c x : BinaryTree} {K n : ℕ} {l : List E} {o : Option BinaryTree}

variable (D ans ok m t) in
/-- After events `μ` that begin an execution of `t`, fewer than `n` rounds show what `t` does not. -/
private def Strays (n : ℕ) (v k : BinaryTree) (μ : List E) : Prop :=
  t.Shown D μ none ∧ ∃ i < n, ∃ l o, played D ans ok m i v k l o ∧ ¬Ending D ans t (μ ++ l) o

private theorem Strays.round {v k μ} (h : Strays D ans ok m t (n + 1) v (c ⫶ k) μ) :
    t.Shown D μ none ∧ ∃ i < n, ∃ l o, played D ans ok m (i + 1) v (c ⫶ k) l o ∧ ¬Ending D ans t (μ ++ l) o := by
  obtain ⟨begun, _ | i, lt, l, o, run, bad⟩ := h
  · obtain ⟨rfl, rfl⟩ := run
    exact (bad (by rwa [List.append_nil])).elim
  · exact ⟨begun, i, by omega, l, o, run, bad⟩

/-- An event after which the rounds stray is not passed, or the rest has the value `⊤`. -/
private theorem top_le_worth {β : Type} {B : Behavior E β} {P : β → Prop} {u : β → BinaryTree} {k μ i b l₁ l₂}
    (lt : i < n) (hb : P b) (first : B l₁ (some b)) (rest : played D ans ok m i (u b) k l₂ o)
    (bad : ¬Ending D ans t (μ ++ (l₁ ++ l₂)) o) :
    ⊤ ≤ B.worth P (t.Shown D · none) (fun b μ => fine (¬Strays D ans ok m t n (u b) k μ)) μ := by
  refine le_iSup₂_of_le b l₁ (le_iSup_of_le ⟨hb, first⟩ ?_)
  by_cases begun : t.Shown D (μ ++ l₁) none
  · exact le_add_left (fine_of_not (not_not.2 ⟨begun, i, lt, l₂, o, rest, by rwa [List.append_assoc]⟩)).ge
  · exact le_add_right (fine_of_not begun).ge

private theorem fine_le {p : Prop} {y : ℝ≥0∞} (h : p → ⊤ ≤ y) : fine (¬p) ≤ y := iSup_le fun hp => h (not_not.1 hp)

variable (ans ok m t) in
/-- The valuation that is `⊤` where the rounds stray from the text. -/
private noncomputable def world (hD : D.Closed) : Tape.World (List E) where
  T n v k _ μ := fine (¬Strays D ans ok m t n v k μ)
  τ := 0
  most := m
  marking := hD.marking (t.Shown D · none)
  zero _ _ _ _ := fine_eq_zero.2 fun ⟨_, _, lt, _⟩ => nomatch lt
  mono _ _ _ _ _ := fine_le fun ⟨begun, i, lt, run⟩ => (fine_of_not (not_not.2 ⟨begun, i, by omega, run⟩)).ge
  step _ _ _ _ _ _ h plain _ := fine_le fun strays =>
    have ⟨begun, i, lt, l, o, run, bad⟩ := strays.round
    le_add_left (fine_of_not (not_not.2 ⟨begun, i, lt, l, o, (by rwa [played, recorded_plain h plain] at run), bad⟩)).ge
  note _ v _ _ _ _ cheap := fine_le fun strays => by
    obtain ⟨-, i, lt, l, o, run, bad⟩ := strays.round
    rw [played, recorded_mark (by decide) (by decide)] at run
    obtain ⟨l₁, l₂, first, rest, rfl⟩ := run v rfl (Nat.cast_le.1 cheap)
    exact le_add_left (top_le_worth (u := fun _ => nil) lt trivial first rest bad)

private theorem answers_world (hD : D.Closed) :
    (world ans ok m t hD).Answers circ ((D.fn ans (t.Shown D · none)).restrict ok) 0 := by
  rintro q (_ | n) k σ μ -
  · exact ((world ans ok m t hD).zero ..).trans_le zero_le
  rw [Fn.restrict, iInf_apply]
  refine le_iInf fun hq => fine_le fun strays => ?_
  obtain ⟨-, i, lt, l, o, run, bad⟩ := strays.round
  rw [played, recorded_host circ_op] at run
  obtain ⟨a, l₁, l₂, ha, first, rest, rfl⟩ := run q rfl hq
  exact top_le_worth (u := enc) (lt.trans n.lt_succ_self) ha first rest bad

/-- The rounds of a program that carries out `t` show an execution of `t`, or an initial part of one. -/
theorem _root_.QL.Sim.shows (h : Sim ans c x t K) (hD : D.Closed) (hm : K ≤ m) (asks : t.Asks ans ok)
    (run : played D ans ok m n x (hosted c ⫶ nil) l o) : Ending D ans t l o := by
  by_contra bad
  let W := world ans ok m t hD
  have strays : W.T (n + 1) x (hosted c ⫶ nil) .nil [] = ⊤ :=
    fine_of_not (not_not.2 ⟨(hD.shown t).start, n, n.lt_succ_self, l, o, run, bad⟩)
  have enter := W.steps_of_le (steps_hosted c x) le_top (n + 1) .nil []
  have body := h.run W (Display.good_fn.restrict ok) rfl rfl (Nat.cast_le.2 hm) (answers_world hD) (n + 1) nil
    .nil []
  have text : wp[W] t (D.fn ans (t.Shown D · none)) 0 (fun a => W.T (n + 1) (enc a) nil .nil) [] = 0 := by
    refine hD.wp_eq_zero (fun _ => id) fun l a out shown => fine_eq_zero.2 ?_
    rintro ⟨-, i, -, l', o', run, bad⟩
    rw [played, recorded_nil] at run
    obtain ⟨rfl, rfl⟩ := run
    exact bad ⟨a, rfl, out, by simpa using shown⟩
  simp only [show W.τ = 0 from rfl, mul_zero, zero_add] at enter body
  refine ENNReal.top_ne_zero (le_zero_iff.1 (strays.ge.trans (enter.trans (body.trans (le_trans ?_ text.le)))))
  exact wp_mono_fn_apply Display.good_fn le_rfl
    (fun q o f μ => (zero_add _).trans_le (Pi.le_def.1 (iInf_le _ (asks q o)) μ)) []

variable (D ans ok m) in
/-- The number of rounds, fewer than `n`, that may be used up. -/
private noncomputable def clock : Tape.World Unit where
  T n v k _ _ := ⨆ (i < n) (l) (_ : played D ans ok m i v k l none), i
  τ := 1
  most := m
  marking := .unseen
  zero := by simp
  mono n _ _ _ _ := biSup_mono fun _ h => h.trans n.lt_succ_self
  step n _ _ _ _ _ h plain _ := iSup₂_le fun
    | 0, _ => by simp
    | i + 1, lt => iSup₂_le fun l run => by
      rw [played, recorded_plain h plain] at run
      rw [Nat.cast_succ, add_comm]
      exact add_le_add_right (le_iSup₂_of_le i (by omega) (le_iSup₂_of_le (f := fun _ _ => _) l run le_rfl)) _
  note n v _ _ _ _ cheap := iSup₂_le fun
    | 0, _ => by simp
    | i + 1, lt => iSup₂_le fun l run => by
      rw [played, recorded_mark (by decide) (by decide)] at run
      obtain ⟨-, l₂, -, rest, -⟩ := run v rfl (Nat.cast_le.1 cheap)
      rw [Nat.cast_succ, add_comm, mul_one]
      exact add_le_add (Nat.one_le_cast.2 (by simp [noteCost]))
        (le_iSup₂_of_le i (by omega) (le_iSup₂_of_le l₂ rest le_rfl))

private theorem answers_clock : (clock D ans ok m).Answers circ (((Laws.on ans).fn 1).restrict ok).toT 0 :=
  fun q n k _ _ _ => le_iInf fun hq => iSup₂_le fun
    | 0, _ => by simp
    | i + 1, lt => iSup₂_le fun l run => by
      rw [played, recorded_host circ_op] at run
      obtain ⟨a, -, l₂, ha, -, rest, -⟩ := run q rfl hq
      refine le_trans ?_ (Laws.le_fn_on ha)
      rw [Nat.cast_succ, add_comm]
      exact add_le_add_right (le_iSup₂_of_le i (by omega) (le_iSup₂_of_le (f := fun _ _ => _) l₂ rest le_rfl)) _

/-- For a text that makes at most `N` calls and rounds in every execution, what is shown ends with a result. -/
theorem _root_.QL.Sim.completes (h : Sim ans c x t K) (hm : K ≤ m) (asks : t.Asks ans ok) {N : ℕ}
    (events : t.events (.on ans) ≤ N) (hn : 6 + K + (K + 1) * N < n) :
    ¬played D ans ok m n x (hosted c ⫶ nil) l none := by
  intro run
  let W := clock D ans ok m
  have good (p) : ((Laws.on ans).fn p).Good ans := Laws.good_of (fun _ _ h => h) p
  have long : n ≤ W.T (n + 1) x (hosted c ⫶ nil) .nil () :=
    le_iSup₂_of_le n n.lt_succ_self (le_iSup₂_of_le l run le_rfl)
  have enter := W.steps_of_le (steps_hosted c x) le_top (n + 1) .nil ()
  have body := (h.run W ((good 1).restrict ok).toT rfl rfl (Nat.cast_le.2 hm) answers_clock (n + 1) nil .nil
    ()).trans_eq (congrArg _ (wp_toT ((((Laws.on ans).fn 1).restrict ok).price (K * W.τ)) _))
  have halted (a : α) : W.T (n + 1) (enc a) nil .nil () = 0 := by simp [W, clock, played]
  simp only [show W.τ = 1 from rfl, mul_one, halted] at enter body
  have priced : t.wp ((((Laws.on ans).fn 1).restrict ok).price K) K (fun _ => 0) ≤ (K + 1) * t.events (.on ans) := by
    refine le_trans ?_ (wp_smul_le (c := K + 1) (f := 0))
    refine (wp_le (c := 0) (good _) (by simp) (fun q o g => ?_) (by simp)).trans_eq (zero_add _)
    exact (add_le_add_right (iInf_le _ (asks q o)) _).trans_eq (by simp [Laws.fn, add_assoc])
  refine (Nat.cast_lt (α := ℝ≥0∞).2 hn).not_ge (long.trans (enter.trans ?_))
  grw [body, priced, events]
  exact le_of_eq (by push_cast; ring)

end QL.Machine
