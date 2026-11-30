/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Average
public import QL.Machine.Value.Law

/-! # Means over the branches of a program whose run has a price -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree Filter Topology
open Prog (Store)
open scoped ENNReal

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P : Prog Ω Empty} {ps : List ℕ}
  {n m p : ℕ} {input : List Word} {M : ℕ∞} {τ B : ℝ≥0∞} {F : List Bool → Seen ar → ℝ≥0∞}

omit [DecidableEq Ω] in
/-- A run of `k` steps of the machine is paid by the cost of its start and the price of its leaf. -/
private theorem paid_by_leaf {τ' : ℝ≥0∞} (hτ : (p + 1) * τ ≤ τ') {k a : ℕ} {D κ μ}
    (hk : k ≤ a + (p + 1) * κ.steps) {c : ℝ≥0∞} (hc : ∀ l, Shows D.mem (D.aregs 0) l → c ≤ τ * k + F l μ) :
    c ≤ τ * a + pay M τ' F (some D, κ) μ := by
  have steps : τ * k ≤ τ * a + τ' * κ.steps :=
    calc τ * k ≤ τ * (a + (p + 1) * κ.steps) := mul_le_mul_right (by exact_mod_cast hk) _
      _ = τ * a + (p + 1) * τ * κ.steps := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ (add_le_add le_rfl le_pay)
  simp only [Option.elim_some, ← add_assoc, ENNReal.add_iInf]
  exact le_iInf₂ fun l shows => (hc l shows).trans (add_le_add steps le_rfl)

/-- If `g` is at most `τ` for each step and `F l` for each string `l` that agrees with the output, its mean is at most
the value of the run, calls being paid by the higher price `τ'` of a step. -/
theorem Priced.avg_le_add {τ' : ℝ≥0∞} (hp : ∀ o, ar.price o ≤ p) (hτ : (p + 1) * τ ≤ τ')
    (h : Priced P ps input M (drawn K) τ' F (Seen.start ar 0) B 0) {g : RunOutcome ar m → ℝ≥0∞}
    (hg : ∀ r l φ, (∀ j < m, j < l.length → r.out.getLsbD j = l.getD j false) → g r ≤ τ * r.cost + F l (r.side, φ))
    (n : ℕ) : K.avg P ps n input g ≤ τ * (startCost(P, ps) : ℕ) + B := by
  let bound (r : BitVec m) (k : ℕ) (x : Transcript ar) : ℝ≥0∞ :=
    ⨅ (l) (φ) (_ : ∀ j < m, j < l.length → r.getLsbD j = l.getD j false), τ * k + F l (x, φ)
  have bound_le (D : Store) (k) (μ : Seen ar) (l) (shows : Shows D.mem (D.aregs 0) l) :
      bound (D.result m) k μ.1 ≤ τ * k + F l μ :=
    iInf₂_le_of_le l μ.2 (iInf_le _ fun _ => shows.getLsbD_eq)
  calc K.avg P ps n input g
      ≤ K.avg P ps n input fun r => bound r.out r.cost r.side :=
        OracleLaw.avg_mono fun r => le_iInf₂ fun l φ => le_iInf (hg r l φ)
    _ ≤ val (drawn K) (cutRun ar P ps 0 n input)
        (fun l μ => τ * (startCost(P, ps) : ℕ) + pay M τ' F l μ) (Seen.start ar 0) :=
        avg_le_val hp fun _ D _ k μ _ hk => paid_by_leaf hτ hk (bound_le D k μ)
    _ ≤ τ * (startCost(P, ps) : ℕ) + val (drawn K) (cutRun ar P ps 0 n input) (pay M τ' F)
        (Seen.start ar 0) :=
        val_le good_drawn (fun _ _ _ _ => le_rfl) _
    _ ≤ τ * (startCost(P, ps) : ℕ) + B := add_le_add le_rfl (h n)

omit [DecidableEq Ω] in
private theorem steps_le_pay {l μ} : l.2.steps ≤ pay M 1 F l μ := (one_mul _).ge.trans (le_self_add.trans le_pay)

omit [DecidableEq Ω] in
private theorem Priced.val_le (h : Priced P ps input M (drawn K) 1 F (Seen.start ar 0) B 0) (a b : ℝ≥0∞) :
    val (drawn K) (cutRun ar P ps 0 n input) (fun l μ => a + b * pay M 1 F l μ) (Seen.start ar 0) ≤ a + b * B :=
  (Tape.val_le good_drawn (fun _ _ _ _ => le_rfl) _).trans (by rw [averages_drawn.val_mul]; gcongr; exact h n)

/-- Markov's inequality: where `g` is below one, or the time is exceeded, the run on fuel `n` has cost `n`. -/
theorem Priced.one_le_avg_add (hp : ∀ o, ar.price o ≤ p) (h : Priced P ps input M (drawn K) 1 F (Seen.start ar 0) B 0)
    (hn : 0 < n) {g : BitVec m → Transcript ar → ℝ≥0∞} {bad : Option Store × Cost → Seen ar → ℝ≥0∞}
    (cases : ∀ l μ, (l.1 = none → n ≤ l.2.steps) →
      1 ≤ (l.1.elim 0 fun D => g (D.result m) μ.1) + bad l μ ∨ n ≤ pay M 1 F l μ) :
    1 ≤ (K.avg P ps n input fun r => g r.out r.side) + val (drawn K) (cutRun ar P ps 0 n input) bad
        (Seen.start ar 0) +
      (n : ℝ≥0∞)⁻¹ * (startCost(P, ps) + (p + 1) * B) := by
  have all := all_ptree (Θ := ar.qsig) (w := 0) (.root P 0 id 0 (.start ps input)) n
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (h.val_le (n := n) ..) _))
  rw [avg_eq_val_cutRun fun r _ _ => g r, ← averages_drawn.val_mul, ← averages_drawn.val_add, ← averages_drawn.val_add]
  refine (val_drawn_one all.total).ge.trans (val_drawn_mono_of_price fun es l path μ paid => ?_)
  have unit : (n : ℝ≥0∞)⁻¹ * n = 1 := ENNReal.inv_mul_cancel (by simpa using hn.ne') (by simp)
  have dear (spent : (n : ℝ≥0∞) ≤ startCost(P, ps) + (p + 1) * pay M 1 F l μ) {a : ℝ≥0∞} :
      1 ≤ a + (n : ℝ≥0∞)⁻¹ * (startCost(P, ps) + (p + 1) * pay M 1 F l μ) :=
    (unit.ge.trans (mul_le_mul_right spent _)).trans le_add_self
  obtain ended | spent := cases l μ (all.path path)
  · by_cases time : startCost(P, ps) + l.2.steps + price μ.1 ≤ n
    · simp only [time, ite_true]; exact ended.trans le_self_add
    · have calls := (weight_le_steps hp _ n).path path
      have late : n ≤ startCost(P, ps) + (p + 1) * l.2.steps := by
        rw [paid, price_nil] at time
        rw [Nat.add_mul]
        omega
      exact dear (le_trans (by exact_mod_cast late) (add_le_add le_rfl (mul_le_mul_right steps_le_pay _)))
  · exact dear (spent.trans ((le_mul_of_one_le_left' le_add_self).trans le_add_self))

/-- A program whose expected number of steps is finite halts with probability one. -/
theorem Priced.tendsto_avg_halts (hp : ∀ o, ar.price o ≤ p)
    (h : Priced P ps input M (drawn K) 1 F (Seen.start ar 0) B 0)
    (fin : B ≠ ⊤) : Tendsto (fun n => K.avg (m := m) P ps n input fun _ => 1) atTop (𝓝 1) := by
  have lim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) (ENNReal.Tendsto.mul_const
    (b := startCost(P, ps) + (p + 1) * B) ENNReal.tendsto_inv_nat_nhds_zero (.inr (by finiteness)))
    (.inl ENNReal.one_ne_top)
  rw [zero_mul, tsub_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ((eventually_gt_atTop 0).mono fun n hn => ?_)
    (.of_forall fun n => Tape.avg_le fun _ => le_rfl)
  have markov := h.one_le_avg_add (m := m) hp hn (g := fun _ _ => 1) (bad := fun _ _ => 0) fun ⟨o, κ⟩ μ spent => by
    cases o
    exacts [.inr (le_pay.trans' (by simpa using spent rfl)), .inl le_self_add]
  rw [le_zero_iff.1 (averages_drawn.val_le_const fun _ _ _ _ => le_rfl), add_zero] at markov
  exact tsub_le_iff_right.2 markov

theorem Priced.avg_cost_le (hp : ∀ o, ar.price o ≤ p) (h : Priced P ps input M (drawn K) 1 F (Seen.start ar 0) B 0)
    (n : ℕ) :
    (K.avg (m := m) P ps n input fun r => r.cost) ≤ startCost(P, ps) + (p + 1) * B :=
  (avg_le_val hp (f := fun _ k _ => k) fun _ _ _ _ _ _ hk =>
    le_trans (by exact_mod_cast hk) (add_le_add le_rfl (mul_le_mul_right steps_le_pay _))).trans (h.val_le ..)

omit [DecidableEq Ω] in
theorem Priced.to_drawn (hP : P.classical) {F : List Bool → Transcript ar → ℝ≥0∞}
    (h : Priced P ps input M (logged K) τ F [] B) :
    Priced P ps input M (drawn K) τ (fun l μ => F l μ.1) (Seen.start ar 0) B :=
  fun n => (worth_eq_val_logged (classical_cutRun hP) (pay M τ F) [] _).trans_le (h n)

end QL.Tape
