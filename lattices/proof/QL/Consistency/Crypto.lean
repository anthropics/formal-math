/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Bridge
public import QLStatement.Base.Tie.Party.Course
import QL.Close.Party.Code
import QL.Quantum.Texts.Close.QPT
import QL.Prob.Uniform.Coins
import QL.Text.Party.Laws
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Prob.Test.Planted

/-! # The trusted notions of efficiency and security are neither empty nor trivial

Small members and non-members of the classes; games; the cases in which a notion says nothing. -/

public section

namespace QL.Cryptography.Consistency

open Crypto Process

/-! ## Members -/

/-- The tape of `n` fair bits is what the calls for coins return in the texts of algorithms. -/
theorem coins_eq_fairBits (n : ℕ) : coins n = (fairBits n).map List.ofFn := coins_eq_uniform n

/-! ## Non-members -/

private theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = .pure b) : a = b :=
  PMF.eq_of_mem_support_pure (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)

/-- A function that is a positive constant from some point on is not negligible. -/
theorem not_negligible_of_eventually {ε : ℕ → ℝ} {c : ℝ} (pos : 0 < c) (large : ∀ᶠ n in Filter.atTop, ε n = c) :
    ¬Negligible ε :=
  have ⟨_, h⟩ := Filter.eventually_atTop.1 large
  Crypto.not_negligible_of_le pos fun n le => (h n le).ge

/-- The uniform law on three points is not sampled exactly. -/
theorem not_ppt_three : ¬PPT unary fun _ => PMF.uniformOfFintype (Fin 3) := by
  rintro ⟨_, _, c, f, -, e⟩
  have third := congrArg (PMF.prob · {0}) (e 0)
  simp only [coins_eq_uniform, PMF.pr_map, PMF.pr_uniform_natCard, Nat.card_unique, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at third
  field_simp at third
  exact absurd (Nat.prime_three.dvd_of_dvd_pow (m := 2) ⟨_, (one_mul _).symm.trans (mod_cast third)⟩) (by decide)

/-! ## Games -/

/-- With the bit in hand, the advantage in guessing it is the greatest possible. -/
theorem guessAdv_told : guessAdvantage .pure = 1 / 2 := by simp [guessAdv_eq]

/-- Without information on the bit there is no advantage. -/
theorem guessAdv_blind (μ : PMF Bool) : guessAdvantage (fun _ => μ) = 0 := by simp [guessAdv_eq]

theorem not_same_ret : ¬(ret true : Process (functionInterface Unit Bool) Bool).Same (ret false) := fun h => by
  simpa using pure_inj (h Unit (fun _ _ => .pure (true, ())) ())

theorem not_same_ask : ¬(ask () fun _ => ret () : Process (functionInterface Unit Bool) Unit).Same (ret ()) :=
  fun h => by
  have same := h Bool (fun _ _ => .pure (true, true)) false
  simpa using pure_inj (by simpa using same : PMF.pure ((), true) = .pure ((), false))

/-! ## Where a notion says nothing -/

/-- If one query has no answer, there is no challenger. -/
theorem same_of_isEmpty {S : Interface} {α : Type} {q₀} [IsEmpty (S.Answer q₀)] (t t' : Process S α) :
    t.Same t' := fun _ h s =>
  isEmptyElim (h q₀ s).support_nonempty.some.1

/-- An example: a possible branch puts a query without an allowed answer, so no challenger keeps to these answers. -/
theorem near_of_unanswered : Process.Near (S := functionInterface Unit Unit) (fun _ _ => False) 0 (ret true)
    (draw fair fun b => bif b then ret true else ask () fun _ => ret false) where
  next _ _ h := ⟨true, by simp [fair], h⟩
  tv_le _ h s within := (within false (by simp [fair]) _ (h () s).support_nonempty.some_mem).1.elim

/-! ## Quantum algorithms -/

/-- One Hadamard gate. -/
def hadamard : Common.QuantumCircuit :=
  ⟨0, 1, 0, [.inl ⟨.h, fun _ => 0, Function.injective_of_subsingleton (α := Fin 1) _⟩]⟩

private theorem wf_hadamard : hadamard.WellFormed := ⟨fun _ _ _ _ => Nat.zero_le _, List.pairwise_singleton ..⟩

private theorem prob_hadamard (y) : hadamard.prob (fun _ => false) y = 1 / 2 := by
  have amplitude (u : BitVec 1) : ‖(onQubits Crypto.Gate.h.mat fun _ => 0).mulVec (Pi.single 0 1) u‖ ^ 2 = 1 / 2 := by
    rw [Matrix.mulVec_single_one]
    simp [onQubits, Crypto.Gate.mat]
  have no_work {M : Type} [AddCommMonoid M] (f : BitVec hadamard.otherQubits → M) : ∑ h, f h = f 0 :=
    Fintype.sum_eq_single _ fun h hh => (hh (BitVec.of_length_zero.trans BitVec.of_length_zero.symm)).elim
  have no_input : Unique (Fin hadamard.inputQubits → Bool) := inferInstanceAs (Unique (Fin 0 → Bool))
  rw [← amplitude (hadamard.join [] (.ofFn y) 0)]
  simp only [Common.QuantumCircuit.prob, no_work, Fintype.sum_unique]
  exact add_zero _

/-- Its outcome is a fair bit. -/
theorem outcome_hadamard : outcome hadamard = fair.map ([·]) := by
  let row (b : Bool) (_ : Fin hadamard.outputQubits) := b
  have inj : row.Injective := fun _ _ h => congrFun h ⟨0, one_pos⟩
  have law : hadamard.law (fun _ => false) = fair.map row := PMF.ext_real fun y => by
    obtain ⟨b, rfl⟩ : ∃ b, row b = y := ⟨_, funext fun i => congrArg y (Subsingleton.elim (α := Fin 1) ⟨0, one_pos⟩ i)⟩
    rw [Common.QuantumCircuit.law_real wf_hadamard, prob_hadamard, PMF.real_map_of_injective _ inj]
    simp [fair, PMF.real]
  rw [outcome, law, PMF.map_comp]
  rfl

/-- A fair bit is sampled in quantum polynomial time. -/
theorem qpt_fair : QPT unary fun _ => fair := by
  have read : fair = (outcome hadamard).map (·.headD false) := by
    rw [outcome_hadamard, PMF.map_comp]
    exact (PMF.map_id _).symm
  have seen := Poly.given (ι := Σ _ : ℕ, {y // y ∈ (outcome hadamard).support}) (x := fun p => (unary p.1, p.2.1))
  exact ⟨fun _ => hadamard, fun _ y => y.headD false, (Poly.const _).fp, fun _ => ⟨wf_hadamard, read⟩,
    (seen.snd.list_headD (.const false)).fp⟩

end QL.Cryptography.Consistency
