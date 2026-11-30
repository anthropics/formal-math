/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Coupling.Functional
public import QL.Prob.Tail.Successes
import QL.Prob.Pmf.Bits

/-! # A count that grows with a given conditional probability

A count never falls and, until it is large enough, grows in each round with probability at least `p` given the earlier
rounds. Two arguments bound the probability that it stays small: the comparison with independent trials, and the union
bound over blocks of rounds. The rounds are expectations: those of algorithms, of discrete laws, or of measures. -/

public section

open scoped ENNReal

namespace QL.Expect

variable {β σ : Type} {I : σ → Prop} {len : σ → ℕ} {D : Set ℕ} {ν : PMF Bool} {r : ℝ≥0∞} {s : σ} {A : Expect σ}
  {k : β → σ → Expect σ} {l : List β}

/-- The round `A` from the state `s` keeps `I` and does not lower `len`; if `len s` is in `D`, it fails to raise `len`
with probability at most `r`. -/
structure Grows (I : σ → Prop) (len : σ → ℕ) (D : Set ℕ) (r : ℝ≥0∞) (s : σ) (A : Expect σ) : Prop where
  affine : A.Affine
  keep : ∀ f g, (∀ s', I s' → len s ≤ len s' → f s' ≤ g s') → A f ≤ A g
  grow : len s ∈ D → (A.pr fun s' => ¬len s < len s') ≤ r

theorem Grows.le_const (h : Grows I len D r s A) {f : σ → ℝ≥0∞} {y} (hf : ∀ s', I s' → len s ≤ len s' → f s' ≤ y) :
    A f ≤ y := (h.keep f _ hf).trans (by simpa using h.affine (fun _ => y) 0 0 y ENNReal.zero_ne_top (by simp))

/-- A function that is at most `y` where the count has grown, and at most `x + y` elsewhere. -/
private theorem Grows.le_of_two (h : Grows I len D r s A) (mem : len s ∈ D) {f : σ → ℝ≥0∞} {x y} (hx : x ≠ ∞)
    (same : ∀ s', I s' → len s = len s' → f s' ≤ x + y) (grown : ∀ s', I s' → len s < len s' → f s' ≤ y) :
    A f ≤ x * r + y := by
  classical
  calc A f ≤ A fun s' => x * (if ¬len s < len s' then 1 else 0) + y := h.keep _ _ fun s' hs' le => by
        obtain e | lt := le.eq_or_lt
        exacts [by simpa [e] using same s' hs' e, by simpa [lt] using grown s' hs' lt]
    _ ≤ x * (A.pr fun s' => ¬len s < len s') + y := h.affine _ _ _ _ hx fun _ => by congr!
    _ ≤ _ := by grw [h.grow mem]

/-! ## The comparison with independent trials -/

/-- The probability that the count stays in `D` if it starts at `i` and grows by the successes of `N` trials. -/
private noncomputable def stays (D : Set ℕ) (ν : PMF Bool) (N i : ℕ) : ℝ := (ν.successes N).prob {j | i + j ∈ D}

private theorem stays_anti (hD : IsLowerSet D) (N : ℕ) : Antitone (stays D ν N) :=
  fun _ _ le => PMF.pr_mono _ fun _ => hD (Nat.add_le_add_right le _)

private theorem Grows.le_stays (hD : IsLowerSet D) (h : Grows I len D (.ofReal (1 - ν.real true)) s A) {N : ℕ}
    {f : σ → ℝ≥0∞} (hf : ∀ s', I s' → f s' ≤ .ofReal (stays D ν N (len s'))) :
    A f ≤ .ofReal (stays D ν (N + 1) (len s)) := by
  by_cases mem : len s ∈ D
  swap
  · refine (h.le_const fun s' hs' le => (hf s' hs').trans_eq ?_).trans zero_le
    have out (j) : len s' + j ∉ D := fun hj => mem (hD (le.trans (Nat.le_add_right ..)) hj)
    simp [stays, out]
  set x := stays D ν N (len s)
  set y := stays D ν N (len s + 1)
  have hy : 0 ≤ y := PMF.pr_nonneg ..
  have gap : 0 ≤ x - y := sub_nonneg.2 (stays_anti hD N (Nat.le_succ _))
  have fails : 0 ≤ 1 - ν.real true := sub_nonneg.2 (ν.real_le_one true)
  calc A f ≤ .ofReal (x - y) * .ofReal (1 - ν.real true) + .ofReal y :=
        h.le_of_two mem ENNReal.ofReal_ne_top
          (fun s' hs' e => (hf s' hs').trans_eq (by rw [← ENNReal.ofReal_add gap hy, sub_add_cancel, ← e]))
          fun s' hs' lt => (hf s' hs').trans (ENNReal.ofReal_le_ofReal (stays_anti hD N lt))
    _ = .ofReal (ν.real true * y + (1 - ν.real true) * x) := by
        rw [← ENNReal.ofReal_mul gap, ← ENNReal.ofReal_add (mul_nonneg gap fails) hy]
        ring_nf
    _ = _ := by simp only [x, y, stays, PMF.pr_successes_succ, Set.mem_ofPred_eq, add_assoc, add_comm 1]

theorem pr_rounds_le (hD : IsLowerSet D) (h : ∀ x ∈ l, ∀ s, I s → Grows I len D (.ofReal (1 - ν.real true)) s (k x s))
    (hs : I s) : (rounds k l s).pr (len · ∈ D) ≤ .ofReal ((ν.successes l.length).prob {j | len s + j ∈ D}) := by
  induction l generalizing s with
  | nil => by_cases mem : len s ∈ D <;> simp [pr, rounds, PMF.prob, mem]
  | cons x l ih =>
    exact (h x List.mem_cons_self s hs).le_stays hD fun s' => ih fun y hy => h y (List.mem_cons_of_mem x hy)

/-! ## Blocks of rounds -/

/-- A block of `n` rounds fails to raise the count with probability at most `r ^ n`. -/
private theorem Grows.block (hr : r ≠ ∞) (h : ∀ x ∈ l, ∀ s, I s → Grows I len D r s (k x s)) (hs : I s) :
    Grows I len D (r ^ l.length) s (rounds k l s) := by
  induction l generalizing s with
  | nil => exact ⟨fun _ _ _ _ _ le => le s, fun _ _ le => le s hs le_rfl, fun _ => by simp [pr, rounds]⟩
  | cons x l ih =>
    have first := h x List.mem_cons_self s hs
    have rest {s'} := ih (s := s') fun y hy => h y (List.mem_cons_of_mem x hy)
    refine ⟨fun f g x y hx le => (first.keep _ _ fun s' hs' _ => (rest hs').affine f g x y hx le).trans
      (first.affine _ _ x y hx fun _ => le_rfl), fun f g le => first.keep _ _ fun s' hs' le' =>
        (rest hs').keep f g fun s'' hs'' le'' => le s'' hs'' (le'.trans le''), fun mem => ?_⟩
    rw [List.length_cons, pow_succ, ← add_zero (_ * r)]
    refine first.le_of_two mem (ENNReal.pow_ne_top hr) (fun s' hs' e => ?_) fun s' hs' lt => ?_
    · rw [add_zero, e]
      exact (rest hs').grow (e ▸ mem)
    · exact (rest hs').le_const fun _ _ le => by simp [lt.trans_le le]

/-- P01, proofs of Propositions 3.8 (Step 3), 7.4 (Step 2) and 30.1: if the count is less than `m` at
the end of `j ≥ m - len s` blocks of `n` rounds, there is a block that begins with a count less than `m` and does not
raise it; the union bound over the blocks. -/
theorem pr_rounds_lt_blocks {m n j : ℕ} (hr : r ≠ ∞) (h : ∀ x ∈ l, ∀ s, I s → Grows I len (Set.Iio m) r s (k x s))
    (hs : I s) (enough : m ≤ len s + j) (hl : j * n ≤ l.length) : (rounds k l s).pr (len · < m) ≤ j * r ^ n := by
  have reached {l s} (h : ∀ x ∈ l, ∀ s, I s → Grows I len (Set.Iio m) r s (k x s)) (hs : I s) (le : m ≤ len s) :
      (rounds k l s).pr (len · < m) ≤ 0 := (Grows.block hr h hs).le_const fun _ _ le' => by simp [le.trans le']
  induction j generalizing l s with
  | zero => exact (reached h hs enough).trans zero_le
  | succ j ih =>
    obtain le | lt := le_or_gt m (len s)
    · exact (reached h hs le).trans zero_le
    rw [add_one_mul] at hl
    have later x (hx : x ∈ l.drop n) := h x (List.mem_of_mem_drop hx)
    have first := Grows.block hr (fun x (hx : x ∈ l.take n) => h x (List.mem_of_mem_take hx)) hs
    rw [pr, ← l.take_append_drop n, rounds_append]
    refine (first.le_of_two lt ENNReal.one_ne_top (fun s' hs' _ => le_add_right ?_)
      fun s' hs' lt => ih later hs' (by omega) (by simp; omega)).trans_eq ?_
    · exact (Grows.block hr later hs').le_const fun _ _ _ => by split <;> simp
    · rw [List.length_take, min_eq_left (by omega), Nat.cast_succ, add_mul, add_comm]

end QL.Expect

namespace PMF

open QL Expect

variable {β σ : Type} {I : σ → Prop} {len : σ → ℕ} {D : Set ℕ} {p : ℝ}

theorem grows_lex {μ : PMF σ} {s : σ} (keep : ∀ s' ∈ μ.support, I s' ∧ len s ≤ len s')
    (grow : len s ∈ D → p ≤ μ.prob {s' | len s < len s'}) : Grows I len D (.ofReal (1 - p)) s μ.lex :=
  ⟨affine_lex _, fun _ _ le => tsum_mul_mono fun s' hs' => le s' (keep s' hs').1 (keep s' hs').2, fun mem =>
    (pr_lex ..).trans_le (ENNReal.ofReal_le_ofReal ((pr_compl _ {s' | len s < len s'}).trans_le
      (sub_le_sub_left (grow mem) 1)))⟩

/-- The comparison with independent trials, for a chain of discrete laws. -/
theorem pr_foldlM_le {f : σ → β → PMF σ} {l : List β} (hD : IsLowerSet D) (hp : p ∈ Set.Icc 0 1)
    (keep : ∀ x ∈ l, ∀ s, I s → ∀ s' ∈ (f s x).support, I s' ∧ len s ≤ len s')
    (grow : ∀ x ∈ l, ∀ s, I s → len s ∈ D → p ≤ (f s x).prob {s' | len s < len s'}) {s : σ} (hs : I s) :
    (l.foldlM f s).prob {s' | len s' ∈ D} ≤ ((bernoulliReal p).successes l.length).prob {j | len s + j ∈ D} := by
  rw [← ENNReal.ofReal_le_ofReal_iff (pr_nonneg ..), ← pr_lex, lex_foldlM]
  exact pr_rounds_le hD
    (fun x hx s hs => (real_bernoulliReal hp).1.symm ▸ grows_lex (keep x hx s hs) (grow x hx s hs)) hs

end PMF
