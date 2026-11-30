/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.P03.Lemmas.Descent
public import QL.P03.Descent.Chol
import QL.Text.Alg.Value.Compute
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Text.Alg.Law.Chance
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 3, Section 15.1: the algorithm Descent

The number `a` of a round is `a₀ + i` with an integer `i ≥ 1`; `T i` is the rational number `2^t` of this round. -/

public section

namespace QL.P03

open P02 Euclid Real Matrix
open scoped ENNReal

variable {n : ℕ} {S : Interface}

section
variable {R : List (QVec n) → ℚ → Alg S (Option (TransOut n))} {g g' : ℝ} {j K : ℕ}
  {P : List (QVec n) → ℕ → Alg S (Option (List (QVec n)))} {T : ℕ → ℚ} {Θ B v : List (QVec n)} {a₀ : ℝ}
  {ans : AllowedAnswers S} {L : Laws S} {A H : EReal} {s s' : DescState n}

private theorem isFull_iff (h : Indep Θ) :
    IsFull (latL Θ) (fam v) ↔ Indep v ∧ v.length = Θ.length ∧ ∀ u ∈ v, u ∈ listSpan ℤ Θ := by
  simp only [mem_spanZ, List.forall_mem_iff_forall_getElem, ← h.rk_latL]
  exact ⟨fun hv => ⟨hv.indep, hv.card, fun i hi => hv.mem ⟨i, hi⟩⟩, fun ⟨indep, card, mem⟩ =>
    ⟨indep, fun i => mem i i.2, card⟩⟩

/-- Fact 1.1 (b) for the vectors of an output of the first kind. -/
private theorem fits_basisFrom {a : ℝ} (hΘ : Indep Θ) (h : IsFull (latL Θ) (fam v))
    (le : ∀ x ∈ v, ‖toSpace x‖ ≤ 2 ^ a) :
    Fits Θ (basisFrom Θ v) a := by
  obtain ⟨indep, card, mem⟩ := (isFull_iff hΘ).1 h
  obtain ⟨indep', lat, -, -, gs, -⟩ := hΘ.basisFrom indep card mem
  refine ⟨⟨indep', lat⟩, gs.trans (maxGramSchmidtNorm_le (by positivity) fun i => ?_)⟩
  exact (norm_gramSchmidtVector_le _ i).trans (le _ (List.getElem_mem i.2))

private theorem level_out {T : ℚ} {a} (h : (level R g g' j Θ B T).Out ans (some a)) : IsOut Θ (g * T) (g' / T) a := by
  obtain ⟨o, -, e⟩ := Alg.out_tries h
  simpa using (Option.filter_eq_some_iff.1 (Alg.out_step.1 e).symm).2

/-- No output of one of the two kinds is found in `j` runs with probability at most `2^(-j)`. -/
theorem prob_level {T : ℚ} (hB : IsBasis (fam B) (latL Θ))
    (h : (R B T).prob L (fun o => ¬∃ a ∈ o, IsOut B (g * T) (g' / T) a) ≤ 1 / 2) :
    (level R g g' j Θ B T).prob L (· = none) ≤ 2⁻¹ ^ j := by
  have same : IsOut B = IsOut Θ := by
    unfold IsOut
    rw [show latL B = latL Θ from hB.spannedLattice_eq]
  refine Alg.prob_tries (le_trans (Alg.prob_mono (t := R B T) ?_) (h.trans_eq (one_div _)))
  rintro _ - e ⟨a, rfl, out⟩
  exact Option.filter_eq_none_iff.1 e a rfl (@decide_eq_true _ (_) (same ▸ out))

/-- PAPER. P03 Section 15: `O(ln (1/ε))` independent repetitions, namely more than `lg (1/ε)`, make the probability that
no output of one of the two kinds is found smaller than `ε`. Runs without end are counted neither in the hypothesis nor
in the conclusion; the algorithms of Definition 15.2 halt. -/
theorem chance_level_lt {K : ∀ q, PMF (S.Answer q)} {T : ℚ} {ε : ℝ} (hB : IsBasis (fam B) (latL Θ))
    (h : (R B T).chance (.fresh K) {o | ¬∃ a ∈ o, IsOut B (g * T) (g' / T) a} ≤ 1 / 2) (hε : 0 < ε)
    (hj : Real.logb 2 (1 / ε) < j) : (level R g g' j Θ B T).chance (.fresh K) {none} < ε := by
  have small : (2⁻¹ : ℝ) ^ j < ε := by logs
  rw [Alg.chance_fresh, ← ENNReal.le_ofReal_iff_toReal_le (Alg.prob_le_one.trans_lt ENNReal.one_lt_top).ne
    (by norm_num), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  refine (Alg.chance_le (L := .one K) (fun _ _ => rfl) (by positivity) ((prob_level hB h).trans_eq ?_)).trans_lt small
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The outputs of a round. -/
private theorem round_out {y} (h : (descentRound R g g' j P T Θ s).Out ans y) :
    s.round = 0 ∧ y = .inr (some (.inl s.last)) ∨
      1 ≤ s.round ∧ ∃ o, (∀ a ∈ o, IsOut Θ (g * T s.round) (g' / T s.round) a) ∧ y = s.next Θ o := by
  replace h := Alg.out_step_bind.1 h
  split at h
  · exact .inl ⟨‹_›, Alg.out_step.1 h⟩
  refine .inr ⟨Nat.one_le_iff_ne_zero.2 ‹_›, ?_⟩
  obtain ⟨_ | B', -, h⟩ := h
  · exact ⟨none, nofun, h⟩
  · obtain ⟨t, ht, o, out, h⟩ := h
    exact ⟨o, fun a e => level_out (e ▸ Alg.out_step.1 ht ▸ out), Alg.out_step.1 h⟩

variable (g g' T Θ B a₀ K s) in
/-- The invariant of the loop: new bases come from `Θ` and vectors that pass the norm test. -/
private structure Inv : Prop where
  le : s.round ≤ K
  fits : Fits Θ s.basis (a₀ + s.round)
  origin : s = (K, B, []) ∨ s.round + 1 ≤ K ∧
    IsOut Θ (g * T (s.round + 1)) (g' / T (s.round + 1)) (.inl s.last) ∧ s.basis = basisFrom Θ s.last

private theorem Inv.start (hB : Fits Θ B (a₀ + K)) : Inv g g' K T Θ B a₀ (K, B, []) := ⟨le_rfl, hB, .inl rfl⟩

private theorem Inv.step (hΘ : Indep Θ) (hT : ∀ i, 1 ≤ i → i ≤ K → g * T i ≤ 2 ^ (a₀ + i - 1))
    (h : Inv g g' K T Θ B a₀ s) (o : (descentRound R g g' j P T Θ s).Out ans (.inl s')) :
    Inv g g' K T Θ B a₀ s' ∧ s'.round + 1 = s.round := by
  obtain ⟨-, ⟨⟩⟩ | ⟨one_le, _ | v | y, out, ⟨⟩⟩ := round_out o
  have out : IsOut Θ (g * T s.round) (g' / T s.round) (.inl v) := out _ rfl
  have succ : s.round - 1 + 1 = s.round := Nat.sub_add_cancel one_le
  have short (x) (hx : x ∈ v) : ‖toSpace x‖ ≤ 2 ^ (a₀ + (s.round - 1 : ℕ)) :=
    calc _ ≤ _ := out.2 x hx
      _ ≤ 2 ^ (a₀ + s.round - 1) := hT _ one_le h.le
      _ = _ := by rw [Nat.cast_pred one_le, add_sub_assoc]
  exact ⟨⟨(Nat.sub_le ..).trans h.le, fits_basisFrom hΘ out.1 short, .inr ⟨succ.trans_le h.le, succ.symm ▸ out, rfl⟩⟩,
    succ⟩

theorem descent_sure (hΘ : Indep Θ) (hB : Fits Θ B (a₀ + K)) (hK : 1 ≤ K)
    (hT : ∀ i, 1 ≤ i → i ≤ K → g * T i ≤ 2 ^ (a₀ + i - 1)) :
    (descent R g g' j P T Θ B K).Sure ans fun o => ∀ a ∈ o, Descended Θ a₀ K (fun i => g' / T i) a := by
  refine .loop (Inv g g' K T Θ B a₀) (.start hB) fun s h y o => ?_
  obtain s' | y := y
  · exact (h.step hΘ hT o).1
  obtain ⟨zero, ⟨⟩⟩ | ⟨one_le, _ | v | y, out, ⟨⟩⟩ := round_out o
  · rintro _ ⟨⟩
    obtain rfl | ⟨-, ⟨full, short⟩, -⟩ := h.origin
    · exact absurd zero (Nat.one_le_iff_ne_zero.1 hK)
    · rw [zero] at short
      exact ⟨full, fun x hx => (short x hx).trans ((hT 1 le_rfl hK).trans_eq (by simp))⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
    exact ⟨one_le, h.le, h.fits, out _ rfl⟩

/-- PAPER. P03, after Algorithm 15.4: the two kinds of outputs, items (Linearly independent vectors) and (Basis and dual
vector). -/
theorem descent_kinds (hΘ : Indep Θ) (hB : Fits Θ B (a₀ + K)) (hK : 1 ≤ K) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (hT : ∀ i, 1 ≤ i → i ≤ K →
      0 < T i ∧ a₀ + i - logb 2 g - 1.01 ≤ logb 2 (T i) ∧ logb 2 (T i) ≤ a₀ + i - logb 2 g - 1) :
    (descent R g g' j P T Θ B K).Sure ans fun o => ∀ a ∈ o,
      Descended Θ a₀ K (fun i => 2 ^ (-(a₀ + i) + logb 2 g + logb 2 g' + 1.01 : ℝ)) a := by
  have bounds (i) (lo : 1 ≤ i) (hi : i ≤ K) : g * T i ≤ 2 ^ (a₀ + i - 1) ∧
      g' / T i ≤ 2 ^ (-(a₀ + i) + logb 2 g + logb 2 g' + 1.01 : ℝ) := by
    obtain ⟨pos, lower, upper⟩ := hT i lo hi
    have primal : logb 2 (g * T i) ≤ a₀ + i - 1 := by logs
    have dual : logb 2 (g' / T i) ≤ -(a₀ + i) + logb 2 g + logb 2 g' + 1.01 := by logs
    exact ⟨(logb_le_iff_le_rpow one_lt_two (by positivity)).1 primal,
      (logb_le_iff_le_rpow one_lt_two (by positivity)).1 dual⟩
  refine (descent_sure hΘ hB hK fun i lo hi => (bounds i lo hi).1).mono ?_
  rintro o h (v | ⟨i, C, y⟩) e
  · exact h _ e
  · obtain ⟨lo, hi, fits, mem, ne, short⟩ := h _ e
    exact ⟨lo, hi, fits, mem, ne, short.trans (bounds i lo hi).2⟩

/-- PAPER. P03 (15.1). -/
theorem trivial_bounds {a t h : ℝ} (hB : Indep B) (h0 : B ≠ []) (hgs : maxGramSchmidtNorm (fam B) ≤ 2 ^ a) (hh : 0 ≤ h)
    (ht : a - h - 1.01 ≤ t) : height (fam B) t ≤ h + 1.01 ∧ area (fam B) t ≤ B.length * (h + 1.01) := by
  have hH : height (fam B) t ≤ h + 1.01 :=
    calc height (fam B) t ≤ a - t := by logs [height, hB.maxGramSchmidtNorm_pos h0]
      _ ≤ h + 1.01 := by linarith
  have term (i) : max (profile (fam B) i - t) 0 ≤ h + 1.01 :=
    calc max (profile (fam B) i - t) 0 ≤ max (height (fam B) t) 0 := max_le_max_right _
          (sub_le_sub_right (logb_le_logb_of_le one_lt_two (norm_gs_pos hB i)
            (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i)) t)
      _ ≤ h + 1.01 := max_le hH (by positivity)
  refine ⟨hH, (Finset.sum_le_card_nsmul _ _ _ fun i _ => term i).trans_eq ?_⟩
  rw [nsmul_eq_mul, Finset.card_fin]

/-- Costs `c i` of the rounds add up. -/
private theorem wp_descent_le {E : Fn S ℝ≥0∞} (hE : E.Good ans) {τ : ℝ≥0∞} {c : ℕ → ℝ≥0∞} {f} (hΘ : Indep Θ)
    (hB : Fits Θ B (a₀ + K)) (hT : ∀ i, 1 ≤ i → i ≤ K → g * T i ≤ 2 ^ (a₀ + i - 1))
    (low : ∀ v, f (some (.inl v)) = 0) (h : ∀ s, 1 ≤ s.round → s.round ≤ K → Fits Θ s.basis (a₀ + s.round) →
      (descentStep R g g' j P T Θ s).wp E τ (Sum.elim 0 f) ≤ c s.round) :
    (descent R g g' j P T Θ B K).wp E τ f ≤ τ + ∑ i ∈ Finset.Icc 1 K, (τ + c i) := by
  refine Alg.wp_loop_le_of_inv hE (Inv g g' K T Θ B a₀) (fun s => τ + ∑ i ∈ Finset.Icc 1 s.round, (τ + c i))
    (.start hB) (fun s s' inv o => (inv.step hΘ hT o).1) ?_
  rintro ⟨_ | m, C, v⟩ inv
  · simp [descentRound, low]
  have one_le : 1 ≤ m + 1 := m.succ_pos
  calc _ ≤ τ + (τ + ∑ i ∈ Finset.Icc 1 m, (τ + c i) +
        (descentRound R g g' j P T Θ (m + 1, C, v)).wp E τ (Sum.elim 0 f)) := by
        refine add_le_add_right (Alg.wp_le_add hE ?_) _
        rintro (s' | y) o
        · simp [show s'.round = m from Nat.succ_injective (inv.step hΘ hT o).2]
        · exact le_add_self
    _ ≤ τ + (τ + ∑ i ∈ Finset.Icc 1 m, (τ + c i) + c (m + 1)) := by
        gcongr
        exact h _ one_le inv.le inv.fits
    _ = _ := by rw [Finset.sum_Icc_succ_top one_le]; ring

/-- If in round `i` the procedure `P` fails or returns a basis outside the bounds with probability at most `e i`, then
Descent returns `⊥` with probability at most `K 2^(-j) + ∑ e i`. -/
theorem descent_prob (hΘ : Indep Θ) (hB : Fits Θ B (a₀ + K)) (hR : Transfers L R g g' A H (· = Θ.length))
    (hT : ∀ i, 1 ≤ i → i ≤ K → 0 < T i ∧ g * T i ≤ 2 ^ (a₀ + i - 1)) {e : ℕ → ℝ≥0∞}
    (hP : ∀ i, 1 ≤ i → i ≤ K → ∀ B, Fits Θ B (a₀ + i) → (P B i).prob L (fun o => ¬∃ B' ∈ o,
      IsBasis (fam B') (latL Θ) ∧ area (fam B') (logb 2 (T i)) ≤ A ∧ height (fam B') (logb 2 (T i)) ≤ H) ≤ e i) :
    (descent R g g' j P T Θ B K).prob L (· = none) ≤ K * 2⁻¹ ^ j + ∑ i ∈ Finset.Icc 1 K, e i := by
  have fails (s : DescState n) (lo : 1 ≤ s.round) (hi : s.round ≤ K) (fits : Fits Θ s.basis (a₀ + s.round)) :
      (descentStep R g g' j P T Θ s).prob L (· = .inr none) ≤ e s.round + 2⁻¹ ^ j := by
    refine Alg.prob_bind_le (hP _ lo hi _ fits) fun o _ good => ?_
    obtain ⟨B', ⟨⟩, hB', hA, hH⟩ := not_not.1 good
    have runs := prob_level (j :=
      j) hB' (hR B' _ hB'.indep (hB'.latticeRank_eq.symm.trans hΘ.rk_latL) (hT _ lo hi).1 hA hH)
    refine (Alg.prob_bind_pure _).trans_le ((Alg.prob_mono ?_).trans runs)
    rintro (_ | v | y) - ⟨⟩
    rfl
  refine (wp_descent_le (c := fun i => e i + 2⁻¹ ^ j) (L.good 0) hΘ hB (fun i lo hi => (hT i lo hi).2) (by simp)
    fun s lo hi fits => le_trans (Alg.wp_mono (L.good 0) ?_) (fails s lo hi fits)).trans_eq ?_
  · rintro (_ | _ | _) - <;> simp
  · simp [Finset.sum_add_distrib, add_comm]

/-- At most `K` rounds. -/
theorem descent_wp {p : S.Query → ℝ≥0∞} {τ x y : ℝ≥0∞} (hΘ : Indep Θ) (hB : Fits Θ B (a₀ + K))
    (hT : ∀ i, 1 ≤ i → i ≤ K → g * T i ≤ 2 ^ (a₀ + i - 1))
    (hP : ∀ i, 1 ≤ i → i ≤ K → ∀ B, Fits Θ B (a₀ + i) → (P B i).wp (L.fn p) τ 0 ≤ x)
    (hR : ∀ (i : ℕ) B B', Fits Θ B (a₀ + i) → (P B i).Out L.ans (some B') → (R B' (T i)).wp (L.fn p) τ 0 ≤ y) :
    (descent R g g' j P T Θ B K).wp (L.fn p) τ 0 ≤ τ + K * (τ + x + (j * (y + τ) + τ)) := by
  refine (wp_descent_le (c := fun _ => x + (j * (y + τ) + τ)) (L.good p) hΘ hB hT (fun _ => rfl)
    fun s lo hi fits => ?_).trans_eq (by simp [add_assoc, mul_add])
  rw [Sum.elim_zero_zero]
  refine Alg.wp_bind_le (L.good p) (hP _ lo hi _ fits) ?_
  rintro (_ | B') out
  exacts [zero_le, Alg.wp_tries (hR _ _ B' fits out)]

/-- The basis `C` of a round is the input `B` or is computed from vectors of norm at most `b`. -/
@[expose] def Arises (Θ B : List (QVec n)) (b : ℝ) (C : List (QVec n)) : Prop :=
  C = B ∨ ∃ v, IsFull (latL Θ) (fam v) ∧ (∀ x ∈ v, ‖toSpace x‖ ≤ b) ∧ C = basisFrom Θ v

theorem descent_asks {ok : S.Query → Prop} {Q : ℕ → List (QVec n) → Prop} (hΘ : Indep Θ) (hB : Fits Θ B (a₀ + K))
    (hT : ∀ i, 1 ≤ i → i ≤ K → g * T i ≤ 2 ^ (a₀ + i - 1))
    (hP : ∀ i, 1 ≤ i → i ≤ K → ∀ C, Fits Θ C (a₀ + i) → Arises Θ B (2 ^ (a₀ + K)) C →
      (P C i).Abides ans ok fun o => ∀ B' ∈ o, Q i B')
    (hR : ∀ i, 1 ≤ i → i ≤ K → ∀ B', Q i B' → (R B' (T i)).Asks ans ok) : (descent R g g' j P T Θ B K).Asks ans ok := by
  refine .loop (Inv g g' K T Θ B a₀) (.start hB) (fun s s' inv o => (inv.step hΘ hT o).1) ?_
  rintro ⟨_ | m, C, v⟩ inv
  · exact .bind .step fun _ _ => .step
  have arises : Arises Θ B (2 ^ (a₀ + K)) C := by
    refine inv.origin.imp (congrArg DescState.basis) fun ⟨le, out, e⟩ => ⟨v, out.1, fun x hx => ?_, e⟩
    exact (out.2 x hx).trans ((hT _ (Nat.succ_pos _) le).trans (by logs))
  obtain ⟨sure, asks⟩ := hP _ m.succ_pos inv.le C inv.fits arises
  refine .bind .step fun _ _ => asks.bind ?_
  rintro (_ | B') o
  · exact .pure
  · refine .bind .step fun t ht => .bind (.tries (.bind ?_ fun _ _ => .step)) fun _ _ => .step
    exact Alg.out_step.1 ht ▸ hR _ m.succ_pos inv.le B' (sure _ o _ rfl)

end

/-! ## Running times -/

variable {Γ : Ctx} {n j K : Γ.ι → ℕ} {Θ B v : ∀ i, List (QVec (n i))} {x : ∀ i, QVec (n i)} {b b' g g' : Γ.ι → ℝ}

@[poly] theorem Poly.isFull (hΘ : Poly Γ Θ) (hv : Poly Γ v) (h : ∀ i, Indep (Θ i)) :
    Poly Γ fun i => IsFull (latL (Θ i)) (fam (v i)) := by
  simp only [isFull_iff (h _)]
  poly

theorem poly_basisFrom_of_isFull (hn : PolyU Γ n) (hΘ : Poly Γ Θ) (hv : Poly Γ v) (h : ∀ i, Indep (Θ i))
    (full : ∀ i, IsFull (latL (Θ i)) (fam (v i))) : Poly Γ fun i => basisFrom (Θ i) (v i) :=
  have spec i := (isFull_iff (h i)).1 (full i)
  poly_basisFrom hn hΘ hv h (fun i => (spec i).1) (fun i => (spec i).2.1) fun i => (spec i).2.2

variable (Γ Θ) in
/-- The basis `Θ` of `X` is at hand, with its Gram matrix, its dual basis and the lattices `X` and `X^*`. -/
structure BasisAtHand : Prop where
  dim : PolyU Γ n
  basis : Poly Γ Θ
  gram : Poly Γ fun i => gramL (Θ i)
  dualRows : Poly Γ fun i => (Common.dualOf (rowsOf (Θ i))ᵀ)ᵀ
  lattice : Poly Γ fun i => listSpan ℤ (Θ i)
  dual : Poly Γ fun i => listSpan ℤ (dualL (Θ i))
  indep : ∀ i, Indep (Θ i)

namespace BasisAtHand

local_rules [le] BasisAtHand

/-- These objects are computed once, before the text `t` is carried out. -/
theorem first {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {α : Γ.ι → Type}
    [∀ i, Enc (α i)] {t : ∀ i, Alg (S i) (α i)} (hn : PolyU Γ n) (hΘ : Poly Γ Θ) (h : ∀ i, Indep (Θ i))
    (rest : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → BasisAtHand Δ (fun j => Θ (φ j)) →
      Brisk Δ (fun j => ans (φ j)) fun j => t (φ j)) : Brisk Γ ans t :=
  Feas.share (poly_gramL hΘ) fun gram =>
    Feas.share (poly_dualRows_of_gram hn.weaken hΘ.weaken gram) fun rows =>
      Feas.share (poly_spanZ hn.weaken⁺ hΘ.weaken⁺) fun lattice =>
        Feas.share (poly_spanZ hn.weaken⁺ rows.rows.ofFn_fun.weaken) fun dual => rest Ctx.Le.refl.ext⁺
          ⟨hn.weaken⁺, hΘ.weaken⁺, gram.weaken⁺, rows.weaken⁺, lattice.weaken, dual, fun _ => h _⟩

variable (kept : BasisAtHand Γ Θ)
include kept

theorem isFull (hv : Poly Γ v) : Poly Γ fun i => IsFull (latL (Θ i)) (fam (v i)) := by
  have members : Poly Γ fun i => ∀ u ∈ v i, u ∈ listSpan ℤ (Θ i) :=
    hv.list_forall (Poly.var.zmem kept.lattice.weaken fun _ => fg_listSpan _)
  simp only [isFull_iff (kept.indep _)]
  poly [kept.basis]

theorem mem_dual (hx : Poly Γ x) : Poly Γ fun i => toSpace (x i) ∈ Euclid.dual (latL (Θ i)) :=
  (hx.zmem kept.dual fun _ => fg_listSpan _).congr fun i => by
    rw [mem_spanZ, (Indep.latL_dualL (kept.indep i)).2]

/-- After Definition 15.2: it can be decided in polynomial time whether an output is of one of the two kinds. -/
theorem isOut {o : ∀ i, TransOut (n i)} (hb : PolyRad Γ b) (hb' : PolyRad Γ b') (ho : Poly Γ o) :
    Poly Γ fun i => IsOut (Θ i) (b i) (b' i) (o i) := by
  unfold IsOut
  refine .sum_elim ho (.and' ((kept.le Ctx.Le.refl.ext).isFull .var) (by poly))
    (.and' ((kept.le Ctx.Le.refl.ext).mem_dual .var) (by poly))

theorem basisFrom (hv : Poly Γ v) (full : ∀ i, IsFull (latL (Θ i)) (fam (v i))) :
    Poly Γ fun i => basisFrom (Θ i) (v i) :=
  have spec i := (isFull_iff (kept.indep i)).1 (full i)
  poly_basisFrom_of kept.dim kept.basis hv kept.indep (fun i => (spec i).1) (fun i => (spec i).2.1)
    (fun i => (spec i).2.2) kept.gram kept.dualRows

private theorem basisFrom_full : Poly (Γ.ext (fun i => List (QVec (n i))) fun i v => IsFull (latL (Θ i)) (fam v))
    fun p => P02.basisFrom (Θ p.1) p.2.1 := (kept.le Ctx.Le.refl.ext).basisFrom .var (·.2.2)

private theorem next {s : ∀ i, DescState (n i)} {o : ∀ i, Option (TransOut (n i))} (hs : Poly Γ s) (ho : Poly Γ o)
    (full : ∀ i v, o i = some (.inl v) → IsFull (latL (Θ i)) (fam v)) : Poly Γ fun i => (s i).next (Θ i) (o i) := by
  unfold DescState.next
  refine .option_elim ho (.inr .none) (.sum_elim .var (.inl (.mk (by poly) (.mk ?_ .var))) (by poly))
  exact Poly.feed (f := fun i => P02.basisFrom (Θ i)) kept.basisFrom_full Ctx.Le.refl.ext⁺ .var
    fun ⟨⟨i, a, e⟩, v, (e' : a = .inl v)⟩ => full i v (e' ▸ e)

end BasisAtHand

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {R : ∀ i, List (QVec (n i)) → ℚ → Alg (S i) (Option (TransOut (n i)))}
  {P : ∀ i, List (QVec (n i)) → ℕ → Alg (S i) (Option (List (QVec (n i))))} {T : Γ.ι → ℕ → ℚ} {a₀ : Γ.ι → ℝ}

section
variable (kept : BasisAtHand Γ Θ) (hg : PolyRad Γ g)
include kept hg

/-- The states of the loop are of polynomial size. -/
private theorem small_inv (hB : Poly Γ B) (hK : Poly Γ K)
    (hT : Poly (Γ.ext (fun _ => ℕ) fun i m => 1 ≤ m ∧ m ≤ K i) fun p => T p.1 p.2.1) :
    Small Γ (fun i => DescState (n i)) fun i => Inv (g i) (g' i) (K i) (T i) (Θ i) (B i) (a₀ i) := by
  have rounds : Small Γ (fun _ => ℕ) fun i m => 1 ≤ m ∧ m ≤ K i := (Small.nat_le hK).mono fun _ _ => And.right
  have vectors : Small Γ (fun i => List (QVec (n i))) fun i v => ∃ m, (1 ≤ m ∧ m ≤ K i) ∧
      IsOut (Θ i) (g i * T i m) (g' i / T i m) (.inl v) := by
    have bound := ((hg.weaken.mul (.ratCast hT)).pow (.un_const 2)).natCeil.rat_natCast
    refine (rounds.bind ((small_short kept.dim.weaken kept.basis.weaken bound).list
      (PBd.length kept.basis).weaken)).mono fun i v ⟨m, hm, full, short⟩ => ?_
    obtain ⟨-, card, mem⟩ := (isFull_iff (kept.indep i)).1 full
    refine ⟨m, hm, card.le, fun u hu => ⟨mem u hu, (Rat.cast_le (K := ℝ)).1 ?_⟩⟩
    grw [← norm_vecR_sq, Rat.cast_natCast, ← Nat.le_ceil, short u hu]
  have bases := vectors.image (f := fun i v => (basisFrom (Θ i) v, v))
    (.mk (kept.basisFrom_full.extMono fun _ _ ⟨_, _, out⟩ => out.1) .var)
  refine ((Small.nat_le hK).prod ((hB.mk .nil).small.or bases)).mono fun i s inv => ⟨inv.le, ?_⟩
  exact inv.origin.imp (congrArg Prod.snd) fun ⟨le, out, e⟩ => ⟨_, ⟨_, ⟨Nat.succ_pos _, le⟩, out⟩, Prod.ext e rfl⟩

variable (hg' : PolyRad Γ g') (hj : PolyU Γ j)
include hg' hj

/-- Step 1 (ii) of Algorithm 15.4. -/
private theorem brisk_level {T : Γ.ι → ℚ} (hT : Poly Γ T) (hR : Brisk Γ ans fun i => R i (B i) (T i)) :
    Brisk Γ ans fun i => level (R i) (g i) (g' i) (j i) (Θ i) (B i) (T i) := by
  refine .tries hj (hR.bind (.step _ (Poly.option_filter .var ?_)))
  exact (kept.le Ctx.Le.refl.ext⁺).isOut (hg.mul (.ratCast hT)).weaken⁺ (hg'.div (.ratCast hT)).weaken⁺ .var

private theorem brisk_step {s : ∀ i, DescState (n i)} (hs : Poly Γ s) (hT : Poly Γ fun i => T i (s i).round)
    (hP : Brisk Γ ans fun i => P i (s i).basis (s i).round)
    (hR : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℚ) fun i p =>
      (P i (s i).basis (s i).round).Out (ans i) (some p.1) ∧ p.2 = T i (s i).round) (fun p => ans p.1)
      fun p => R p.1 p.2.1.1 p.2.1.2) :
    Brisk Γ ans fun i => descentStep (R i) (g i) (g' i) (j i) (P i) (T i) (Θ i) (s i) := by
  have runs := brisk_level (Γ := Γ.ext _ _) (R := fun p => R p.1) (kept.le Ctx.Le.refl.ext) hg.weaken hg'.weaken
    hj.weaken Poly.var.snd hR
  refine hP.bind (.optionCases .var (.pure (.inr .none)) (Feas.step_share hT.weaken⁺ fun number => .bind ?_
    (.step _ ?_)))
  · exact Feas.feed (f := fun i (p : _ × ℚ) => level (R i) (g i) (g' i) (j i) (Θ i) p.1 p.2) runs
      Ctx.Le.refl.ext⁺ (Poly.var.weaken.mk number) fun ⟨⟨⟨_, o, out⟩, C, (e : o = some C)⟩, _⟩ => ⟨e ▸ out, rfl⟩
  · exact (kept.le Ctx.Le.refl.ext⁺).next hs.weaken⁺ .var fun p v e => (level_out (a := .inl v) (e ▸ p.2.2)).1

end

/-- Algorithm 15.4. `Q i m` is what is known of the bases that `P` returns in round `m`. -/
theorem BasisAtHand.descent {Q : ∀ i, ℕ → List (QVec (n i)) → Prop} (kept : BasisAtHand Γ Θ) (hB : Poly Γ B)
    (hg : PolyRad Γ g) (hg' : PolyRad Γ g') (hj : PolyU Γ j) (hK : PolyU Γ K)
    (hT : Poly (Γ.ext (fun _ => ℕ) fun i m => 1 ≤ m ∧ m ≤ K i) fun p => T p.1 p.2.1)
    (hP : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℕ) fun i p => 1 ≤ p.2 ∧ p.2 ≤ K i ∧ Fits (Θ i) p.1 (a₀ i + p.2))
      (fun p => ans p.1) fun p => P p.1 p.2.1.1 p.2.1.2)
    (hR : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℚ) fun i p => ∃ m, 1 ≤ m ∧ m ≤ K i ∧ Q i m p.1 ∧ p.2 = T i m)
      (fun p => ans p.1) fun p => R p.1 p.2.1.1 p.2.1.2)
    (fits : ∀ i, Fits (Θ i) (B i) (a₀ i + K i))
    (le : ∀ i m, 1 ≤ m → m ≤ K i → g i * T i m ≤ 2 ^ (a₀ i + m - 1))
    (hQ : ∀ i m, 1 ≤ m → m ≤ K i → ∀ C, Fits (Θ i) C (a₀ i + m) → (P i C m).Sure (ans i) fun o => ∀ B' ∈ o, Q i m B') :
    Brisk Γ ans fun i => descent (R i) (g i) (g' i) (j i) (P i) (T i) (Θ i) (B i) (K i) := by
  let I i := Inv (g i) (g' i) (K i) (T i) (Θ i) (B i) (a₀ i)
  let Δ := (Γ.ext (fun i => DescState (n i)) I).sub fun p => ¬p.2.1.round = 0
  let s (p : Δ.ι) : DescState (n p.1.1) := p.1.2.1
  have inv (p : Δ.ι) : I p.1.1 (s p) := p.1.2.2
  have one_le (p : Δ.ι) : 1 ≤ (s p).round := Nat.one_le_iff_ne_zero.2 p.2
  have hΔ : Δ.Le Γ (·.1.1) := Ctx.Le.refl.ext⁺
  have hs : Poly Δ s := Poly.var.weakenSub
  have hT' : Poly Δ fun p => T p.1.1 (s p).round := Poly.feed (f := T) hT hΔ hs.fst fun p => ⟨one_le p, (inv p).le⟩
  have procedure : Brisk Δ (fun p => ans p.1.1) fun p => P p.1.1 (s p).basis (s p).round :=
    hP.le (hΔ.cut (hs.snd.fst.mk hs.fst) fun p => ⟨one_le p, (inv p).le, (inv p).fits⟩)
  let Δ' := Δ.ext _ fun p (y : _ × ℚ) => (P p.1.1 (s p).basis (s p).round).Out (ans p.1.1) (some y.1) ∧
    y.2 = T p.1.1 (s p).round
  have runs : Brisk Δ' (fun p => ans p.1.1.1) fun p => R p.1.1.1 p.2.1.1 p.2.1.2 :=
    hR.le (hΔ.ext.cut .var fun ⟨p, _, out, e⟩ =>
      ⟨_, one_le p, (inv p).le, hQ _ _ (one_le p) (inv p).le _ (inv p).fits _ out _ rfl, e⟩)
  have step := brisk_step (Γ := Δ) (P := fun p => P p.1.1) (T := fun p => T p.1.1) (R := fun p => R p.1.1)
    (kept.le hΔ) (hg.le' hΔ) (hg'.le' hΔ) (hj.le hΔ) hs hT' procedure runs
  refine .loop_measure I (fun _ s => s.round) (hK.toPoly.mk (hB.mk .nil))
    (.step_bind .var (.ite (by poly) (.step _ (by poly)) step)) (small_inv kept hg hB hK.toPoly hT) hK.bd
    (fun i => .start (fits i)) fun i s s' inv o => ?_
  exact (inv.step (kept.indep i) (le i) o).imp_right (Nat.lt_of_succ_le ·.le)

/-- The same; what belongs to `Θ` is computed once, before the first round. -/
theorem Brisk.descent {Q : ∀ i, ℕ → List (QVec (n i)) → Prop} (hn : PolyU Γ n) (hΘ : Poly Γ Θ) (hB : Poly Γ B)
    (hg : PolyRad Γ g) (hg' : PolyRad Γ g') (hj : PolyU Γ j) (hK : PolyU Γ K)
    (hT : Poly (Γ.ext (fun _ => ℕ) fun i m => 1 ≤ m ∧ m ≤ K i) fun p => T p.1 p.2.1)
    (hP : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℕ) fun i p => 1 ≤ p.2 ∧ p.2 ≤ K i ∧ Fits (Θ i) p.1 (a₀ i + p.2))
      (fun p => ans p.1) fun p => P p.1 p.2.1.1 p.2.1.2)
    (hR : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℚ) fun i p => ∃ m, 1 ≤ m ∧ m ≤ K i ∧ Q i m p.1 ∧ p.2 = T i m)
      (fun p => ans p.1) fun p => R p.1 p.2.1.1 p.2.1.2)
    (h : ∀ i, Indep (Θ i)) (fits : ∀ i, Fits (Θ i) (B i) (a₀ i + K i))
    (le : ∀ i m, 1 ≤ m → m ≤ K i → g i * T i m ≤ 2 ^ (a₀ i + m - 1))
    (hQ : ∀ i m, 1 ≤ m → m ≤ K i → ∀ C, Fits (Θ i) C (a₀ i + m) → (P i C m).Sure (ans i) fun o => ∀ B' ∈ o, Q i m B') :
    Brisk Γ ans fun i => descent (R i) (g i) (g' i) (j i) (P i) (T i) (Θ i) (B i) (K i) :=
  BasisAtHand.first hn hΘ h fun hφ kept => kept.descent (Q := fun _ => Q _) (hB.le hφ) (hg.le' hφ) (hg'.le' hφ)
    (hj.le hφ) (hK.le hφ) (hT.le (hφ.ext.cut .var (·.2.2))) (hP.le (hφ.ext.cut .var (·.2.2)))
    (hR.le (hφ.ext.cut .var (·.2.2))) (fun _ => fits _) (fun _ => le _) fun _ => hQ _

end QL.P03
