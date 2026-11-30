/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Quotient.Reduce
import QL.P03.Quotient.Dilate
import QL.P03.Quotient.Gaussian
import QL.Quantum.Texts.Jobs.Prompt
import QL.P03.Quotient.Params
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced

/-! # Paper 3, Proposition 8.8: the runs and the output of the preprocessing algorithm -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Real Alg
open scoped InnerProductSpace ENNReal

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] {B : Matrix (Fin n) (Fin n) K} {τ2 δ H2 : K} {hn : 0 < n}
  {ψ : Rep K n}

/-! ## What every run asks and returns -/

section
variable {ans : AllowedAnswers (redSig K n)}

variable [Enc K]

/-- LLL reduction is called in step 2; the calls in step 5 are made with a representation that reached step 4. -/
theorem reduce_asks : (reduce B τ2 δ H2 hn).Asks ans fun
    | .inl (.inl ψ) => AtStep2 B τ2 δ H2 hn ans ψ
    | .inl (.inr q) => AtStep4 B τ2 δ H2 hn ans q.1 ∧
        ∃ R, Reach ans (gatherAt B τ2 δ q.1) [] R ∧ q.2 = ((q.1.gram B τ2)⁻¹, R.map (·.2))
    | .inr q => AtStep4 B τ2 δ H2 hn ans q.1 ∧
        ∃ R, Reach ans (gatherAt B τ2 δ q.1) [] R ∧ ans (chooseAt B τ2 q.1 R) (some q.2) := by
  refine .loop (AtStep2 B τ2 δ H2 hn ans) .refl (fun _ _ r o => r.tail o) fun ψ r => .step_bind (.bind ?_ ?_)
  · refine .bind (by rintro _ rfl; exact r) fun _ _ => .step_bind (.step_bind (.step_bind ?_))
    split
    · exact .step
    · refine .bind (.loop ⊤ trivial (fun _ _ _ _ => trivial) fun _ _ => .step) ?_
      rintro (_ | _) - <;> exact .pure
  rintro (_ | ψ₁) s
  · exact .pure
  refine .step_bind (.step_bind (.loop (Reach ans (gatherAt B τ2 δ ψ₁) []) .refl (fun _ _ r' o => r'.tail o)
    fun R r' => .step_bind (.bind (by rintro _ rfl; exact ⟨⟨ψ, r, s⟩, R, r', rfl⟩) ?_)))
  rintro (_ | w) h
  · exact .pure
  refine .bind (by rintro _ rfl; exact ⟨⟨ψ, r, s⟩, R, r', h⟩) fun _ _ => .step_bind ?_
  split
  exacts [.pure, .step]

/-- What is returned in every run. -/
theorem reduce_out : (reduce B τ2 δ H2 hn).Sure ans fun
    | none => True
    | some (.inl d) => ∃ ψ U', AtStep2 B τ2 δ H2 hn ans ψ ∧ ans (.inl (.inl ψ)) U' ∧
        (ψ.change U').gram B τ2 (ψ.change U').first (ψ.change U').first < H2 ∧
        d = ((ψ.change U').D B).col (ψ.change U').first
    | some (.inr x) => AtStep4 B τ2 δ H2 hn ans x.1 ∧ Reach ans (gatherAt B τ2 δ x.1) [] x.2 ∧
        ans (chooseAt B τ2 x.1 x.2) none := by
  rintro x ⟨ψ, r, o⟩
  obtain ⟨_, s, ⟨⟩⟩ | ⟨ψ₁, s, R, r', o⟩ := reduceRound_out.1 o
  · obtain ⟨U', hU, s⟩ := shape_out.1 s
    split_ifs at s with h
    · cases s
      exact ⟨ψ, U', r, hU, h, rfl⟩
    · obtain ⟨_, -, ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := s
      trivial
  · obtain ⟨h, ⟨⟩⟩ | ⟨w, g, -, -, e⟩ := gatherStep_out.1 o
    · exact ⟨⟨ψ, r, s⟩, r', h⟩
    · split_ifs at e <;> cases e
      trivial

variable {p : (redSig K n).Query → ℝ≥0∞} {τ x z : ℝ≥0∞}

private theorem cost_gatherStep {R : Rows ψ} (hz : ∀ q, p (.inr q) ≤ z) :
    (gatherAt B τ2 δ ψ R).wp ((Laws.on ans).fn p) τ 0 ≤ p (chooseAt B τ2 ψ R) + z := by
  refine Laws.fn_le_const (L := .on ans) ?_
  rintro (_ | w) -
  · exact zero_le
  · refine (Laws.fn_le_const (L := .on ans) (x := 0) fun _ _ => ?_).trans (by simpa using hz _)
    simp only [bind_eq, wp_bind, wp_step]
    split <;> exact le_rfl

private theorem cost_project {s} : (loop (projectStep H2 s) ψ).wp ((Laws.on ans).fn p) τ 0 ≤ n * τ := by
  have fewer (ψ₁ ψ₂ : Rep K n) (o : (projectStep H2 s ψ₁).Out ans (.inl ψ₂)) : ψ₂.k - 1 < ψ₁.k - 1 := by
    obtain ⟨-, ne, rfl⟩ := projectStep_inl.1 o
    have pos : 0 < ψ₁.k := ψ₁.pos
    simp only [Rep.drop]
    omega
  refine (wp_loop_measure (r := 0) (good_on ans p) ⊤ (fun ψ => ψ.k - 1) trivial
    (fun ψ₁ ψ₂ _ o => ⟨trivial, fewer ψ₁ ψ₂ o⟩) fun _ _ => le_rfl).trans ?_
  rw [add_zero, ← Nat.cast_succ]
  gcongr
  exact (Nat.succ_pred_eq_of_pos ψ.pos).trans_le ψ.le

private theorem cost_shape (hx : ∀ q, p (.inl (.inl q)) ≤ x) :
    (shape B τ2 H2 ψ).wp ((Laws.on ans).fn p) τ 0 ≤ x + n * τ := by
  refine (Laws.fn_le_const (L := .on ans) fun U' _ => ?_).trans (add_le_add_left (hx _) _)
  simp only [bind_eq, wp_bind, wp_step]
  split
  · exact zero_le
  · refine (wp_bind_le (r' := 0) (good_on ..) cost_project ?_).trans_eq (add_zero _)
    rintro (_ | _) _ <;> exact le_rfl

end

variable [Emb K]

/-! ## Part (a): the profile at step 4 -/

/-- P03 Proposition 8.8, part (a), for data in `K`: whenever step 4 is reached, the basis is LLL-reduced and (8.3)
holds. -/
theorem AtStep4.profile [Enc K] {hn : 0 < n} (hd : Data B τ2) (h : AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) :
    ψ.Valid ∧ IsSiegelReduced (Sp.c (ψ.G B τ2)) ∧ ψ.Profile B τ2 H2 := by
  obtain ⟨⟨ψ₀, U', h₀, hU, long, r⟩, short⟩ := atStep4_iff.1 h
  obtain ⟨v, red, -, -, same⟩ := project_red hd h₀ hU r
  have first : √(re H2) ≤ ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) ψ.first‖ := by
    rw [sqrt_le_left (norm_nonneg _), Rep.normSq_gs hd v, re_le_re]
    exact long.trans_eq (same.symm.trans (gsSq_first ..).symm)
  have last : ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) ψ.last‖ < √(re H2) := by
    rwa [lt_sqrt (norm_nonneg _), Rep.normSq_gs hd v, re_lt_re]
  refine ⟨v, red, fun j => ⟨?_, ?_⟩⟩
  · rw [neg_div, rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity), rpow_half zero_le_two]
    exact first.trans (red.norm_gramSchmidtVector_le (j := j) (Nat.zero_le _))
  · have hj : j ≤ ψ.last := Nat.le_sub_one_of_lt j.2
    have cast : ((ψ.last : ℕ) : ℝ) = ψ.k - 1 := Nat.cast_pred ψ.pos
    refine (red.norm_gramSchmidtVector_le hj).trans_lt ?_
    rw [← rpow_half zero_le_two, Nat.cast_sub hj, cast]
    gcongr

/-! ## The number of rank-one updates -/

variable (B τ2 H2 ψ) in
/-- The potential function `Π`. -/
private noncomputable def pot : ℝ := covolume (ψ.M B τ2) / (2 ^ ((n : ℝ) / 2) * √(re H2)) ^ ψ.k

private theorem pot_eq (hd : Data B τ2) (v : ψ.Valid) :
    pot B τ2 H2 ψ = ∏ j, ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ / (2 ^ ((n : ℝ) / 2) * √(re H2)) := by
  rw [pot, IsBasis.covol_eq (Λ := ψ.M B τ2) ⟨Sp.linearIndependent_c (Rep.posDef_G hd v), rfl⟩, Finset.prod_div_distrib]
  simp

private theorem prod_le_castLE {k l : ℕ} (h : l ≤ k) {f : Fin k → ℝ} (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) :
    ∏ j, f j ≤ ∏ j, f (Fin.castLE h j) :=
  calc _ ≤ ∏ j ∈ Finset.univ.map (Fin.castLEEmb h), f j :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _) (fun j _ => h0 j) fun j _ _ => h1 j
    _ = _ := Finset.prod_map ..

private theorem prod_profile : (2 : ℝ) ^ (-(3 * (n : ℝ) ^ 2 - n) / 4) = ∏ j : Fin n, 2 ^ (-(j : ℝ) / 2 - n / 2) := by
  have sum (m : ℕ) : ∑ j ∈ Finset.range m, (-(j : ℝ) / 2 - n / 2) = -((m : ℝ) ^ 2 - m) / 4 - m * n / 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← rpow_sum_of_pos two_pos, Fin.sum_univ_eq_sum_range (fun j => -(j : ℝ) / 2 - n / 2), sum]
  ring_nf

/-- By (8.3), `Π ≥ 2^(-(3n² - n)/4)`. -/
private theorem le_pot_of_profile (hd : Data B τ2) (hH : 0 < √(re H2)) (v : ψ.Valid) (pro : ψ.Profile B τ2 H2) :
    (2 : ℝ) ^ (-(3 * (n : ℝ) ^ 2 - n) / 4) ≤ pot B τ2 H2 ψ := by
  have small (j : Fin n) : (2 : ℝ) ^ (-(j : ℝ) / 2 - n / 2) ≤ 1 := by logs
  have factor (j : Fin ψ.k) :
      (2 : ℝ) ^ (-(j : ℝ) / 2 - n / 2) ≤ ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ / (2 ^ ((n : ℝ) / 2) * √(re H2)) := by
    grw [← (pro j).1]
    logs [hH]
  rw [pot_eq hd v, prod_profile]
  calc _ ≤ ∏ j : Fin ψ.k, (2 : ℝ) ^ (-(j : ℝ) / 2 - n / 2) := prod_le_castLE ψ.le (fun _ => by positivity) small
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => factor j

/-- By (8.3), `2^(1/2) ‖c̃_j‖ < 2^(n/2) H`. -/
private theorem sqrt_two_mul_lt (pro : ψ.Profile B τ2 H2) (j : Fin ψ.k) :
    2 ^ ((1 : ℝ) / 2) * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ < 2 ^ ((n : ℝ) / 2) * √(re H2) := by
  refine (mul_lt_mul_of_pos_left (pro j).2 (by positivity)).trans_le ?_
  logs [ψ.le, sqrt_nonneg (re H2)]

/-- By (8.3), all factors of `Π` are smaller than `1`. -/
private theorem pot_lt_one (hd : Data B τ2) (hH : 0 < √(re H2)) (v : ψ.Valid) (pro : ψ.Profile B τ2 H2) :
    pot B τ2 H2 ψ < 1 := by
  have factor (j) : ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ / (2 ^ ((n : ℝ) / 2) * √(re H2)) < 1 := by
    logs [sqrt_two_mul_lt pro j]
  have others :
      ∏ j ∈ Finset.univ.erase ψ.first, ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ / (2 ^ ((n : ℝ) / 2) * √(re H2)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => (factor j).le
  rw [pot_eq hd v, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ψ.first)]
  exact (mul_le_of_le_one_right (by positivity) others).trans_lt (factor _)

variable (B τ2 H2 ψ) in
/-- What holds after `i ≥ 1` rank-one updates; `i` is the number of rows of `W`. -/
private structure Grown : Prop where
  gs_lt : ∀ j, ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ < 2 ^ ((n : ℝ) / 2) * √(re H2)
  le_pot : (1.45 : ℝ) ^ ((ψ.W.length : ℝ) / 2) * (2 : ℝ) ^ (-(3 * (n : ℝ) ^ 2 - n) / 4) ≤ pot B τ2 H2 ψ

/-- LLL reduction does not change `Π` and does not increase `max ‖c̃_j‖`. -/
private theorem Grown.change (hd : Data B τ2) (v : ψ.Valid) {U'} (hU : lllAns B τ2 ψ U') (h : Grown B τ2 H2 ψ) :
    Grown B τ2 H2 (ψ.change U') := by
  obtain ⟨unit, -, le⟩ := hU v
  obtain ⟨e, -, -, he, -⟩ := Rep.exists_change hd v unit
  have nonempty : Nonempty (Fin ψ.k) := ⟨ψ.first⟩
  obtain ⟨i, largest⟩ := exists_eq_ciSup_of_finite (f := fun j => ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖)
  have max_lt : maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) < 2 ^ ((n : ℝ) / 2) * √(re H2) := largest.ge.trans_lt (h.gs_lt i)
  have length : (ψ.change U').W.length = ψ.W.length := List.length_map _
  refine ⟨fun j => (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..).trans_lt (le.trans_lt max_lt), ?_⟩
  rw [length, pot, ← he,
    (IsDiscreteLattice.isometric_linearImage (Λ := ψ.M B τ2) (Sp.spans_c (Rep.posDef_G hd v)).isLattice
      fun x _ => e.norm_map x).covol_eq]
  exact h.le_pot

/-- A removal cancels a factor of `Π` that is smaller than `1`; so it increases `Π`. -/
private theorem Grown.drop (hd : Data B τ2) (hH : 0 < √(re H2)) (v : ψ.Valid) (hk : ψ.k ≠ 1) (h : Grown B τ2 H2 ψ) :
    Grown B τ2 H2 ψ.drop := by
  have length : ψ.drop.W.length = ψ.W.length := List.length_map _
  have rank : ψ.drop.k = ψ.k - 1 := max_eq_right (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne ψ.pos hk.symm))
  have kept : Finset.univ.map (Fin.castLEEmb ψ.drop_le) = Finset.univ.erase ψ.last := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by simp [← rank])
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    exact Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (i.2.trans_eq rank).ne, Finset.mem_univ _⟩
  have pos (j) : 0 < ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ :=
    norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero j (Sp.linearIndependent_c (Rep.posDef_G hd v)))
  have increase : pot B τ2 H2 ψ < pot B τ2 H2 ψ.drop := by
    rw [pot_eq hd v, pot_eq hd (ψ := ψ.drop) v, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ψ.last), ← kept,
      Finset.prod_map]
    simp only [Rep.norm_gs_drop hd v]
    exact mul_lt_of_lt_one_left (Finset.prod_pos fun j _ => div_pos (pos _) (by positivity))
      ((div_lt_one (by positivity)).2 (h.gs_lt _))
  exact ⟨fun j => Rep.norm_gs_drop hd v j ▸ h.gs_lt _, length ▸ h.le_pot.trans increase.le⟩

/-- By Lemma 8.4 (a), a rank-one update multiplies `Π` by at least `√1.45`, and each `‖c̃_j‖` by at most `√(3/2)`. -/
private theorem grown_widen (hd : Data B τ2) (hH : 0 < √(re H2)) (v : ψ.Valid) (pro : ψ.Profile B τ2 H2) {w}
    (lo : 0.45 ≤ ‖ψ.zeta B τ2 w‖ ^ 2) (hi : ‖ψ.zeta B τ2 w‖ ^ 2 ≤ 0.5) (ih : ψ.W ≠ [] → Grown B τ2 H2 ψ) :
    Grown B τ2 H2 (ψ.widen w) := by
  have zero : IsAcceptOn (latK B) 0 := ⟨⟨measurable_zero, fun _ => le_rfl, fun _ => zero_le_one⟩, fun _ _ _ => rfl⟩
  obtain ⟨-, -, det, norms⟩ := Rep.dilate_widen hd v zero w
  have before : (1.45 : ℝ) ^ ((ψ.W.length : ℝ) / 2) * (2 : ℝ) ^ (-(3 * (n : ℝ) ^ 2 - n) / 4) ≤ pot B τ2 H2 ψ := by
    by_cases hW : ψ.W = []
    · simpa [hW] using le_pot_of_profile hd hH v pro
    · exact (ih hW).le_pot
  have length : (ψ.widen w).W.length = ψ.W.length + 1 := List.length_append
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨r, ⟨-, r_le⟩, scaled⟩ := norms j
    have factor : r ≤ √(3 / 2) := r_le.trans (sqrt_le_sqrt (by linarith))
    calc _ = r * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ := scaled
      _ ≤ √(3 / 2) * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ := by gcongr
      _ ≤ √2 * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ := by gcongr; norm_num
      _ < _ := sqrt_eq_rpow 2 ▸ sqrt_two_mul_lt pro j
  · have factor : √1.45 ≤ √(1 + ‖ψ.zeta B τ2 w‖ ^ 2) := sqrt_le_sqrt (by linarith)
    have grows : √1.45 * pot B τ2 H2 ψ ≤ pot B τ2 H2 (ψ.widen w) := by
      rw [pot.eq_1 (ψ := ψ.widen w), det, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right factor (le_trans (by positivity) before)
    calc _ = √1.45 * (1.45 ^ ((ψ.W.length : ℝ) / 2) * 2 ^ (-(3 * (n : ℝ) ^ 2 - n) / 4)) := by
          rw [length, Nat.cast_succ, add_div, rpow_add (by norm_num), ← sqrt_eq_rpow]
          ring
      _ ≤ √1.45 * pot B τ2 H2 ψ := by gcongr
      _ ≤ _ := grows

private theorem InStep3.grown [Enc K] (hd : Data B τ2) (hp : Params n δ H2)
    (h : InStep3 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) : ψ.W ≠ [] → Grown B τ2 H2 ψ := by
  refine (run_induction (I := fun ψ => ψ.W ≠ [] → Grown B τ2 H2 ψ) (fun h => (h rfl).elim) ?_ ?_ ?_).2 ψ h
  · exact fun ψ U' h hU ih hW => (ih fun e => hW (by simp [Rep.change, e])).change hd h.valid hU
  · exact fun ψ h ih hW => (ih fun e => hW (by simp [Rep.drop, e])).drop hd hp.sqrt_pos h.inStep3.valid h.ne
  · rintro ψ w ⟨h, R, g, -, ⟨lo, hi, -⟩, -⟩ ih -
    obtain ⟨v, -, pro⟩ := h.profile hd
    exact grown_widen hd hp.sqrt_pos v pro lo hi ih

/-- P03 Proposition 8.8, part (a), for data in `K`: the removals after the first rank-one update. -/
theorem AtRemoval.gs_lt [Enc K] {hn : 0 < n} (hd : Data B τ2) (hp : Params n δ H2)
    (h : AtRemoval B τ2 δ H2 hn (anyAns B τ2 δ) ψ) (hW : ψ.W ≠ []) (j) :
    ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ < 2 ^ ((n : ℝ) / 2) * √(re H2) :=
  (h.inStep3.grown hd hp hW).gs_lt j

private theorem lt_logb : 0.536 < logb 2 1.45 := by interval

/-- `(3n² - n) / (2 lg 1.45) < 2.8 n² - 0.93 n ≤ N - 1` -/
private theorem updates_lt (hn : 0 < n) : (3 * n ^ 2 - n) / (2 * logb 2 1.45) < 2.8 * n ^ 2 - 0.93 * n ∧
    2.8 * n ^ 2 - 0.93 * n ≤ (bigN n : ℝ) - 1 := by
  rw [div_lt_iff₀ (by linarith [lt_logb])]
  logs [bigN, lt_logb, (0 : ℝ) < 2.8 * n ^ 2 - 0.93 * n]

/-- If step 4 is reached after `i` rank-one updates, then `1.45^(i/2) 2^(-(3n² - n)/4) < 1`, so `i < N - 1`. -/
theorem AtStep4.length_lt [Enc K] (hd : Data B τ2) (hp : Params n δ H2) (h : AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) :
    ψ.W.length + 1 < bigN n := by
  obtain ⟨v, -, pro⟩ := h.profile hd
  have lt_one : (1.45 : ℝ) ^ ((ψ.W.length : ℝ) / 2) * (2 : ℝ) ^ (-(3 * (n : ℝ) ^ 2 - n) / 4) < 1 := by
    refine lt_of_le_of_lt ?_ (pot_lt_one hd hp.sqrt_pos v pro)
    by_cases hW : ψ.W = []
    · simpa [hW] using le_pot_of_profile hd hp.sqrt_pos v pro
    · exact (h.inStep3.grown hd hp hW).le_pot
  have updates : (ψ.W.length : ℝ) < bigN n - 1 :=
    calc (ψ.W.length : ℝ) < (3 * n ^ 2 - n) / (2 * logb 2 1.45) := by logs [lt_one]
      _ < 2.8 * n ^ 2 - 0.93 * n := (updates_lt hn).1
      _ ≤ bigN n - 1 := (updates_lt hn).2
  exact_mod_cast (by linarith : (ψ.W.length : ℝ) + 1 < bigN n)

/-- P03 Proposition 8.8, part (a), for data in `K`: each rank-one update appends a row to `W`; there are at most `N`. -/
theorem AtStep2.length_le [Enc K] {hn : 0 < n} (hd : Data B τ2) (hp : Params n δ H2)
    (h : AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) :
    ψ.W.length ≤ bigN n := by
  obtain rfl | ⟨ψ₁, w, u, rfl⟩ := h.cases
  · exact Nat.zero_le _
  · exact List.length_append.trans_le (u.1.length_lt hd hp).le

/-! ## The number of estimates -/

variable (B τ2 δ) in
/-- The pair `x = (𝐰, ǧ)` is appended to the rows `R` in step 6. -/
private structure Appended (R : Rows ψ) (x : (Fin ψ.k → K) × (Fin ψ.k → K)) : Prop where
  lower : 0.45 ≤ ‖ψ.zeta B τ2 x.1‖ ^ 2
  upper : ‖ψ.zeta B τ2 x.1‖ ^ 2 ≤ 0.5
  row_le : ‖ψ.row B τ2 x.2‖ ≤ 1 / 2
  small : (R.map fun y => ⟪ψ.row B τ2 y.2, ψ.zeta B τ2 x.1⟫_ℝ ^ 2).sum < re (theta n δ) ^ 2 * ‖ψ.zeta B τ2 x.1‖ ^ 2
  large : re (theta n δ) ≤ |⟪ψ.row B τ2 x.2, ψ.zeta B τ2 x.1⟫_ℝ|

private theorem normSq_rowMap (R : Rows ψ) (x : ψ.V B τ2) :
    ‖rowMap (ψ.rows B τ2 (R.map (·.2))) x‖ ^ 2 = (R.map fun y => ⟪ψ.row B τ2 y.2, x⟫_ℝ ^ 2).sum := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Fin.sum_univ_fun_getElem (R.map (·.2)) fun g => ⟪ψ.row B τ2 g, x⟫_ℝ ^ 2).trans (congrArg _ List.map_map)

private theorem appended [Enc K] (hd : Data B τ2) (v : ψ.Valid) {R R' : Rows ψ}
    (o : (gatherAt B τ2 δ ψ R).Out (anyAns B τ2 δ) (.inl R')) : ∃ x, Appended B τ2 δ R x ∧ R' = R ++ [x] := by
  obtain ⟨w, g, ⟨lower, upper, small⟩, -, short, large, rfl⟩ := gatherStep_inl o
  refine ⟨(w, g), ⟨lower, upper, le_of_sq_le_sq ?_ one_half_pos.le, ?_, le_of_sq_le_sq ?_ (abs_nonneg _)⟩, rfl⟩
  · rw [Rep.normSq_row hd v]
    refine (re_le_re.2 short).trans_eq ?_
    rw [map_div₀, map_one, map_ofNat]
    norm_num
  · rw [← normSq_rowMap, ← mul_pow]
    exact pow_lt_pow_left₀ small (norm_nonneg _) two_ne_zero
  · rwa [sq_abs, Rep.sq_inner_row_zeta hd v, ← map_pow, re_le_re]

private theorem appended_take [Enc K] (hd : Data B τ2) (v : ψ.Valid) {R : Rows ψ}
    (r : Reach (anyAns B τ2 δ) (gatherAt B τ2 δ ψ) [] R) (i : ℕ) (hi : i < R.length) :
    Appended B τ2 δ (R.take i) R[i] := by
  induction r with
  | refl => cases hi
  | @tail R _ _ o ih =>
    obtain ⟨x, new, rfl⟩ := appended hd v o
    rcases lt_or_ge i R.length with lt | ge
    · rw [List.getElem_append_left lt, List.take_append_of_le_length lt.le]
      exact ih lt
    · obtain rfl : i = R.length := ge.antisymm' (Nat.le_of_lt_succ (by simpa using hi))
      rwa [List.getElem_concat_length rfl, List.take_left]

/-- After step 4 there are fewer than `m̄` rows, by the second assertion of Lemma 8.6; they passed the tests of
step 5. -/
theorem length_lt_mbar [Enc K] [FloorRing K] (hd : Data B τ2) (hp : Range n δ) (h : ψ.Valid) {R : Rows ψ}
    (r : Reach (anyAns B τ2 δ) (gatherAt B τ2 δ ψ) [] R) : R.length < mbar n δ ∧
      ∀ x ∈ R, 0.45 ≤ ‖ψ.zeta B τ2 x.1‖ ^ 2 ∧ ‖ψ.zeta B τ2 x.1‖ ^ 2 ≤ 0.5 ∧ ‖ψ.row B τ2 x.2‖ ≤ 1 / 2 := by
  have row (i : Fin R.length) : Appended B τ2 δ (R.take i) R[i] := appended_take hd h r i i.2
  have sum (i : Fin R.length) (z : ψ.V B τ2) : ∑ j ∈ Finset.Iio i, ⟪ψ.row B τ2 R[j].2, z⟫_ℝ ^ 2 =
      ((R.take i).map fun y => ⟪ψ.row B τ2 y.2, z⟫_ℝ ^ 2).sum := by
    rw [List.map_take, ← List.ofFn_getElem_eq_map, List.sum_take_ofFn]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have count : (R.length : ℝ) < 4 * Module.finrank ℝ (ψ.V B τ2) * logb 2 (1 / (2 * re (theta n δ))) := by
    refine growth_count (g := fun i : Fin R.length => ψ.row B τ2 R[i].2) (Sp.finrank_eq.symm ▸ ψ.pos) hp.re_theta_pos
      (by linarith [hp.re_theta_le]) (fun i => (row i).row_le) fun i => ?_
    exact ⟨ψ.zeta B τ2 R[i].1, by linarith [(row i).lower], by linarith [(row i).upper],
      (sum i _).trans_lt (row i).small, (row i).large⟩
  rw [Sp.finrank_eq] at count
  refine ⟨mod_cast count.trans_le (hp.le_mbar ψ.le), fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact ⟨(row i).lower, (row i).upper, (row i).row_le⟩

/-! ## Counting -/

private theorem cost_reduce [Enc K] {p : (redSig K n).Query → ℝ≥0∞} {τ x y : ℝ≥0∞} (hd : Data B τ2) (hp : Params n δ H2)
    (hx : ∀ q, p (.inl (.inl q)) ≤ x)
    (hy : ∀ ψ : Rep K n, ψ.Valid → (gather B τ2 δ ψ).wp ((Laws.on (anyAns B τ2 δ)).fn p) τ 0 ≤ y) :
    (reduce B τ2 δ H2 hn).wp ((Laws.on (anyAns B τ2 δ)).fn p) τ 0 ≤ (bigN n + 1) * (τ + (x + n * τ + y)) := by
  have fewer {ψ ψ'} (r : AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ)
      (o : (reduceRound B τ2 δ H2 ψ).Out (anyAns B τ2 δ) (.inl ψ')) : bigN n - ψ'.W.length < bigN n - ψ.W.length := by
    obtain ⟨ψ₁, w, s, update, rfl⟩ := reduceRound_inl r o
    obtain ⟨U', hU, s⟩ := shape_out.1 s
    split_ifs at s
    obtain ⟨_, r', ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := s
    have same : ψ₁.W.length = ψ.W.length := (project_red hd r hU r').length
    have lt : ψ₁.W.length + 1 < bigN n := update.1.length_lt hd hp
    simp only [Rep.widen, List.length_append, List.length_singleton]
    omega
  have round (ψ) (r : AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) :
      (reduceRound B τ2 δ H2 ψ).wp ((Laws.on (anyAns B τ2 δ)).fn p) τ 0 ≤ x + n * τ + y := by
    refine wp_bind_le (t := shape B τ2 H2 ψ) (good_on ..) (cost_shape hx) ?_
    rintro (_ | ψ₁) o
    · exact zero_le
    · exact hy _ (AtStep4.inStep3 ⟨ψ, r, o⟩).valid
  exact wp_loop_measure (good_on ..) (AtStep2 B τ2 δ H2 hn _) (fun ψ => bigN n - ψ.W.length) .refl
    (fun ψ ψ' r o => ⟨r.tail o, fewer r o⟩) round

private theorem cost_gather [Enc K] {p : (redSig K n).Query → ℝ≥0∞} {τ y z : ℝ≥0∞} [FloorRing K] (hd : Data B τ2)
    (hp : Range n δ) (h : ψ.Valid) (hy : ∀ q, p (.inl (.inr q)) ≤ y) (hz : ∀ q, p (.inr q) ≤ z) :
    (gather B τ2 δ ψ).wp ((Laws.on (anyAns B τ2 δ)).fn p) τ 0 ≤ mbar n δ * (τ + (y + z)) := by
  have fewer {R R'} (r : Reach (anyAns B τ2 δ) (gatherAt B τ2 δ ψ) [] R)
      (o : (gatherAt B τ2 δ ψ R).Out (anyAns B τ2 δ) (.inl R')) :
      mbar n δ - 1 - R'.length < mbar n δ - 1 - R.length := by
    have lt : R'.length < mbar n δ := (length_lt_mbar hd hp h (r.tail o)).1
    obtain ⟨x, -, rfl⟩ := appended hd h o
    simp only [List.length_append, List.length_singleton] at *
    omega
  have rounds : mbar n δ - 1 - 0 + 1 = mbar n δ := by
    have : 8 ≤ mbar n δ := hp.eight_le_mbar
    omega
  rw [← rounds, Nat.cast_succ]
  exact wp_loop_measure (good_on ..) (Reach _ _ []) (fun R => mbar n δ - 1 - R.length) .refl
    (fun R R' r o => ⟨r.tail o, fewer r o⟩) fun R _ => (cost_gatherStep hz).trans (add_le_add_left (hy _) _)

/-- P03 Proposition 8.8, part (a), for data in `K`: step 4 is reached at most `N + 1` times. -/
theorem reduce_cntStep4 [Enc K] (hd : Data B τ2) (hp : Params n δ H2) :
    (reduce B τ2 δ H2 hn).wp ((Laws.on (anyAns B τ2 δ)).fn cntStep4) 0 0 ≤ bigN n + 1 := by
  have once (ψ : Rep K n) : (gather B τ2 δ ψ).wp ((Laws.on (anyAns B τ2 δ)).fn cntStep4) 0 0 ≤ 1 := by
    refine wp_loop_le (fun R => R.casesOn 1 fun _ _ => 0) (fun R => ?_) []
    grw [wp_mono (g := 0) (good_on ..), cost_gatherStep (z := 0) fun _ => le_rfl]
    · cases R <;> simp [cntStep4, chooseAt]
    · rintro (R' | _) o
      · obtain ⟨w, g, -, -, -, -, rfl⟩ := gatherStep_inl o
        cases R <;> exact le_rfl
      · exact le_rfl
  simpa using cost_reduce (τ := 0) (p := cntStep4) (x := 0) hd hp (fun _ => le_rfl) fun ψ _ => once ψ

variable [FloorRing K]

/-- P03 Proposition 8.8, part (a), for data in `K`: at most `m̄` estimates before step 4 is reached again or the
algorithm stops. -/
theorem gather_cntEst [Enc K] (hd : Data B τ2) (hp : Params n δ H2) (h : ψ.Valid) :
    (gather B τ2 δ ψ).wp ((Laws.on (anyAns B τ2 δ)).fn cntEst) 0 0 ≤ mbar n δ := by
  simpa using cost_gather (τ := 0) (p := cntEst) (y := 0) (z := 1) hd hp.toRange h (fun _ => le_rfl) fun _ => le_rfl

/-- Hence there are at most `(N + 1) m̄` estimates (proof of Theorem 5.1, «The estimates»). -/
theorem reduce_cntEst [Enc K] (hd : Data B τ2) (hp : Params n δ H2) :
    (reduce B τ2 δ H2 hn).wp ((Laws.on (anyAns B τ2 δ)).fn cntEst) 0 0 ≤ (bigN n + 1) * mbar n δ := by
  simpa using cost_reduce (τ := 0) (p := cntEst) (x := 0) hd hp (fun _ => le_rfl) fun _ => gather_cntEst hd hp

/-- Every run ends: calls and rounds of loops together. -/
theorem reduce_events [Enc K] (hd : Data B τ2) (hp : Params n δ H2) :
    (reduce B τ2 δ H2 hn).wp ((Laws.on (anyAns B τ2 δ)).fn 1) 1 0 ≤ (bigN n + 1) * (n + 2 + 3 * mbar n δ) :=
  calc _ ≤ (bigN n + 1 : ℝ≥0∞) * (1 + (1 + n * 1 + mbar n δ * (1 + (1 + 1)))) :=
        cost_reduce hd hp (fun _ => le_rfl) fun _ h => cost_gather hd hp.toRange h (fun _ => le_rfl) fun _ => le_rfl
    _ = _ := by ring

/-! ## Part (b): the output -/

variable {a : Vec (Fin n) → ℝ}

theorem goodAns_le (q x) (h : goodAns B τ2 δ a q x) : anyAns B τ2 δ q x := by
  rcases q with q | q
  exacts [h, trivial]

/-- An accurate estimate is within `θ / 400` of the gradient. -/
private theorem norm_sub_grd_le (hp : Range n δ) {w g : Fin ψ.k → K} (acc : accurate B τ2 δ a ⟨ψ, w⟩ g) :
    ‖ψ.row B τ2 g - grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w)‖ ≤ re (theta n δ) / 400 :=
  acc.trans (by logs [hp.re_theta_pos, hp.eight_le_mbar])

/-- An accurate estimate has the norm at most `1/π + θ/400 < 1/2`, so that step 5 does not return `⊥`. -/
private theorem quad_le_of_accurate (hd : Data B τ2) (hp : Range n δ) (ha : IsAcceptOn (latK B) a) (v : ψ.Valid)
    {w g : Fin ψ.k → K} (acc : accurate B τ2 δ a ⟨ψ, w⟩ g) : quad (ψ.gram B τ2) g ≤ 1 / 4 := by
  have norm_lt : ‖ψ.row B τ2 g‖ < 1 / 2 :=
    calc _ ≤ ‖grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w)‖ + ‖ψ.row B τ2 g - grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w)‖ :=
          norm_le_norm_add_norm_sub' ..
      _ ≤ 1 / π + re (theta n δ) / 400 :=
          add_le_add (norm_grd_le (Rep.isAcceptOn_acc v ha).toIsAcceptanceFunction _) (norm_sub_grd_le hp acc)
      _ < 1 / 2 := by logs [hp.re_theta_le]
  rw [← re_le_re, ← Rep.normSq_row hd v, map_div₀, map_one, map_ofNat]
  nlinarith [norm_nonneg (ψ.row B τ2 g)]

/-- A rank-one update changes `A(ψ)` by less than `1.01 θ`, by Lemma 8.4 (a). -/
private theorem widen_lt [Enc K] (hd : Data B τ2) (hp : Range n δ) (ha : IsAcceptOn (latK B) a) {w : Fin ψ.k → K}
    (h : AtUpdate B τ2 δ H2 hn (goodAns B τ2 δ a) ψ w) :
    |(ψ.widen w).A B τ2 a - ψ.A B τ2 a| < 1.01 * re (theta n δ) := by
  obtain ⟨h, R, g, -, ⟨-, upper, -⟩, acc, -, small⟩ := h
  have v : ψ.Valid := (h.inStep3.mono goodAns_le).valid
  have θ_pos : 0 < re (theta n δ) := hp.re_theta_pos
  obtain ⟨-, change, -⟩ := Rep.dilate_widen hd v ha w
  have estimate : |⟪ψ.row B τ2 g, ψ.zeta B τ2 w⟫_ℝ| < re (theta n δ) := by
    refine abs_lt_of_sq_lt_sq ?_ θ_pos.le
    rwa [Rep.sq_inner_row_zeta hd v, ← map_pow, re_lt_re]
  have norm_le : ‖ψ.zeta B τ2 w‖ ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have error : |⟪ψ.row B τ2 g - grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w), ψ.zeta B τ2 w⟫_ℝ| ≤ re (theta n δ) / 400 * 1 := by
    grw [abs_real_inner_le_norm, norm_sub_grd_le hp acc, norm_le]
  have gradient : |⟪grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w), ψ.zeta B τ2 w⟫_ℝ| < 1.01 * re (theta n δ) := by
    rw [inner_sub_left, abs_sub_comm] at error
    linarith [(abs_sub_abs_le_abs_sub ..).trans error]
  rwa [change]

omit [FloorRing K] in
/-- Lemma 8.4 (b) with `ι = δ / 8n`. -/
private theorem drop_le (hd : Data B τ2) (hp : Params n δ H2) (ha : IsAcceptOn (latK B) a) (v : ψ.Valid)
    (h : H2 ≤ gsSq (ψ.gram B τ2) ψ.last) :
    (2 ≤ ψ.k → |ψ.drop.A B τ2 a - ψ.A B τ2 a| ≤ 1.01 * (re δ / (8 * n))) ∧
      (ψ.k = 1 → |ψ.A B τ2 a - mean (latK B) a| ≤ 1.01 * (re δ / (8 * n))) := by
  refine Rep.dilate_drop hd v ha (le_trans ?_ hp.exp_le) (by logs [hp.real.le_one, hp.one_le])
  rw [Rep.normSq_gs hd v]
  logs [re_le_re.2 h]

/-- The change of `A(ψ)` along the run. -/
private theorem drift [Enc K] (hd : Data B τ2) (hp : Params n δ H2) (ha : IsAcceptOn (latK B) a)
    (h : InStep3 B τ2 δ H2 hn (goodAns B τ2 δ a) ψ) : |ψ.A B τ2 a - (Rep.start K hn).A B τ2 a| ≤
      ψ.W.length * (1.01 * re (theta n δ)) + (n - ψ.k) * (1.01 * (re δ / (8 * n))) := by
  refine (run_induction (I := fun ψ => |ψ.A B τ2 a - (Rep.start K hn).A B τ2 a| ≤
    ψ.W.length * (1.01 * re (theta n δ)) + (n - ψ.k) * (1.01 * (re δ / (8 * n)))) ?_ ?_ ?_ ?_).2 _ h
  · simp [Rep.start]
  · intro ψ U' h hU ih
    have v : ψ.Valid := (h.mono goodAns_le).valid
    have length : (ψ.change U').W.length = ψ.W.length := List.length_map _
    rwa [Rep.A_change hd v ha (hU v).1, length]
  · intro ψ h ih
    have hk : 2 ≤ ψ.k := Nat.lt_of_le_of_ne ψ.pos h.ne.symm
    have length : ψ.drop.W.length = ψ.W.length := List.length_map _
    have rank : ψ.drop.k = ψ.k - 1 := max_eq_right (by omega)
    rw [length, rank, Nat.cast_pred ψ.pos]
    linarith [abs_sub_le (ψ.drop.A B τ2 a) (ψ.A B τ2 a) ((Rep.start K hn).A B τ2 a),
      (drop_le hd hp ha (h.inStep3.mono goodAns_le).valid h.le).1 hk]
  · intro ψ w h ih
    have length : (ψ.widen w).W.length = ψ.W.length + 1 := List.length_append
    have rank : (ψ.widen w).k = ψ.k := rfl
    rw [length, rank, Nat.cast_succ]
    linarith [abs_sub_le ((ψ.widen w).A B τ2 a) (ψ.A B τ2 a) ((Rep.start K hn).A B τ2 a), widen_lt hd hp.toRange ha h]

/-- Throughout the run, `|A(ψ) - ā| > δ/2 + 1.01 δ / 8n`. -/
private theorem far [Enc K] (hd : Data B τ2) (hp : Params n δ H2) (ha : IsAcceptOn (latK B) a)
    (hadv : re δ ≤ adv (latK B) a √(re τ2)) (h : InStep3 B τ2 δ H2 hn (goodAns B τ2 δ a) ψ) :
    re δ / 2 + 1.01 * (re δ / (8 * n)) < |ψ.A B τ2 a - mean (latK B) a| := by
  obtain ⟨ψ₀, U', h₀, hU, -, r⟩ := h.mono goodAns_le
  obtain ⟨-, -, -, start⟩ := Rep.frame hd (Rep.valid_start hn) ha
  have δ_pos : 0 < re δ := hp.real.pos
  have θ_pos : 0 < re (theta n δ) := hp.re_theta_pos
  have length : ψ.W.length ≤ bigN n := (project_red hd h₀ hU r).length.trans_le (h₀.length_le hd hp)
  have updates : ψ.W.length * (1.01 * re (theta n δ)) < 0.34 * re δ :=
    calc _ ≤ bigN n * (1.01 * re (theta n δ)) := by gcongr
      _ = 1.01 / 3 * re δ := by
        rw [re_theta, theta, bigN]
        push_cast
        field
      _ < 0.34 * re δ := by linarith
  have removals : (n - ψ.k) * (1.01 * (re δ / (8 * n))) ≤ 1.01 * (re δ / 8) - 1.01 * (re δ / (8 * n)) :=
    calc _ ≤ (n - 1) * (1.01 * (re δ / (8 * n))) := by gcongr; exact_mod_cast ψ.pos
      _ = _ := by field
  rw [adv, ← start rfl rfl] at hadv
  linarith [abs_sub_le ((Rep.start K hn).A B τ2 a) (ψ.A B τ2 a) (mean (latK B) a), drift hd hp ha h,
    abs_sub_comm ((Rep.start K hn).A B τ2 a) (ψ.A B τ2 a)]

omit [FloorRing K] in
/-- The output of step 2: `‖d_1‖ ≤ ‖c_1‖ / τ < H / τ` by (Domination). -/
private theorem short (hd : Data B τ2) (v : ψ.Valid) (h : ψ.gram B τ2 ψ.first ψ.first < H2) :
    ψ.d B ψ.first ∈ dual (latK B) ∧ ψ.d B ψ.first ≠ 0 ∧ ‖ψ.d B ψ.first‖ < √(re H2) / √(re τ2) := by
  refine ⟨(Rep.isSat_sub hd v).le (Submodule.subset_span ⟨_, rfl⟩), (Rep.linearIndependent_d hd v).ne_zero _, ?_⟩
  have dom : √(re τ2) * ‖ψ.d B ψ.first‖ ≤ ‖Sp.c (ψ.G B τ2) ψ.first‖ := by
    simpa [Pi.single_apply, ite_smul] using (Rep.domination hd v).1 (Pi.single ψ.first 1)
  rw [lt_div_iff₀' hd.sqrt_pos]
  refine dom.trans_lt (lt_sqrt_of_sq_lt ?_)
  rw [← real_inner_self_eq_norm_sq, Sp.inner_c (Rep.posDef_G hd v)]
  exact re_lt_re.2 h

variable [Enc K]

private theorem rows_accurate {R : Rows ψ} (r : Reach (goodAns B τ2 δ a) (gatherAt B τ2 δ ψ) [] R) :
    ∀ x ∈ R, accurate B τ2 δ a ⟨ψ, x.1⟩ x.2 := by
  induction r with
  | refl => exact fun _ h => (List.not_mem_nil h).elim
  | tail _ o ih =>
    obtain ⟨w, g, -, h, -, -, rfl⟩ := gatherStep_inl o
    exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 h⟩

/-- Fewer than `m̄` rows within `θ / (400 √m̄)` give `‖Ĝ - G‖_F ≤ θ / 400`. -/
private theorem frobRows_le {V : Type} [NormedAddCommGroup V] {m M : ℕ} (h : m < M) {g : Fin m → V} {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ i, ‖g i‖ ≤ c / (400 * √M)) : √(∑ i, ‖g i‖ ^ 2) ≤ c / 400 := by
  have le : (m : ℝ) ≤ M := mod_cast h.le
  have pos : (0 : ℝ) < M := mod_cast h.pos
  rw [sqrt_le_left (by positivity)]
  calc _ ≤ ∑ _i : Fin m, (c / (400 * √M)) ^ 2 := by gcongr; exact hg _
    _ = m * (c / (400 * √M)) ^ 2 := by simp
    _ ≤ M * (c / (400 * √M)) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow, mul_pow, sq_sqrt pos.le]
      field

/-- The output of step 5 is a system of gradients. -/
private theorem isSystem (hd : Data B τ2) (hp : Range n δ) (v : ψ.Valid) {R : Rows ψ}
    (r : Reach (goodAns B τ2 δ a) (gatherAt B τ2 δ ψ) [] R)
    (h : ∀ x, 0.9 * re (theta n δ) * ‖x‖ ≤ ‖rowMap (ψ.rows B τ2 (R.map (·.2))) x‖) :
    Pre.IsSystem B τ2 δ ⟨ψ, R⟩ a := by
  have row (i : Fin R.length) : Appended B τ2 δ (R.take i) R[i] := appended_take hd v (reach_mono goodAns_le r) i i.2
  have θ_pos : 0 < re (theta n δ) := hp.re_theta_pos
  have few : R.length < mbar n δ := (length_lt_mbar hd hp v (reach_mono goodAns_le r)).1
  refine ⟨fun i => (row i).lower, fun i => (row i).upper, fun x => ?_,
    frobRows_le few θ_pos.le fun i => rows_accurate r _ (List.getElem_mem _)⟩
  have same : ‖rowMap (ψ.rows B τ2 (R.map (·.2))) x‖ = ‖rowMap (fun i : Fin R.length => ψ.row B τ2 R[i].2) x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), normSq_rowMap, EuclideanSpace.real_norm_sq_eq]
    exact (Fin.sum_univ_fun_getElem R fun y => ⟪ψ.row B τ2 y.2, x⟫_ℝ ^ 2).symm
  refine le_trans ?_ ((h x).trans_eq same)
  nlinarith [mul_nonneg θ_pos.le (norm_nonneg x)]

/-- P03 Proposition 8.8, part (b), for data in `K`. -/
theorem reduce_good {hn : 0 < n} (hd : Data B τ2) (hp : Params n δ H2) (ha : IsAcceptOn (latK B) a)
    (hadv : re δ ≤ adv (latK B) a √(re τ2)) :
    (reduce B τ2 δ H2 hn).Sure (goodAns B τ2 δ a) (RedGood B τ2 δ H2 a) := by
  have δ_pos : 0 < re δ := hp.real.pos
  rintro x ⟨ψ, r, o⟩
  obtain ⟨_, s, ⟨⟩⟩ | ⟨ψ₁, s, R, r', o⟩ := reduceRound_out.1 o
  · obtain ⟨U', hU, s⟩ := shape_out.1 s
    have v : ψ.Valid := AtStep2.valid (AtStep2.mono goodAns_le r)
    split_ifs at s with h
    · cases s
      exact short hd (v.change (hU v).1) h
    · obtain ⟨ψ₁, r', ⟨-, ⟨⟩⟩ | ⟨long, rank, ⟨⟩⟩⟩ := s
      have step : InStep3 B τ2 δ H2 hn (goodAns B τ2 δ a) ψ₁ := ⟨ψ, U', r, hU, not_lt.1 h, r'⟩
      linarith [far hd hp ha hadv step, (drop_le hd hp ha (step.mono goodAns_le).valid long).2 rank]
  · have step : InStep3 B τ2 δ H2 hn (goodAns B τ2 δ a) ψ₁ := AtStep4.inStep3 ⟨ψ, r, s⟩
    have v : ψ₁.Valid := (step.mono goodAns_le).valid
    obtain ⟨verified, ⟨⟩⟩ | ⟨w, g, -, acc, e⟩ := gatherStep_out.1 o
    · refine ⟨Rep.exists_represents hd v, ?_, ?_, ?_⟩
      · exact le_trans (le_add_of_nonneg_right (by positivity)) (far hd hp ha hadv step).le
      · exact isSystem hd hp.toRange v r' verified
      · exact (length_lt_mbar hd hp.toRange v (reach_mono goodAns_le r')).1
    · rw [ite_eq_right (quad_le_of_accurate hd hp.toRange ha v acc).not_gt] at e
      split_ifs at e
      cases e

end QL.P03
