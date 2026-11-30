/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Runs
public import QL.Text.Alg.Semantics.Wp
import QL.P03.Quotient.Frame
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Algo.Lattice.Rat.Basic
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Reduce.LLL.Size

/-! # Paper 3, Algorithm 8.7: preprocessing

One text for real numbers (Section 8) and for rational numbers (Section 11.1). The steps that the algorithm leaves
open are calls: LLL reduction, the alternative in step 5, the estimate. A vector `ζ = τ 𝐰` is given by `𝐰`, a row `g`
of `Ĝ` by `ǧ`. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Alg

section
variable {K : Type} {n : ℕ} [Field K] [LinearOrder K] (B : Matrix (Fin n) (Fin n) K) (τ2 δ H2 : K) [Enc K]

/-- Step 3, begun with `ψ`, reaches `ψ'`. -/
abbrev Removed (ans : AllowedAnswers (redSig K n)) (ψ ψ' : Rep K n) : Prop :=
  Reach ans (projectStep H2 (ψ.norms B τ2)) ψ ψ'

/-- Steps 5 and 6, with the matrices that step 4 has computed. -/
noncomputable abbrev gatherAt (ψ : Rep K n) : Rows ψ → Alg (redSig K n) (Rows ψ ⊕ (Rep K n ⊕ RedOut K n)) :=
  gatherStep τ2 δ ψ (ψ.gram B τ2) (ψ.gram B τ2)⁻¹

/-- The first call in step 5, after the rows `R`. -/
noncomputable abbrev chooseAt (ψ : Rep K n) (R : Rows ψ) : (redSig K n).Query :=
  .inl (.inr ⟨ψ, (ψ.gram B τ2)⁻¹, R.map (·.2)⟩)

/-- The rank-one update with `w` is applied to `ψ` in step 6. -/
@[expose] def AtUpdate (hn : 0 < n) (ans : AllowedAnswers (redSig K n)) (ψ : Rep K n) (w : Fin ψ.k → K) : Prop :=
  AtStep4 B τ2 δ H2 hn ans ψ ∧ ∃ R g, Reach ans (gatherAt B τ2 δ ψ) [] R ∧
    ans (chooseAt B τ2 ψ R) (some w) ∧ ans (.inr ⟨ψ, w⟩) g ∧ quad (ψ.gram B τ2) g ≤ 1 / 4 ∧
    τ2 * (g ⬝ᵥ w) ^ 2 < theta n δ ^ 2

/-- Counts the times that step 4 is reached: step 5 with no rows. -/
@[expose] def cntStep4 : (redSig K n).Query → ENNReal
  | .inl (.inr ⟨_, _, []⟩) => 1
  | _ => 0

/-- Counts the estimates. -/
@[expose] def cntEst : (redSig K n).Query → ENNReal
  | .inr _ => 1
  | _ => 0

end

/-! ## The steps one by one, and induction along a run -/

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [Enc K] {B : Matrix (Fin n) (Fin n) K} {τ2 δ H2 : K} {hn : 0 < n}
  {ψ ψ' : Rep K n} {ans ans' : AllowedAnswers (redSig K n)}

section
variable {s : List K}

theorem projectStep_inl : (projectStep H2 s ψ).Out ans (.inl ψ') ↔
    H2 ≤ s.getD (ψ.k - 1) 0 ∧ ψ.k ≠ 1 ∧ ψ' = ψ.drop := by
  unfold projectStep; split_ifs <;> simp_all

theorem projectStep_none : (projectStep H2 s ψ).Out ans (.inr none) ↔ H2 ≤ s.getD (ψ.k - 1) 0 ∧ ψ.k = 1 := by
  unfold projectStep; split_ifs <;> simp_all

theorem projectStep_some : (projectStep H2 s ψ).Out ans (.inr (some ψ')) ↔ s.getD (ψ.k - 1) 0 < H2 ∧ ψ' = ψ := by
  unfold projectStep; split_ifs <;> simp_all

end

omit [LinearOrder K] [Enc K] in
private theorem getD_norms (j : Fin ψ.k) : (ψ.norms B τ2).getD j 0 = gsSq (ψ.gram B τ2) j := by simp [Rep.norms]

omit [LinearOrder K] [Enc K] in
theorem gsSq_first : ∀ {k : ℕ} (Γ : Matrix (Fin k) (Fin k) K) (h : 0 < k), gsSq Γ ⟨0, h⟩ = Γ ⟨0, h⟩ ⟨0, h⟩
  | _ + 1, _, _ => rfl

/-- The removals do not change the Gram-Schmidt norms that step 3 reads. -/
private theorem Removed.norm_last (r : Removed B τ2 H2 ans ψ ψ') :
    (ψ.norms B τ2).getD (ψ'.k - 1) 0 = gsSq (ψ'.gram B τ2) ψ'.last := by
  have kept : ∀ j : Fin ψ'.k, (ψ.norms B τ2).getD j 0 = gsSq (ψ'.gram B τ2) j := by
    refine r.inv (I := fun φ => ∀ j : Fin φ.k, (ψ.norms B τ2).getD j 0 = gsSq (φ.gram B τ2) j) getD_norms ?_
    intro φ _ same o
    obtain ⟨-, -, rfl⟩ := projectStep_inl.1 o
    refine fun j => (same (j.castLE φ.drop_le)).trans ?_
    rw [Rep.gram_drop]
    exact (gsSq_lead ..).symm
  exact kept ψ'.last

/-- The outcomes of steps 2 and 3. -/
theorem shape_out {x} : (shape B τ2 H2 ψ).Out ans x ↔ ∃ U', ans (.inl (.inl ψ)) U' ∧
    if (ψ.change U').gram B τ2 (ψ.change U').first (ψ.change U').first < H2 then
      x = .inl (some (.inl (((ψ.change U').D B).col (ψ.change U').first)))
    else ∃ ψ', Removed B τ2 H2 ans (ψ.change U') ψ' ∧
      (gsSq (ψ'.gram B τ2) ψ'.last < H2 ∧ x = .inr ψ' ∨
        H2 ≤ gsSq (ψ'.gram B τ2) ψ'.last ∧ ψ'.k = 1 ∧ x = .inl none) := by
  have first (φ : Rep K n) : (φ.norms B τ2).getD 0 0 = φ.gram B τ2 φ.first φ.first :=
    (getD_norms φ.first).trans (gsSq_first ..)
  simp only [shape, askLLL, bind_eq, pure_eq, out_bind, out_inl, out_ite, out_loop, out_step, exists_eq_left,
    decide_eq_true_eq, first]
  refine exists_congr fun U' => and_congr_right fun _ => if_congr .rfl rfl (propext ⟨?_, ?_⟩) |>.to_iff
  · rintro ⟨_ | ψ', ⟨ψ₁, r, o⟩, e⟩
    · obtain ⟨long, one⟩ := projectStep_none.1 o
      exact ⟨ψ₁, r, .inr ⟨Removed.norm_last r ▸ long, one, e⟩⟩
    · obtain ⟨h, rfl⟩ := projectStep_some.1 o
      exact ⟨_, r, .inl ⟨Removed.norm_last r ▸ h, e⟩⟩
  · rintro ⟨ψ', r, ⟨h, e⟩ | ⟨h, h', e⟩⟩
    · exact ⟨_, ⟨ψ', r, projectStep_some.2 ⟨r.norm_last ▸ h, rfl⟩⟩, e⟩
    · exact ⟨_, ⟨ψ', r, projectStep_none.2 ⟨r.norm_last ▸ h, h'⟩⟩, e⟩

/-- The outcomes of steps 5 and 6. -/
theorem gatherStep_out {R : Rows ψ} {x} : (gatherAt B τ2 δ ψ R).Out ans x ↔
    ans (chooseAt B τ2 ψ R) none ∧ x = .inr (.inr (some (.inr ⟨ψ, R⟩))) ∨
    ∃ w g, ans (chooseAt B τ2 ψ R) (some w) ∧ ans (.inr ⟨ψ, w⟩) g ∧
      x = if 1 / 4 < quad (ψ.gram B τ2) g then .inr (.inr none)
        else if τ2 * (g ⬝ᵥ w) ^ 2 < theta n δ ^ 2 then .inr (.inl (ψ.widen w)) else .inl (R ++ [(w, g)]) := by
  simp only [gatherStep, askChoose, askEst, bind_eq, pure_eq, out_bind, out_inl, out_inr, Option.exists,
    out_step, out_ite, out_pure, exists_eq_left, decide_eq_true_eq, exists_and_left]
  refine or_congr_right (exists_congr fun w => and_congr_right fun _ => exists_congr fun g =>
    and_congr_right fun _ => ?_)
  split_ifs <;> rfl

theorem gatherStep_inl {R R' : Rows ψ} (h : (gatherAt B τ2 δ ψ R).Out ans (.inl R')) :
    ∃ w g, ans (chooseAt B τ2 ψ R) (some w) ∧ ans (.inr ⟨ψ, w⟩) g ∧ quad (ψ.gram B τ2) g ≤ 1 / 4 ∧
      theta n δ ^ 2 ≤ τ2 * (g ⬝ᵥ w) ^ 2 ∧ R' = R ++ [(w, g)] := by
  obtain ⟨-, ⟨⟩⟩ | ⟨w, g, h, h', e⟩ := gatherStep_out.1 h
  split_ifs at e with h₁ h₂
  exact ⟨w, g, h, h', not_lt.1 h₁, not_lt.1 h₂, Sum.inl.inj e⟩

theorem reduceRound_out {x} : (reduceRound B τ2 δ H2 ψ).Out ans x ↔
    (∃ o, (shape B τ2 H2 ψ).Out ans (.inl o) ∧ x = .inr o) ∨ ∃ ψ', (shape B τ2 H2 ψ).Out ans (.inr ψ') ∧
      ∃ R, Reach ans (gatherAt B τ2 δ ψ') [] R ∧ (gatherAt B τ2 δ ψ' R).Out ans (.inr x) := by
  simp only [reduceRound, bind_eq, out_step_bind]
  simp only [out_bind, Sum.exists, gather, bind_eq, out_step, exists_eq_left]
  rfl

theorem atStep4_iff : AtStep4 B τ2 δ H2 hn ans ψ ↔ InStep3 B τ2 δ H2 hn ans ψ ∧ gsSq (ψ.gram B τ2) ψ.last < H2 := by
  simp only [AtStep4, InStep3, shape_out]
  constructor
  · rintro ⟨ψ₀, h, U', hU, o⟩
    split_ifs at o with h₁
    obtain ⟨ψ', r, ⟨h₂, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := o
    exact ⟨⟨ψ₀, U', h, hU, not_lt.1 h₁, r⟩, h₂⟩
  · rintro ⟨⟨ψ₀, U', h, hU, h₁, r⟩, h₂⟩
    exact ⟨ψ₀, h, U', hU, by rw [ite_eq_right h₁.not_gt]; exact ⟨ψ, r, .inl ⟨h₂, rfl⟩⟩⟩

theorem AtStep4.inStep3 (h : AtStep4 B τ2 δ H2 hn ans ψ) : InStep3 B τ2 δ H2 hn ans ψ := (atStep4_iff.1 h).1

/-- A round leads back to step 2 only by a rank-one update. -/
theorem reduceRound_inl (h : AtStep2 B τ2 δ H2 hn ans ψ) (o : (reduceRound B τ2 δ H2 ψ).Out ans (.inl ψ')) :
    ∃ ψ₁ w, (shape B τ2 H2 ψ).Out ans (.inr ψ₁) ∧ AtUpdate B τ2 δ H2 hn ans ψ₁ w ∧ ψ' = ψ₁.widen w := by
  obtain ⟨_, -, ⟨⟩⟩ | ⟨ψ₁, s, R, r, o⟩ := reduceRound_out.1 o
  obtain ⟨-, ⟨⟩⟩ | ⟨w, g, h₁, h₂, e⟩ := gatherStep_out.1 o
  split_ifs at e with h₃ h₄
  · cases e
  · cases e
    exact ⟨ψ₁, w, s, ⟨⟨ψ, h, s⟩, R, g, r, h₁, h₂, not_lt.1 h₃, h₄⟩, rfl⟩

/-- Step 2 is reached at the start and after a rank-one update. -/
theorem AtStep2.cases (h : AtStep2 B τ2 δ H2 hn ans ψ) :
    ψ = .start K hn ∨ ∃ ψ₁ w, AtUpdate B τ2 δ H2 hn ans ψ₁ w ∧ ψ = ψ₁.widen w := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨ψ₀, r, o⟩
  · exact .inl e
  · obtain ⟨ψ₁, w, -, h⟩ := reduceRound_inl r o
    exact .inr ⟨ψ₁, w, h⟩

/-- An invariant of step 3. -/
theorem project_induction {I : Rep K n → Prop} {ψ₀ U'} (h₀ : AtStep2 B τ2 δ H2 hn ans ψ₀) (hU : ans (.inl (.inl ψ₀)) U')
    (long : H2 ≤ (ψ₀.change U').gram B τ2 (ψ₀.change U').first (ψ₀.change U').first)
    (r : Removed B τ2 H2 ans (ψ₀.change U') ψ) (base : I (ψ₀.change U'))
    (drop : ∀ ψ, AtRemoval B τ2 δ H2 hn ans ψ → I ψ → I ψ.drop) : I ψ := by
  induction r with
  | refl => exact base
  | tail r o ih =>
    obtain ⟨le, ne, rfl⟩ := projectStep_inl.1 o
    exact drop _ ⟨⟨ψ₀, U', h₀, hU, long, r⟩, Removed.norm_last r ▸ le, ne⟩ ih

/-- An invariant of the representation along a run. -/
theorem run_induction {I : Rep K n → Prop} (start : I (.start K hn))
    (change : ∀ ψ U', AtStep2 B τ2 δ H2 hn ans ψ → ans (.inl (.inl ψ)) U' → I ψ → I (ψ.change U'))
    (drop : ∀ ψ, AtRemoval B τ2 δ H2 hn ans ψ → I ψ → I ψ.drop)
    (widen : ∀ ψ w, AtUpdate B τ2 δ H2 hn ans ψ w → I ψ → I (ψ.widen w)) :
    (∀ ψ, AtStep2 B τ2 δ H2 hn ans ψ → I ψ) ∧ ∀ ψ, InStep3 B τ2 δ H2 hn ans ψ → I ψ := by
  have step2 (ψ) (h : AtStep2 B τ2 δ H2 hn ans ψ) : I ψ := by
    induction h with
    | refl => exact start
    | tail r o ih =>
      obtain ⟨ψ₁, w, s, u, rfl⟩ := reduceRound_inl r o
      obtain ⟨U', hU, s⟩ := shape_out.1 s
      split_ifs at s with long
      obtain ⟨_, r', ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := s
      exact widen _ w u (project_induction r hU (not_lt.1 long) r' (change _ _ r hU ih) drop)
  refine ⟨step2, fun ψ ⟨_, _, h, hU, long, r⟩ => ?_⟩
  exact project_induction h hU long r (change _ _ h hU (step2 _ h)) drop

theorem reach_mono {S : Interface} {σ α : Type} {ans ans' : AllowedAnswers S} {b : σ → Alg S (σ ⊕ α)} {s s' : σ}
    (e : ∀ q x, ans q x → ans' q x) (h : Reach ans b s s') : Reach ans' b s s' := .mono (fun _ _ => Out.mono e) _ _ h

section
variable (e : ∀ q x, ans q x → ans' q x)
include e

theorem AtStep2.mono (h : AtStep2 B τ2 δ H2 hn ans ψ) : AtStep2 B τ2 δ H2 hn ans' ψ := reach_mono e h

theorem AtStep4.mono : AtStep4 B τ2 δ H2 hn ans ψ → AtStep4 B τ2 δ H2 hn ans' ψ :=
  fun ⟨ψ₀, h, o⟩ => ⟨ψ₀, h.mono e, o.mono e⟩

theorem InStep3.mono : InStep3 B τ2 δ H2 hn ans ψ → InStep3 B τ2 δ H2 hn ans' ψ :=
  fun ⟨ψ₀, U', h, hU, o, r⟩ => ⟨ψ₀, U', h.mono e, e _ _ hU, o, reach_mono e r⟩

end

/-! ## Removals keep the first Gram-Schmidt vectors -/

private theorem isRed_iff {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) : IsSiegelReduced (Sp.c Γ) ↔
    IsSizeReduced Γ ∧ ∀ i j : Fin k, (j : ℕ) = i + 1 → gsSq Γ i ≤ 2 * gsSq Γ j := by
  rw [RatLat.isRed_iff_gram (Sp.linearIndependent_c hΓ), Sp.gram_c hΓ]

private theorem isRed_lead {k l : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ} {Γ' : Matrix (Fin l) (Fin l) ℝ} (hΓ : Γ.PosDef)
    (hΓ' : Γ'.PosDef) (h : l ≤ k) (e : Γ' = lead Γ h) (red : IsSiegelReduced (Sp.c Γ)) : IsSiegelReduced (Sp.c Γ') := by
  obtain ⟨size, siegel⟩ := (isRed_iff hΓ).1 red
  rw [isRed_iff hΓ', e]
  simp only [IsSizeReduced, gsMu_lead, gsSq_lead]
  exact ⟨fun i j => size _ _, fun i j succ => siegel _ _ succ⟩

variable [Emb K]

section
omit [Enc K]

/-- A unimodular matrix that makes the basis LLL-reduced without longer Gram-Schmidt vectors is an answer in step 2. -/
theorem lllAns_of_isLLL (hd : Data B τ2) (h : ψ.Valid) {U'} (unit : IsUnit U'.det) (red : IsLLL ((ψ.change U').G B τ2))
    (le : ∀ i, gsSq ((ψ.change U').G B τ2) i ≤ maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) ^ 2) : lllAns B τ2 ψ U' := by
  have pd := Rep.posDef_G hd (h.change unit)
  refine fun _ => ⟨unit, (isRed_iff pd).2 ⟨red.size, fun i j succ => ?_⟩,
    maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun i => le_of_sq_le_sq (Sp.normSq_gs pd i ▸ le i)
      (maxGramSchmidtNorm_nonneg _)⟩
  simpa [succ] using red.gsSq_le pd (j := i) (i := j) (Fin.le_def.2 (succ ▸ Nat.le_succ _))

theorem Rep.G_drop : ψ.drop.G B τ2 = lead (ψ.G B τ2) ψ.drop_le := congrArg (Matrix.map · re) Rep.gram_drop

theorem Rep.norm_gs_drop (hd : Data B τ2) (h : ψ.Valid) (j) :
    ‖gramSchmidt ℝ (Sp.c (ψ.drop.G B τ2)) j‖ = ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) (Fin.castLE ψ.drop_le j)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Rep.normSq_gs hd (ψ := ψ.drop) h, Rep.normSq_gs hd h, Rep.gram_drop]
  exact congrArg re (gsSq_lead ..)

theorem Rep.isRed_drop (hd : Data B τ2) (h : ψ.Valid) (red : IsSiegelReduced (Sp.c (ψ.G B τ2))) :
    IsSiegelReduced (Sp.c (ψ.drop.G B τ2)) :=
  isRed_lead (Rep.posDef_G hd h) (Rep.posDef_G hd (ψ := ψ.drop) h) ψ.drop_le Rep.G_drop red

theorem Rep.gsMax_drop (hd : Data B τ2) (h : ψ.Valid) :
    maxGramSchmidtNorm (Sp.c (ψ.drop.G B τ2)) ≤ maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) :=
  maxGramSchmidtNorm_le
    (maxGramSchmidtNorm_nonneg _) fun j => Rep.norm_gs_drop hd h j ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm ..

end

private theorem valid_run : (∀ ψ, AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ → ψ.Valid) ∧
    ∀ ψ, InStep3 B τ2 δ H2 hn (anyAns B τ2 δ) ψ → ψ.Valid :=
  run_induction (Rep.valid_start hn) (fun _ _ _ hU h => h.change (hU h).1) (fun _ _ h => h) fun _ _ _ h => h

theorem AtStep2.valid (h : AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) : ψ.Valid := valid_run.1 _ h

theorem InStep3.valid (h : InStep3 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) : ψ.Valid := valid_run.2 _ h

variable (B τ2) in
/-- What holds of `ψ` if its basis consists of the first vectors of the basis `ψ₁` that step 2 made of `ψ₀`. -/
structure Rep.Projects (ψ₀ ψ₁ ψ : Rep K n) : Prop where
  valid : ψ.Valid
  red : IsSiegelReduced (Sp.c (ψ.G B τ2))
  gsMax_le : maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) ≤ maxGramSchmidtNorm (Sp.c (ψ₀.G B τ2))
  length : ψ.W.length = ψ₀.W.length
  first : ψ.gram B τ2 ψ.first ψ.first = ψ₁.gram B τ2 ψ₁.first ψ₁.first

theorem project_red (hd : Data B τ2) {ψ₀ U'} (h₀ : AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ₀)
    (hU : anyAns B τ2 δ (.inl (.inl ψ₀)) U') (r : Removed B τ2 H2 (anyAns B τ2 δ) (ψ₀.change U') ψ) :
    Rep.Projects B τ2 ψ₀ (ψ₀.change U') ψ := by
  obtain ⟨unit, red, le⟩ := hU h₀.valid
  induction r with
  | refl => exact ⟨h₀.valid.change unit, red, le, List.length_map .., rfl⟩
  | tail _ o ih =>
    obtain ⟨-, -, rfl⟩ := projectStep_inl.1 o
    refine ⟨ih.valid, Rep.isRed_drop hd ih.valid ih.red, (Rep.gsMax_drop hd ih.valid).trans ih.gsMax_le,
      (List.length_map ..).trans ih.length, ?_⟩
    rw [Rep.gram_drop, ← ih.first]
    rfl

end QL.P03
