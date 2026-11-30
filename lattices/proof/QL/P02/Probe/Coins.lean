/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Cut.Poly
public import QLStatement.P02.Text.TwoRuns
public import QL.P02.Probe.Walk
import QL.Data.Real.Fun
public import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Draw.Klein.Rules
import QL.P02.Haar.Hom
import QL.Poly.Given.Held
import QL.Data.ZModule.Vectors
public import QL.Prob.Pmf.Bits
import QL.Num.Special.Zeta
import QL.Run.Texts.BriskCosts
public import QL.Algo.Draw.Lattice.Bits
public import QL.Prob.Laws.LeadingOnes

/-! # Paper 2, Appendix A.3: the query procedure with random bits -/

public section

namespace QL.P02.Rand

open InnerProductSpace (gramSchmidt)
open Real Alg Euclid Module Submodule Matrix End
open scoped ENNReal

/-! ## Appendix A.3: an integer `d ≥ 1` with probability proportional to `d^(-j)`, by rejection sampling -/

section
/-- The output of an iteration, given `l`, if the acceptance with probability `θ` has the distribution `β θ`. -/
@[expose] noncomputable def givenLaw (β : ℚ → PMF Bool) (j l : ℕ) : PMF (Option ℕ) :=
  (uniformBelow (2 ^ l)).bind fun x => (β (accept j l (2 ^ l + x))).map fun keep =>
    if keep then some (2 ^ l + x) else none

/-- The distribution of the output of `ones`, after `l` bits equal to `1` and with at most `r` bits left. -/
@[expose] noncomputable def onesLaw : (r l : ℕ) → PMF (Option ℕ)
  | 0, _ => .pure none
  | r + 1, l => (PMF.uniformOfFintype Bool).bind fun b => if b then onesLaw r (l + 1) else .pure (some l)

/-- The distribution of the output of one iteration. -/
@[expose] noncomputable def tryLaw (β : ℚ → PMF Bool) (j p : ℕ) : PMF (Option ℕ) :=
  (onesLaw (2 * p + 1) 0).bind fun o => o.elim (.pure none) (givenLaw β j)

/-- The distribution of the output of `zeta`. -/
@[expose] noncomputable def zetaApx (j p : ℕ) : PMF ℕ := PMF.firstOf (tryLaw (Draw.bernApx · (2 * p)) j p) (2 * p) 1

variable {j p k : ℕ}

theorem dist_coin : coin.Dist .fair (.uniformOfFintype Bool) :=
  ((Draw.dist_flips 1).map _).congr
    (PMF.map_uniform_of_bijective (f := fun ω : Fin 1 → Bool => ω 0) (Equiv.funUnique _ _).bijective)

theorem dist_ones (k : ℕ) : (ones k).Dist .fair (onesLaw (k + 1) 0) := by
  refine Law.loop (X := fun l => onesLaw (k + 1 - l) l) (κ := fun l => if k < l then .pure (.inr none) else
    (PMF.uniformOfFintype Bool).map fun b => if b then .inl (l + 1) else .inr (some l)) ⊤ (k + 1 - ·) trivial
    (fun l _ => .ite (fun _ => .pure _) fun _ => dist_coin.map _) (fun l l' _ next => ⟨trivial, ?_⟩) fun l _ => ?_
  · split_ifs at next with aborted
    · simp at next
    · obtain ⟨_ | _, -, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 next
      omega
  · split_ifs with aborted
    · rw [Nat.sub_eq_zero_of_le aborted, PMF.pure_bind, onesLaw, Sum.elim_inr]
    · rw [show k + 1 - l = k + 1 - (l + 1) + 1 by omega, onesLaw, PMF.bind_map]
      exact congrArg _ (funext fun | true => rfl | false => rfl)

theorem sure_ones {ans} : (ones k).Sure ans fun o => ∀ l ∈ o, l ≤ k := by
  refine .loop ⊤ trivial fun l _ => .bind (P := (· = l)) (.step rfl) ?_
  rintro _ rfl
  split_ifs with aborted
  · exact .pure nofun
  · rintro _ ⟨_ | _, -, rfl⟩
    exacts [by simpa using aborted, trivial]

theorem real_bit (b : Bool) : (PMF.uniformOfFintype Bool).real b = 2⁻¹ := by simp [PMF.real]

private theorem leadingOnes_eq : PMF.leadingOnes =
    (PMF.uniformOfFintype Bool).bind fun b => if b then PMF.leadingOnes.map (· + 1) else .pure 0 := by
  refine PMF.ext_real fun t => ?_
  rw [PMF.real_bind, PMF.ex_bool]
  cases t <;> simp [PMF.real_map, PMF.real_leadingOnes, PMF.real_pure, real_bit, pow_succ']

/-- An iteration with at most `r` bits is aborted with probability at most `2^(-r)`. -/
theorem tv_onesLaw (r l : ℕ) : (onesLaw r l).totalVariation (PMF.leadingOnes.map fun t => some (l + t)) ≤ 2⁻¹ ^ r := by
  induction r generalizing l with
  | zero => simpa using PMF.tv_le_one ..
  | succ r ih =>
    rw [onesLaw, leadingOnes_eq, PMF.map_bind]
    refine (PMF.tv_bind_right ..).trans ?_
    simpa [PMF.ex_bool, real_bit, PMF.map_comp, PMF.pure_map, Function.comp_def, pow_succ', add_assoc,
      add_comm 1] using ih (l + 1)

theorem dist_zeta (j p : ℕ) : (zeta j p).Dist .fair (zetaApx j p) :=
  (Law.tries ((dist_ones _).bind fun
    | none, _ => .pure _
    | some _, _ => (Draw.dist_bits _).bind fun _ _ =>
      .step_bind ((Draw.dist_bern _ _).bind fun _ _ => .step _)) _).map _

theorem sure_zeta {ans} : (zeta j p).Sure ans (1 ≤ ·) := by
  rintro _ ⟨_ | d, o, rfl⟩
  · exact le_rfl
  · obtain ⟨l, -, x, -, _, ⟨-, -, rfl⟩, _ | _, -, -, -, ⟨⟩⟩ := out_andThen.1 (out_tries o)
    exact Nat.one_le_two_pow.trans (Nat.le_add_right ..)

/-- PAPER. P02 Appendix A.3, second item: `2^(2l) d^(-j) ≤ 1` for `d ≥ 2^l`. -/
theorem accept_mem (hj : 2 ≤ j) (l x : ℕ) : (accept j l (2 ^ l + x) : ℝ) ∈ Set.Icc 0 1 := by
  have h : (2 : ℝ) ^ l ≤ 2 ^ l + x := le_add_of_nonneg_right x.cast_nonneg
  simp only [accept]
  push_cast
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  grw [mul_comm, pow_mul, h]
  exact pow_le_pow_right₀ ((one_le_pow₀ one_le_two).trans h) hj

/-- An iteration with exact acceptance, given `l`. -/
theorem givenLaw_real (hj : 2 ≤ j) (l d : ℕ) : (givenLaw (fun θ => PMF.bernoulliReal θ) j l).real (some d) =
    if l = Nat.log 2 d ∧ d ≠ 0 then 2 ^ l * (d : ℝ)⁻¹ ^ j else 0 := by
  have range : l = Nat.log 2 d ∧ d ≠ 0 ↔ 2 ^ l ≤ d ∧ d < 2 ^ (l + 1) :=
    ⟨fun ⟨e, ne⟩ => e ▸ ⟨Nat.pow_log_le_self 2 ne, Nat.lt_pow_succ_log_self one_lt_two d⟩,
      fun h => ⟨(Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2).symm, ((Nat.two_pow_pos l).trans_le h.1).ne'⟩⟩
  have accepted (x) :
      ((PMF.bernoulliReal (accept j l (2 ^ l + x))).map fun keep => if keep then some (2 ^ l + x) else none).real
        (some d) =
      if d = 2 ^ l + x then (accept j l (2 ^ l + x) : ℝ) else 0 := by
    rw [← PMF.bind_pure_comp, PMF.real_bind, PMF.ex_bool, (PMF.real_bernoulliReal (accept_mem hj l x)).1]
    simp [PMF.real_pure]
  simp only [range, givenLaw, PMF.real_bind, PMF.expectation, accepted, real_uniformBelow Nat.one_le_two_pow]
  rw [tsum_eq_single (d - 2 ^ l) fun x hx => by rw [ite_eq_right (show ¬d = 2 ^ l + x by omega), mul_zero]]
  by_cases h : 2 ^ l ≤ d ∧ d < 2 ^ (l + 1)
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), accept, Nat.add_sub_cancel' h.1]
    push_cast
    rw [two_mul, pow_add, inv_pow]
    field_simp
  · rw [ite_eq_right h]
    split_ifs <;> first | omega | simp

/-- An iteration with exact acceptance that is never aborted. -/
@[expose] noncomputable def idealTry (j : ℕ) : PMF (Option ℕ) :=
  PMF.leadingOnes.bind (givenLaw (fun θ => PMF.bernoulliReal θ) j)

theorem idealTry_real (hj : 2 ≤ j) (d : ℕ) : (idealTry j).real (some d) = if d = 0 then 0 else (d : ℝ)⁻¹ ^ j / 2 := by
  simp only [idealTry, PMF.real_bind .leadingOnes, PMF.expectation, givenLaw_real hj]
  rw [tsum_eq_single (Nat.log 2 d) fun l hl => by simp [hl], PMF.real_leadingOnes, pow_succ, inv_pow (2 : ℝ)]
  by_cases zero : d = 0
  · simp [zero]
  · simp only [zero, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
    field_simp

theorem idealTry_real_eq (hj : 2 ≤ j) (d : ℕ) :
    (idealTry j).real (some d) = (riemannZeta j).re / 2 * (zetaLaw j).real d := by
  have z : 1 ≤ (riemannZeta j).re := one_le_re_zeta hj
  rw [idealTry_real hj, zetaLaw_real hj]
  split_ifs
  · simp
  · field_simp

/-- PAPER. P02 Appendix A.3, second item: an iteration accepts with probability `ζ(j)/2 ≥ 1/2`; `ℓ` is the distribution
of the number of bits `1` before the first `0`. -/
theorem pr_accept (hj : 2 ≤ j) {ℓ : PMF ℕ} (hℓ : ∀ l, ℓ l = 2⁻¹ ^ (l + 1)) :
    (ℓ.bind fun l => (uniformBelow (2 ^ l)).bind fun x => (PMF.bernoulliReal (accept j l (2 ^ l + x))).map fun keep =>
      if keep then some (2 ^ l + x) else none).prob {none}ᶜ = (riemannZeta j).re / 2 ∧
    1 / 2 ≤ (riemannZeta j).re / 2 := by
  obtain rfl : ℓ = .leadingOnes := PMF.ext hℓ
  change (idealTry j).prob _ = _ ∧ _
  rw [PMF.pr_compl, PMF.pr_singleton, PMF.real_none_eq (idealTry_real_eq hj), sub_sub_cancel]
  exact ⟨rfl, by linarith [one_le_re_zeta hj]⟩

/-- The sample `d` is within `(3p + 1) 2^(-2p)` of the exact one. -/
theorem tv_zetaApx_le_mul (hj : 2 ≤ j) : (zetaApx j p).totalVariation (zetaLaw j) ≤ (3 * p + 1) * 2⁻¹ ^ (2 * p) := by
  have approx : (tryLaw (Draw.bernApx · (2 * p)) j p).totalVariation (idealTry j) ≤
      2⁻¹ ^ (2 * p + 1) + 2⁻¹ ^ (2 * p) := by
    have ideal : idealTry j = (PMF.leadingOnes.map fun t => some (0 + t)).bind fun o =>
        o.elim (.pure none) (givenLaw (fun θ => PMF.bernoulliReal θ) j) := by
          simp [idealTry, PMF.bind_map, Function.comp_def]
    refine ideal ▸ PMF.tv_bind_bind_le (tv_onesLaw _ 0) fun
      | none, _ => by simp
      | some _, _ => PMF.tv_bind_le_of_forall fun x _ => (PMF.tv_map_le ..).trans
        ((Draw.tv_bernApx (e := 0) (accept_mem hj _ x) (by simp) _).trans_eq (zero_add _))
  have fail : (idealTry j).real none ≤ 2⁻¹ := by
    have accepts : 1 / 2 ≤ (idealTry j).prob {none}ᶜ :=
      (pr_accept hj (ℓ := .leadingOnes) fun _ => rfl).elim fun exact half => half.trans_eq exact.symm
    rw [PMF.pr_compl, PMF.pr_singleton] at accepts
    linarith
  calc _ ≤ (2 * p : ℕ) * (2⁻¹ ^ (2 * p + 1) + 2⁻¹ ^ (2 * p)) + (idealTry j).real none ^ (2 * p) :=
        (PMF.tv_triangle ..).trans
          (add_le_add (tv_firstOf_le approx (2 * p) 1) (PMF.tv_tries_getD_le _ (idealTry_real_eq hj) 1))
    _ ≤ _ := by
        grw [fail]
        exact le_of_eq (by push_cast; ring)

theorem mul_inv_pow_two_mul_le (hp : 8 ≤ p) : (3 * p + 1) * (2⁻¹ : ℝ) ^ (2 * p) ≤ 2⁻¹ ^ p := by
  have count : (3 * p + 1 : ℝ) ≤ 2 ^ p := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    have growth : (q : ℝ) + 1 ≤ 2 ^ q := mod_cast Nat.lt_two_pow_self
    push_cast
    rw [pow_add]
    linarith [q.cast_nonneg (α := ℝ)]
  grw [count, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

theorem tv_zetaApx (hj : 2 ≤ j) (hp : 8 ≤ p) : (zetaApx j p).totalVariation (zetaLaw j) ≤ 2⁻¹ ^ p :=
  (tv_zetaApx_le_mul hj).trans (mul_inv_pow_two_mul_le hp)

variable {Γ : Ctx}

theorem brisk_coin : Brisk Γ (fun _ => ⊤) fun _ => coin := by poly [Draw.swift_flips, coin]

theorem brisk_ones {k : Γ.ι → ℕ} (hk : PolyU Γ k) : Brisk Γ (fun _ => ⊤) fun i => ones (k i) := by
  refine .loop_measure (fun i l => l ≤ k i + 1) (fun i l => k i + 1 - l) (.const 0)
    (Feas.step_bind .var (.ite (by poly) (.pure (.inr .none)) (.bind brisk_coin (.pure (by poly)))))
    ⟨_, (PBd.const 2).mul hk.un_succ.toPoly.leafCount, fun _ _ => leafCount_nat_mono⟩ hk.un_succ.bd (fun _ =>
      zero_le) ?_
  rintro i l l' - ⟨_, ⟨-, -, rfl⟩, next⟩
  rw [out_ite] at next
  split_ifs at next with aborted
  · cases next
  · obtain ⟨_ | _, -, ⟨⟩⟩ := next
    omega

theorem brisk_zeta {j p : Γ.ι → ℕ} (hj : PolyU Γ j) (hp : PolyU Γ p) :
    Brisk Γ (fun _ => ⊤) fun i => zeta (j i) (p i) := by
  have twice : PolyU Γ fun i => 2 * p i := by poly
  have lead : PolyU (Γ.ext (fun _ => ℕ) fun i l => (ones (2 * p i)).Out ⊤ (some l)) fun x => x.2.1 :=
    .of_le .var twice.weaken fun x => sure_ones _ x.2.2 _ rfl
  refine .bind (.tries twice (.andThen (brisk_ones twice) (.bind (Draw.swift_bits lead) (.step_let (by poly)
    (.bind (Draw.swift_bern ?_ twice.weaken.weaken.weaken) (.step _ ?_)))))) (.pure (by poly))
  · poly [accept]
  · poly

end

/-! ## Appendix A.3: the samples of Part 2 with random bits -/

section
variable {n p : ℕ}

noncomputable instance : Logs := ⟨fun _ => inferInstance, fun _ => inferInstance⟩

theorem tentQ_spec (τ : ℚ) (p : ℕ) : |tentQ τ p - tent τ| ≤ 2⁻¹ ^ p := app_spec _ (h := Logs.omega τ) p

/-- The distributions of the samples. -/
@[expose] noncomputable def apxDraws (n p : ℕ) : Draws PMF n where
  step _ := pure
  reduce B := pure (redOf B)
  orth G L := pure (gsFrom G L)
  bit := .uniformOfFintype Bool
  bits k := uniformBelow (2 ^ k)
  cols B sq C := (PMF.pi fun j : Fin n => (Draw.kleinLaw (cols B) sq (-C.col j) p).map (· + C.col j)).map fun f =>
    of fun i j => f j i
  zetas := PMF.pi fun i : Fin n => if i.1 = 0 then .pure 1 else zetaApx (i + 1) p
  unif a := Draw.unifApx a p
  bern θ := Draw.bernApx θ p
  bernW τ := Draw.bernApx (tentQ τ (p + 1)) (p + 1)
  hnf d := (PMF.pi fun x : Fin n × Fin n => if x.1 < x.2 then Draw.unifApx (d x.1) p else
    .pure (if x.1 = x.2 then d x.1 else 0)).map fun f => of fun i j => f (i, j)

theorem ColsOk.klein {B : QMat n} {sq : ℚ} (h : ColsOk B sq) (c : QVec n) : Draw.KleinOk (cols B) sq c := by
  refine ⟨indep_cols_iff.2 h.det_ne, mem_spanQ.2 ?_, h.pos, by rw [congrArg Nat.cast (length_cols B)]; exact h.le⟩
  rw [← sp_latL, ← lat_eq_latL, (full_ratLat h.det_ne).top]
  trivial

theorem ptLaw_eq {B : QMat n} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s) (c : QVec n) :
    ptLaw B s (toSpace c) = (Draw.exact (cols B) s (-c)).map (· + c) := by
  have e : (ptLaw B s (toSpace c)).map toSpace = ((Draw.exact (cols B) s (-c)).map (· + c)).map toSpace := by
    rw [ptLaw_map hB hs, PMF.map_comp, show toSpace ∘ (· + c) = (· + toSpace c) ∘ toSpace from
      funext fun x => map_add toSpace x c, ← PMF.map_comp, Draw.map_exact (indep_cols_iff.2 hB) hs, ← lat_eq_latL,
        map_neg toSpace,
        cosetLaw, neg_neg, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => (neg_add_cancel_right ..).symm)
  exact PMF.ext_real fun x => by
    rw [← PMF.real_map_of_injective _ toSpace_injective, e,
      PMF.real_map_of_injective _ toSpace_injective]

theorem ColsOk.tv_column {B : QMat n} {sq : ℚ} (h : ColsOk B sq) (hp : 8 ≤ p) (c : QVec n) :
    ((Draw.kleinLaw (cols B) sq (-c) p).map (· + c)).totalVariation (ptLaw B √sq (toSpace c)) ≤ 2⁻¹ ^ p := by
  rw [ptLaw_eq h.det_ne (sqrt_pos.2 (mod_cast h.pos))]
  exact (PMF.tv_map_le ..).trans (Draw.tv_kleinLaw (h.klein _) hp)

theorem tv_bernoulliReal {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (Draw.bernApx θ p).totalVariation (PMF.bernoulliReal θ) ≤ 2⁻¹ ^ p :=
  (Draw.tv_bernApx (e := 0) ⟨mod_cast h0, mod_cast h1⟩ (by simp) p).trans_eq (zero_add _)

theorem tv_bernW (τ : ℚ) :
    (Draw.bernApx (tentQ τ (p + 1)) (p + 1)).totalVariation (PMF.bernoulliReal (tent τ)) ≤ 2⁻¹ ^ p :=
  (Draw.tv_bernApx (tent_mem _) (tentQ_spec _ _) _).trans_eq (by ring)

/-- Appendix A.3: every sample is within `2^(-p)` of the exact one, and an instruction draws at most `n²` samples. -/
theorem sound_near (hn : 1 ≤ n) (hp : 8 ≤ p) :
    (apxDraws n p).Sound (nearJudge (e := n ^ 2 * 2⁻¹ ^ p) (by positivity)) (exact n) := by
  have one : (2⁻¹ : ℝ) ^ p ≤ (1 : ℕ) * (n ^ 2 * 2⁻¹ ^ p) := by simpa using hn
  have row : ∑ _ : Fin n, (2⁻¹ : ℝ) ^ p ≤ (1 : ℕ) * (n ^ 2 * 2⁻¹ ^ p) := by
    simpa using le_self_pow₀ (Nat.one_le_cast (α := ℝ).2 hn) two_ne_zero
  refine
    { step _ _ := (nearJudge _).pure rfl
      last := (nearJudge _).map
      lastMap h hf := by simpa only [apxDraws, exact_step, pure_bind] using (nearJudge _).map h hf
      reduce _ := (nearJudge _).pure rfl
      orth _ _ := (nearJudge _).pure rfl
      bit := nearJudge_self fun _ _ => trivial
      bits k := nearJudge_self ((sound_exact (n := n)).bits k).2
      cols C h := ⟨?_, (sound_exact.cols C h).2⟩
      zetas := ⟨?_, sound_exact.zetas.2⟩
      unif ha := ⟨(Draw.tv_unifApx ha p).trans one, (sound_exact.unif ha).2⟩
      bern h0 h1 := ⟨(tv_bernoulliReal h0 h1).trans one, fun _ _ => trivial⟩
      bernW _ := ⟨(tv_bernW _).trans one, fun _ _ => trivial⟩
      hnf hd := ⟨?_, (sound_exact.hnf hd).2⟩ }
  · exact (PMF.tv_map_le ..).trans
      ((PMF.tv_pi_le ..).trans ((Finset.sum_le_sum fun j _ => h.tv_column hp (C.col j)).trans row))
  · refine (PMF.tv_pi_le ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans row)
    split
    exacts [by simp, tv_zetaApx (by omega) hp]
  · refine (PMF.tv_map_le ..).trans
      ((PMF.tv_pi_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2⁻¹ ^ p) fun x _ => ?_).trans_eq
      (by simp [sq])))
    split
    exacts [Draw.tv_unifApx (hd _) p, by simp]

/-! ### Gram-Schmidt orthogonalization of a list -/

section
variable {D : List (QVec n)} {v : QVec n}

private theorem spanL_concat_le {x y : QVec n} (h : toSpace x ∈ spanL D ⊔ spanL [y]) :
    spanL D ⊔ spanL [x] ≤ spanL D ⊔ spanL [y] := sup_le le_sup_left (spanL_le.2 (List.forall_mem_singleton.2 h))

/-- A nonzero multiple of the Gram-Schmidt vector of `e` adds the same direction as `e`. -/
theorem spanL_concat_gs (e : QVec n) {c : ℚ} (hc : c ≠ 0) :
    spanL D ⊔ spanL [c • (e - projL D *ᵥ e)] = spanL D ⊔ spanL [e] := by
  have proj : toSpace (projL D *ᵥ e) ∈ spanL D := by
    rw [vecR_mulVec, act_projL]
    exact starProjection_apply_mem ..
  refine le_antisymm (spanL_concat_le ?_) (spanL_concat_le ?_)
  · rw [toSpace_smul, map_sub toSpace]
    exact smul_mem _ _ (sub_mem (mem_sup_right (fam_mem_spanL (.head _))) (mem_sup_left proj))
  · have split : toSpace e = (c : ℝ)⁻¹ • toSpace (c • (e - projL D *ᵥ e)) + toSpace (projL D *ᵥ e) := by
      rw [toSpace_smul, inv_smul_smul₀ (mod_cast hc), map_sub toSpace, sub_add_cancel]
    rw [split]
    exact add_mem (smul_mem _ _ (mem_sup_right (fam_mem_spanL (.head _)))) (mem_sup_left proj)

/-- The Gram-Schmidt vectors of the members of `D`. -/
private abbrev gsAll (D : List (QVec n)) : List (QVec n) := gsFrom [] D

private theorem gsAll_concat : gsAll (D ++ [v]) = gsAll D ++ [gsNext (gsAll D) v] := List.foldl_concat ..

private theorem gsFrom_gsAll (D L : List (QVec n)) : gsFrom (gsAll D) L = gsAll (D ++ L) := List.foldl_append.symm

private theorem map_gsAll_take {k : ℕ} (hk : k ≤ D.length) :
    (gsAll (D.take k)).map toSpace = (List.range k).map (gramSchmidt ℝ fun j => toSpace (D.getD j 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have next (G : List (QVec n)) (v) :
        toSpace (gsNext G v) =
          toSpace v - ((G.map toSpace).map fun w => (inner ℝ w (toSpace v) / ‖w‖ ^ 2) • w).sum := by
      rw [gsNext, map_sub toSpace, sub_right_inj]
      induction G <;> simp_all
        [inner_toSpace, norm_vecR_sq, dotProduct_comm v, toSpace_smul, map_add toSpace, map_zero toSpace]
    rw [List.take_succ_eq_append_getElem hk, gsAll_concat, List.map_append, List.map_singleton, next,
      ih (Nat.le_of_succ_le hk), List.range_succ, List.map_append, List.map_singleton, List.map_map,
      show List.sum _ = ∑ j ∈ .range k, _ from rfl, ← Nat.Iio_eq_range, ← List.getD_eq_getElem _ 0 hk]
    exact congrArg (_ ++ [·])
      (sub_eq_of_eq_add (InnerProductSpace.gramSchmidt_def'' ℝ (fun j => toSpace (D.getD j 0)) k))

private theorem gsAll_eq (D : List (QVec n)) :
    gsAll D = (List.range D.length).map fun j => D.getD j 0 - projL (D.take j) *ᵥ D.getD j 0 := by
  refine List.map_injective_iff.2 (toSpace_injective) ?_
  rw [← D.take_length, map_gsAll_take le_rfl, D.take_length, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have span : span ℝ ((fun j => toSpace (D.getD j 0)) '' Set.Iio j) = spanL (D.take j) := by
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by grind⟩, by grind [fam]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by grind, by grind [fam]⟩
  rw [gramSchmidtVector_eq_projAlong, Function.comp, map_sub toSpace, vecR_mulVec, act_projL, ← span]
  exact starProjection_orthogonal_val _

theorem always_orthText {S : Interface} (G L : List (QVec n)) : Always (orthText G L : Alg S _) (gsFrom G L) :=
  Always.forEach (g := fun G v => G ++ [gsNext G v]) fun v G => .step_bind (a := gsNext G v) .pure

/-- The Gram-Schmidt vectors of `e_1, …, e_n` after those of `D`. -/
theorem drop_gsFrom (D : List (QVec n)) :
    (gsFrom (gsFrom [] D) ((List.finRange n).map (Pi.single · 1))).drop D.length = gsTail D := by
  rw [gsFrom_gsAll, gsAll_eq]
  refine List.ext_getElem (by simp [gsTail]) fun j _ lt => ?_
  have lt : j < n := by simpa [gsTail] using lt
  simp [gsTail, List.getD_eq_getElem?_getD, List.take_append, List.take_of_length_le, List.map_take, lt]

/-- `π_V = ∑ b̃ b̃ᵀ / ‖b̃‖²` -/
theorem projSum_gsFrom (D : List (QVec n)) : projSum (gsFrom [] D) = projL D := by
  have next (G : List (QVec n)) (v) : gsNext G v = v - projSum G *ᵥ v := by
    rw [gsNext, projSum, sub_right_inj]
    induction G with
    | nil => simp
    | cons u G ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, add_mulVec, smul_mulVec, vecMulVec_mulVec,
        op_smul_eq_smul, smul_smul, dotProduct_comm v, div_eq_inv_mul]
  refine ext_iff_mulVec.2 fun v => sub_right_injective (b := v) ?_
  have last := gsAll_eq (D ++ [v])
  rw [gsAll_concat, List.length_append, List.length_singleton, List.range_succ, List.map_append] at last
  simpa [next, List.getD_eq_getElem?_getD] using (List.append_inj' last rfl).2

/-- `‖B̃‖² = max ‖b̃‖²` -/
theorem maxNormSq_gsFrom (h : Indep D) : maxNormSq (gsFrom [] D) = gsMaxSq D := by
  rw [maxNormSq, gsMaxSq, ← gsAll, gsAll_eq]
  congr 1
  refine List.ext_getElem (by simp) fun j _ lt => Rat.cast_injective (α := ℝ) ?_
  have lt : j < D.length := by simpa using lt
  have span : span ℝ (fam D '' Set.Iio ⟨j, lt⟩) = spanL (D.take j) := by
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by grind⟩, by grind [fam]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, by grind⟩, by grind, by grind [fam]⟩
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [h.isGram.gsSq_eq, ← norm_vecR_sq, map_sub toSpace, vecR_mulVec, act_projL, ← span,
    List.getD_eq_getElem _ _ lt]
  exact congrArg (‖·‖ ^ 2) ((gramSchmidtVector_eq_projAlong (fam D) ⟨j,
    lt⟩).trans (starProjection_orthogonal_val _)).symm

end

/-! ### What holds of every sample -/

theorem dist_reduceText {B : QMat n} (hB : B.det ≠ 0) : (reduceText B).Dist .fair (.pure (redOf B)) :=
  (((indep_cols_iff.2 hB).out_lllList.computed.dist _).map ofCols).congr (PMF.pure_map ..)

/-- Each column is an output of the algorithm of Lemma A.2 (a). -/
theorem sure_drawCols_of {B : QMat n} {sq : ℚ} {C : QMat n} {P : Fin n → QVec n → Prop}
    (h : ∀ j, (Draw.klein (cols B) sq (-C.col j) p).Sure ⊤ fun y => P j (y + C.col j)) :
    (drawCols p B sq C).Sure ⊤ fun U => ∀ j, P j (U.col j) := by
  refine .step_bind (.step_bind (.step_bind ((Sure.tab (P := P) fun j => .step_bind
    (.bind (P := fun y => P j (y + C.col j)) (fun y out => h j y ?_) fun _ => .pure)).bind fun _ all => .pure all)))
  refine (Draw.out_prepared (rest := (Draw.kleinOn (cols B) · p · (-C.col j)))).2 ?_
  rwa [P02.coords, Common.coords_eq_dualOf]

theorem sure_drawCols {B : QMat n} {sq : ℚ} {C : QMat n} :
    (drawCols p B sq C).Sure ⊤ fun U => Common.latticeOf U ≤ Common.latticeOf B :=
  (sure_drawCols_of (P := fun _ y => y ∈ listSpan ℤ (cols B))
    fun _ => Draw.sure_klein.mono fun _ h => by simpa using h).mono fun _ h => latM_le.2 fun j => vecR_mem_lat.2 (h j)

theorem dist_drawCols {B : QMat n} {sq : ℚ} {C : QMat n} :
    (drawCols p B sq C).Dist .fair ((apxDraws n p).cols B sq C) := by
  refine .step_bind (.step_bind (.step_bind ((Law.tab fun j => .step_bind (.map ?_ _)).map _)))
  have column := Draw.dist_kleinOn (cols B) sq (-C.col j) p
  rwa [P02.coords, Common.coords_eq_dualOf] at column

theorem sure_zetas : (zetas n p).Sure ⊤ fun z => ∀ i, 1 ≤ z i := Sure.tab (P := fun _ d => 1 ≤ d) fun _ => by
  split
  exacts [.pure le_rfl, sure_zeta]

theorem sure_drawHnf {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) : (drawHnf p d).Sure ⊤ IsHermiteForm := by
  refine (Sure.tab (P := fun x y => if x.1 < x.2 then y < d x.1 else y = if x.1 = x.2 then d x.1 else 0) fun x =>
    ?_).bind
    fun f h => .pure ?_
  · by_cases e : x.1 < x.2 <;> simp only [e, ite_true, ite_false]
    exacts [Draw.sure_unif (hd _), .pure rfl]
  · have diag (i) : f (i, i) = d i := by simpa using h (i, i)
    refine ⟨fun i j lt => ?_, fun i => ?_, fun i j lt => ⟨by simp, ?_⟩⟩
    · simpa [lt.not_gt, lt.ne'] using h (i, j)
    · simpa [diag] using Nat.lt_of_succ_le (hd i)
    · simpa [diag, lt] using h (i, j)

/-! ### Judgments on runs with random bits -/

section
variable {S : Interface} {α β : Type} {L : Laws S} {ans : AllowedAnswers (coinSig ⊞ S)} {ok : S.Query → Prop}
  {pr : S.Query → ℝ≥0∞} {q q' : ℝ≥0∞}

/-- The procedure `ask` has the distributions `ask'`. -/
@[expose] def HasLaws (L : Laws S) (ask : IMat n → Alg (coinSig ⊞ S) β) (ask' : IMat n → PMF β) : Prop :=
  ∀ H, Query H → (ask H).Dist (Laws.fair.add L) (ask' H)

/-- The calls of `t` to the oracles `S` are `ok`. -/
abbrev Calls {α : Type} (ans : AllowedAnswers (coinSig ⊞ S)) (t : Alg (coinSig ⊞ S) α) (ok : S.Query → Prop) : Prop :=
  t.Asks ans (Sum.elim ⊤ ok)

/-- The largest total price of the calls of `t` to the oracles `S`. -/
noncomputable abbrev cost {α : Type} (ans : AllowedAnswers (coinSig ⊞ S)) (pr : S.Query → ℝ≥0∞)
    (t : Alg (coinSig ⊞ S) α) :
    ℝ≥0∞ :=
  t.wp ((Laws.on ans).fn (Sum.elim 0 pr)) 0 0

/-- In every run, the output satisfies `P`, the calls are `ok`, and their total price is at most `q`. -/
abbrev Tame (ans : AllowedAnswers (coinSig ⊞ S)) (ok : S.Query → Prop) (pr : S.Query → ℝ≥0∞)
    (t : Alg (coinSig ⊞ S) α) (q : ℝ≥0∞) (P : α → Prop) : Prop :=
  Spends ans (Sum.elim ⊤ ok) (.on ans) (Sum.elim 0 pr) 0 t q P

section
variable {t : Alg (coinSig ⊞ S) α} {P : α → Prop}

theorem Tame.then_plain {k : α → Alg (coinSig ⊞ S) β} {f : α → β} {Q : β → Prop} (h : Tame ans ok pr t q P)
    (hk : ∀ a, (k a).Plain (f a)) (e : ∀ a, P a → Q (f a)) : Tame ans ok pr (t.bind k) q Q :=
  h.finish fun a ha => (hk a).spends.imp fun _ eq => eq ▸ e a ha

theorem Tame.coins {t : Alg coinSig α} (h : t.Sure ⊤ P) : Tame ans ok pr t.inl q P :=
  .inl (.free (.of_sure h.of_top))

theorem calls_top (t : Alg (coinSig ⊞ S) α) : Calls ans t ⊤ := by rintro (_ | _) _ <;> trivial

end

/-- A judgment holds of the samples with random bits if it holds of the texts that only use coins and if marks do
not matter. -/
theorem sound_coinDraws {𝒥 : Judge (Alg (coinSig ⊞ S)) PMF} (h : ∀ {α} {t : Alg coinSig α} {μ d} {P : α → Prop},
    t.Dist .fair μ → t.Sure ⊤ P → 𝒥.J t.inl μ d false P)
    (plain : ∀ {α β} {t μ d c} {P : α → Prop} {Q : β → Prop} {k f}, 𝒥.J t μ d c P → (∀ a, Alg.Plain (k a) (f a)) →
      (∀ a, P a → Q (f a)) → 𝒥.J (t.bind k) (μ.map f) d c Q) : (coinDraws S n p).Sound 𝒥 (apxDraws n p) where
  step l a := h (t := .step l a) (P := (· = a)) (.step a) (.step rfl)
  last ht := plain ht fun _ => .step
  lastMap ht hf := by
    simp only [apxDraws, pure_bind]
    exact plain ht (fun a => .step_bind .pure) hf
  reduce hB := h (dist_reduceText hB) (.compute_bind sure_lllList (.pure rfl))
  orth G L := h ((always_orthText G L).dist _) ((always_orthText G L).sure _)
  bit := h dist_coin fun _ _ => trivial
  bits _ := h (Draw.dist_bits _) Draw.sure_bits
  cols _ _ := h dist_drawCols sure_drawCols
  zetas := h (.tab fun _ => .ite (fun _ => .pure _) fun _ => dist_zeta _ _) sure_zetas
  unif ha := h (Draw.dist_unif _ _) (Draw.sure_unif ha)
  bern _ _ := h (Draw.dist_bern _ _) fun _ _ => trivial
  bernW _ := h (Draw.dist_bern _ _) fun _ _ => trivial
  hnf hd := h ((Law.tab fun _ => .ite (fun _ => Draw.dist_unif _ _) fun _ => .pure _).map _) (sure_drawHnf hd)

/-- The text has the distribution `μ`, which is concentrated on `P`. -/
@[expose] def distJudge (L : Laws S) : Judge (Alg S) PMF where
  J t μ _ _ P := t.Dist L μ ∧ Supp μ P
  pure h := ⟨.pure _, .pure h⟩
  bind h hk := ⟨h.1.bind fun a ha => (hk a (h.2 a ha)).1, h.2.bind fun a ha => (hk a ha).2⟩
  map h hf := ⟨h.1.map _, h.2.map hf⟩
  mono h _ hP := ⟨h.1, h.2.mono hP⟩

theorem sound_dist (L : Laws S) : (coinDraws S n p).Sound (distJudge (Laws.fair.add L)) (apxDraws n p) :=
  sound_coinDraws (fun hd hs => ⟨.inl hd, fun a ha => hs a ((hd.out ha).mono fun _ _ _ => trivial)⟩)
    fun h hk hf => ⟨h.1.bind fun a _ => (hk a).dist _, h.2.map hf⟩

theorem HasLaws.asks {ask : IMat n → Alg (coinSig ⊞ S) β} {ask'} (h : HasLaws L ask ask') :
    (distJudge (Laws.fair.add L)).Asks ask ask' := fun H hH => ⟨h H hH, fun _ _ => trivial⟩

/-- Every family of distributions is that of an oracle. -/
theorem hasLaws_ask (ask : IMat n → PMF β) : HasLaws (.one (S := ⟨IMat n, fun _ => β⟩) ask)
    (fun H => (Alg.ask (S := ⟨IMat n, fun _ => β⟩) H).inr) ask := fun _ _ => .inr (.ask rfl)

variable (ans ok pr q) in
/-- `Tame`, where a run that may query costs at most `q`. -/
@[expose] def tameJudge : Judge (Alg (coinSig ⊞ S)) PMF where
  J t _ _ c P := Tame ans ok pr t (bif c then q else 0) P
  pure := .pure
  bind := .first
  map := .map
  mono h _ hP := h.imp hP

theorem sound_tame : (coinDraws S n p).Sound (tameJudge ans ok pr q) (apxDraws n p) :=
  sound_coinDraws (fun _ => Tame.coins) Tame.then_plain

/-- What holds of the output of every run, for every oracle. -/
theorem sound_sure : (coinDraws S n p).Sound (tameJudge ans ⊤ 0 ⊤) (apxDraws n p) := sound_tame

variable [Inhabited β] {ask : IMat n → Alg (coinSig ⊞ S) β}

theorem asks_sure (ask : IMat n → Alg (coinSig ⊞ S) β) : (tameJudge ans ⊤ 0 ⊤).Asks ask fun _ => .pure default :=
  fun _ _ => .of_abides ⟨fun _ _ => trivial, calls_top _⟩

theorem asks_calls (h : ∀ H, Query H → Calls ans (ask H) ok) : (tameJudge ans ok 0 ⊤).Asks ask fun _ => .pure default :=
  fun H hH => .of_abides ⟨fun _ _ => trivial, h H hH⟩

theorem asks_cost (h : ∀ H, Query H → cost ans pr (ask H) ≤ q) :
    (tameJudge ans ⊤ pr q).Asks ask fun _ => .pure default :=
  fun H hH => .of_wp ⟨fun _ _ => trivial, calls_top _⟩ (h H hH)

end

/-! ### Running time -/

variable {Γ : Ctx} {n p a : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {θ : Γ.ι → ℚ}

/-- Any bits, and the answers `ans` of the further oracles. -/
abbrev anyBits {S : Interface} (ans : AllowedAnswers S) : AllowedAnswers (coinSig ⊞ S) :=
  AllowedAnswers.add (S := coinSig) ⊤ ans

@[poly] theorem poly_tentQ (hθ : Poly Γ θ) (hp : PolyU Γ p) : Poly Γ fun i => tentQ (θ i) (p i) := by poly [tentQ]

theorem brisk_bit : Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).bit := .inl brisk_coin

theorem brisk_bits (ha : PolyU Γ a) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).bits (a i) := .inl (Draw.swift_bits ha)

theorem brisk_unif (ha : Poly Γ a) (hp : PolyU Γ p) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).unif (a i) := .inl (Draw.swift_unif ha hp)

theorem brisk_bern (hθ : Poly Γ θ) (hp : PolyU Γ p) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).bern (θ i) := .inl (Draw.swift_bern hθ hp)

theorem brisk_bernW (hθ : Poly Γ θ) (hp : PolyU Γ p) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).bernW (θ i) :=
  .inl (Draw.swift_bern (poly_tentQ hθ hp.un_succ) hp.un_succ)

theorem brisk_zetas (hn : PolyU Γ n) (hp : PolyU Γ p) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).zetas := by
  have hj : PolyU (Γ.all fun i => Fin (n i)) fun x => x.2.1.1 := by poly
  exact .inl (.tab (.fin hn) (.ite (hj.toPoly.eq (.const 0)) (.pure (.const 1))
    (brisk_zeta hj.un_succ.weakenSub hp.weaken.weakenSub)))

theorem brisk_hnf {d : ∀ i, Fin (n i) → ℕ} (hn : PolyU Γ n) (hp : PolyU Γ p) (hd : Poly Γ d) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).hnf (d i) := by
  have he : PolyEnum Γ fun i => Fin (n i) := .fin hn
  refine .inl (.bind (.tab (he.prod he) (.ite (by poly) (Draw.swift_unif (by poly) hp.weaken.weakenSub)
    (.pure (by poly)))) (.pure (by poly)))

/-- A column, from the Gram matrix, the dual basis and the Gram-Schmidt numbers, which are kept. -/
private theorem brisk_column {B : ∀ i, List (QVec (n i))} {c : ∀ i, QVec (n i)} (hn : PolyU Γ n) (hp : PolyU Γ p)
    (hB : Poly Γ B) (hθ : Poly Γ θ) (hc : Poly Γ c) (ok : ∀ i, Draw.KleinOk (B i) (θ i) (-c i))
    (gram : Poly Γ fun i => gramL (B i)) (dual : Poly Γ fun i => (Common.dualOf (rowsOf (B i))ᵀ)ᵀ)
    (numbers : Poly Γ fun i => Klein.ortho (gramL (B i)) (θ i)) : Brisk Γ (fun _ => ⊤) fun i =>
      (Alg.step [200801, 4, 2, 5] ((Common.dualOf (rowsOf (B i))ᵀ)ᵀ *ᵥ -c i)).bind fun t =>
        (Draw.kleinOn (B i) t (p i) (Klein.ortho (gramL (B i)) (θ i)) (-c i)).bind fun y => .pure (y + c i) := by
  have center : Poly Γ fun i => -c i := by poly
  simp only [← Common.coords_eq_dualOf]
  exact .step_share (Common.poly_coords_of_dual hB.un_length.bd dual center) fun coefficients =>
    (Draw.swift_kleinOn hn.weaken hB.weaken hθ.weaken center.weaken hp.weaken (fun _ => ok _) gram.weaken coefficients
      numbers.weaken).bind (.pure (by poly))

theorem brisk_cols {B C : ∀ i, QMat (n i)} (hn : PolyU Γ n) (hp : PolyU Γ p) (hB : Poly Γ B)
    (hθ : Poly Γ θ) (hC : Poly Γ C) (h : ∀ i, ColsOk (B i) (θ i)) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).cols (B i) (θ i) (C i) := by
  have basis : Poly Γ fun i => cols (B i) := by poly
  have he : PolyEnum Γ fun i => Fin (n i) := .fin hn
  have indep i := ((h i).klein 0).indep
  exact .inl (.step_share (poly_gramL basis) fun gram =>
    .step_share (poly_dualRows_of_gram hn.weaken basis.weaken gram) fun dual =>
    .step_share (Klein.poly_ortho gram.weaken (fun _ => gsSq_ne_zero (indep _).posDef) hθ.weaken⁺) fun numbers =>
    .bind (.tab he.weaken⁺ (brisk_column hn.weaken⁺ hp.weaken⁺ basis.weaken⁺ hθ.weaken⁺ (by poly)
      (fun _ => (h _).klein _) gram.weaken⁺ dual.weaken⁺ numbers.weaken)) (.pure (by poly)))

end

/-! ## Appendix A.3: sizes and running time of the query procedure -/

section
variable {n : ℕ} {H : IMat n} {g : ℚ} {u : QVec n}

theorem shortIn_iff (hn : 1 ≤ n) (h : H.det ≠ 0) (hg : 0 < g) :
    ShortIn g H u ↔ u ∈ listSpan ℤ (cols (ratM H)) ∧ normSq u ^ n ≤ g ^ (2 * n) * H.det ^ 2 := by
  rw [ShortIn, ← vecR_mem_lat, lat_ratM, ← Rat.cast_le (K := ℝ), ← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show 2 * n ≠ 0 by omega), pow_mul, norm_vecR_sq, mul_pow, mul_comm 2, pow_mul (normalizedDet _),
      nd_latI_pow h, sq_abs]
  push_cast
  rfl

theorem shortDual_iff (hn : 1 ≤ n) (h : H.det ≠ 0) (hg : 0 < g) :
    ShortDual g H u ↔ u ∈ listSpan ℤ (cols (ratM H)⁻¹ᵀ) ∧ normSq u ^ n ≤ g ^ (2 * n) / H.det ^ 2 := by
  rw [ShortDual, lat_ratM, ← vecR_mem_lat, ← dual_latI h, ← Rat.cast_le (K := ℝ),
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show 2 * n ≠ 0 by omega), pow_mul, norm_vecR_sq, div_pow, mul_comm 2, pow_mul (normalizedDet _),
      nd_latI_pow h, sq_abs]
  push_cast
  rfl

end

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B U : ∀ i, QMat (n i)}
  {H A : ∀ i, IMat (n i)} {g g' s σ m : Γ.ι → ℚ} {ans : ∀ i, AllowedAnswers (S i)} {u : ∀ i, QVec (n i)}

@[poly] theorem poly_dilation (hn : PolyU Γ n) : Poly Γ fun i => dilation (n i) := by poly [dilation]
@[poly] theorem poly_hZero (hn : PolyU Γ n) (hs : Poly Γ s) : Poly Γ fun i => hZero (n i) (s i) := by poly [hZero]
@[poly] theorem poly_sZero (hn : PolyU Γ n) (hs : Poly Γ s) : Poly Γ fun i => sZero (n i) (s i) := by poly [sZero]
@[poly] theorem poly_tZero (hn : PolyU Γ n) : Poly Γ fun i => tZero (n i) := by poly [tZero]
@[poly] theorem poly_sOne (hn : PolyU Γ n) : Poly Γ fun i => sOne (n i) := by poly [sOne]

@[poly] theorem poly_one (hn : PolyU Γ n) : Poly Γ fun i => (1 : QMat (n i)) := by poly

/-- P02 Section 13.2: the Hermite normal form is computed in polynomial time from any basis [KB79]. -/
@[poly] theorem poly_hnfCols (hn : PolyU Γ n) (hH : Poly Γ H) : Poly Γ fun i => hnfCols (H i) :=
  have form : Poly Γ fun i => hnf (rowForm (H i)) := by poly [rowForm]
  form.let_ (f := fun i (M : IMat (n i)) => rowForm M) (by poly [rowForm])

@[poly] theorem poly_coords (hn : PolyU Γ n) (hB : Poly Γ B) (hU : Poly Γ U) : Poly Γ fun i => coords (B i) (U i) := by
  poly [coords]

derive_poly dualHnf flip given unary n

theorem brisk_reduceText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hn : PolyU Γ n) (hB : Poly Γ B) (det : ∀ i, (B i).det ≠ 0) : Brisk Γ ans fun i => reduceText (B i) :=
  (brisk_lllList hn (poly_cols_sq hB) fun i => indep_cols_iff.2 (det i)).compute.bind (by poly)

/-- The Gram-Schmidt vectors are components orthogonal to initial parts of the list, so they are small. -/
theorem brisk_orthText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {D G L : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hD : Poly Γ D) (hG : Poly Γ G)
    (found : ∀ i, G i = gsFrom [] (D i)) (hL : Poly Γ L) :
    Brisk Γ ans fun i => orthText (G i) (L i) := by
  have all : Poly Γ fun i => D i ++ L i := by poly
  have parts : Small Γ (fun i => List (QVec (n i)) × QVec (n i)) fun i x => x.1 <+: D i ++ L i ∧ x.2 ∈ D i ++ L i :=
    have initial : Small Γ _ fun i E => E <+: D i ++ L i :=
      .of_le all.leafCount fun _ _ h => leafCount_le_of_sublist h.sublist
    initial.prod (.of_le all.leafCount fun _ _ => leafCount_le_of_mem)
  have vectors := parts.image (f := fun _ x => x.2 - projL x.1 *ᵥ x.2) (by poly)
  have states : Small Γ _ fun i G' => ∃ u v, L i = u ++ v ∧ G' = gsAll (D i ++ u) := by
    refine (vectors.list all.un_length.bd).mono ?_
    rintro i _ ⟨u, v, e, rfl⟩
    rw [gsAll_eq, e, ← List.append_assoc]
    generalize D i ++ u = E
    refine ⟨by simp, List.forall_mem_map.2 fun j hj => ⟨(E.take j, E.getD j 0), ⟨?_, ?_⟩, rfl⟩⟩
    · exact (List.take_prefix ..).trans (List.prefix_append ..)
    · exact List.mem_append_left _ (List.getD_eq_getElem _ _ (List.mem_range.1 hj) ▸ List.getElem_mem _)
  refine .forEach (fun i u G' => G' = gsAll (D i ++ u)) (fun i => by simpa using found i) ?_ states hL hG ?_
  · rintro i u x v _ - rfl
    exact .step_bind (.pure (List.append_assoc .. ▸ gsAll_concat.symm))
  · exact .bind (.step _ (by poly [gsNext])) (.pure (by poly))

theorem poly_gsMaxSq_cols (hB : Poly Γ B) (det : ∀ i, (B i).det ≠ 0) :
    Poly Γ fun i => gsMaxSq (cols (B i)) := poly_gsMaxSq (poly_cols_sq hB) fun i => indep_cols_iff.2 (det i)

@[poly] theorem poly_nearS (hn : PolyU Γ n) (hA : Poly Γ A) : Poly Γ fun i => NearS (A i) := by
  have difference : Poly Γ fun i => ratM (A i) - (dilation (n i) ^ 2 : ℚ) • (1 : QMat (n i)) := by poly
  exact difference.let_ (f := fun i (M : QMat (n i)) => ∑ j, ∑ l, M j l ^ 2 ≤ (tZero (n i) * dilation (n i) ^ 2) ^ 2)
    (by poly)

derive_poly Run.vec given unary n

section
variable (hn : PolyU Γ n) (hg : Poly Γ g) (hH : Poly Γ H) (one : ∀ i, 1 ≤ n i) (det : ∀ i, (H i).det ≠ 0)
  (pos : ∀ i, 0 < g i)
include hn hg hH one det pos

theorem poly_shortIn (hu : Poly Γ u) : Poly Γ fun i => ShortIn (g i) (H i) (u i) := by poly [shortIn_iff]

theorem poly_shortDual (hu : Poly Γ u) : Poly Γ fun i => ShortDual (g i) (H i) (u i) := by poly [shortDual_iff]

theorem poly_isPair (hg' : Poly Γ g') (pos' : ∀ i, 0 < g' i) {a : ∀ i, QVec (n i) × (Fin (n i) → QVec (n i))}
    (ha : Poly Γ a) : Poly Γ fun i => (PrimalDualPair (n i) (g i) (g' i)).IsSolution (ratM (H i)) (a i) := by
  refine .congr_iff (R := fun i => ((a i).1 ≠ 0 ∧ ShortIn (g i) (H i) (a i).1) ∧ LinearIndependent ℚ (a i).2 ∧
    ∀ j, ShortDual (g' i) (H i) ((a i).2 j)) ?_ fun _ => and_congr_left' sol_hsvp_iff.symm
  have index : Poly Γ fun i => (H i).det := by poly
  have first : Poly Γ fun i => ShortIn (g i) (H i) (a i).1 := by poly [shortIn_iff]
  have lattice : Poly Γ fun i => listSpan ℤ (cols (ratM (H i))⁻¹ᵀ) := by poly
  have bound : Poly Γ fun i => g' i ^ (2 * n i) / (H i).det ^ 2 := by poly
  have duals : Poly Γ fun i => ∀ j, (a i).2 j ∈ listSpan ℤ (cols (ratM (H i))⁻¹ᵀ) ∧
      normSq ((a i).2 j) ^ n i ≤ g' i ^ (2 * n i) / (H i).det ^ 2 :=
    .forall_enum (.fin hn) <|
      (Poly.zmem (by poly) lattice.weaken fun _ => fg_listSpan _).and' (.rat_le (by poly) bound.weaken)
  have duals := duals.congr_iff fun i => forall_congr' fun _ => (shortDual_iff (one i) (det i) (pos' i)).symm
  poly

theorem poly_solves {a : ∀ i, QVec (n i) × Bool} (ha : Poly Γ a) :
    Poly Γ fun i => (HermiteSVPOrDual (n i) (g i)).IsSolution (ratM (H i)) (a i) := by
  simp only [sol_hermiteSVPOrDual_iff]
  poly [poly_shortIn, poly_shortDual]

theorem poly_dualSol {a : ∀ i, Option (QVec (n i) × Bool)} (ha : Poly Γ a) :
    Poly Γ fun i => dualSol (g i) (H i) (a i) := by poly [poly_solves, dualSol]

end

theorem poly_ite_none {R : Γ.ι → Prop} {d : ∀ i, Decidable (R i)} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {a : ∀ i, Option (α i)} (h : Poly Γ R) (ha : Poly Γ a) : Poly Γ fun i => @ite _ (R i) (d i) (a i) none :=
  .ite' h ha .none

section
variable (hn : PolyU Γ n) (hg : Poly Γ g) (one : ∀ i, 1 ≤ n i) (pos : ∀ i, 0 < g i)
include hn hg one pos

theorem poly_primalSol {a : ∀ i, Option (IMat (n i) × IMat (n i) × Option (QVec (n i) × Bool))} (ha : Poly Γ a)
    (det : ∀ i x, a i = some x → x.2.1.det ≠ 0) : Poly Γ fun i => primalSol (g i) (a i) := by
  poly [poly_solves, poly_ite_none, primalSol]

theorem poly_pairSol {a : ∀ i, Option (IMat (n i) × IMat (n i) × Option (QVec (n i) × (Fin (n i) → QVec (n i))))}
    (hg' : Poly Γ g') (pos' : ∀ i, 0 < g' i) (ha : Poly Γ a) (det : ∀ i x, a i = some x → x.2.1.det ≠ 0) :
    Poly Γ fun i => pairSol (g i) (g' i) (a i) := by poly [poly_ite_none, poly_isPair, pairSol]

end

/-- A query is held with a bound for its size that depends on the dimension only. -/
theorem poly_query (hn : PolyU Γ n) (hH : Poly Γ H) (h : ∀ i, Query (H i)) : Poly Γ H :=
  hH.resize_small (.finPi hn.bd (.finPi hn.bd (.int_abs_le_two_pow (by poly)))) fun i => (h i).abs_le

/-- The procedure `ask` runs in polynomial time on the queries. -/
@[expose] def Quick (Γ : Ctx) {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type}
    [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i)) (ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (β i)) : Prop :=
  Brisk (Γ.ext (fun i => IMat (n i)) fun _ => Query) (fun x => anyBits (ans x.1)) fun x =>
    ask x.1 x.2.1

section
variable {β : Γ.ι → Type} [∀ i, Enc (β i)] {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (β i)} (h : Quick Γ ans ask)
  {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ)
include h hφ

theorem Quick.call {H : ∀ j, IMat (n (φ j))} (hH : Poly Δ H) (q : ∀ j, Query (H j)) :
    Brisk Δ (fun j => anyBits (ans (φ j))) fun j => ask (φ j) (H j) := Feas.le h (hφ.cut hH q)

theorem Quick.le : Quick Δ (fun j => ans (φ j)) fun j => ask (φ j) := h.call hφ.ext .var fun p => p.2.2

end

section
variable {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {P : ∀ i, α i → Prop}

/-- The second part may use what is sure of the first. -/
theorem brisk_bind {t : ∀ i, Alg (coinSig ⊞ S i) (α i)} {k : ∀ i, α i → Alg (coinSig ⊞ S i) (β i)}
    (h : Brisk Γ (fun i => anyBits (ans i)) t) (sure : ∀ i, (t i).Sure (anyBits (ans i)) (P i))
    (hk : Brisk (Γ.ext α P) (fun x => anyBits (ans x.1)) fun x => k x.1 x.2.1) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (t i).bind (k i) := by poly

theorem brisk_orFail {t : ∀ i, Alg (coinSig ⊞ S i) (Option (α i))} {k : ∀ i, α i → Alg (coinSig ⊞ S i) (Option (β i))}
    (h : Brisk Γ (fun i => anyBits (ans i)) t) (sure : ∀ i, (t i).Sure (anyBits (ans i)) fun o => ∀ a ∈ o, P i a)
    (hk : Brisk (Γ.ext α P) (fun x => anyBits (ans x.1)) fun x => k x.1 x.2.1) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => t i >>= orFail (k i) :=
  .bind h (.option_elim .var (.pure .none) (hk.le (Ctx.Le.refl.ext.ext.cut .var fun x => sure _ _ x.1.2.2 _ x.2.2)))

theorem brisk_draw {t : ∀ i, Alg (coinSig ⊞ S i) (α i)} {l} (h : Brisk Γ (fun i => anyBits (ans i)) t) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).draw l (t i) := .bind h (.step _ .var)

theorem brisk_failIf {R : Γ.ι → Prop} {d : ∀ i, Decidable (R i)} {t : ∀ i, Alg (coinSig ⊞ S i) (Option (α i))} {l}
    (hR : Poly Γ R) (h : Brisk (Γ.sub fun i => ¬R i) (fun x => anyBits (ans x.1)) fun x => t x.1) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).failIf l (R i) (t i) :=
  Feas.step_let hR.decide <| .ite (Poly.var.eq (.const true)) (.pure .none) <|
    h.le (Ctx.Le.refl.ext.sub.toSub fun x => by simpa [x.1.2.2] using x.2)

theorem brisk_reduce_bind {k : ∀ i, QMat (n i) → Alg (coinSig ⊞ S i) (β i)} (hn : PolyU Γ n) (hB : Poly Γ B)
    (det : ∀ i, (B i).det ≠ 0)
    (hk : Brisk (Γ.ext _ fun i R => R = redOf (B i)) (fun x => anyBits (ans x.1)) fun x => k x.1 x.2.1) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (coinDraws (S i) (n i) (p i)).reduce (B i) >>= k i :=
  brisk_bind (.inl (brisk_reduceText hn hB det)) (fun i => (sound_sure (p := p i).reduce (det i)).sure) hk

end

variable (hn : PolyU Γ n) (hp : PolyU Γ p)
include hn hp

theorem brisk_noise (hs : Poly Γ s) (hσ : Poly Γ σ) (h : ∀ i, ProbeInput (B i) (s i) (σ i)) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => noise (coinDraws (S i) (n i) (p i)) (s i) (σ i) := by
  poly [brisk_cols, noise, colsOk_noise]

omit hn in
theorem brisk_firstEntry (hm : Poly Γ m) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => firstEntry (coinDraws (S i) (n i) (p i)) (m i) :=
  Feas.step_let (by poly) <| Feas.step_let (by poly) <| brisk_failIf (by poly) <|
    .bind (brisk_unif (by poly) (by poly)) <| Feas.step_let (by poly) <|
      .bind (brisk_draw (brisk_bern (by poly) (by poly))) (.pure (by poly))

theorem brisk_sparsify (hm : Poly Γ m) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => sparsify (coinDraws (S i) (n i) (p i)) (m i) := by
  exact .bind (brisk_draw (brisk_zetas hn hp)) <| Feas.step_let (by poly) <|
    .bind (by poly [brisk_firstEntry]) <| .option_elim .var (.pure .none) <|
      .bind (by poly [brisk_hnf, brisk_draw, withFirst]) (.pure (.some .var))

theorem brisk_sampleWn : Brisk Γ (fun i => anyBits (ans i)) fun i => sampleWn (coinDraws (S i) (n i) (p i)) :=
  .bind (brisk_sparsify hn hp (by poly [dilation])) <| .option_elim .var (.pure .none) <|
    .bind (brisk_draw (brisk_bernW (by poly [dilation]) (by poly))) (.pure (by poly))

omit hp in
theorem brisk_testEligible {d : Γ.ι → ℤ} (hH : Poly Γ H) (hd : Poly Γ d) (h : ∀ i, IsHermiteForm (H i)) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => testEligible (coinDraws (S i) (n i) (p i)) (H i) (d i) := by
  have primal (i) : (ratM (H i)).det ≠ 0 := det_ratM_ne (h i).det_ne_zero
  have dual (i) : (ratM (H i))⁻¹ᵀ.det ≠ 0 := by simpa using primal i
  refine brisk_reduce_bind hn (by poly) primal <| brisk_reduce_bind hn.weaken (by poly) (fun x => dual x.1) ?_
  enter R hR reduced, R' hR' reduced'
  have norms := poly_gsMaxSq_cols hR fun i => reduced i ▸ det_redOf_ne (primal i)
  have norms' := poly_gsMaxSq_cols hR' fun i => reduced' i ▸ det_redOf_ne (dual i)
  exact .step _ (by poly)

section
variable (one : ∀ i, 1 ≤ n i) (det : ∀ i, (B i).det ≠ 0) (pos : ∀ i, 0 < s i)
include det

theorem brisk_stepFour {x : ∀ i, QMat (n i) × QMat (n i)} (hx : Poly Γ x)
    (h : ∀ i, ∃ H, IsHermiteForm H ∧ Rounded (B i) H (x i)) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => stepFour (coinDraws (S i) (n i) (p i)) (x i) := by
  have hermite (i) : IsHermiteForm (hnfCols (coords (x i).1 (x i).2)ᵀ) := by
    obtain ⟨_, hH, hx⟩ := h i
    exact (dualHnf_spec (hx.det_smul_ne (det i) hH.det_ne_zero) hx.det_ne hx.le).1
  refine Feas.step_let (by poly) <| Feas.step_let (by poly) <|
    .bind (brisk_draw (brisk_bernW (by poly) hp.weaken⁺)) <| .ite (by poly) (Feas.step_let (by poly) ?_) (.pure .none)
  enter N hN coordinates, d hd index, bit hbit drawn, accepted, H hH form
  exact .bind (brisk_testEligible hn hH hd fun i => form i ▸ coordinates i ▸ hermite i) (.pure (by poly))

variable (hB : Poly Γ B) (hs : Poly Γ s)
include hB hs one pos

theorem brisk_rounding (hU : Poly Γ U) (hH : Poly Γ H) (det' : ∀ i, (H i).det ≠ 0) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => rounding (coinDraws (S i) (n i) (p i)) (B i) (s i) (U i) (H i) := by
  have ne (i) : (B i * ratM (H i)).det ≠ 0 := det_mul_ratM_ne (det i) (det' i)
  refine Feas.step_let (by poly) <| brisk_reduce_bind hn.weaken .var (fun x => x.2.2 ▸ ne _) ?_
  enter C hC product, R hR reduced
  have basis (i) : (R i).det ≠ 0 := reduced i ▸ det_redOf_ne (product i ▸ ne i)
  have norms := poly_gsMaxSq_cols hR basis
  refine brisk_failIf (by poly) ?_
  enter passed
  have fine (i) := colsOk_round (one i) (basis i) (pos i) ((test_iff (basis i) (pos i)).1 (passed i))
  refine Feas.step_let (by poly) ?_
  enter F hF scaled
  exact .bind (brisk_draw (brisk_cols hn hp hF (by poly) hU fun i => scaled i ▸ fine i))
    (brisk_failIf (by poly) (.pure (by poly)))

theorem brisk_toRound (hU : Poly Γ U) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => toRound (coinDraws (S i) (n i) (p i)) (B i) (s i) (U i) := by
  have detU : Poly Γ fun i => (U i).det := by poly
  refine Feas.step_let (by poly) <| brisk_failIf (by poly) ?_
  enter m₀ hm₀ ratio, nonsingular
  have positive (i) : 0 < m₀ i := ratio i ▸ div_pos (abs_pos.2 (nonsingular i)) (abs_pos.2 (det i))
  refine brisk_orFail (brisk_sparsify hn hp hm₀) (fun i => (sound_sure.sparsify (positive i)).sure) ?_
  poly [brisk_rounding, IsHermiteForm.det_ne_zero]

theorem brisk_toQuery (hU : Poly Γ U) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => toQuery (coinDraws (S i) (n i) (p i)) (B i) (s i) (U i) :=
  brisk_orFail (brisk_toRound hn hp one det pos hB hs hU) (fun i => (sound_sure.toRound (one i) (det i) (pos i)).sure)
    (by poly [brisk_stepFour])

theorem brisk_probe {first : ∀ i, Alg (coinSig ⊞ S i) (QMat (n i))}
    {valid : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i)))}
    (h₁ : Brisk Γ (fun i => anyBits (ans i)) first)
    (h : Brisk (Γ.ext (fun i => IMat (n i)) fun _ => Eligible) (fun i => anyBits (ans i.1)) fun x => valid x.1 x.2.1) :
    Brisk Γ (fun i => anyBits (ans i)) fun i =>
      probe (coinDraws (S i) (n i) (p i)) (first i) (valid i) (B i) (s i) := by
  refine .bind (.bind (brisk_draw h₁) (.bind (brisk_orFail ?_
    (fun _ => (sound_sure.toQuery (one _) (det _) (pos _)).sure) (.bind ?_ (.pure (by poly)))) (.pure (by poly))))
    (by poly [coinDraws])
  · poly [brisk_toQuery]
  · exact h.le (Ctx.Le.refl.ext.ext.cut (poly_query hn.weaken.weaken Poly.var.fst fun i => i.2.2.eligible.query)
      fun i => i.2.2.eligible)

end

variable (hH : Poly Γ H) (large : ∀ i, nZero ≤ n i) (el : ∀ i, Eligible (H i))
include hH large el

theorem brisk_drawRows : Brisk Γ (fun i => anyBits (ans i)) fun i => drawRows (coinDraws (S i) (n i) (p i)) (H i) := by
  have det (i) : (ratM (H i)).det ≠ 0 := det_ratM_ne (el i).hnf.det_ne_zero
  exact brisk_reduce_bind hn (by poly) det <| .bind (brisk_cols hn.weaken hp.weaken .var (by poly) (by poly)
    fun x => x.2.2 ▸ (el _).colsOk (large _)) (.step _ (by poly))

theorem brisk_mirror {β : Γ.ι → Type} [∀ i, Enc (β i)] {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (β i)}
    (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => mirror (coinDraws (S i) (n i) (p i)) (ask i) (H i) := by
  refine brisk_bind (brisk_drawRows hn hp hH large el) (fun i => (sound_sure.drawRows (large i) (el i)).sure)
    (brisk_failIf (by poly) (Feas.step_let (by poly) ?_))
  enter A hA rows, near, H' hH' form
  have query (i) : Query (H' i) := form i ▸ (el i).query_flip (large i) (rows i) (not_not.1 (near i))
  exact .bind (h.call .refl (poly_query hn hH' query) query) (.pure (by poly))

omit hn hp hH [∀ i, InterfaceCode (S i)] in
private theorem sure_mirror {β : Γ.ι → Type} [∀ i, Inhabited (β i)]
    (ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (β i)) (i) :
    (mirror (coinDraws (S i) (n i) (p i)) (ask i) (H i)).Sure (anyBits (ans i))
      fun o => ∀ x, o = some x → x.2.1.det ≠ 0 :=
  (sound_sure.mirror (large i) (el i) (asks_sure _)).sure.mono fun _ h x e =>
    have ⟨rows, near, query⟩ := h x e
    query ▸ ((el i).query_flip (large i) rows near).hermite.det_ne_zero

variable (hg : Poly Γ g) (pos : ∀ i, 0 < g i)
include hg pos

theorem brisk_validPm {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × Bool))} (h : Quick Γ ans ask)
    {b : Γ.ι → Bool} (hb : Poly Γ b) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => validPm (coinDraws (S i) (n i) (p i)) (ask i) (g i) (b i) (H i) := by
  have one (i) : 1 ≤ n i := one_le_of_large (large i)
  refine .ite (by poly) (brisk_bind ?_ (fun i => sure_mirror large el ask i.1) (.step _ ?_))
    (.bind ?_ (.step _ ?_))
  · poly [brisk_mirror]
  · exact poly_primalSol (by poly) (by poly) (fun _ => one _) (fun _ => pos _) .var fun i => i.2.2
  · poly [Quick.call, Eligible.query]
  · poly [poly_dualSol, IsHermiteForm.det_ne_zero]

theorem brisk_validPair {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × (Fin (n i) → QVec (n i))))}
    (h : Quick Γ ans ask) (hg' : Poly Γ g') (pos' : ∀ i, 0 < g' i) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => validPair (coinDraws (S i) (n i) (p i)) (ask i) (g i) (g' i) (H i) :=
  brisk_bind (brisk_mirror hn hp hH large el h) (sure_mirror large el ask) (.step _ (poly_pairSol hn.weaken
    hg.weaken (fun _ => one_le_of_large (large _)) (fun _ => pos _) hg'.weaken (fun _ => pos' _) .var fun i => i.2.2))

end QL.P02.Rand
