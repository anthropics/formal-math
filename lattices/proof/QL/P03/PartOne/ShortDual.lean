/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.Sampler
import QL.P03.PartOne.Prep
public import QLStatement.P03.Side.Front
import QL.Text.Alg.Law.Chance
import QL.Algo.Lattice.Data.Size
import QL.Algo.Lattice.Basis.ListsPoly
import QL.P02.Q.Step
import QL.Num.Logs.Basic
public import QL.Gauss.Weight.TailFn
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 3, Theorem A: short dual vectors from a distinguisher -/

public section

namespace QL.P03

open P02 Euclid Matrix Real Alg
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The algorithm of Theorem A; `r` answers the calls for means, `u` is the sampler. -/
@[expose]
noncomputable def shortDual (r : ∀ n, ℕ → (meanSig n).Query → Alg holeSig ℚ)
    (u : ∀ n p, Str n p → Alg holeSig (Fin n → ℚ)) (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (p : ℕ) :
    Alg holeSig (Option (Fin n → ℚ)) :=
  (dualText hn B τ2 δ p).subst (Sum.rec (motive := fun q => Alg holeSig ((dualSig n p).Answer q)) (r n p) (u n p))

private theorem shortDual_eq (r u) (hn : 0 < n) (B τ2 δ p) :
    shortDual r u hn B τ2 δ p = ((prep B τ2 δ 0.02 p hn).subst (r n p)).bind (afterPrep (u n p)) :=
  congrArg₂ Alg.bind (subst_subst (prep B τ2 δ 0.02 p hn) ..) (funext fun o : PrepOut n p => by
    rcases o with _ | _ | _ <;> rfl)

/-- The right side of P03 (11.4). -/
noncomputable def normBound (n : ℕ) (τ2 δ : ℚ) : ℝ := kappa n δ * (√n + 2.54) / (√(2 * π) * √τ2)

/-! ## The success probability -/

/-- P03, proof of Theorem A, for `t = (1 + 2.54 / √k) / √(2π)`. -/
private theorem tailFn_pow_le {k : ℕ} (hk : 0 < k) : tailFn ((1 + 2.54 / √k) / √(2 * π)) ^ k ≤ 0.04 := by
  have k_pos : (0 : ℝ) < k := mod_cast hk
  have square : (k : ℝ) = √k ^ 2 := (sq_sqrt k_pos.le).symm
  have root_pos : 0 < √k := sqrt_pos.2 k_pos
  have log_le : log (1 + 2.54 / √k) ≤ 2.54 / √k := by
    linarith [log_le_sub_one_of_pos (x := 1 + 2.54 / √k) (by positivity)]
  have exp_large : 25 ≤ exp (2.54 ^ 2 / 2) := by interval
  calc _ = exp (k * log (1 + 2.54 / √k) + k / 2 - (√k + 2.54) ^ 2 / 2) := by
        rw [tailFn_eq, div_mul_cancel₀ _ (by positivity), div_pow, sq_sqrt (by positivity), mul_pow, add_sub_assoc,
          exp_add, exp_nat_mul, exp_log (by positivity), ← exp_nat_mul]
        congr 2
        generalize √k = r at *
        rw [square]
        field
    _ ≤ exp (k * (2.54 / √k) + k / 2 - (√k + 2.54) ^ 2 / 2) := by gcongr
    _ = exp (-2.54 ^ 2 / 2) := by
        congr 1
        generalize √k = r at *
        rw [square]
        field
    _ ≤ 0.04 := by
        grw [neg_div, exp_neg, ← exp_large]
        norm_num

namespace Str

variable {p : ℕ} {s : Str n p} {D : Grid p n → PMF Bool}

private theorem vecR_pointOf (x : Coefficients s.ψ.k) : toSpace (s.pointOf x) = ∑ j, (x j : ℝ) • s.ψ.d s.B j := by
  ext i
  simp [toSpace, toSpace, Str.pointOf, Rep.d, mulVec, dotProduct, mul_comm]

private theorem Check.pointOf_mem (h : s.Check) (x : Coefficients s.ψ.k) :
    toSpace (s.pointOf x) ∈ Euclid.dual (latK s.B) :=
  vecR_pointOf x ▸ (Rep.isSat_sub h.data h.bounded.valid).le (mem_spannedLattice.2 ⟨x, rfl⟩)

private theorem Check.eq_zero_of_pointOf (h : s.Check) {x : Coefficients s.ψ.k} (zero : s.pointOf x = 0) : x = 0 := by
  have sum : ∑ j, (x j : ℝ) • s.ψ.d s.B j = 0 := by
    rw [← vecR_pointOf, zero]
    ext
    simp [toSpace, toSpace]
  exact funext fun j =>
    mod_cast Fintype.linearIndependent_iff.1 (Rep.linearIndependent_d h.data h.bounded.valid) _ sum j

/-- `‖d‖_Γ` for `d = ∑ x_j d_j`. -/
noncomputable def normΓ (s : Str n p) (x : Coefficients s.ψ.k) : ℝ := √(quad s.Γ fun j => x j : ℚ)

/-- `S₀`, the set of nonzero `d ∈ L'` with `‖d‖_Γ ≤ κ (√k + 2.54) / √(2π)` (P03, proof of Theorem A). -/
def S₀ (s : Str n p) : Set (Fin n → ℚ) :=
  {d | d ≠ 0 ∧ ∃ x, d = s.pointOf x ∧ s.normΓ x ≤ s.κ * (√s.ψ.k + 2.54) / √(2 * π)}

private theorem Check.norm_latPoint_sq (h : s.Check) (x : Coefficients s.ψ.k) :
    ‖latticePoint (Sp.c (s.ψ.G s.B s.τ2)) x‖ ^ 2 = (quad s.Γ fun j => x j : ℚ) := by
  rw [latticePoint_eq_sum_cast ℝ, ← Sp.row_eq_sum, Sp.normSq_row h.posDef]
  exact (congrArg _ (by simp [funext_iff])).trans (quad_map re s.Γ fun j => x j)

/-- The lattice `L'` with the norm `‖·‖_Γ` is isometric to `M_ψ`. -/
private theorem Check.normΓ_eq (h : s.Check) (x : Coefficients s.ψ.k) :
    s.normΓ x = ‖latticePoint (Sp.c (s.ψ.G s.B s.τ2)) x‖ := by
  rw [normΓ, ← h.norm_latPoint_sq, sqrt_sq (norm_nonneg _)]

private theorem Check.gauss_eq (h : s.Check) : s.gauss = (pointGaussian (Sp.c (s.ψ.G s.B s.τ2)) s.κ).map s.pointOf := by
  simp only [Str.gauss, pointGaussian, h.norm_latPoint_sq]

/-- The elements of `S₀` satisfy (11.4), as `τ ‖d‖ ≤ ‖d‖_Γ`. -/
private theorem Check.le_normBound (h : s.Check) {d} (hd : d ∈ s.S₀) : ‖toSpace d‖ ≤ normBound n s.τ2 s.δ := by
  obtain ⟨-, x, rfl, short⟩ := hd
  have τ_pos : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  have dominated : √s.τ2 * ‖toSpace (s.pointOf x)‖ ≤ s.normΓ x := by
    rw [h.normΓ_eq, vecR_pointOf, latticePoint_eq_sum_cast ℝ]
    exact (Rep.domination h.data h.bounded.valid).1 _
  rw [normBound, ← div_div, le_div_iff₀' (by positivity)]
  calc _ ≤ s.κ * (√s.ψ.k + 2.54) / √(2 * π) := dominated.trans short
    _ ≤ _ := by gcongr; exact s.ψ.le

/-- The mass of `S₀` under `D_((L', Γ), κ)`. -/
private theorem Good.le_pr_gauss (h : s.Good D) : 1 - 0.7073 - 0.04 ≤ s.gauss.prob s.S₀ := by
  have posDef := h.check.posDef
  have basis := isBasis_spannedLattice (Sp.linearIndependent_c posDef)
  have κ_pos : (0 : ℝ) < s.κ := mod_cast Nat.succ_pos _
  have k_pos : (0 : ℝ) < s.ψ.k := mod_cast s.ψ.pos
  have zero := (covol_le_of_system (Sp.finrank_eq.ge.trans' s.ψ.pos) (Sp.spans_c posDef) h.system h.range.re_theta_pos
    (Sp.dual_c posDef ▸ h.isAcceptOn) h.fineJ).2 s.κ (by simp [kappa])
  have long := (basis.pr_xLaw_tail κ_pos le_rfl (t := (1 + 2.54 / √s.ψ.k) / √(2 * π))
    (by rw [inv_eq_one_div]; gcongr; exact le_add_of_nonneg_right (by positivity))).trans (tailFn_pow_le s.ψ.pos)
  rw [← basis.xLaw_map κ_pos, ← PMF.pr_singleton, PMF.pr_map] at zero
  rw [h.check.gauss_eq, PMF.pr_map, sub_sub, sub_le_comm, ← PMF.pr_compl]
  refine le_trans (PMF.pr_mono _ fun x bad => by_contra fun neither => bad ?_)
    ((PMF.pr_union_le ..).trans (add_le_add zero long))
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_le] at neither
  obtain ⟨nonzero, short⟩ := neither
  refine ⟨fun e => nonzero (by simp [h.check.eq_zero_of_pointOf e, latticePoint_apply]), x, rfl, ?_⟩
  rw [h.check.normΓ_eq]
  exact short.le.trans_eq (by field_simp)

/-- P03, proof of Theorem A: a run of the algorithm of Proposition 11.7 returns a vector of `S₀` with probability at
least `0.225`. -/
theorem Good.le_pr_sample (h : s.Good D) {μ : PMF (Fin n → ℚ)} (near : μ.totalVariation s.gauss ≤ 1 / 40) :
    0.225 ≤ μ.prob s.S₀ :=
  calc (0.225 : ℝ) ≤ 1 - 0.7073 - 0.04 - 1 / 40 := by norm_num
    _ ≤ s.gauss.prob s.S₀ - s.gauss.totalVariation μ := sub_le_sub h.le_pr_gauss (PMF.tv_comm .. ▸ near)
    _ ≤ μ.prob s.S₀ := sub_le_iff_le_add.2 (PMF.pr_le_add_tv ..)

end Str

/-- As `κ = O(ℓ)`, the bound (11.4) and the bound `√κ / τ` give the bound of Theorem A. -/
private theorem Range.le_normA {τ2 δ : ℚ} (h : Range n δ) :
    √(kappa n δ) / √τ2 ≤ normA cA n τ2 δ ∧ normBound n τ2 δ ≤ normA cA n τ2 δ := by
  have one_le_κ : 1 ≤ kappa n δ := Nat.succ_pos _
  have main : (kappa n δ : ℝ) * (√n + 2.54) ≤ cA * √n * log (2 * n / δ) := by
    rw [← ell]
    logs [h.kappa_le, h.one_le, 1 ≤ √n, cA]
  unfold normA normBound
  constructor <;> grw [← main] <;> logs

section
variable {B : Matrix (Fin n) (Fin n) ℚ} {x : ℝ}

private theorem exists_mem_leastNonzero {l : List (Fin n → ℚ)} (hl : ∀ d ∈ l, toSpace d ∈ Euclid.dual (latK B))
    (h : ∃ d ∈ l, d ≠ 0 ∧ ‖toSpace d‖ ≤ x) : ∃ d ∈ leastNonzero l, ShortDual B x d := by
  obtain ⟨d, hd, ne, short⟩ := h
  have mem : d ∈ l.filter (· ≠ 0) := List.mem_filter.2 ⟨hd, by simpa using ne⟩
  obtain ⟨y, listed, chosen, least⟩ := List.exists_argmin P02.normSq (List.ne_nil_of_mem mem)
  obtain ⟨hy, ne'⟩ := List.mem_filter.1 listed
  have shorter : ‖toSpace y‖ ≤ ‖toSpace d‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [toSpace, toSpace, P02.normSq, dotProduct, sq, ← Rat.norm_cast_real, ← abs_mul] using
      (Rat.cast_le (K := ℝ)).2 (least d mem)
  exact ⟨y, chosen, shortDual_iff.2 ⟨hl y hy, by simpa using ne', shorter.trans short⟩⟩

/-- The output is good unless all three samples are bad. -/
private theorem thrice_prob {S : Interface} {L : Laws S} {t : Alg S (Fin n → ℚ)} {r : ℝ≥0∞}
    (mem : t.Sure L.ans fun d => toSpace d ∈ Euclid.dual (latK B))
    (one : t.prob L (fun d => ¬(d ≠ 0 ∧ ‖toSpace d‖ ≤ x)) ≤ r) :
    (thrice t).prob L (fun o => ¬∃ d ∈ o, ShortDual B x d) ≤ r * (r * r) := by
  have good {d₁ d₂ d₃} (o₁ : t.Out L.ans d₁) (o₂ : t.Out L.ans d₂) (o₃ : t.Out L.ans d₃) :=
    exists_mem_leastNonzero (B := B) (l := [d₁, d₂, d₃]) (x := x) (by simp [mem _ o₁, mem _ o₂, mem _ o₃])
  refine prob_bind_le_mul one (fun d₁ o₁ _ => prob_bind_le_mul one (fun d₂ o₂ _ => ?_) ?_) ?_
  · exact le_trans (prob_mono (t := t) fun d₃ o₃ => mt fun h => good o₁ o₂ o₃ ⟨d₃, by simp, h⟩) one
  · rintro d₂ o₂ h _ ⟨d₃, o₃, o⟩
    rw [out_step.1 o]
    exact not_not.2 (good o₁ o₂ o₃ ⟨d₂, by simp, not_not.1 h⟩)
  · rintro d₁ o₁ h _ ⟨d₂, o₂, d₃, o₃, o⟩
    rw [out_step.1 o]
    exact not_not.2 (good o₁ o₂ o₃ ⟨d₁, by simp, not_not.1 h⟩)

variable {p : ℕ} {τ2 δ : ℚ} {D : Grid p n → PMF Bool}

/-- A sample that misses the bound of Theorem A lies outside `S₀`. -/
private theorem Str.Good.pr_bad_le {s : Str n p} (good : s.Good D) {μ : PMF (Fin n → ℚ)}
    (near : μ.totalVariation s.gauss ≤ 1 / 40) : μ.prob {d | ¬(d ≠ 0 ∧ ‖toSpace d‖ ≤ normA cA n s.τ2 s.δ)} ≤ 0.775 :=
  calc _ ≤ μ.prob s.S₀ᶜ := PMF.pr_mono _ fun _ => mt fun h =>
        ⟨h.1, (good.check.le_normBound h).trans good.range.le_normA.2⟩
    _ = 1 - μ.prob s.S₀ := μ.pr_compl _
    _ ≤ 0.775 := by linarith [good.le_pr_sample near]

/-- P03, proof of Theorem A: `1 - 0.02 - 0.775³ ≥ 1/2`, with the margin `0.01` for the errors of the gates. -/
private theorem le_success : (1 / 2 + 0.01 : ℝ) ≤ 1 - 0.02 - 0.775 ^ 3 := by norm_num

/-- The step «The success probability», for any way `t` to carry out the preprocessing and any sampler `u`. -/
private theorem afterPrep_prob_le {S : Interface} {L : Laws S} (hδ : Range n δ) {t : Alg S (PrepOut n p)}
    {u : Str n p → Alg S (Fin n → ℚ)} (input : t.Sure L.ans (PrepFrom B τ2 δ))
    (fails : t.prob L (¬PrepGood B τ2 δ D ·) ≤ .ofReal (0.02 : ℚ))
    (mem : ∀ s, s.Good D → (u s).Sure L.ans fun d => ∃ x, d = s.pointOf x)
    (one : ∀ s, s.Good D → (u s).prob L (fun d => ¬(d ≠ 0 ∧ ‖toSpace d‖ ≤ normA cA n s.τ2 s.δ)) ≤ .ofReal 0.775) :
    (t.bind (afterPrep u)).prob L (fun o => ¬∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d) ≤
      .ofReal (1 - 1 / 2 - 0.01) := by
  refine (prob_bind_le (r' := .ofReal 0.775 * (.ofReal 0.775 * .ofReal 0.775)) fails fun o ho good => ?_).trans ?_
  · rw [not_not] at good
    obtain _ | d | s := o
    · exact good.elim
    · obtain ⟨mem, ne, short⟩ := good
      exact (prob_eq_zero fun o e => not_not.2 ⟨d, e, mem, ne, short.trans hδ.le_normA.1⟩).trans_le zero_le
    · obtain ⟨rfl, rfl, rfl⟩ := input _ ho
      refine thrice_prob (fun d o => ?_) (one s good)
      obtain ⟨x, rfl⟩ := mem s good d o
      exact good.check.pointOf_mem x
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), Rat.cast_ofScientific]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_success])

private theorem rounds_thrice {S : Interface} {L : Laws S} {t : Alg S (Fin n → ℚ)} (h : t.wp (L.fn 0) 1 0 = 0) :
    (thrice t).wp (L.fn 0) 1 0 = 0 := by
  simp only [thrice, bind_eq, wp_bind, wp_step, Pi.zero_apply, ← Pi.zero_def, h]

/-- The first algorithm of Theorem 5.1 terminates. -/
private theorem Input.events_prep_ne_top {ε : ℚ} {hn : 0 < n} (input : Input B τ2 δ ε) :
    ((prep B τ2 δ ε p hn).subst (meanC p)).events (.on (Common.askAns fun _ => 2)) ≠ ⊤ := by
  obtain ⟨-, E, -, unpaid⟩ := time_meanC (Γ := .of Unit) (brisk_prep (hn := fun _ => hn) (.const B) (.const τ2)
    (.const δ) (.const ε) (.const (UnaryNumber.mk p)) fun _ => input) (.const (UnaryNumber.mk p))
  exact ne_top_of_le_ne_top (by finiteness) (events_le_unpaid.trans
    (add_le_add (unpaid ()) (mul_le_mul_right (uses_prep input).runs_meanC_le _)))

end

/-- PAPER. P03 Section 5.1: apart from the runs of `𝒟`, only the last step of the algorithm of Theorem A requires
quantum computation. The steps before it are carried out by the first algorithm of Theorem 5.1, with fair coins and runs
of `𝒟`; the last step calls a sampler with a law as in Proposition 11.7, and there is such a law. -/
theorem classical_steps : ∃ _ : Reals, ∀ (n p : ℕ) (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ)
    (D : Grid p n → PMF Bool), Data B τ2 → Range n δ → δ ≤ advantage B p √τ2 D →
    let S := RunSig (Grid p n) ⊞ ⟨Str n p, fun _ => Fin n → ℚ⟩
    let t : Alg S _ := ((prep B τ2 δ 0.02 p hn).subst (meanC p)).inl.bind (afterPrep fun s => .ask (S := S) (.inr s))
    (∀ s, s.gauss ∈ samplerLaws D s) ∧
      ∀ O : S.Oracle, (∀ h q, O h q ∈ ((Laws.fair.add (runs D)).add (samplerLaws D)) q) →
        1 / 2 ≤ t.chance O {o | ∃ d ∈ o, ShortDual B (normA (10 ^ 16) n τ2 δ) d} := by
  refine ⟨inferInstance, fun n p hn B τ2 δ D hd hδ hadv => ?_⟩
  intro S t
  refine ⟨fun s => ⟨fun _ h => ((PMF.mem_support_map_iff ..).1 h).imp fun _ h => h.2.symm, fun _ => by simp⟩,
    fun O hO => ?_⟩
  have input : Input B τ2 δ 0.02 := ⟨hd, hδ, by norm_num, by norm_num⟩
  have laws : testLaws D = Laws.fair.add (runs D) := by
    rw [testLaws, Common.askLaws_spec_eq_add, Common.RandomFunction.clip_bool _ fun _ => le_rfl]
    rfl
  have fails := ((uses_prep input).prob_meanC_le D _).trans (prep_prob (hn := hn) input hadv)
  have halts : t.wp (((testLaws D).add (samplerLaws D)).fn 0) 1 0 ≠ ⊤ := by
    have short : ∀ q, testLaws D q ⊆ Laws.on (Common.askAns fun _ => 2) q := by
      rintro (_ | _) _ _ _ _
      exacts [trivial, fun y _ => leafCount_bool_le y]
    have first := wp_mono_laws (t := (prep B τ2 δ 0.02 p hn).subst (meanC p)) (f := 0) short zero_le_one (le_refl 1)
    refine ne_top_of_le_ne_top ((add_zero _).trans_ne input.events_prep_ne_top)
      (wp_bind_le (Laws.good ..) ((wp_inl ..).trans_le first) ?_)
    rintro (_ | _ | s) -
    exacts [le_rfl, le_rfl, (rounds_thrice (nonpos_iff_eq_zero.1 (wp_ask_le ..))).le]
  have bad : t.prob ((testLaws D).add (samplerLaws D)) (fun o => ¬∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d) ≤
      .ofReal (1 - 1 / 2 - 0.01) := by
    refine afterPrep_prob_le hδ (fun o out => prep_from _ (out_subst.1 (out_inl.1 out))) (prob_inl.trans_le fails)
      (fun s _ d out => ?_) fun s good => prob_ask_le fun μ law => good.pr_bad_le (law.2 good)
    obtain ⟨μ, law, possible⟩ := out_ask.1 out
    exact law.1 d possible
  have found := le_chance (laws ▸ hO) halts (by norm_num) bad
    (A := {o | ∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d})
  exact le_trans (by norm_num) found

section
variable [HMode] [Phase] [Among] [Turns] [Alphabet]

/-- Theorem A, the success probability, with room for the errors of the gates. -/
private theorem shortDual_prob_le {r u} (hr : MeanQ r) (hu : SamplerQ u) {hn : 0 < n} {B : Matrix (Fin n) (Fin n) ℚ}
    {τ2 δ : ℚ} {p : ℕ} (hd : Data B τ2) (hδ : Range n δ) {β : HBox (n * p) 1} (hβ : β.Plain)
    (env : Among.ok β.env) (hadv : δ ≤ advantage B p √τ2 (boxLaw p β)) :
    (shortDual r u hn B τ2 δ p).prob (holeLaws β) (fun o => ¬∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d) ≤
      .ofReal (1 - 1 / 2 - 0.01) := by
  rw [shortDual_eq]
  have prep_fails :=
    (hr.prob_subst hβ _ _ env).trans (prep_prob (hn := hn) ⟨hd, hδ, by norm_num, by norm_num⟩ hadv (ε := 0.02))
  refine afterPrep_prob_le hδ (fun o out => prep_from _ (out_subst.1 out)) prep_fails
    (fun s good d out => (hu.isSampler good.check.toFormed).mem d (out.mono holeAns_of_laws)) fun s good => ?_
  obtain ⟨μ, law, near⟩ := (hu.isSampler good.check.toFormed).law β hβ env good
  exact (law.prob _).trans_le (ENNReal.ofReal_le_ofReal (good.pr_bad_le (near.trans (by norm_num))))

end

/-! ## The calls and the running time -/

/-- The number of calls is `⌈1/δ⌉` times a polynomial. -/
private theorem Range.callsA_le {δ : ℚ} (h : Range n δ) :
    callsA cA n δ ≤ ⌈1 / δ⌉₊ * (cA * n ^ 7 * (4 * bigJ n δ) ^ 3) := by
  have ell_le : ell n δ ≤ 4 * bigJ n δ :=
    calc _ ≤ log (8 * n / δ) := log_le_log (by positivity) (by gcongr; norm_num)
      _ ≤ π * hSq n δ := sub_nonneg.1 h.params.lower
      _ ≤ π * bigJ n δ := by gcongr; exact_mod_cast h.bigJ_spec.2.2
      _ ≤ _ := by gcongr; exact pi_le_four
  refine Nat.floor_le_of_le ?_
  push_cast
  grw [← ell, ell_le, ← Rat.cast_le_natCeil]
  exact le_of_eq (by push_cast; ring)

private theorem log_mul_log_le {x l : ℝ} (hx : 1 ≤ x) (hl : 1 / 2 ≤ l) :
    log (2 * l) * log (2 * x * l) ≤ 32 * √x * √l := by
  have nonneg : 0 ≤ log (2 * l) := log_nonneg (by linarith)
  have mono : log (2 * l) ≤ log (2 * x * l) := log_le_log (by positivity) (by nlinarith)
  have root : log (2 * x * l) ≤ 4 * √√(2 * x * l) := by
    linarith [log_sqrt (x := 2 * x * l) (by positivity), log_sqrt (sqrt_nonneg (2 * x * l)),
      log_le_self (sqrt_nonneg √(2 * x * l))]
  calc _ ≤ (4 * √√(2 * x * l)) * (4 * √√(2 * x * l)) := by
        gcongr
        exacts [nonneg.trans mono, mono.trans root]
    _ ≤ _ := by logs

section
variable {δ : ℚ} (h : Range n δ)
include h

/-- For `ε = 0.02`, the bound (11.3) is `O(n^7 δ⁻¹ ℓ^(5/2))`, hence `O(n^7 δ⁻¹ ℓ³)` (P03, proof of Theorem A). -/
private theorem Range.prepCalls_le : prepCalls n δ 0.02 ≤ 14 * 10 ^ 12 * (n ^ 7 / δ * ell n δ ^ 3) := by
  have log_le : log (1 / (0.02 : ℚ) : ℝ) ≤ 6 * ell n δ := by logs [h.log_two_le_ell]
  have power_le : ell n δ ^ (5 / 2 : ℝ) ≤ 2 * ell n δ ^ 3 := by logs [log_two_gt_d9.trans_le h.log_two_le_ell]
  calc _ ≤ 7 * 10 ^ 12 * (n ^ 7 / δ * ell n δ ^ (5 / 2 : ℝ)) := by
        grw [prepCalls, log_le]
        logs [h.ell_pos]
    _ ≤ _ := by
        grw [power_le]
        exact le_of_eq (by ring)

private theorem Range.decodeCalls_le : decodeCalls n δ ≤ 32 * 10 ^ 13 * (n ^ 7 / δ * ell n δ ^ 3) := by
  have ell_large := log_two_gt_d9.trans_le h.log_two_le_ell
  grw [decodeCalls_eq, mul_assoc _ (log _), log_mul_log_le (mod_cast h.one_le) (by linarith)]
  logs [h.ell_pos]

/-- `O(n^7 δ⁻¹ ℓ^(5/2) + n^4.5 δ⁻¹ ℓ^(5/2) log(2ℓ) log(2nℓ)) = O(n^7 δ⁻¹ ℓ³)` -/
private theorem Range.calls_le :
    ⌈prepCalls n δ 0.02⌉₊ + (samplerCalls n δ + (samplerCalls n δ + samplerCalls n δ)) ≤ callsA cA n δ := by
  have prep := h.prepCalls_le
  have decode := h.decodeCalls_le
  have large : 1 ≤ 4 * (n ^ 7 / δ * ell n δ ^ 3) := by
    logs [h.le_one, log_two_gt_d9.trans_le h.log_two_le_ell, 1 ≤ 4 * ell n δ ^ 3]
  refine Nat.le_floor ?_
  rw [cA, ← ell, mul_div_assoc, mul_assoc]
  generalize n ^ 7 / δ * ell n δ ^ 3 = X at *
  have prep' : (⌈prepCalls n δ 0.02⌉₊ : ℝ) ≤ 14 * 10 ^ 12 * X + 1 :=
    (Nat.cast_le.2 (Nat.ceil_le_ceil prep)).trans (Nat.ceil_lt_add_one (by linarith)).le
  have sampler : (samplerCalls n δ : ℝ) ≤ 2 * (32 * 10 ^ 13 * X) :=
    (Nat.cast_le.2 (Nat.floor_le_floor (by gcongr))).trans (Nat.floor_le (by linarith))
  push_cast
  linarith

end

section
variable [HMode] [Phase]

private theorem hfast_thrice {Γ : Ctx} {a o N c n : Γ.ι → ℕ} {t : ∀ i, Alg holeSig (Fin (n i) → ℚ)} (hn : PolyU Γ n)
    (h : HFast Γ a o N c t) :
    HFast Γ a o (fun i => N i + (N i + N i)) (fun i => c i + (c i + c i)) fun i => thrice (t i) :=
  h.bind (h.weaken.bind (h.weaken.weaken.bind (N' := fun _ => 0) (c' := fun _ => 0)
    (.step _ (by poly [leastNonzero]))))

variable [Among] [Turns] [Alphabet]

theorem SamplerQ.hfast {u} (hu : SamplerQ u) {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} {δ : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hp : PolyU Γ p) (hs : Poly Γ s) (formed : ∀ i, (s i).Formed)
    (e : ∀ i, (s i).δ = δ i) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊) (fun i => samplerCalls (n i) (δ i))
      fun i => u (n i) (p i) (s i) :=
  funext e ▸ hu.fast.le (φ := fun i => ⟨⟨(⟨n i⟩, ⟨p i⟩), s i⟩, formed i⟩)
    ((Ctx.Le.call (Γ := Γ) (δ := AnyStr) (x := fun i => ⟨(⟨n i⟩, ⟨p i⟩), s i⟩) (PolyT.cons (hn.mk hp) hs)).toSub formed)

/-- The three cases of the output of the preprocessing. -/
private theorem SamplerQ.hfast_afterPrep {u} (hu : SamplerQ u) {Γ : Ctx} {n p : Γ.ι → ℕ} {δ : Γ.ι → ℚ}
    {o : ∀ i, PrepOut (n i) (p i)} (hn : PolyU Γ n) (hp : PolyU Γ p) (ho : Poly Γ o)
    (formed : ∀ i s, o i = some (.inr s) → s.Formed ∧ s.δ = δ i) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊ + (⌈1 / δ i⌉₊ + ⌈1 / δ i⌉₊))
      (fun i => samplerCalls (n i) (δ i) + (samplerCalls (n i) (δ i) + samplerCalls (n i) (δ i)))
      fun i => afterPrep (u (n i) (p i)) (o i) := by
  refine .optionSplit ho ?_ (.sumSplit (F := fun _ z => afterPrep _ (some z)) .var ?_ ?_)
  · exact .free .none
  · exact .free (by poly)
  · refine hfast_thrice (by poly) (hu.hfast (by poly) (by poly) .var ?_ ?_) <;> rintro ⟨⟨i, z, output⟩, s, string⟩
    exacts [(formed i s (output.trans (congrArg some string))).1, (formed i s (output.trans (congrArg some string))).2]

private theorem hfast_shortDual {r u} (hr : MeanQ r) (hu : SamplerQ u) {Γ : Ctx} {n p : Γ.ι → ℕ} {hn : ∀ i, 0 < n i}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ : Γ.ι → ℚ} (hB : Poly Γ B) (hτ : Poly Γ τ2) (hδ : Poly Γ δ)
    (hp : PolyU Γ p) (hd : ∀ i, Data (B i) (τ2 i)) (h : ∀ i, Range (n i) (δ i)) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊) (fun i => callsA cA (n i) (δ i))
      fun i => shortDual r u (hn i) (B i) (τ2 i) (δ i) (p i) := by
  have input (i) : Input (B i) (τ2 i) (δ i) 0.02 := ⟨hd i, h i, by norm_num, by norm_num⟩
  have first := hr.subst (brisk_prep (hn := hn) hB hτ hδ (.const _) hp input) (by poly) hp fun i => uses_prep (input i)
  have size : PBd Γ fun i => cA * n i ^ 7 * (4 * bigJ (n i) (δ i)) ^ 3 + 3 := by poly
  have cost (i) : ⌈prepCalls (n i) (δ i) 0.02⌉₊ + (⌈1 / δ i⌉₊ + (⌈1 / δ i⌉₊ + ⌈1 / δ i⌉₊)) ≤
      ⌈1 / δ i⌉₊ * (cA * n i ^ 7 * (4 * bigJ (n i) (δ i)) ^ 3 + 3) := by
    have prep_le := (le_of_add_le_left (h i).calls_le).trans (h i).callsA_le
    rw [mul_add]
    omega
  simp only [shortDual_eq]
  refine (first.bind (hu.hfast_afterPrep (by poly) (by poly) .var ?_)).mono size cost fun i => (h i).calls_le
  rintro ⟨i, o, out⟩ s (string : o = some (.inr s))
  obtain ⟨-, -, same⟩ := string ▸ prep_from o (out_subst.1 out)
  exact ⟨(input i).prep_formed o (out_subst.1 out) s string, same⟩

end

variable [HMode] [Phase] [Among] [Turns] [Alphabet]

/-- The claims of Theorem A, of the algorithm `shortDual r u`. -/
structure ShortDualSpec (r : ∀ n, ℕ → (meanSig n).Query → Alg holeSig ℚ)
    (u : ∀ n p, Str n p → Alg holeSig (Fin n → ℚ)) :
    Prop where
  /-- The calls and the running time, for every distinguisher. -/
  fast {Γ : Ctx} {n p : Γ.ι → ℕ} {hn : ∀ i, 0 < n i} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ : Γ.ι → ℚ}
    (hB : Poly Γ B) (hτ : Poly Γ τ2) (hδ : Poly Γ δ) (hp : PolyU Γ p) (hd : ∀ i, Data (B i) (τ2 i))
    (h : ∀ i, Range (n i) (δ i)) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊) (fun i => callsA cA (n i) (δ i))
      fun i => shortDual r u (hn i) (B i) (τ2 i) (δ i) (p i)
  /-- The success probability, if the errors of the circuits add up to at most `s`. -/
  risk {n p : ℕ} {hn : 0 < n} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 δ : ℚ} (hd : Data B τ2) (hδ : Range n δ)
    {β : HBox (n * p) 1} (hβ : β.Plain) (hadv : δ ≤ advantage B p √τ2 (boxLaw p β))
    (env : Among.ok β.env := by trivial) (s : ℝ≥0 := tolerance) :
    (shortDual r u hn B τ2 δ p).risk β s (fun o => ¬∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d) ≤
      .ofReal (1 - 1 / 2 - 0.01) + s
  /-- The algorithm follows the print. -/
  follows {n p : ℕ} {hn : 0 < n} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 δ : ℚ} (hd : Data B τ2) (hδ : Range n δ) :
    Follows (n * p) 1 (thmA B τ2 δ p) (shortDual r u hn B τ2 δ p)

/-- P03 Theorem A, for boxes, of the algorithm `shortDual r u`. -/
theorem shortDual_spec {r u} (hr : MeanQ r) (hu : SamplerQ u) : ShortDualSpec r u where
  fast := hfast_shortDual hr hu
  risk {_ p hn B τ2 δ} hd hδ _ hβ hadv env _ :=
    have fast := hfast_shortDual hr hu (Γ := .of Unit) (hn := fun _ => hn) (.const B) (.const τ2) (.const δ)
      (.const (UnaryNumber.mk p)) (fun _ => hd) fun _ => hδ
    (risk_le_add (fast.wf ())).trans
      (add_le_add_left (shortDual_prob_le hr hu hd hδ hβ env hadv) _)
  follows {n p hn B τ2 δ} hd hδ := by
    have input : Input B τ2 δ 0.02 := ⟨hd, hδ, by norm_num, by norm_num⟩
    refine Follows.mono (.calling (u := dualText hn B τ2 δ p) (P := Sum.rec (meanP p) Str.samplerP)
      (ans := meanAns.add ⊤) ?_ (.bind (.inl fun q _ => ?_) ?_)) fun _ _ h => ⟨hn, h⟩
    · rintro (q | s)
      exacts [fun y o _ => hr.sure n p q y o, fun _ _ => trivial]
    · exact hr.follows n p q
    · rintro (_ | d | s) out
      exacts [.pure, .pure, have sample := Asks.ask (hu.isSampler (input.prep_formed _ (out_inl.1 out) s rfl)).follows
        .bind sample fun _ _ => .bind sample fun _ _ => .bind sample fun _ _ => .step]

/-- P03 Theorem A, for boxes. -/
theorem does_shortDual [Fact HMode.allow] [Turns.Built] [Alphabet.Built] {Γ : Ctx} {n p : Γ.ι → ℕ}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ : Γ.ι → ℚ} (hB : Poly Γ B) (hτ : Poly Γ τ2) (hδ : Poly Γ δ)
    (hp : PolyU Γ p) (hd : ∀ i, Data (B i) (τ2 i)) (h : ∀ i, Range (n i) (δ i)) :
    HDoes Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊) (fun i => callsA cA (n i) (δ i))
      (fun i _ => thmA (B i) (τ2 i) (δ i) (p i)) fun i β μ => β.Plain →
        δ i ≤ advantage (B i) (p i) √(τ2 i) (boxLaw (p i) β) →
        μ.prob {o | ¬∃ d ∈ o, ShortDual (B i) (normA cA (n i) (τ2 i) (δ i)) d} ≤ 0.49 :=
  have ⟨_, hr⟩ := exists_meanQ
  have ⟨_, hu⟩ := exists_samplerQ
  .of_dist (hfast_shortDual hr hu (hn := fun i => (h i).one_le) hB hτ hδ hp hd h)
    (fun i => (shortDual_spec hr hu).follows (hd i) (h i)) fun i _ _ env law plain adv =>
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1
        (((law.prob _).symm.trans_le (shortDual_prob_le hr hu (hd i) (h i) plain env adv)).trans_eq (by norm_num))

/-- The success probability if the circuits are carried out exactly. -/
theorem ShortDualSpec.prob {r u} (h : ShortDualSpec r u) {p : ℕ} {hn : 0 < n} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 δ : ℚ}
    (hd : Data B τ2) (hδ : Range n δ) {β : HBox (n * p) 1} (hβ : β.Plain)
    (hadv : δ ≤ advantage B p √τ2 (boxLaw p β)) (env : Among.ok β.env := by trivial) :
    (shortDual r u hn B τ2 δ p).prob (holeLaws β) (fun o => ¬∃ d ∈ o, ShortDual B (normA cA n τ2 δ) d) ≤ 1 / 2 :=
  have within := (h.risk (hn := hn) hd hδ hβ hadv env).trans (add_tolerance_le le_rfl (by norm_num))
  (prob_le_risk.trans within).trans (ENNReal.ofReal_le_of_le_toReal (by norm_num))

end QL.P03
