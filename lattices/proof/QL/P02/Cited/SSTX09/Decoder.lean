/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Cited.SSTX09.Grid
import QL.Crypto.Lwe.Gadget
import QL.Algo.Lattice.Qary
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
public import QL.Run.Texts.Draw
import QL.Algo.Lattice.Basis.ListsPoly
import QL.P02.Q.Draw
import QL.P02.Q.StepBase
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic
import QL.LinAlg.Det.Entries
import QL.Lattice.Euclid.Flag.Basic
import QL.Gauss.Int.Floor
import QL.Lattice.Lwe.Basic
import QL.Text.Alg.Course.Meets
public import PaperDefs.Common.Lattices

/-! # [SSTX09] Section 4.1: from LWE to CVP

Everything is divided by `q`: the lattice is `L(G)/q`, the dual of `Λ^⊥(Gᵀ)`, and the errors have the width `α`. -/

public section

namespace QL.SSTX09

open Common P02 Euclid Real Matrix Alg
open Reg09 (Secret)

variable {n m q N p l : ℕ}

/-! ## What the solver reads -/

/-- Solvers that read the numbers of the samples as residues modulo `N`. -/
abbrev Solver (n m q N : ℕ) : Type := RandomFunction (Samples (ZMod q) (ZMod N) m n) fun _ => Secret n q

/-- The matrix `G` with `⌊N b + c⌋` modulo `N`, for `b = G s / q + e` and `e ∼ ν_α`. -/
@[expose] noncomputable def readWith (N : ℕ) (c α : ℝ) (G : Matrix (Fin m) (Fin n) (ZMod q)) (s : Secret n q) :
    PMF (Samples (ZMod q) (ZMod N) m n) :=
  (PMF.pi fun i => floorLaw (N * α) (N * (((G *ᵥ s) i).val / q) + c)).map fun b => (G, fun i => b i)

/-- The same for a uniform matrix. -/
@[expose]
noncomputable def readAt (m q N : ℕ) [NeZero q] (c α : ℝ) (s : Secret n q) : PMF (Samples (ZMod q) (ZMod N) m n) :=
  (uniformLaw _).bind fun G => readWith N c α G s

section
variable [NeZero q]

theorem readAt_two_pow (α : ℝ) : readAt (n := n) m q (2 ^ p) (0 : ℚ) α = lweTorusAt m q p α := funext fun s => by
  simp [readAt, readWith, lweTorusAt_eq_bind]

theorem readAt_round (α : ℝ) :
    readAt (n := n) m q q (1 / 2 : ℚ) α = lweSamplesAt (errors q m (floorLaw (α * q) (1 / 2))) := funext fun s => by
  have coord (x : ZMod q) : floorLaw (q * α) (q * (x.val / q) + (1 / 2 : ℚ)) =
      (floorLaw (α * q) (1 / 2)).map (· + (x.val : ℤ)) := by
    rw [mul_div_cancel₀ _ (NeZero.ne _), add_comm, ← Int.cast_natCast (ZMod.val _), floorLaw_add_int, mul_comm]
    simp
  simp only [readAt, readWith, lweSamplesAt, errors, iid, coord, ← PMF.map_pi, PMF.map_comp]
  simp [Function.comp_def, Pi.add_def, add_comm]

variable (𝒪 : Solver n m q N)

/-- The probability that `𝒪` finds a uniform secret when the matrix is `G`. -/
@[expose] noncomputable def rate (c α : ℝ) (G : Matrix (Fin m) (Fin n) (ZMod q)) : ℝ :=
  (uniformLaw _).expectation fun s => ((readWith N c α G s).bind 𝒪).real (some s)

theorem rate_mem (c α : ℝ) (G) : rate 𝒪 c α G ∈ Set.Icc 0 1 :=
  PMF.ex_mem_Icc _ fun _ => ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩

theorem finds_readAt (c α : ℝ) :
    𝒪.finds (uniformLaw _) (readAt m q N c α) = (uniformLaw _).expectation (rate 𝒪 c α) := by
  simp only [RandomFunction.finds_eq_ex, readAt, PMF.bind_bind]
  simp only [PMF.real_bind (uniformLaw _)]
  exact PMF.Bdd.ex_comm

end

/-- `⌊N b + c⌋` is determined by the `B` binary digits of `q b` after the point, `B = digits q N`. -/
@[sign] structure Reads (q N : ℕ) (c : ℚ) : Prop where
  two_le : 2 ≤ q
  pos : 0 < N
  grid : ∃ (K : ℕ) (z : ℤ), K * N = mesh q N ∧ K * c = z

theorem lt_two_pow_digits (hN : 0 < N) : q < 2 ^ digits q N :=
  (Nat.le_mul_of_pos_right q hN).trans_lt (Nat.lt_size_self _)

theorem reads_two_pow (hq : 2 ≤ q) : Reads q (2 ^ p) 0 := by
  have le : p ≤ digits q (2 ^ p) := (Nat.lt_size.2 (Nat.le_mul_of_pos_left _ (by omega))).le
  refine ⟨hq, by positivity, q * 2 ^ (digits q (2 ^ p) - p), 0, ?_, by simp⟩
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel le, mesh]

theorem reads_round (hq : 2 ≤ q) : Reads q q (1 / 2) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (show 0 < digits q q from Nat.size_pos.2 (by positivity))
  refine ⟨hq, by omega, 2 ^ digits q q, 2 ^ k, mul_comm .., ?_⟩
  rw [hk]
  push_cast
  ring

theorem Reads.four_le {c : ℚ} (h : Reads q N c) : 4 ≤ mesh q N :=
  Nat.mul_le_mul h.two_le (h.two_le.trans (lt_two_pow_digits h.pos).le)

/-! ## The algorithm `𝒜'` of Lemma 4.1 -/

section
variable (c : ℚ) (G : Matrix (Fin m) (Fin n) (ZMod q))

/-- The output of `𝒜'` if `s` is drawn and the solver returns `o`. -/
@[expose] def output (t : QVec m) (s : Secret n q) (o : Option (Secret n q)) : QVec m :=
  t - centered (t + fracVec (G *ᵥ s) - fracVec (G *ᵥ o.getD 0))

/-- The law of the output when `s` has the law `σ`. -/
@[expose] noncomputable def closestLaw (𝒪 : Solver n m q N) (σ : PMF (Secret n q)) (t : QVec m) : PMF (QVec m) :=
  σ.bind fun s => (𝒪 (sample c G N (t + fracVec (G *ᵥ s)))).map (output G t s)

/-- The law of `s`. -/
@[expose] noncomputable def seedLaw (n q p : ℕ) : PMF (Secret n q) := iid ((Draw.unifApx q p).map (↑)) n

variable {c G} {𝒪 : Solver n m q N} {b e : QVec m} {α : ℝ}

variable [NeZero q]

theorem dist_closest (t : QVec m) :
    (closest c G N p t).Dist (askLaws (fun _ => secretBd n q) 𝒪.spec) (closestLaw c G 𝒪 (seedLaw n q p) t) := by
  have fits (s : Secret n q) : leafCount s ≤ secretBd n q :=
    (leafCount_fin_fun_le fun j => leafCount_zmod_le (s j)).trans_eq (by rw [secretBd]; ring)
  have unclipped (x) : 𝒪.clip (fun _ => secretBd n q) x = 𝒪 x :=
    (congrArg (PMF.map · _) (funext fun o => clip_of_le fun s _ => fits s)).trans (PMF.map_id _)
  exact ((Law.tab fun _ => Draw.dist_unifMod q p).coined fair_ask).bind fun s _ => .step_bind <|
    .step_bind (((dist_query _).congr (unclipped _)).bind fun _ _ => .step_bind (.step _))

theorem mesh_pos : 0 < mesh q N := Nat.mul_pos (NeZero.pos q) (Nat.two_pow_pos _)

theorem tv_seedLaw : (seedLaw n q p).totalVariation (uniformLaw _) ≤ n * 2⁻¹ ^ p := by
  rw [show uniformLaw (Secret n q) = _ from PMF.pi_uniform.symm]
  simpa [seedLaw] using PMF.tv_pi_le_card_mul fun _ : Fin n => Draw.tv_unifMod q p

/-- `L(G)/q = G ℤ^n / q + ℤ^m` -/
private theorem exists_point (hb : toSpace b ∈ Euclid.dual (kernelLattice Gᵀ)) :
    ∃ (s₀ : Secret n q) (k : Fin m → ℤ), b = fracVec (G *ᵥ s₀) + fun i => (k i : ℚ) := by
  obtain ⟨z, ⟨s₀, residue⟩, scaled⟩ := mem_qspan.1 (mem_dual_qperp.1 hb)
  refine ⟨s₀, fun i => z i / q, funext fun i => ?_⟩
  have scaled : q * b i = z i := Rat.cast_injective (α := ℝ) (by simpa using scaled i)
  have split : ((z i : ZMod q).val : ℚ) + q * (z i / q : ℤ) = z i := by
    rw [← Int.cast_natCast (ZMod.val _), ZMod.val_intCast]
    exact_mod_cast Int.emod_add_mul_ediv (z i) q
  rw [transpose_transpose] at residue
  simp only [fracVec, residue, Pi.add_apply]
  field_simp
  linarith

omit [NeZero q] in
private theorem sample_add_int (t : QVec m) (k : Fin m → ℤ) :
    sample c G N (t + fun i => (k i : ℚ)) = sample c G N t := by
  refine Prod.ext rfl (funext fun i => ?_)
  have shift : N * (t i + k i) + c = N * t i + c + (N * k i : ℤ) := by
    push_cast
    ring
  simp only [sample, Pi.add_apply, shift, Int.floor_add_intCast]
  simp

/-- The probability that `𝒪` finds a uniform secret when the error is `e`. -/
private noncomputable def hit (𝒪 : Solver n m q N) (c : ℚ) (G : Matrix (Fin m) (Fin n) (ZMod q)) (e : QVec m) : ℝ :=
  (uniformLaw _).expectation fun s => (𝒪 (sample c G N (fracVec (G *ᵥ s) + e))).real (some s)

/-- If the solver succeeds and `‖e‖_∞ < 1/2`, then `e' = e`. -/
private theorem hit_le (hb : toSpace b ∈ Euclid.dual (kernelLattice Gᵀ)) (he : ∀ i, |e i| < 1 / 2) :
    hit 𝒪 c G e ≤ (closestLaw c G 𝒪 (uniformLaw _) (b + e)).real b := by
  obtain ⟨s₀, k, rfl⟩ := exists_point hb
  rw [hit, ← PMF.map_add_left_uniform s₀, PMF.ex_map_eq, PMF.map_add_left_uniform, closestLaw, PMF.real_bind]
  refine PMF.ex_le_ex fun s _ => ?_
  obtain ⟨k', sum⟩ := exists_fracVec_add (G *ᵥ s₀) (G *ᵥ s)
  have target : fracVec (G *ᵥ s₀) + (fun i => (k i : ℚ)) + e + fracVec (G *ᵥ s) =
      fracVec (G *ᵥ (s₀ + s)) + e + fun i => ((k + k') i : ℚ) := by
    rw [add_right_comm, add_right_comm (fracVec (G *ᵥ s₀)), sum, mulVec_add]
    ext i
    simp only [Pi.add_apply, Int.cast_add]
    ring
  rw [target, sample_add_int, ← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map]
  refine PMF.pr_mono _ fun o (ho : o = _) => funext fun i => ?_
  have rounded : round (e i) = 0 := round_eq_zero_iff.2 ⟨by linarith [neg_abs_le (e i), he i], by
    linarith [le_abs_self (e i), he i]⟩
  simp only [output, centered, ho, Option.getD_some, target, Pi.add_apply, Pi.sub_apply]
  rw [add_assoc (fracVec (G *ᵥ (s₀ + s)) i), add_sub_cancel_left, round_add_intCast, rounded]
  simp

private theorem floorLaw_map_floor_div {K : ℕ} (hK : 0 < K) (s : ℝ) {u : ℚ} {j : ℤ} (integral : K * u = j) :
    ((floorLaw (K * s) 0).map fun z : ℤ => ⌊u + z / K⌋) = floorLaw s u := by
  have K_ne : (K : ℚ) ≠ 0 := by positivity
  rw [← floorLaw_map_ediv hK s u, show (K * u : ℝ) = 0 + j by exact_mod_cast integral.trans (zero_add _).symm,
    floorLaw_add_int, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun z => ?_)
  rw [Function.comp, ← Int.floor_intCast (R := ℚ) (z + j), ← Int.floor_div_natCast, Int.cast_add, ← integral]
  congr 1
  field

/-- The solver reads the same on `e` and on `e` rounded down to multiples of `1/M`. -/
private theorem map_sample (hN : Reads q N c) (s : Secret n q) :
    ((roundedGauss m (mesh q N) α).map fun e => sample c G N (fracVec (G *ᵥ s) + e)) = readWith N c α G s := by
  obtain ⟨K, z₀, multiple, offset⟩ := hN.grid
  have K_pos : 0 < K := Nat.pos_of_mul_pos_right (multiple ▸ mesh_pos)
  have coord (x : ZMod q) : floorLaw (N * α) (N * (x.val / q) + c) =
      (floorLaw (mesh q N * α) 0).map fun z : ℤ => ⌊N * (x.val / q + z / mesh q N : ℚ) + c⌋ := by
    have integral : (K : ℚ) * (N * (x.val / q) + c) = (2 ^ digits q N * x.val + z₀ : ℤ) := by
      have multiple : (K * N : ℚ) = q * 2 ^ digits q N := mod_cast multiple
      push_cast
      rw [mul_add, ← mul_assoc, multiple, offset]
      field
    have := floorLaw_map_floor_div K_pos (N * α) integral
    push_cast at this
    rw [← this, ← multiple]
    push_cast
    rw [mul_assoc _ (N : ℝ)]
    refine congrArg (PMF.map · _) (funext fun z => congrArg _ ?_)
    field
  same_draws [roundedGauss, readWith, coord, ← PMF.map_pi]

private theorem ex_hit (hN : Reads q N c) : (roundedGauss m (mesh q N) α).expectation (hit 𝒪 c G) = rate 𝒪 c α G := by
  simp only [rate, ← map_sample hN, PMF.real_bind, PMF.ex_map_eq]
  exact PMF.Bdd.ex_comm

omit [NeZero q] in
/-- «The standard tail bound on the continuous Gaussian and the upper bound on `α`». -/
private theorem pr_large_le (hN : Reads q N c) (hα : 0 < α) (small : α < 1 / (16 * √m)) :
    (roundedGauss m (mesh q N) α).prob {e | ¬∀ i, |e i| < 1 / 2} ≤ 2⁻¹ ^ m := by
  have four_le := hN.four_le
  generalize mesh q N = M at four_le
  have four_le' : (4 : ℝ) ≤ M := mod_cast four_le
  have root_pos : 0 < √m := by linarith [one_div_pos.1 (hα.trans small)]
  have width : 4 * √m * α ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at small
    linarith
  have coord : (floorLaw (M * α) 0).prob {z | 1 / 2 ≤ |(z / M : ℚ)|} ≤ 2 * exp (-π * (4 * √m) ^ 2) := by
    refine le_trans (PMF.pr_mono _ fun z (hz : 1 / 2 ≤ |(z / M : ℚ)|) => ?_)
      (floorLaw_tail (by positivity) (by positivity) 0)
    have large : (M / 2 : ℝ) ≤ |(z : ℝ)| := by
      rw [abs_div, Nat.abs_cast, le_div_iff₀ (by positivity), ← Rat.cast_le (K := ℝ)] at hz
      push_cast at hz
      linarith
    rw [Set.mem_ofPred_eq, sub_zero, mul_left_comm]
    nlinarith
  calc _ = (iid (floorLaw (M * α) 0) m).prob {z | ∃ i, z i ∈ {z : ℤ | 1 / 2 ≤ |(z / M : ℚ)|}} := by
        simp [roundedGauss, PMF.pr_map]
    _ ≤ Fintype.card (Fin m) * (2 * exp (-π * (4 * √m) ^ 2)) := PMF.pr_pi_exists_le_card_mul fun _ => coord
    _ = 2 * m * exp (-π * (16 * m)) := by
        rw [mul_pow, sq_sqrt m.cast_nonneg, Fintype.card_fin]
        ring_nf
    _ ≤ 2 * m * 2⁻¹ ^ (2 * m) := by
        gcongr
        exact exp_neg_pi_mul_le_half_pow (by num)
    _ ≤ 2⁻¹ ^ m := mul_half_pow_le (Nat.two_mul_cast_le_two_pow (mod_cast sqrt_pos.1 root_pos)) (by omega)

/-- [SSTX09] Lemma 4.1, the set `𝒮`. -/
theorem half_le_pr_rate (𝒪 : Solver n m q N) (c α : ℝ) {ε : ℝ} (hε : ε = 𝒪.finds (uniformLaw _) (readAt m q N c α)) :
    ε / 2 ≤ (uniformLaw _).prob {G | ε / 2 ≤ rate 𝒪 c α G} := by
  have half_nonneg : 0 ≤ ε / 2 := by linarith [hε ▸ 𝒪.finds_nonneg (uniformLaw _) (readAt m q N c α)]
  have markov :=
    (uniformLaw _).ex_sub_le_pr (fun G => abs_le.2 ⟨by linarith [(rate_mem 𝒪 c α G).1], (rate_mem 𝒪 c α G).2⟩)
    half_nonneg
  rw [← finds_readAt, ← hε] at markov
  linarith

/-- [SSTX09] Lemma 4.1, the algorithm `𝒜'`; the errors are those that it reads (proof of Lemma 4.2). -/
theorem rate_sub_le (hN : Reads q N c) (hα : 0 < α) (small : α < 1 / (16 * √m)) (σ : PMF (Secret n q)) :
    rate 𝒪 c α G - 2⁻¹ ^ m - σ.totalVariation (uniformLaw _) ≤
      cvpSuccess (closestLaw c G 𝒪 σ) (Euclid.dual (kernelLattice Gᵀ)) (roundedGauss m (mesh q N) α) := by
  have hit_mem (e) : hit 𝒪 c G e ∈ Set.Icc 0 1 := PMF.ex_mem_Icc _ fun _ => ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩
  have seeded (b e : QVec m) : (closestLaw c G 𝒪 (uniformLaw _) (b + e)).real b - σ.totalVariation (uniformLaw _) ≤
      (closestLaw c G 𝒪 σ (b + e)).real b := by
    rw [← PMF.pr_singleton, ← PMF.pr_singleton, sub_le_iff_le_add, PMF.tv_comm]
    exact (PMF.pr_le_add_tv ..).trans (add_le_add_right (PMF.tv_bind_left ..) _)
  have bdd_hit := PMF.Bdd.of_mem_Icc hit_mem
  have found := PMF.ex_le_ex_add_pr (μ := roundedGauss m (mesh q N) α) (S := {e | ¬∀ i, |e i| < 1 / 2})
    (fun e => (sub_le_self _ (σ.tv_nonneg (uniformLaw _))).trans (hit_mem e).2) (fun e => (worst_mem e).1)
    (fun e _ he => le_worst fun b hb => (sub_le_sub_right (hit_le hb (not_not.1 he)) _).trans (seeded b e))
    (bdd_hit.sub (.const _)).hasEx bdd_worst.hasEx
  rw [bdd_hit.hasEx.ex_sub, PMF.ex_const, ex_hit hN] at found
  linarith [pr_large_le hN hα small, cvpSuccess.eq_1 (closestLaw c G 𝒪 σ) _ _ ▸ found]

end

/-! ## The decoder `ℬ` -/

variable {B : List (QVec m)}

/-- An algorithm for `CVP_(D_(L/R,s))` is run on the representative `t` of the coset, and `t - b` is returned. -/
theorem cvpSuccess_le_succProb (hB : Indep B) (𝒜 : QVec m → PMF (QVec m)) (s : ℝ) :
    cvpSuccess 𝒜 (Euclid.dual (latL B)) ((gridGaussian (fam B) l s).map (gptQ B l)) ≤
      decodingProbability (fam B) l s fun x =>
      (𝒜 (cosetRep B l x)).map fun b => gridCoef B l (cosetRep B l x - b) := by
  rw [cvpSuccess, PMF.ex_map_eq]
  refine PMF.ex_le_ex fun e _ => ?_
  have mem := hB.latL_dualL.2 ▸ mem_spanZ.1 (cosetRep_red_sub (B := B) (l := l) e)
  refine (worst_le mem).trans ?_
  rw [sub_add_cancel, ← PMF.pr_singleton, PMF.real_map]
  refine PMF.pr_mono _ fun b (hb : b = _) => ?_
  rw [Set.mem_ofPred_eq, hb, sub_sub_cancel, gridCoef_gptQ hB]

variable {c : ℚ} {G : Matrix (Fin m) (Fin n) (ZMod q)} {α2 : ℚ}

section Modulus

variable (hB : Indep B) (full : B.length = m) (entry : ∀ i j, ∃ z ≤ q, rowsOf B i j = (z : ℕ))
include entry

private theorem exists_gram : ∃ Z : Matrix (Fin B.length) (Fin B.length) ℤ,
    gramL B = Z.map (↑) ∧ ∀ i j, |Z i j| ≤ m * q ^ 2 := by
  choose z le eq using entry
  refine ⟨of fun i j => ∑ k, z i k * z j k, ext fun i j => by simp [gramL, Common.colGram, mul_apply, eq],
    fun i j => ?_⟩
  rw [of_apply, abs_of_nonneg (by positivity)]
  calc (∑ k, z i k * z j k : ℤ) ≤ ∑ _ : Fin m, (q * q : ℤ) := by gcongr <;> apply le
    _ = _ := by simp [sq]

include hB full

/-- Cramer's rule. -/
private theorem norm_dual_le (hq : 1 ≤ q) (j) : ‖dualFamily (fam B) j‖ ≤ (m * q) ^ m := by
  obtain ⟨Z, gram_eq, le⟩ := exists_gram entry
  have hm : 1 ≤ m := full ▸ j.pos
  have det_ge : (1 : ℚ) ≤ (gramL B).det := by
    have pos := hB.posDef.det_pos
    rw [gram_eq, ← Int.cast_det] at pos ⊢
    exact_mod_cast pos
  have minor : |Z.adjugate j j| ≤ (m * q : ℤ) ^ (2 * m) := by
    refine (abs_adjugate_le_pow (mod_cast Nat.mul_pos hm (by positivity)) le j j).trans_eq ?_
    rw [Fintype.card_fin, full]
    ring
  have square : ‖dualFamily (fam B) j‖ ^ 2 = ((gramL B)⁻¹ j j : ℚ) := by
    rw [← real_inner_self_eq_norm_sq, ← gram_apply, gram_dualFamily hB, gram_fam, matR, Matrix.inv_map_ringHom]
    rfl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [square, ← pow_mul, mul_comm m 2]
  have cramer : (gramL B)⁻¹ j j = (gramL B).det⁻¹ * Z.adjugate j j := by
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, gram_eq]
    exact congrArg _ (congrFun₂ ((Int.castRingHom ℚ).map_adjugate Z).symm j j)
  have bound : (gramL B)⁻¹ j j ≤ 1 * (m * q) ^ (2 * m) := by
    rw [cramer]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    · exact inv_le_one_of_one_le₀ det_ge
    · exact_mod_cast minor
  exact_mod_cast bound.trans_eq (one_mul _)

/-- The first Gram-Schmidt vector of the dual basis has the inner product `1` with the first member of `B`. -/
private theorem one_le_mul_gsMax (hm : 1 ≤ m) : 1 ≤ m * q * maxGramSchmidtNorm (dualFamily (fam B)) := by
  obtain ⟨Z, gram_eq, le⟩ := exists_gram entry
  have : NeZero B.length := ⟨by omega⟩
  have short : ‖fam B 0‖ ≤ m * q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← real_inner_self_eq_norm_sq, ← gram_apply, gram_fam, gram_eq]
    have : Z 0 0 ≤ (m * q) ^ 2 := ((le_abs_self _).trans (le 0 0)).trans (by nlinarith [sq_nonneg (q : ℤ)])
    simpa [matR] using (show (Z 0 0 : ℝ) ≤ (m * q) ^ 2 from mod_cast this)
  have first : ‖dualFamily (fam B) 0‖ ≤ maxGramSchmidtNorm (dualFamily (fam B)) :=
    gramSchmidtVector_eq_of (b := dualFamily (fam B)) (i := 0) (x := dualFamily (fam B) 0) (by simp)
      (by simp) ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm ..
  calc (1 : ℝ) = inner ℝ (dualFamily (fam B) 0) (fam B 0) := by simp [inner_dualFamily hB]
    _ ≤ ‖dualFamily (fam B) 0‖ * ‖fam B 0‖ := real_inner_le_norm ..
    _ ≤ maxGramSchmidtNorm (dualFamily (fam B)) * (m * q) := by gcongr
    _ = _ := mul_comm ..

omit full entry in
/-- `R ≤ 2^l`; of `max(s^m, 1/s^m)` only the lower bound `1/s` is kept. -/
private theorem modulus_le (hm : 1 ≤ m) (hq : 1 ≤ q) (hα : 0 < α2) :
    16 * 2 ^ (2 * m * digits q N + 2 * m) * m ^ (3 * m) * maxGramSchmidtNorm (dualFamily (fam B)) ≤
      2 ^ lgR (dualL B) q N α2 * √α2 := by
  have gs_eq : (gsMaxSq (dualL B) : ℝ) = maxGramSchmidtNorm (dualFamily (fam B)) ^ 2 := by
    obtain ⟨e, he⟩ := hB.dualL
    rw [hB.latL_dualL.1.gsMaxSq_eq, he, maxGramSchmidtNorm_comp_cast]
  have s_pos : 0 < α2 * q ^ 2 := by positivity
  have power : 1 ≤ max ((α2 * q ^ 2) ^ m) (1 / (α2 * q ^ 2) ^ m) * (α2 * q ^ 2) := by
    rcases le_total 1 (α2 * q ^ 2) with large | small
    · exact one_le_mul_of_one_le_of_one_le ((one_le_pow₀ large).trans (le_max_left ..)) large
    · rw [← div_le_iff₀ s_pos]
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one s_pos.le small (by omega))).trans
        (le_max_right ..)
  have rounded : modulusSq (dualL B) q N α2 ≤ (2 ^ lgR (dualL B) q N α2) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact (Nat.le_ceil _).trans (mod_cast Nat.le_pow_clog (by norm_num) _)
  rw [← Rat.cast_le (K := ℝ)] at power rounded
  push_cast [modulusSq, gs_eq] at power rounded
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow (2 ^ _ : ℝ) √_, sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right rounded (by positivity))
  rw [mul_pow _ (maxGramSchmidtNorm _)]
  refine (le_mul_of_one_le_right (by positivity) power).trans_eq (by ring)

/-- The number `R` is large enough for Lemmas 4.2 and 4.3. -/
theorem mul_sum_norm_le (hm : 2 ≤ m) (samples : q ^ 2 ≤ 2 ^ m) (hN : Reads q N c) (hα : 0 < α2) :
    20 * mesh q N * m ^ 2 * 2 ^ m * ∑ j, ‖dualFamily (fam B) j‖ ≤ 2 ^ lgR (dualL B) q N α2 * √α2 := by
  have hq : 1 ≤ q := one_le_two.trans hN.two_le
  have q_le := (lt_two_pow_digits (q := q) hN.pos).le
  have sum_le : ∑ j, ‖dualFamily (fam B) j‖ ≤ m * (m * q) ^ m := by
    simpa [full] using Finset.sum_le_card_nsmul .univ _ _ fun j _ => norm_dual_le hB full entry hq j
  have numbers : 20 * mesh q N * m ^ 2 * 2 ^ m * (m * (m * q) ^ m) * (m * q) ≤
      16 * 2 ^ (2 * m * digits q N + 2 * m) * m ^ (3 * m) := by
    rw [mesh]
    generalize digits q N = b at q_le
    calc _ = 10 * (2 * 2 ^ b * q ^ m * q ^ 2 * 2 ^ m) * m ^ (m + 4) := by ring
      _ ≤ 16 * (2 ^ b * 2 ^ b * (2 ^ b) ^ m * 2 ^ m * 2 ^ m) * m ^ (3 * m) := by
          gcongr
          exacts [by norm_num, hN.two_le.trans q_le, by omega]
      _ = 16 * 2 ^ ((2 + m) * b + 2 * m) * m ^ (3 * m) := by ring
      _ ≤ _ := by gcongr; omega
  refine le_trans ?_ (modulus_le hB (by omega) hq hα)
  calc _ ≤ 20 * mesh q N * m ^ 2 * 2 ^ m * (m * (m * q) ^ m : ℝ) * (m * q * maxGramSchmidtNorm (dualFamily (fam B))) :=
        le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (one_le_mul_gsMax hB full entry (by omega)))
    _ ≤ _ := by
        rw [← mul_assoc _ (m * q : ℝ)]
        gcongr ?_ * _
        exact_mod_cast numbers

theorem one_le_lgR (hm : 2 ≤ m) (samples : q ^ 2 ≤ 2 ^ m) (hN : Reads q N c) (hα : 0 < α2) (small : √α2 ≤ 1) :
    1 ≤ lgR (dualL B) q N α2 := by
  have large := mul_sum_norm_le hB full entry hm samples hN hα
  have gs_le : maxGramSchmidtNorm (dualFamily (fam B)) ≤ ∑ j, ‖dualFamily (fam B) j‖ :=
    maxGramSchmidtNorm_le_of_norm_le (by positivity) fun j => Finset.single_le_sum (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
  have m_ge : (1 : ℝ) ≤ m := mod_cast one_le_two.trans hm
  have q_le : (q : ℝ) ≤ mesh q N := mod_cast Nat.le_mul_of_pos_right q (Nat.two_pow_pos _)
  by_contra! zero
  rw [Nat.lt_one_iff.1 zero, pow_zero, one_mul] at large
  have : 20 * (m * q * maxGramSchmidtNorm (dualFamily (fam B))) ≤ 1 :=
    calc _ = 20 * q * (m * 1) * 1 * maxGramSchmidtNorm (dualFamily (fam B)) := by ring
      _ ≤ 20 * mesh q N * (m * m) * 2 ^ m * ∑ j, ‖dualFamily (fam B) j‖ := by
          gcongr
          exact one_le_pow₀ one_le_two
      _ ≤ 1 := by rw [← sq]; exact large.trans small
  linarith [one_le_mul_gsMax hB full entry (one_le_two.trans hm)]

end Modulus

/-- The decoder succeeds nearly as often as the solver does for `G`; for the matrices of `𝒮` (`half_le_pr_rate`) this is
`ε/2 - 2^(-Ω(n))`. -/
theorem rate_sub_le_succProb [NeZero q] {𝒪 : Solver n m q N}
    (hB : Indep B) (basis : latL B = kernelLattice Gᵀ) (hN : Reads q N c) (hα : 0 < α2) (small : √α2 < 1 / (16 * √m))
    (fine : 20 * mesh q N * m ^ 2 * 2 ^ m * ∑ j, ‖dualFamily (fam B) j‖ ≤ 2 ^ l * √α2)
    {κ} (hκ : ∀ x, (decode c G B (dualL B) N p l x).Dist (askLaws (fun _ => secretBd n q) 𝒪.spec) (κ x)) :
    rate 𝒪 c √α2 G - 3 * 2⁻¹ ^ m - n * 2⁻¹ ^ p ≤ decodingProbability (fam B) l √α2 κ := by
  have α_pos : 0 < √(α2 : ℝ) := sqrt_pos.2 (mod_cast hα)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun zero => by simp [zero, α_pos.not_gt] at small
  have α_le : √(α2 : ℝ) ≤ 1 := small.le.trans (by num [one_le_sqrt.2 (Nat.one_le_cast.2 hm)])
  have integral (b : QVec m) (hb : toSpace b ∈ Euclid.dual (latL B)) (i) : ∃ z : ℤ, mesh q N * b i = z := by
    obtain ⟨z, -, scaled⟩ := mem_qspan.1 (mem_dual_qperp.1 (basis ▸ hb))
    have scaled : q * b i = z i := Rat.cast_injective (α := ℝ) (by simpa using scaled i)
    refine ⟨2 ^ digits q N * z i, ?_⟩
    push_cast [mesh, ← scaled]
    ring
  have continuous := rate_sub_le (c := c) (G := G) (𝒪 := 𝒪) hN α_pos small (seedLaw n q p)
  have discrete := cvpSuccess_sub_le (closestLaw c G 𝒪 (seedLaw n q p)) hB
    (hB.rk_latL.symm.trans (basis ▸ rk_qperp _)) hm mesh_pos α_pos α_le integral fine
  have target (x : Coset B.length l) : ((of fun i (j : Fin B.length) => (dualL B).getD j 0 i) *ᵥ
      fun j => ((x j).val : ℚ) / 2 ^ l) = cosetRep B l x := by
    simp only [dualL, getD_cols, cosetRep, gptQ, Int.cast_natCast]
    rfl
  simp only [decode, target] at hκ
  rw [funext fun x => (hκ x).unique (.step_bind (.step_bind ((dist_closest _).map_step _)))]
  refine le_trans ?_ (cvpSuccess_le_succProb hB (closestLaw c G 𝒪 (seedLaw n q p) ∘ roundDown (mesh q N)) _)
  rw [← basis] at continuous
  linarith [tv_seedLaw (n := n) (q := q) (p := p)]

theorem total_decode {bd D} (x : Coset B.length l) :
    (decode c G B D N p l x).total (askAns bd) (Sum.elim 0 1) ≤ (1 : ℕ) := by
  refine (total_bind_le (t := closest c G N p _) (x := 1) (y := 0) ?_ fun _ _ => le_rfl).trans_eq (by simp)
  refine (total_bind_le (x := (0 : ℕ)) (y := 1) ?_ fun _ _ => ?_).trans_eq (by simp)
  · refine (total_subst_le (S := coinSig) (ans := ⊤) (p := 0) (fun _ _ _ _ => trivial) fun k _ => ?_).trans total_zero
    exact total_ask_le (S := Ask _ _) (.inl k)
  · exact (total_bind_le (t := query _) (y := 0) (total_ask_le _) fun _ _ => le_rfl).trans_eq (by simp)

variable {Γ : Ctx} {n m q N p l : Γ.ι → ℕ} {c α2 : Γ.ι → ℚ} {G : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod (q i))}
  {B D : ∀ i, List (QVec (m i))}

derive_poly unary digits secretBd
derive_poly sample centered mesh roundDown

theorem polyU_lgR (hm : PolyU Γ m) (hq : Poly Γ q) (hN : Poly Γ N) (hα : Poly Γ α2) (hD : Poly Γ D)
    (indep : ∀ i, Indep (D i)) : PolyU Γ fun i => lgR (D i) (q i) (N i) (α2 i) := by
  have longest := poly_gsMaxSq hD indep
  poly [lgR, modulusSq]

theorem fast_decode (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hN : Poly Γ N) (hc : Poly Γ c) (hG : Poly Γ G)
    (hB : Poly Γ B) (hD : Poly Γ D) (hp : PolyU Γ p) (hl : PolyU Γ l) {x : ∀ i, Coset (B i).length (l i)}
    (hx : Poly Γ x) :
    Fast Γ (fun i _ => secretBd (n i) (q i)) fun i => decode (c i) (G i) (B i) (D i) (N i) (p i) (l i) (x i) :=
  .of_brisk (by poly [decode, closest]) ⟨by poly, .pi (.fin hn.weaken) (.zmod hq.weaken)⟩

end QL.SSTX09
