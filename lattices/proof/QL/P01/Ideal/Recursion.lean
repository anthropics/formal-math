/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Sum
import Mathlib.Data.Int.Star
import QL.Lattice.Geometry.Transference
import QL.Algo.Lattice.Rat.Frame
public import QL.Algo.Lattice.Routines
import QL.Num.Logs.Basic
import QL.NumberField.Ideal.Iso
import QL.Lattice.Reduce.Reduced
public import PaperDefs.Common.Lattices

/-! # Algorithm 30.3: its output and the number of executions (Proposition 30.4), and the bounds (30.2) -/

public section

namespace QL.NumberFields

open Matrix Alg Module FractionalIdeal
open scoped ENNReal

variable {K : Type} [Field K] [NumberField K] {C₂ : ℕ}

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-! ## The numbers `max_c α_c` and `ν` -/

private theorem le_foldl_max (l : List ℚ) (b : ℚ) : b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons y l ih =>
    obtain ⟨start_le, mem_le⟩ := ih (max b y)
    exact ⟨le_of_max_le_left start_le, List.forall_mem_cons.2 ⟨le_of_max_le_right start_le, mem_le⟩⟩

private theorem le_maxOf {ι : Type} [Enumeration ι] (α : ι → ℚ) (a) : α a ≤ maxOf α := (le_foldl_max _ 0).2 _ (by simp)

theorem maxOf_le {ι : Type} [Enumeration ι] {α : ι → ℚ} {x : ℝ} (hx : 0 ≤ x) (hα : ∀ a, α a ≤ x) : maxOf α ≤ x := by
  refine List.foldlRecOn (motive := fun y : ℚ => (y : ℝ) ≤ x) _ max (by simpa) fun y hy z hz => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
  simpa using ⟨hy, hα a⟩

variable {𝔳 : Conjugation K → FractionalIdealOf K}

private theorem rpow_le_nuMax (c) : (absNorm (𝔳 c) : ℝ) ^ (-1 / n : ℝ) ≤ nuMax 𝔳 :=
  le_ciSup (f := fun c => (absNorm (𝔳 c) : ℝ) ^ (-1 / n : ℝ)) (Set.finite_range _).bddAbove c

@[sign] theorem nuMax_nonneg (𝔳 : Conjugation K → FractionalIdealOf K) : 0 ≤ nuMax 𝔳 :=
  Real.iSup_nonneg fun c => Real.rpow_nonneg (mod_cast absNorm_nonneg (𝔳 c)) _

/-- `‖x‖² ≥ n ν⁻²` for `x ∈ 𝔳_c ∖ 0`. -/
private theorem div_le_cnorm_sq {c x} (hc : 𝔳 c ≠ 0) (hx : x ∈ 𝔳 c) (x_ne : x ≠ 0) :
    n / nuMax 𝔳 ^ 2 ≤ canonicalNorm x ^ 2 := by
  obtain ⟨norm_le, absNorm_le⟩ := (idealNorm hc).2 x hx x_ne
  have norm_pos : (0 : ℝ) < absNorm (𝔳 c) := absNorm_pos hc
  calc n / nuMax 𝔳 ^ 2 ≤ n * (absNorm (𝔳 c) : ℝ) ^ (2 / n : ℝ) := by
        logs [rpow_le_nuMax (𝔳 := 𝔳) c, finrank_pos (R := ℚ) (M := K)]
    _ ≤ canonicalNorm x ^ 2 := absNorm_le.trans norm_le

/-- `ν = Nm(I)^(-2/n)` for the ideals `I c(I)`, as `Nm(I c(I)) = Nm(I)²`. -/
private theorem nuMax_twists [GaloisOverReal K] (I : FractionalIdealOf K) :
    nuMax (twists I) = (absNorm I : ℝ) ^ (-2 / n : ℝ) := by
  have : Nonempty (Conjugation K) := ⟨conjAt (Classical.arbitrary _)⟩
  simp only [nuMax, twists, map_mul, absNorm_mapIdeal, ciSup_const, Rat.cast_mul]
  rw [← sq, ← Real.rpow_natCast_mul (mod_cast absNorm_nonneg I)]
  congr 1
  push_cast; ring

private theorem nuMax_twists_le [GaloisOverReal K] (𝔳 : Conjugation K → FractionalIdealOf K) (c) :
    nuMax (twists (𝔳 c)) ≤ nuMax 𝔳 ^ 2 := by
  have norm_nonneg : (0 : ℝ) ≤ absNorm (𝔳 c) := mod_cast absNorm_nonneg (𝔳 c)
  rw [nuMax_twists, show (-2 / n : ℝ) = -1 / n * (2 : ℕ) by push_cast; ring, Real.rpow_mul_natCast norm_nonneg]
  gcongr
  exact rpow_le_nuMax c

/-! ## The case `j = 0` -/

section Matrices

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℚ} (hH : H.PosDef)
include hH

open Euclid in
/-- Proof of 30.4(a), `j = 0`, the first two inequalities of the display: `⟨wᵢ, wᵢ⟩ ≤ 2^(m-1) λ_m(Λ*)² ≤ 2^(m-1)
m²/λ₁(Λ)²`, by [LLL82, (1.12)] and Banaszczyk's transference theorem; `l` is a lower bound for `λ₁(Λ)`. -/
private theorem quad_lll_le {l : ℝ} (l_pos : 0 < l) (hl : ∀ z : Fin m → ℤ, z ≠ 0 → l ^ 2 ≤ (quad H (ratV z) : ℚ)) (i) :
    ((quad H⁻¹ (ratV (lllRat H⁻¹ i)) : ℚ) : ℝ) ≤ 2 ^ (m - 1) * (m ^ 2 / l ^ 2) := by
  have gram := isGram_vecsOf hH
  have basis := gram.isBasis
  set Λ := spannedLattice (vecsOf H)
  have ne : Λ ≠ ⊥ := basis.isLat.one_le_rk_iff.1 (i.pos.trans_eq basis.latticeRank_eq.symm)
  have le_min : l ≤ successiveMinimum Λ 1 := (le_lam_one_iff basis.isLat ne).2 fun x mem x_ne => by
    obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 mem
    refine le_of_sq_le_sq ((hl z fun e => x_ne (by simp [e])).trans_eq ?_) (norm_nonneg _)
    rw [← pt_intCast, gram.norm_pt_sq]
  have transference : successiveMinimum (dual Λ) m ≤ m / successiveMinimum Λ 1 := by
    rw [le_div_iff₀' (l_pos.trans_le le_min)]
    simpa only [basis.latticeRank_eq] using Euclid.transference basis.isLat ne
  obtain ⟨reduced, red, -⟩ := gram.dual.lll
  rw [basis.dual.spannedLattice_eq] at reduced
  calc ((quad H⁻¹ (ratV (lllRat H⁻¹ i)) : ℚ) : ℝ) = ‖comb (lllRat H⁻¹) (dualFamily (vecsOf H)) i‖ ^ 2 := by
        rw [comb, ← pt_intCast, gram.dual.norm_pt_sq]
    _ ≤ 2 ^ (m - 1) * successiveMinimum (dual Λ) m ^ 2 := red.norm_sq_le_lam reduced i.2 le_rfl
    _ ≤ 2 ^ (m - 1) * (m / successiveMinimum Λ 1) ^ 2 := by gcongr
    _ ≤ 2 ^ (m - 1) * (m / l) ^ 2 := by gcongr
    _ = 2 ^ (m - 1) * (m ^ 2 / l ^ 2) := by rw [div_pow]

/-- Cauchy-Schwarz. -/
private theorem quad_transpose_mul_le (W : Matrix (Fin m) (Fin m) ℚ) (x) :
    quad (Wᵀ * W) x ≤ (∑ i, quad H⁻¹ (W i)) * quad H x := by
  rw [quad_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (sq _).ge.trans (dotProduct_sq_le hH (W i) x)

end Matrices

section Reduced

/-- The LLL-reduced basis `(w_i)` of `Λ^*` that item 1 computes, given by the integers `⟨w_i, e_j⟩_c`. -/
@[expose] noncomputable def reduced [Based K] [Enumeration (Conjugation K)] {m : ℕ} (ω : Conjugation K → K)
    (e : Fin m → K) :
    Matrix (Fin m) (Fin m) ℤ := lllRat (innGram ω e)⁻¹

variable [Based K] [Enumeration (Conjugation K)] [GaloisOverReal K] {m : ℕ} {c : Conjugation K} {e : Fin m → K}
  (hb : c.IsBasis e)
include hb

private theorem isForm_reduced : Matrix.PosDef ((reduced (omega K) e)ᵀ * reduced (omega K) e) :=
  have unimodular : IsUnit (reduced (omega K) e).det := (lllRat_spec (isOmega_omega.posDef_innGram hb.indep).inv).1
  .conjTranspose_mul_self _ (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 unimodular))

/-- `b_c(x, x) ≤ α_c ⟨x, x⟩_c ≤ α b_ω(x, x)`. -/
private theorem reduced_le {α : ℚ} (α_nonneg : 0 ≤ α)
    (hα : ∑ i, quad (innGram (omega K) e)⁻¹ (ratV (reduced (omega K) e i)) ≤ α) :
    (α • gram (omega K) e - ratM ((reduced (omega K) e)ᵀ * reduced (omega K) e)).PosSemidef := by
  have gram_pos : (gram (omega K) e).PosDef :=
    posDef_gram isOmega_omega.inV (fun _ => isOmega_omega.traceForm_pos) hb.indep
  have inn_pos : (innGram (omega K) e).PosDef := isOmega_omega.posDef_innGram hb.indep
  have ratio_le : (m / n : ℚ) ≤ 1 := div_le_one_of_le₀ (mod_cast hb.le) (by positivity)
  rw [ratM, Matrix.map_mul, posSemidef_iff_quad]
  refine ⟨(gram_pos.isSymm.smul _).sub (isSymm_transpose_mul_self (ratM (reduced (omega K) e))),
    fun x => ?_⟩
  rw [map_sub, Pi.sub_apply, sub_nonneg, map_smul]
  calc quad ((ratM (reduced (omega K) e))ᵀ * ratM (reduced (omega K) e)) x
      ≤ (∑ i, quad (innGram (omega K) e)⁻¹ (ratV (reduced (omega K) e i))) * quad (innGram (omega K) e) x :=
        quad_transpose_mul_le inn_pos ..
    _ ≤ α * quad (innGram (omega K) e) x := mul_le_mul_of_nonneg_right hα (inn_pos.quad_nonneg x)
    _ ≤ α * quad (gram (omega K) e) x := by
        rw [innGram, map_smul, Pi.smul_apply, smul_eq_mul]
        gcongr
        exact mul_le_of_le_one_left (gram_pos.quad_nonneg x) ratio_le

variable (hc : 𝔳 c ≠ 0) (mem : ∀ i, e i ∈ 𝔳 c)
include hc mem

/-- `⟨x, x⟩_c ≥ (7/8) m ν⁻²` on `Λ_c ∖ 0`. -/
private theorem le_quad_innGram (z : Fin m → ℤ) (hz : z ≠ 0) :
    7 / 8 * m / nuMax 𝔳 ^ 2 ≤ (quad (innGram (omega K) e) (ratV z) : ℚ) := by
  set x := ∑ i, ratV z i • e i with hx
  have x_ne : x ≠ 0 := fun x_eq => hz <| funext fun i => by
    simpa [ratV] using Fintype.linearIndependent_iff.1 hb.indep _ x_eq i
  have x_mem : x ∈ 𝔳 c := (grp (𝔳 c)).sum_mem fun i _ => by
    rw [castVec_apply, eq_intCast, Int.cast_smul_eq_zsmul]
    exact (grp (𝔳 c)).smul_mem _ (mem i)
  calc 7 / 8 * m / nuMax 𝔳 ^ 2 = m / n * (7 / 8 * (n / nuMax 𝔳 ^ 2)) := by field_simp
    _ ≤ m / n * (7 / 8 * canonicalNorm x ^ 2) := by gcongr; exact div_le_cnorm_sq hc x_mem x_ne
    _ ≤ m / n * traceForm (omega K) x x := by gcongr; exact (isOmega_omega.traceForm_bounds x).1
    _ = (quad (innGram (omega K) e) (ratV z) : ℚ) := by
        rw [innGram, map_smul, Pi.smul_apply, smul_eq_mul, quad_gram, ← hx]
        push_cast; rfl

/-- The display `⟨wᵢ, wᵢ⟩_c ≤ (8/7) 2^(m-1) m ν²`, and `α_c ≤ 2^n n² ν²`. -/
private theorem sum_reduced_le :
    ((∑ i, quad (innGram (omega K) e)⁻¹ (ratV (reduced (omega K) e i)) : ℚ) : ℝ) ≤ 2 ^ n * n ^ 2 * nuMax 𝔳 ^ 2 := by
  have hν : 0 < nuMax 𝔳 := (Real.rpow_pos_of_pos (absNorm_pos hc) _).trans_le (rpow_le_nuMax c)
  have rank_le : m ≤ n := hb.le
  have root_sq : √(7 / 8 * m / nuMax 𝔳 ^ 2) ^ 2 = 7 / 8 * m / nuMax 𝔳 ^ 2 := Real.sq_sqrt (by positivity)
  have display (i) : ((quad (innGram (omega K) e)⁻¹ (ratV (reduced (omega K) e i)) : ℚ) : ℝ) ≤
      8 / 7 * 2 ^ (m - 1) * m * nuMax 𝔳 ^ 2 := by
    refine (quad_lll_le (isOmega_omega.posDef_innGram hb.indep) (by positivity)
      (fun z hz => root_sq.trans_le (le_quad_innGram hb hc mem z hz)) i).trans_eq ?_
    rw [root_sq]
    field_simp
  rw [Rat.cast_sum]
  calc _ ≤ ∑ _ : Fin m, 8 / 7 * 2 ^ (m - 1) * m * nuMax 𝔳 ^ 2 := Finset.sum_le_sum fun i _ => display i
    _ = 8 / 7 * 2 ^ (m - 1) * m ^ 2 * nuMax 𝔳 ^ 2 := by simp; ring
    _ ≤ 2 ^ m * m ^ 2 * nuMax 𝔳 ^ 2 := by gcongr; logs [hb.pos]
    _ ≤ 2 ^ n * n ^ 2 * nuMax 𝔳 ^ 2 := by gcongr; exact one_le_two

end Reduced

section Queries

section
variable (𝔳) [Based K] [Enumeration (Conjugation K)]

/-- The lattice `Λ_c`, the form `b_c` and the number `α_c` for `j = 0`. -/
noncomputable abbrev baseData (c : Conjugation K) : Piece K × ℚ :=
  (⟨_, cutBasis 𝔳 c, (reduced (omega K) (cutBasis 𝔳 c))ᵀ * reduced (omega K) (cutBasis 𝔳 c), 0⟩,
    ∑ i, quad (innGram (omega K) (cutBasis 𝔳 c))⁻¹ (ratV (reduced (omega K) (cutBasis 𝔳 c) i)))

/-- The same for `j ≥ 1`, from the output `r` of the recursive call. -/
noncomputable abbrev stepData (c : Conjugation K) (r : Scaled K) : Piece K × ℚ :=
  (⟨_, cutBasis 𝔳 c, intGram r.2 (cutBasis 𝔳 c), 0⟩, 4 / 3 * r.1)

/-- The input of the algorithm of Lemma 30.2, from the results of item 1. -/
abbrev queryOf (x : Conjugation K → Piece K × ℚ) : PosQuery K := ⟨fun c => (x c).1, maxOf fun c => (x c).2⟩

/-- The input for `j = 0`. -/
@[expose] noncomputable def baseQuery : PosQuery K := queryOf (baseData 𝔳)

/-- The input for `j ≥ 1`, from the outputs `r c` of the recursive calls. -/
@[expose] noncomputable def stepQuery (r : Conjugation K → Scaled K) : PosQuery K := queryOf fun c => stepData 𝔳 c (r c)

/-- A bound for the rounds of each run of the LLL algorithm in the recursion tree of the call `(j, 𝔳)`. -/
@[expose] noncomputable def leafRounds : ℕ → (Conjugation K → FractionalIdealOf K) → ℕ
  | 0, 𝔳 => Finset.univ.sup fun c => lllRounds (innGram (omega K) (cutBasis 𝔳 c))⁻¹
  | j + 1, 𝔳 => Finset.univ.sup fun c => leafRounds j (twists (𝔳 c))

end

variable [Based K] (h𝔳 : ∀ c, 𝔳 c ≠ 0)
include h𝔳

theorem isBasis_cutBasis (c : Conjugation K) : c.IsBasis (cutBasis 𝔳 c) := c.isBasis_cut (h𝔳 c)

theorem span_cutBasis (c) : Submodule.span ℤ (Set.range (cutBasis 𝔳 c)) = c.cut (𝔳 c) :=
  (isBasis_zBasis (c.isLattice_cut (h𝔳 c)).fg).spannedLattice_eq

private theorem cutBasis_mem (c i) : cutBasis 𝔳 c i ∈ 𝔳 c := ((isBasis_zBasis (c.isLattice_cut (h𝔳 c)).fg).mem i).1

variable [GaloisOverReal K] [Enumeration (Conjugation K)]

theorem posDef_dualGram (c) : (innGram (omega K) (cutBasis 𝔳 c))⁻¹.PosDef :=
  (isOmega_omega.posDef_innGram (isBasis_cutBasis h𝔳 c).indep).inv

/-- The proof of Proposition 30.4(a), the case `j = 0`: the input of item 2. -/
theorem valid_baseQuery : (baseQuery 𝔳).Valid where
  basis := isBasis_cutBasis h𝔳
  form c := (isForm_reduced (isBasis_cutBasis h𝔳 c)).map_intCast
  le c := reduced_le (isBasis_cutBasis h𝔳 c) (le_foldl_max _ 0).1 (le_maxOf _ c)

/-- The proof of Proposition 30.4(a), the case `j = 0`: `α ≤ 2^n n² ν²`. -/
theorem baseQuery_α_le : ((baseQuery 𝔳).α : ℝ) ≤ 2 ^ n * n ^ 2 * nuMax 𝔳 ^ 2 :=
  maxOf_le (by positivity) fun c => sum_reduced_le (isBasis_cutBasis h𝔳 c) (h𝔳 c) (cutBasis_mem h𝔳 c)

end Queries

/-! ## The case `j ≥ 1` -/

variable [Based K] [Enumeration (Conjugation K)] {j : ℕ}

namespace FormOut

variable {r : Scaled K} (o : FormOut C₂ (omega K) 𝔳 j r)
include o

theorem pos : 0 < r.1 := o.pow.elim fun i e => e ▸ zpow_pos two_pos i

theorem inV : InV (embV r.2) := inV_embV.2 fun c => (o.mem c).1

/-- `b_θ` is positive definite. -/
theorem traceForm_pos [GaloisOverReal K] {x : K} (hx : x ≠ 0) : 0 < traceForm r.2 x x :=
  (mul_pos (mul_pos (by norm_num) o.pos) (isOmega_omega.traceForm_pos hx)).trans_le (o.twoSided x).1

/-- On an independent family on which `b_θ` is integral, its Gram matrix is a form below `α b_ω` for `α ≥ (4/3) T`. -/
theorem intGram [GaloisOverReal K] {m : ℕ} {e : Fin m → K} (indep : LinearIndependent ℚ e)
    (integral : ∀ i i', ∃ z : ℤ, traceForm r.2 (e i) (e i') = z) {α : ℚ} (hα : 4 / 3 * r.1 ≤ α) :
    Matrix.PosDef (intGram r.2 e) ∧ (α • gram (omega K) e - ratM (intGram r.2 e)).PosSemidef := by
  refine ⟨posDef_map_intCast_iff.1
    ((ratM_intGram integral).symm.subst (posDef_gram o.inV (fun _ => o.traceForm_pos) indep)), ?_⟩
  rw [ratM_intGram integral, ← one_smul ℚ (gram r.2 e)]
  exact (posSemidef_gram_sub o.inV isOmega_omega.inV e).2 fun x _ => (one_mul _).trans_le
    ((o.twoSided x).2.trans (mul_le_mul_of_nonneg_right hα (isOmega_omega.traceForm_nonneg x)))

end FormOut

theorem abides_itemTwo {ans} {ok : PosQuery K → Prop} {x} (h : ok (queryOf x)) :
    (itemTwo x).Abides ans ok (ans (queryOf x)) :=
  .step_bind (.ask h fun _ => .step)

theorem abides_baseItem [GaloisOverReal K] {ans ok} (h𝔳 : ∀ c, 𝔳 c ≠ 0) (c : Conjugation K) :
    (baseItem (omega K) 𝔳 c).Abides ans ok (· = baseData 𝔳 c) :=
  .step_bind (.step_bind (.bind (sure_lllText (posDef_dualGram h𝔳 c)).abides fun _ basis =>
    basis ▸ .step_bind (.step_bind (.pure rfl))))

omit [Enumeration (Conjugation K)] in
theorem abides_stepItem {ans ok} {c : Conjugation K} (call : ok (.inr (twists (𝔳 c)))) :
    (stepItem j 𝔳 c).Abides ans ok fun y => ∃ r, ans (.inr (twists (𝔳 c))) r ∧ y = stepData 𝔳 c r :=
  .step_bind (.ask call fun r answer => .step_bind (.step_bind (.pure ⟨r, answer, rfl⟩)))

/-- The execution and the outputs for `j = 0`. -/
theorem abides_formAlg_zero [GaloisOverReal K] {ans} {ok : PosQuery K → Prop} (h𝔳 : ∀ c, 𝔳 c ≠ 0)
    (last : ok (baseQuery 𝔳)) : (formAlg (omega K) 0 𝔳).Abides ans ok (ans (baseQuery 𝔳)) :=
  .step_bind ((Abides.tab (abides_baseItem h𝔳)).bind fun _ items => funext items ▸ abides_itemTwo last)

/-- For `j + 1`: the recursive calls, then item 2 on an input made from their outputs. -/
theorem abides_formAlg_succ {ans} {ok : PosQuery K → Prop} {P : Conjugation K → Scaled K → Prop} {Q : Scaled K → Prop}
    (calls : ∀ c, (formAlg (omega K) j (twists (𝔳 c))).Abides ans ok (P c))
    (last : ∀ r, (∀ c, P c (r c)) → ok (stepQuery 𝔳 r) ∧ ∀ r', ans (stepQuery 𝔳 r) r' → Q r') :
    (formAlg (omega K) (j + 1) 𝔳).Abides ans ok Q := by
  refine .answer (ans' := fun q => (formAlg (omega K) j q).Out ans)
    (ok' := fun q => (formAlg (omega K) j q).Asks ans ok) ?_ fun _ => .of_asks
  refine .step_bind ((Abides.tab fun c => abides_stepItem (calls c).asks).bind fun x items => ?_)
  choose r answer item using items
  obtain rfl : x = _ := funext item
  have right c := (calls c).sure _ (answer c)
  exact .inl ((abides_itemTwo (last r right).1).imp (last r right).2)

/-- Proof of 30.4(b): the recursion tree has `k^i` nodes at depth `i ≤ j`, and each executes the algorithm of Lemma 30.2
once. -/
private theorem spends_formAlg [GaloisOverReal K] (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K)
    (h𝔳 : ∀ c, 𝔳 c ≠ 0) {ρ : ℕ} (rounds : leafRounds j 𝔳 ≤ ρ) (L : Laws (posSig K)) (T τ : ℝ≥0∞) :
    (formAlg (omega K) j 𝔳).Spends ⊤ ⊤ L (fun _ => T) τ
      ((∑ i ∈ Finset.range (j + 1), k ^ i : ℕ) * (T + ((ρ + 2) * k + 1) * τ)) ⊤ := by
  have last {L} (x : Conjugation K → Piece K × ℚ) : (itemTwo x).Spends ⊤ ⊤ L (fun _ => T) τ T ⊤ :=
    .step_bind (.finish (.call trivial) fun _ _ => .step trivial)
  have count : (Fintype.card (Conjugation K) : ℝ≥0∞) ≤ k := Nat.cast_le.2 conjCount_eq.ge
  induction j generalizing 𝔳 with
  | zero =>
    have item c : (baseItem (omega K) 𝔳 c).Spends ⊤ ⊤ L (fun _ => T) τ (ρ * τ) ⊤ := by
      have lll := (meets_lllText (ans := ⊤) (ok := ⊤) (posDef_dualGram h𝔳 c)).wp_le (L := L) (p := fun _ => T)
        (fun _ _ => le_rfl) τ
      have few : lllRounds (innGram (omega K) (cutBasis 𝔳 c))⁻¹ ≤ ρ :=
        (Finset.le_sup (f := fun c => lllRounds (innGram (omega K) (cutBasis 𝔳 c))⁻¹) (Finset.mem_univ c)).trans rounds
      grw [Nat.cast_zero, zero_mul, zero_add, few] at lll
      exact .step_bind (.step_bind (.finish (.of_cost lll) fun _ _ => .step_bind (.step_bind (.pure trivial))))
    refine .step_bind (((Spends.tab item count).bind fun x _ => last x).le ?_)
    calc _ ≤ k * (ρ * τ + τ) + τ + T + k * τ := le_self_add
      _ = _ := by simp; ring
  | succ j ih =>
    set node := T + ((ρ + 2) * k + 1) * τ with hnode
    set below := ∑ i ∈ Finset.range (j + 1), k ^ i with hbelow
    have nodes : ∑ i ∈ Finset.range (j + 1 + 1), k ^ i = 1 + k * below := by
      simp only [hbelow, Finset.sum_range_succ' _ (j + 1), Finset.mul_sum, pow_succ', pow_zero, add_comm 1]
    refine .answer (S' := formSig K j) (ans' := ⊤) (ok' := fun 𝔴 => (∀ c, 𝔴 c ≠ 0) ∧ leafRounds j 𝔴 ≤ ρ)
      (T := fun _ => below * node) (.step_bind (((Spends.tab (P := ⊤) (r := below * node + τ) (fun c => ?_) count).bind
        fun x _ => .inl (last x)).le ?_)) fun 𝔴 h => ih 𝔴 h.1 h.2
    · exact .step_bind (.finish (.call (S := posSig K ⊞ formSig K j) (q := .inr _) ⟨twists_ne_zero (h𝔳 c),
        (Finset.le_sup (f := fun c => leafRounds j (twists (𝔳 c))) (Finset.mem_univ c)).trans rounds⟩)
        fun _ _ => .step_bind (.step_bind (.pure trivial)))
    calc _ ≤ k * (below * node + τ + τ) + τ + T + ρ * k * τ := le_self_add
      _ = (1 + k * below : ℕ) * node := by push_cast [hnode]; ring
      _ = _ := by rw [nodes]

/-- Proposition 30.4(b): the number of executions, whatever they return. One costs `T`, a round of a loop `τ`, and a run
of the LLL algorithm has at most `ρ` rounds (`pbd_leafRounds`). -/
theorem formAlg_wp_le [GaloisOverReal K] (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) (h𝔳 : ∀ c, 𝔳 c ≠ 0) {ρ : ℕ}
    (rounds : leafRounds j 𝔳 ≤ ρ) (L : Laws (posSig K)) (T τ : ℝ≥0∞) :
    (formAlg (omega K) j 𝔳).wp (L.fn fun _ => T) τ 0 ≤ (j + 1) * k ^ j * (T + ((ρ + 2) * k + 1) * τ) := by
  have nodes : ∑ i ∈ Finset.range (j + 1), k ^ i ≤ (j + 1) * k ^ j := by
    simpa using Finset.sum_le_card_nsmul (Finset.range (j + 1)) (k ^ ·) (k ^ j) fun i hi =>
      Nat.pow_le_pow_right one_le_conjCount (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  exact (spends_formAlg j 𝔳 h𝔳 rounds L T τ).cost.trans (mul_le_mul_left (mod_cast nodes) _)

variable [GaloisOverReal K]

/-- The proof of Proposition 30.4(a), the case `j ≥ 1`: the input of item 2. -/
theorem valid_stepQuery (h𝔳 : ∀ c, 𝔳 c ≠ 0) {r : Conjugation K → Scaled K}
    (o : ∀ c, FormOut C₂ (omega K) (twists (𝔳 c)) j (r c)) :
    (stepQuery 𝔳 r).Valid :=
  have piece c := (o c).intGram (isBasis_cutBasis h𝔳 c).indep
    (fun i i' => trace_form (o c).mem _ (cutBasis_mem h𝔳 c i) _ (cutBasis_mem h𝔳 c i'))
    (le_maxOf (fun c => 4 / 3 * (r c).1) c)
  ⟨isBasis_cutBasis h𝔳, fun c => (piece c).1.map_intCast, fun c => (piece c).2⟩

/-! ## The output -/

variable (hC : 1 ≤ C₂)
include hC

/-- `T² < A_K α / 2 ≤ A_K^(2 - 2γ) (2^n n²)^(2γ) ν²` for `γ = 2^(-j-1)`. -/
private theorem formOut_of_correct {q : PosQuery K} {r} (lat : ∀ c, q.lat c = c.cut (𝔳 c)) (hr : q.Correct C₂ r)
    (hα : (q.α : ℝ) ≤ 2 * ((bigA K C₂ : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) * (2 ^ n * n ^ 2 : ℝ) ^ ((1 / 2 : ℝ) ^ j) *
      nuMax 𝔳 ^ 2)) : FormOut C₂ (omega K) 𝔳 j r := by
  have hA : (1 : ℝ) ≤ bigA K C₂ := mod_cast (bigA_bounds hC).one_le
  have lt : 2 * (r.1 : ℝ) ^ 2 < bigA K C₂ * q.α := mod_cast hr.lt
  set γ := (1 / 2 : ℝ) ^ (j + 1) with hγ
  have double : (1 / 2 : ℝ) ^ j = 2 * γ := by rw [hγ]; ring
  rw [double] at hα
  have sq_lt : (r.1 : ℝ) ^ 2 < ((bigA K C₂ : ℝ) ^ (1 - γ) * (2 ^ n * n ^ 2 : ℝ) ^ γ * nuMax 𝔳) ^ 2 :=
    calc (r.1 : ℝ) ^ 2 < 1 / 2 * bigA K C₂ * q.α := by linarith
      _ ≤ 1 / 2 * bigA K C₂ * (2 * ((bigA K C₂ : ℝ) ^ (1 - 2 * γ) * (2 ^ n * n ^ 2 : ℝ) ^ (2 * γ) * nuMax 𝔳 ^ 2)) := by
        gcongr
      _ = (bigA K C₂ : ℝ) ^ (2 - 2 * γ) * (2 ^ n * n ^ 2 : ℝ) ^ (2 * γ) * nuMax 𝔳 ^ 2 := by
        rw [show 2 - 2 * γ = 1 + (1 - 2 * γ) by ring, Real.rpow_add (by positivity), Real.rpow_one]
        ring
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
        ring_nf
  exact ⟨hr.pow, fun c => lat c ▸ hr.mem c, hr.twoSided, (lt_of_pow_lt_pow_left₀ 2 (by positivity) sq_lt).le⟩

variable (h𝔳 : ∀ c, 𝔳 c ≠ 0)
include h𝔳

private theorem abides_formAlg (j : ℕ) :
    (formAlg (omega K) j 𝔳).Abides (posAns C₂) PosQuery.Valid (FormOut C₂ (omega K) 𝔳 j) := by
  induction j generalizing 𝔳 with
  | zero =>
    refine (abides_formAlg_zero h𝔳 (valid_baseQuery h𝔳)).imp fun r hr =>
      formOut_of_correct hC (q := baseQuery 𝔳) (span_cutBasis h𝔳) hr ((baseQuery_α_le h𝔳).trans ?_)
    simpa using le_mul_of_one_le_left (by positivity) one_le_two
  | succ j ih =>
    refine abides_formAlg_succ (fun c => ih (twists_ne_zero (h𝔳 c))) fun r o =>
      ⟨valid_stepQuery h𝔳 o, fun r' correct => ?_⟩
    refine formOut_of_correct hC (q := stepQuery 𝔳 r) (span_cutBasis h𝔳) correct (maxOf_le (by positivity) fun c => ?_)
    have scale_pos : (0 : ℝ) < (r c).1 := mod_cast (o c).pos
    have scale_le : (r c).1 ≤ (bigA K C₂ : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
        (2 ^ n * n ^ 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (j + 1)) * nuMax 𝔳 ^ 2 :=
      (o c).le.trans (by gcongr; exact nuMax_twists_le 𝔳 c)
    push_cast
    linarith

omit h𝔳 [Based K] [Enumeration (Conjugation K)] in
/-- `(2^n n²)^γ ≤ 2` for `γ = 2^(-j₁)`, because `n + 2 lg n ≤ 2n + 2 ≤ 2^j₁`. -/
private theorem rpow_le_two : (2 ^ n * n ^ 2 : ℝ) ^ ((1 / 2 : ℝ) ^ jOne n) ≤ 2 := by
  have exponent : n + 2 * Real.logb 2 n ≤ 2 ^ jOne n :=
    calc n + 2 * Real.logb 2 n ≤ 2 * n + 2 := by
          logs [finrank_pos (R := ℚ) (M := K), Real.log_le_log_add (x := n) (by positivity) four_pos]
      _ ≤ 2 ^ jOne n := mod_cast (bigA_bounds hC).le_two_pow
  rw [one_div, inv_pow, Real.rpow_inv_le_iff_of_pos (by positivity) zero_le_two (by positivity)]
  calc (2 ^ n * n ^ 2 : ℝ) = 2 ^ (n + 2 * Real.logb 2 n) := by logs [finrank_pos (R := ℚ) (M := K)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two exponent

/-- Proposition 30.4 (a). -/
theorem formAlg_sure (j : ℕ) : (formAlg (omega K) j 𝔳).Sure (posAns C₂) fun r =>
    FormOut C₂ (omega K) 𝔳 j r ∧ (j = jOne n - 1 → r.1 ≤ 2 * bigA K C₂ * nuMax 𝔳) := by
  refine (abides_formAlg hC h𝔳 j).sure.mono fun r o => ⟨o, fun hj => ?_⟩
  have hA : (1 : ℝ) ≤ bigA K C₂ := mod_cast (bigA_bounds hC).one_le
  have last : j + 1 = jOne n := by rw [hj]; rfl
  calc (r.1 : ℝ) ≤ (bigA K C₂ : ℝ) ^ (1 - (1 / 2 : ℝ) ^ jOne n) * (2 ^ n * n ^ 2 : ℝ) ^ ((1 / 2 : ℝ) ^ jOne n) *
          nuMax 𝔳 := last ▸ o.le
    _ ≤ bigA K C₂ * 2 * nuMax 𝔳 := by
        gcongr
        · exact Real.rpow_le_self_of_one_le hA (sub_le_self _ (by positivity))
        · exact rpow_le_two hC
    _ = 2 * bigA K C₂ * nuMax 𝔳 := by ring

/-- The executions of the algorithm of Lemma 30.2 are on inputs that satisfy its hypotheses. -/
theorem formAlg_asks (j : ℕ) : (formAlg (omega K) j 𝔳).Asks (posAns C₂) PosQuery.Valid := (abides_formAlg hC h𝔳 j).asks

/-! ## The algorithm over the algorithms of Part 1 -/

theorem sure_positive (q : PosQuery K) (asked : (formAlg (omega K) j 𝔳).Asked (posAns C₂) q) :
    (tick.bind fun _ => q.positive C₂ (omega K)).Sure part1Ans (posAns C₂ q) :=
  fun r ⟨_, _, out⟩ => ((formAlg_asks hC h𝔳 j q asked).abides hC).sure r out

/-- Proposition 30.4(a) over the algorithms of Part 1; the calls are valid, on lattices of rank at most `n`. -/
theorem formBy_abides : (formBy C₂ (omega K) j 𝔳).Abides part1Ans (Part1.Ok n) fun r =>
    FormOut C₂ (omega K) 𝔳 j r ∧ (j = jOne n - 1 → r.1 ≤ 2 * bigA K C₂ * nuMax 𝔳) :=
  .subst ⟨formAlg_sure hC h𝔳 j, formAlg_asks hC h𝔳 j⟩ fun _ valid => .tick_bind ⟨(valid.abides hC).sure, valid.asks hC⟩

omit h𝔳
variable {𝔪 : FractionalIdealOf K} (h𝔪 : 𝔪 ≠ 0)
include h𝔪

omit hC h𝔪 in
/-- PAPER. (30.2), with `C = 2²⁰ C₂²`, from the bound of Proposition 30.4(a) for `𝔳_c = 𝔪 c(𝔪)`, as `Nm(𝔳_c) = Nm(𝔪)²`;
`a = 3T/2`. -/
theorem scale_le {K : Type} [Field K] [NumberField K] {C₂ : ℕ} {𝔪 : FractionalIdealOf K} [GaloisOverReal K]
    (hC : 1 ≤ C₂) {T : ℚ} (hT : T ≤ 2 * bigA K C₂ * nuMax (twists 𝔪)) :
    T ≤ 2 * bigA K C₂ * (absNorm 𝔪 : ℝ) ^ (-2 / finrank ℚ K : ℝ) ∧
      (3 / 2 * T : ℚ) ≤ 3 * bigA K C₂ * (absNorm 𝔪 : ℝ) ^ (-2 / finrank ℚ K : ℝ) ∧
      3 * bigA K C₂ * (absNorm 𝔪 : ℝ) ^ (-2 / finrank ℚ K : ℝ) ≤
        2 ^ 20 * C₂ ^ 2 * finrank ℚ K * conjugationTerm K * (absNorm 𝔪 : ℝ) ^ (-2 / finrank ℚ K : ℝ) := by
  have hN : (0 : ℝ) ≤ absNorm 𝔪 := mod_cast absNorm_nonneg 𝔪
  have hA : (0 : ℝ) ≤ bigA K C₂ := Nat.cast_nonneg _
  rw [nuMax_twists] at hT
  refine ⟨hT, by push_cast; linarith, ?_⟩
  gcongr ?_ * _
  linarith [(bigA_bounds (K := K) hC).le]

/-- What the proofs of 26.3, 30.5, 30.6 use of `(T, θ)`. -/
theorem scaled_sure : (scaled C₂ (omega K) 𝔪).Sure part1Ans fun r => FormOut C₂ (omega K) (twists 𝔪) (jOne n - 1) r ∧
    (∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∃ z : ℤ, traceForm r.2 x y = z) ∧ r.1 ≤ 2 * bigA K C₂ * nuMax (twists 𝔪) :=
  (formBy_abides hC (twists_ne_zero h𝔪)).sure.mono fun _ ⟨o, le⟩ => ⟨o, trace_form o.mem, le rfl⟩

theorem scaled_asks : (scaled C₂ (omega K) 𝔪).Asks part1Ans (Part1.Ok n) := (formBy_abides hC (twists_ne_zero h𝔪)).asks

omit hC h𝔪 [Based K] [Enumeration (Conjugation K)] in
/-- Proof of Theorem 26.3(a): `4 j₁ k^j₁ ≤ 16 n³ k^⌊lg n⌋`. -/
theorem count_le : 4 * jOne n * k ^ jOne n ≤ 16 * n ^ 3 * k ^ Nat.log 2 n := by
  have jOne_le : jOne n ≤ 4 * n := Nat.lt_two_pow_self.le.trans (bigA_bounds (K := K) le_rfl).two_pow_le
  calc 4 * jOne n * k ^ jOne n = 4 * jOne n * k ^ 2 * k ^ Nat.log 2 n := by rw [jOne]; ring
    _ ≤ 4 * (4 * n) * n ^ 2 * k ^ Nat.log 2 n := by gcongr; exact conjCount_le
    _ = 16 * n ^ 3 * k ^ Nat.log 2 n := by ring

end QL.NumberFields
