/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Recovery
public import QL.P01.Pair.Class
import QL.Lattice.Reduce.Gram.FullRank
import QL.LinAlg.Gram.Reversed
import QL.LinAlg.Positive.Factor
import QL.Algo.Lattice.Rat.Plane
import QL.Algo.Lattice.Rat.Space
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Canonical.Solve
public import QL.LinAlg.Gram.Vectors

/-! # Short bases, reduced representatives, encoding of classes (Lemma A.1 for a lattice; Section 34.1) -/

public section

namespace QL.Pair

open Matrix Real LinearMap.BilinForm

variable {ι : Type} {r : ℕ} {L M : Submodule ℤ (ι → ℚ)} {v e e' : Fin r → ι → ℚ} {c y y' : ι → ℚ}

/-! ## Size reduction in circuits -/

theorem reducingRows_gsMu (G : Matrix (Fin r) (Fin r) ℚ) : reducingRows (of (gsMu G)) = sizeRed G :=
  funext fun _ => value_sizeRedRow _

namespace Input

variable [Fintype ι] (D : Input ι r)

/-- The basis of `M^♯` that is dual to the given basis of `M`. -/
noncomputable abbrev dual : Fin r → ι → ℚ := D.S.bilin.dualFamily D.b'

/-- The matrices of size reduction that the circuit of Theorem 34.3 holds. -/
noncomputable abbrev reductions : Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ :=
  (D.coefficients D.dual (D.flags D.dual)).map reducingRows reducingRows

theorem reductions_eq : D.reductions =
    (sizeRed (rowsGram (gramOn D.S.bilin D.b) (D.flags D.dual).1),
      sizeRed (rowsGram (gramOn D.S.bilin D.dual) (D.flags D.dual).2)) :=
  Prod.ext (reducingRows_gsMu _) (reducingRows_gsMu _)

theorem bases_reductions : D.bases D.dual (D.flags D.dual) D.reductions = (D.e, D.e') := by
  rw [reductions_eq]
  rfl

end Input

/-! ## Coordinates in a basis -/

theorem latPoint_eq_vecMul (z : Fin r → ℤ) : latticePoint e z = ratV z ᵥ* of e := by
  ext j
  simp [latticePoint_apply, vecMul, dotProduct]

variable [Fintype ι] {S : Matrix ι ι ℚ}

theorem isBasis_rankBasis [Enumeration ι] [L.IsLattice ℚ] (hr : Fintype.card ι = r) : IsBasis (rankBasis r L) L ℚ := by
  obtain rfl := hr.symm.trans (Submodule.IsLattice.finrank_of_pi ℚ L).symm
  rw [rankBasis_eq]
  exact isBasis_zBasis Submodule.IsLattice.fg

theorem quad_gram (z : Fin r → ℤ) : quad (gramOn S.bilin e) (ratV z) = quad S (latticePoint e z) := by
  rw [latPoint_eq_vecMul]
  exact (bilin_vecMul (V := of e) ..).symm

private theorem gram_latPoint (B : Matrix (Fin r) (Fin r) ℤ) :
    gramOn S.bilin (fun i => latticePoint e (B i)) = rowsGram (gramOn S.bilin e) B :=
  gramOn_comb_int S.bilin e B

private theorem det_gram_latPoint (B : Matrix (Fin r) (Fin r) ℤ) :
    (gramOn S.bilin fun i => latticePoint e (B i)).det = (B.det ^ 2 : ℤ) * (gramOn S.bilin e).det := by
  rw [gram_latPoint, rowsGram_eq, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_right_comm, ← sq, Int.cast_pow, eq_intCast]

/-! ## Short bases -/

section
variable (S)

/-- What Lemma A.1 says of the basis `b` that it computes from the full-rank set `v`. -/
structure IsShortBasis (L : Submodule ℤ (ι → ℚ)) (v : Fin r → ι → ℚ) (RSq : ℝ) (b : Fin r → ι → ℚ) : Prop where
  basis : IsBasis b L ℚ
  reduced : IsSizeReduced (gramOn S.bilin b)
  gs_le : ∀ i, quad S (S.bilin.gramSchmidt b i) ≤ quad S (S.bilin.gramSchmidt v i)
  frame : IsFrame S L b RSq

end

namespace IsFrame

variable {RSq : ℝ} (hS : S.PosDef) (hv : IsFrame S L v RSq)
include hv

private theorem latPoint_coords (he : IsBasis e L ℚ) :
    (fun k => latticePoint e (of (fun k => intSolve e (v k)) k)) = v :=
  funext fun k => he.latticePoint_intSolve (hv.mem k)

include hS

theorem det_coords_ne (he : IsBasis e L ℚ) : (of fun k => intSolve e (v k)).det ≠ 0 := by
  intro zero
  refine (hS.isInner.posDef hv.indep).det_pos.ne' ?_
  rw [← hv.latPoint_coords he, det_gram_latPoint, zero]
  simp

/-- Lemma A.1 for `L`. -/
theorem shortFrom (he : IsBasis e L ℚ) : IsShortBasis S L v RSq (shortFrom S e v) := by
  have hG := hS.isInner.posDef he.indep
  have hV := hv.det_coords_ne hS he
  have basis : IsBasis (Pair.shortFrom S e v) L ℚ := he.comb (isUnit_det_basisOfFullRank _ hV)
  have gram_new : gramOn S.bilin (Pair.shortFrom S e v) = rowsGram (gramOn S.bilin e) (basisOfFullRank _ _) :=
    gram_latPoint _
  have gram_old : gramOn S.bilin v = rowsGram (gramOn S.bilin e) (of fun k => intSolve e (v k)) := by
    rw [← gram_latPoint, hv.latPoint_coords he]
  have gs_le (i) : quad S (S.bilin.gramSchmidt (Pair.shortFrom S e v) i) ≤ quad S (S.bilin.gramSchmidt v i) := by
    rw [quad_gs_eq hS.isSymm, quad_gs_eq hS.isSymm, gram_new, gram_old]
    exact gsSq_basisOfFullRank_le hG hV i
  have short (i) : (quad S (S.bilin.gramSchmidt (Pair.shortFrom S e v) i) : ℚ) ≤ RSq :=
    (Rat.cast_le.2 (gs_le i)).trans (hv.short i)
  exact ⟨basis, gram_new ▸ isSizeReduced_basisOfFullRank hG hV, gs_le, hv.card, basis.mem, basis.indep, short⟩

end IsFrame

/-! ## The basis of `M` that is dual to a basis of `M^♯` -/

section
variable (S)

/-- `b(y - c, ẽ'_i) ∈ (-1/2, 1/2]` for all `i`. -/
@[expose] def IsReducedAt (e' : Fin r → ι → ℚ) (c y : ι → ℚ) : Prop :=
  ∀ i, S.bilin (y - c) (S.bilin.gramSchmidt e' i) ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2)

/-- The representative of `y + M` reduced at `c`, for the basis `(e'_i)` of `M^♯`. -/
noncomputable abbrev reducedAt (e' : Fin r → ι → ℚ) (c y : ι → ℚ) : ι → ℚ := reducedBy S (planes S e') c y

/-- The reduced representative of a class. -/
@[expose] noncomputable def Cls.rep (e' : Fin r → ι → ℚ) (a : Cls L M) : ι → ℚ := reducedAt S e' 0 (Quotient.out a : L)

/-- The encoding of a class: the coordinates of its reduced representative with respect to `(e_i)`. -/
@[expose] noncomputable def Cls.code (e e' : Fin r → ι → ℚ) (a : Cls L M) : Fin r → ℤ := intSolve e (a.rep S e')

end

/-- PAPER. After Definition 34.1: `b(n_i, ẽ'_i) = 1` and `b(n_l, ẽ'_i) = 0` for `l > i`. -/
theorem pair_dualFam_gs (hS : S.PosDef) (ind : LinearIndependent ℚ e') {i l : Fin r} (le : i ≤ l) :
    S.bilin (S.bilin.dualFamily e' l) (S.bilin.gramSchmidt e' i) = if l = i then 1 else 0 := by
  have earlier : S.bilin (S.bilin.dualFamily e' l) (e' i - S.bilin.gramSchmidt e' i) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (S.bilin _))).2 ?_ (sub_gramSchmidt_mem e' i)
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, pair_dualFam hS ind, ite_eq_right (hj.trans_le le).ne']
  rw [map_sub, sub_eq_zero] at earlier
  rw [← earlier, pair_dualFam hS ind]

/-- The first nonzero coordinate of a vector of `M`. -/
theorem pair_latPoint_gs (hS : S.PosDef) (ind : LinearIndependent ℚ e') {z : Fin r → ℤ} {i : Fin r}
    (zero : ∀ l < i, z l = 0) : S.bilin (latticePoint (S.bilin.dualFamily e') z) (S.bilin.gramSchmidt e' i) = z i := by
  rw [latticePoint_apply, LinearMap.map_sum₂, Finset.sum_eq_single i (fun l _ ne => ?_) (by simp), map_zsmul,
    LinearMap.smul_apply, pair_dualFam_gs hS ind le_rfl]
  · simp
  · rcases ne.lt_or_gt with lt | gt
    · simp [zero l lt]
    · rw [map_zsmul, LinearMap.smul_apply, pair_dualFam_gs hS ind gt.le, ite_eq_right ne, smul_zero]

/-- PAPER. Section 34, first paragraph: for `χ ∈ M^♯` the sines depend only on the classes modulo `M`. -/
theorem sin_pair_eq (hS : S.IsSymm) {χ : ι → ℚ} (hχ : χ ∈ sharp S M) (hy : y - y' ∈ M) :
    sin (2 * π * (S.bilin y χ : ℚ)) = sin (2 * π * (S.bilin y' χ : ℚ)) := by
  obtain ⟨n, hn⟩ := mem_sharp.1 hχ _ hy
  have shift : S.bilin y χ = S.bilin y' χ + n := by rw [← hn, hS.bilin_comm χ, LinearMap.map_sub₂, add_sub_cancel]
  rw [shift, Rat.cast_add, Rat.cast_intCast, mul_add, mul_comm _ (n : ℝ), sin_add_int_mul_two_pi]

variable (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ)
include hS he'

omit hS [M.IsLattice ℚ] he' in
/-- PAPER. After Definition 34.1: the family `(n_l)` that is dual to `(e'_i)` is a basis of `M`. -/
theorem isBasis_dualFam (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ) :
    IsBasis (S.bilin.dualFamily e') M ℚ :=
  have : (sharp S M).IsLattice ℚ := isLattice_sharp hS
  sharp_sharp (L := M) hS ▸ isBasis_sharp_dualFam hS he'

/-! ## Reduced representatives -/

omit [M.IsLattice ℚ] hS he' in
theorem reducedBy_eq_foldl (p : Planes ι r) (c y : ι → ℚ) : reducedBy S p c y =
    (List.finRange r).foldl (fun y i => y - ⌈S.bilin (y - c) (p.1 i) - 1 / 2⌉ • p.2 i) y := by
  simp only [reducedBy, planeRounds, List.getLastD_eq_getLast?, List.getLast?_scanl, Option.getD_some]

theorem reducedAt_spec (c y : ι → ℚ) : reducedAt S e' c y - y ∈ M ∧ IsReducedAt S e' c (reducedAt S e' c y) := by
  let ReducedBelow (k : ℕ) (x : ι → ℚ) : Prop :=
    x - y ∈ M ∧ ∀ i : Fin r, i < k → S.bilin (x - c) (S.bilin.gramSchmidt e' i) ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2)
  suffices h : ReducedBelow r (reducedAt S e' c y) from h.imp_right fun reduced i => reduced i i.2
  rw [reducedAt, reducedBy_eq_foldl]
  refine List.foldl_finRange_induction ReducedBelow ⟨by simp, by simp⟩ fun k x ⟨mem, reduced⟩ => ⟨?_, fun i hi => ?_⟩
  all_goals dsimp only [planes]
  · rw [sub_right_comm]
    exact sub_mem mem (M.smul_mem _ ((isBasis_dualFam hS he').mem k))
  · have le : i ≤ k := Nat.le_of_lt_succ hi
    rw [sub_right_comm, LinearMap.map_sub₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
      pair_dualFam_gs hS he'.indep le]
    rcases le.lt_or_eq with lt | rfl
    · simpa only [ite_eq_right lt.ne', mul_zero, sub_zero] using reduced i lt
    · rw [ite_eq_left rfl, mul_one]
      generalize S.bilin (x - c) (S.bilin.gramSchmidt e' i) = t
      exact ⟨by linarith [Int.ceil_lt_add_one (t - 1 / 2)], by linarith [Int.le_ceil (t - 1 / 2)]⟩

theorem IsReducedAt.eq (h : IsReducedAt S e' c y') (hy : y' - y ∈ M) : reducedAt S e' c y = y' := by
  obtain ⟨mem, reduced⟩ := reducedAt_spec hS he' c y
  have diff_mem : reducedAt S e' c y - y' ∈ M := by simpa using sub_mem mem hy
  obtain ⟨z, hz⟩ := (isBasis_dualFam hS he').mem_iff.1 diff_mem
  have zero (i) : z i = 0 := by
    induction i using WellFoundedLT.induction with | ind i ih => ?_
    have coordinate : S.bilin (reducedAt S e' c y - c) (S.bilin.gramSchmidt e' i) -
        S.bilin (y' - c) (S.bilin.gramSchmidt e' i) = z i := by
      rw [← LinearMap.map_sub₂, sub_sub_sub_cancel_right, ← hz, pair_latPoint_gs hS he'.indep ih]
    have small : |(z i : ℚ)| < 1 := by
      obtain ⟨lower, upper⟩ := reduced i
      obtain ⟨lower', upper'⟩ := h i
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact Int.abs_lt_one_iff.1 (mod_cast small)
  rw [← sub_eq_zero, ← hz, show z = 0 from funext zero, map_zero]

omit hS [M.IsLattice ℚ] he' in
/-- PAPER. Definition 34.1: every class has exactly one representative that is reduced at `c`, and the rounds of the
nearest plane algorithm end with it. -/
theorem existsUnique_reduced (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ) (c y : ι → ℚ) :
    let Reduced (y' : ι → ℚ) :=
      y' - y ∈ M ∧ ∀ i, S.bilin (y' - c) (S.bilin.gramSchmidt e' i) ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2)
    (∃! y', Reduced y') ∧ Reduced (reducedBy S (planes S e') c y) :=
  ⟨⟨_, reducedAt_spec hS he' c y, fun _ ⟨mem, reduced⟩ => (IsReducedAt.eq hS he' reduced mem).symm⟩,
    reducedAt_spec hS he' c y⟩

/-- A vector is the combination of the `n_l` with the coefficients `b(u, e'_l)`. -/
private theorem eq_sum_dualFam (u : ι → ℚ) : u = ∑ l, S.bilin u (e' l) • S.bilin.dualFamily e' l :=
  have := isLattice_sharp (L := M) hS
  (sum_smul_dualFamily (hS.isInner.posDef he'.indep).isUnit_det (he'.span_eq_top.ge trivial)).symm

omit [M.IsLattice ℚ] in
/-- The Gram-Schmidt vectors of `n_r, …, n_1` are dual to those of `(e'_i)`. -/
private theorem gs_rev (k : Fin r) : S.bilin.gramSchmidt e' k.rev =
    (quad S (S.bilin.gramSchmidt (S.bilin.dualFamily e' ∘ Fin.rev) k))⁻¹ •
      S.bilin.gramSchmidt (S.bilin.dualFamily e' ∘ Fin.rev) k := by
  have ne := gsSq_gramOn_ne_zero hS.isInner.isAnisotropic he'.indep k.rev
  rw [gramSchmidt_dualFamily_rev hS.isInner.isAnisotropic he'.indep, quad_smul_vec, quad_gs_eq hS.isSymm, smul_smul,
    show _ * _ = (1 : ℚ) by field, one_smul]

omit hS [M.IsLattice ℚ] he' in
/-- PAPER. After Definition 34.1: the reduced representative is found by the nearest plane algorithm for the basis
`n_r, …, n_1` of `M`; the coordinates of `y - c` in this basis are the `b(y - c, e'_i)`. -/
theorem reducedBy_eq_nearestPlane (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ) (c y : ι → ℚ) :
    reducedBy S (planes S e') c y = y - ∑ k,
      nearestPlane (gramOn S.bilin (S.bilin.dualFamily e' ∘ Fin.rev))
        (fun k => S.bilin (y - c) (e' k.rev)) k • S.bilin.dualFamily e' k.rev := by
  set m := S.bilin.dualFamily e' ∘ Fin.rev with hm
  set t := fun k : Fin r => S.bilin (y - c) (e' k.rev)
  set v := nearestPlane (gramOn S.bilin m) t
  refine IsReducedAt.eq hS he' (fun i => ?_) (by
    simpa using sum_mem fun k _ => M.smul_mem (v k) ((isBasis_dualFam hS he').mem k.rev))
  obtain ⟨k, rfl⟩ := Fin.rev_surjective i
  have rest : y - ∑ j, v j • S.bilin.dualFamily e' j.rev - c = ∑ j, (t j - v j) • m j := by
    rw [sub_right_comm, eq_sum_dualFam hS he' (y - c), ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_sub_distrib]
    simp [t, m, sub_smul, Int.cast_smul_eq_zsmul]
  have coefficient (j) : S.bilin (m j) (S.bilin.gramSchmidt e' k.rev) =
      (if j = k then 1 else 0) + gsMu (gramOn S.bilin m) j k := by
    obtain lt | le := lt_or_ge k j
    · rw [gs_rev hS he', map_smul, smul_eq_mul, inv_mul_eq_div, ← bilin_self,
        apply_gramSchmidt_div hS.isSymm.bilin_comm m lt, ite_eq_right lt.ne', zero_add]
    · rw [gsMu_eq_zero _ le, add_zero, hm, Function.comp, pair_dualFam_gs hS he'.indep (Fin.rev_le_rev.2 le)]
      simp [Fin.rev_inj]
  convert nearestPlane_mem (gramOn S.bilin m) t k using 1
  rw [rest]
  simp [coefficient, gsCenter, add_mul, Finset.sum_add_distrib, mul_comm (t _ - _), v]

/-- A vector that is reduced at `c` is near `c`: `‖y - c‖² ≤ (1/4) ∑ ‖ẽ'_l‖⁻²`. -/
theorem IsReducedAt.quad_le (h : IsReducedAt S e' c y) :
    quad S (y - c) ≤ (∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹) / 4 := by
  have := isLattice_sharp (L := M) hS
  obtain ⟨φ, _, emb⟩ := RatLat.exists_emb (ι → ℚ) hS
  have mem : φ (y - c) ∈ Submodule.span ℝ (Set.range fun l => φ (e' l)) := by
    rw [Set.range_comp' φ, ← RatLat.rspan_span, emb.mem_rspan, he'.span_eq_top]
    trivial
  rw [← Rat.cast_le (K := ℝ), ← emb.norm_sq, Euclid.eq_sum_gramSchmidtVector mem, Euclid.norm_sq_sum_gramSchmidtVector,
    Finset.sum_div, Rat.cast_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← emb.rat.map_gramSchmidt, emb.inner, emb.norm_sq, hS.isSymm.bilin_comm]
  norm_cast
  calc _ = (quad S (S.bilin.gramSchmidt e' l))⁻¹ * S.bilin (y - c) (S.bilin.gramSchmidt e' l) ^ 2 := by grind
    _ ≤ (quad S (S.bilin.gramSchmidt e' l))⁻¹ * (1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (h l).1.le (h l).2) (inv_nonneg.2 (hS.quad_nonneg _))
    _ = _ := by ring

/-! ## The encoding of classes -/

variable (hM : M ≤ L)
include hM

theorem Cls.rep_mem (a : Cls L M) : a.rep S e' ∈ L := by
  simpa [Cls.rep] using add_mem (hM (reducedAt_spec hS he' 0 (Quotient.out a : L)).1) (Quotient.out a : L).2

theorem Cls.mk_rep (a : Cls L M) : quot L M ⟨a.rep S e', a.rep_mem hS he' hM⟩ = a :=
  ((Submodule.Quotient.eq (M.submoduleOf L)).2 (reducedAt_spec hS he' 0 _).1).trans (Quotient.out_eq a)

theorem Cls.rep_quot (y : L) : Cls.rep S e' (quot L M y) = reducedAt S e' 0 y := by
  have same_class : Cls.rep S e' (quot L M y) - y ∈ M :=
    (Submodule.Quotient.eq (M.submoduleOf L)).1 (Cls.mk_rep hS he' hM (quot L M y))
  exact ((reducedAt_spec hS he' 0 _).2.eq hS he' same_class).symm

/-- The encoding of Definition 34.1 determines the class. -/
theorem Cls.code_injective (he : IsBasis e L ℚ) : (Cls.code S e e' : Cls L M → Fin r → ℤ).Injective := by
  intro a b same_code
  have same_rep : a.rep S e' = b.rep S e' := by
    rw [← he.latticePoint_intSolve (a.rep_mem hS he' hM), ← he.latticePoint_intSolve (b.rep_mem hS he' hM)]
    exact congrArg _ same_code
  rw [← a.mk_rep hS he' hM, ← b.mk_rep hS he' hM]
  exact congrArg _ (Subtype.ext same_rep)

end QL.Pair
