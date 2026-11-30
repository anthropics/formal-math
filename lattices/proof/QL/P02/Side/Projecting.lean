/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.Cited.ALS21
import QL.Poly.Tactic.Reuse.Keep
public import QL.Algo.Problems.Det
import QL.Algo.Lattice.Basis.Babai
public import QL.Algo.Lattice.Basis.Proj
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Data.Size
import Mathlib.Algebra.Ring.BooleanRing
import QL.Lattice.Euclid.Section
import QL.Algo.Lattice.Rat.Sizes
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
public import QL.Algo.Lattice.Data.Basis
public import QL.Algo.Lattice.Qary
import QL.Text.Alg.Law.Weights
import QL.Lattice.Euclid.Flag.Complete
import QL.Lattice.Euclid.Minkowski
import QL.Lattice.Euclid.Sub.Projection
import QL.Lattice.Reduce.Reduced
public import QL.LinAlg.Euclid.Norm
import QL.Comb.List.Split
public import QLStatement.P02.Side.Hermite

/-! # Paper 2, Section 12.3: vectors are found, projected away, lifted and size-reduced -/

public section

namespace QL.HSVP

open InnerProductSpace (gramSchmidt)

/-! ## Independent short vectors from an oracle for Hermite-SVP -/

section

open Common Alg Matrix Euclid

/-- The projection of `L` along a sublattice `M` has rank `rk L - rk M` and contains as many independent vectors of norm
at most the last minimum `λ` of `L`; so its volume is at most `λ^(rk L - rk M)`. -/
private theorem nd_along_le_lam {d : ℕ} {L M : Submodule ℤ (EuclideanSpace ℝ (Fin d))} (h : IsDiscreteLattice L)
    (le : M ≤ L)
    (lt : latticeRank M < latticeRank L) :
    normalizedDet (quotientLattice M L) ≤ successiveMinimum L (latticeRank L) := by
  have rank := h.rk_along_add le
  have lattice : IsDiscreteLattice (quotientLattice M L) := along_satOf le ▸ (satOf L M).2.isLat_along h
  refine (nd_le_lam lattice (lattice.one_le_rk_iff.1 (by omega))).trans ?_
  rw [← rank]
  exact lam_along_le h (h.mono le).rk_eq_finrank_linearSpan.ge rank.le

variable {d n : ℕ}

theorem meets_reduceBy {S : Interface} {ans : AllowedAnswers S} {ok} {C : RatMatrix d n} {t : RatVector d} :
    Meets ans ok (reduceBy C t) 0 (n + 1) (· = t - babai C t) :=
  .step_bind (.step_bind (meets_planeText.bind (c' := 0) (e' := 0) fun _ e => .step (e ▸ rfl)))

/-- The basis of `Λ_i = π_i(Λ)`. -/
@[expose] noncomputable def projected (B Y : RatMatrix d n) (i : Fin n) : RatMatrix d (n - i) :=
  basisMat (n - i) (qlat (projAlong (qsub (headOf Y i i.2.le)) * B))

/-- The lift of `v` along the span of `C`, reduced by the nearest plane algorithm for the basis `C`. -/
private noncomputable def lifted {k : ℕ} (B : RatMatrix d n) (C : RatMatrix d k) (v : RatVector d) :
    RatVector d :=
  liftAlong B (qsub C) v - babai C (liftAlong B (qsub C) v)

private theorem meets_choose {ans : AllowedAnswers (hSig d)} {ok} {B Y : RatMatrix d n} {i : Fin n}
    (h : ok ⟨n - i, projected B Y i⟩) :
    Meets ans ok (choose B i Y) 1 (n + 1) fun Z => ∃ a, ans ⟨n - i, projected B Y i⟩ a ∧
      Z = Y.updateCol i (lifted B (headOf Y i i.2.le) (a.getD 0)) :=
  .step_bind (.step_bind (.ask (c := 0) h fun a answer => .step_bind ((meets_reduceBy.bind (c' := 0) (e' := 0)
    fun _ e => .step ⟨a, answer, e ▸ rfl⟩).le le_rfl (by omega))))

/-- The first `k` columns of `Y`. -/
noncomputable abbrev first (Y : RatMatrix d n) (k : ℕ) (h : k ≤ n) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  toSpace ((headOf Y k h).col j)

/-- The first `k` columns of `Y` are independent vectors of the lattice, size-reduced, with Gram-Schmidt vectors of
norm at most `r`; the others are zero. -/
structure Chosen (r : ℝ) (B Y : RatMatrix d n) (k : ℕ) : Prop where
  fits : k ≤ n
  mem : ∀ j, Y.col j ∈ qlat B
  basis : ∀ h, HasIndependentColumns (headOf Y k h)
  le : ∀ h j, ‖gramSchmidt ℝ (first Y k h) j‖ ≤ r
  red : ∀ h, SizeReduced (first Y k h)
  zero : ∀ j : Fin n, k ≤ j → Y.col j = 0

variable {B Y : RatMatrix d n} {R K : ℝ} {i : Fin n}

namespace Chosen

private theorem head_le {k} (h : Chosen R B Y k) (hk : k ≤ n) : latticeOf (headOf Y k hk) ≤ latticeOf B :=
  latP_le_iff.2 fun _ => mem_latP_iff_qlat.2 (h.mem _)

/-- `Λ_i` is a lattice of rank `n - i`. -/
theorem basis_proj (h : Chosen R B Y i) (hB : HasIndependentColumns B) :
    HasIndependentColumns (projected B Y i) ∧
      latticeOf (projected B Y i) = quotientLattice (latticeOf (headOf Y i i.2.le)) (latticeOf B) := by
  have rank := (isLat_latP B).rk_along_add (h.head_le i.2.le)
  rw [(h.basis _).rk_latP, hB.rk_latP] at rank
  rw [← lat_projAlong_mul (rspan_qsub _)] at rank ⊢
  exact basisMat_qlat (by omega)

/-- The volume of `Λ_i` is at most `λ_n(Λ)^(n-i)`. -/
theorem nd_proj_le_lam (h : Chosen R B Y i) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf (projected B Y i)) ≤ successiveMinimum (latticeOf B) n := by
  have bound := nd_along_le_lam (isLat_latP B) (h.head_le i.2.le) (by rw [(h.basis _).rk_latP, hB.rk_latP]; exact i.2)
  rwa [hB.rk_latP, ← (h.basis_proj hB).2] at bound

/-- Size-reduced vectors whose Gram-Schmidt vectors have norm at most `R` (first line of the proof of
[SD16, Lemma 4.1]). -/
theorem norm_col_sq_le {k : ℕ} (h : Chosen R B Y k) (j : Fin n) :
    ‖toSpace (Y.col j)‖ ^ 2 ≤ (n + 3) / 4 * R ^ 2 := by
  rcases lt_or_ge (j : ℕ) k with lt | ge; swap
  · simpa [h.zero j ge] using show 0 ≤ (n + 3) / 4 * R ^ 2 by positivity
  refine ((h.red h.fits).norm_sq_le_maxGramSchmidtNorm ⟨j, lt⟩).trans ?_
  gcongr
  exacts [h.fits, maxGramSchmidtNorm_le ((norm_nonneg _).trans (h.le h.fits ⟨j, lt⟩)) (h.le _)]

/-- Size-reduced vectors whose Gram-Schmidt vectors have norm at most `R` have norm at most `√n R`. -/
theorem norm_col_le {k : ℕ} (h : Chosen R B Y k) (hR : 0 ≤ R) (j : Fin n) : ‖toSpace (Y.col j)‖ ≤ √n * R := by
  have one_le : (1 : ℝ) ≤ n := mod_cast j.pos
  refine (abs_le_of_sq_le_sq' ((h.norm_col_sq_le j).trans ?_) (by positivity)).2
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  gcongr
  linarith

theorem isBasis (h : Chosen R B Y n) : HasIndependentColumns Y := h.basis le_rfl

private theorem col_update (y : RatVector d) (j : Fin n) :
    (Y.updateCol i y).col j = if j = i then y else Y.col j := by
  ext a
  simp only [col_apply, updateCol_apply]
  split <;> rfl

/-- `π_i(y_i) = v_i` -/
private theorem projAlong_lifted (h : Chosen R B Y i) (hB : HasIndependentColumns B) {v : RatVector d}
    (hv : toSpace v ∈ latticeOf (projected B Y i)) :
    projAlong (qsub (headOf Y i i.2.le)) *ᵥ lifted B (headOf Y i i.2.le) v = v := by
  rw [(h.basis_proj hB).2, ← lat_projAlong_mul (rspan_qsub _), mem_latP_iff_qlat] at hv
  rw [lifted, mulVec_sub, projAlong_liftAlong hv, babai, projAlong_eq_zero.2 (mulVec_mem_qsub _ _), sub_zero]

/-- The same in `ℝ^d`. -/
private theorem projAlong_first (h : Chosen R B Y i) (hB : HasIndependentColumns B) {v : RatVector d}
    (hv : toSpace v ∈ latticeOf (projected B Y i)) :
    Euclid.projAlong (Set.range (first Y i i.2.le)) (toSpace (lifted B (headOf Y i i.2.le) v)) = toSpace v := by
  conv_rhs => rw [← h.projAlong_lifted hB hv, pt_projAlong, rspan_qsub, span_latP]
  rfl

/-- The Gram-Schmidt vector of the new column is the answer. -/
private theorem step (h : Chosen R B Y i) (hB : HasIndependentColumns B) {v : RatVector d}
    (hv : toSpace v ∈ latticeOf (projected B Y i)) (h0 : v ≠ 0) (hR : ‖toSpace v‖ ≤ R) :
    Chosen R B (Y.updateCol i (lifted B (headOf Y i i.2.le) v)) (i + 1) := by
  have lifts := h.projAlong_lifted hB hv
  set y := lifted B (headOf Y i i.2.le) v
  have snoc (hk) : first (Y.updateCol i y) (i + 1) hk = Fin.snoc (first Y i i.2.le) (toSpace y) := by
    funext l
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact congrArg _ ((col_update ..).trans (ite_eq_left rfl))
    | cast l => rw [Fin.snoc_castSucc]; exact congrArg _ ((col_update ..).trans (ite_eq_right (Fin.ne_of_lt l.2)))
  refine ⟨i.2, fun j => ?_, fun hk => (isBasis_iff_real).2 ?_, fun hk j => ?_,
    fun hk => snoc hk ▸ (h.red _).snoc ((h.basis _).abs_inner_sub_babai_le _), fun j hj => ?_⟩
  · rw [col_update]
    split
    exacts [sub_mem (liftAlong_mem _ _ _) (mem_latP_iff_qlat.1 (h.head_le _ (babai_mem _ _))), h.mem j]
  · change LinearIndependent ℝ (first _ _ hk)
    rw [snoc, linearIndependent_finSnoc]
    refine ⟨(h.basis _).linearIndependent, fun mem => h0 ?_⟩
    rwa [← lifts, projAlong_eq_zero, ← pt_mem_span_latP_iff_qsub, span_latP]
  · rw [snoc]
    induction j using Fin.lastCases with
    | last => rwa [gramSchmidtVector_snoc_last, h.projAlong_first hB hv]
    | cast j => exact (congrArg norm (gramSchmidtVector_snoc_castSucc ..)).trans_le (h.le _ j)
  · rw [col_update, ite_eq_right (Fin.ne_of_gt (show (i : ℕ) < j by omega))]; exact h.zero j (by omega)

theorem start (R : ℝ) (B : RatMatrix d n) : Chosen R B 0 0 :=
  ⟨n.zero_le, fun _ => zero_mem _, fun _ => linearIndependent_empty_type, fun _ => nofun, fun _ => nofun,
    fun _ _ => rfl⟩

end Chosen

/-- The Gram-Schmidt vectors of the first `k` columns are as short as answers of a `K`-HSVP oracle for the `Λ_j`. -/
private def Answered (K : ℝ) (B Y : RatMatrix d n) (k : ℕ) : Prop :=
  let b j := toSpace (Y.col j)
  ∀ j : Fin n, j < k →
    ‖gramSchmidt ℝ b j‖ ≤ K * normalizedDet (quotientLattice (.span ℤ (b '' .Iio j)) (latticeOf B))

private theorem Answered.step (h : Answered K B Y i) (chosen : Chosen R B Y i) (hB : HasIndependentColumns B)
    {v : RatVector d} (hv : toSpace v ∈ latticeOf (projected B Y i))
    (short : ‖toSpace v‖ ≤ K * normalizedDet (latticeOf (projected B Y i))) :
    Answered K B (Y.updateCol i (lifted B (headOf Y i i.2.le) v)) (i + 1) := by
  intro j hj
  have lifts := chosen.projAlong_first hB hv
  set y := lifted B (headOf Y i i.2.le) v
  have kept {l : Fin n} (lt : l < i) : (Y.updateCol i y).col l = Y.col l :=
    (Chosen.col_update ..).trans (ite_eq_right lt.ne)
  have before : (fun l => toSpace ((Y.updateCol i y).col l)) '' .Iio j =
      (fun l => toSpace (Y.col l)) '' .Iio j :=
    Set.image_congr fun l lt => congrArg _ (kept (lt.trans_le (Nat.le_of_lt_succ hj)))
  rw [before]
  obtain lt | rfl := (show j ≤ i from Nat.le_of_lt_succ hj).lt_or_eq
  · rw [gramSchmidtVector_congr (congrArg _ before) (by simp [kept lt])]
    exact h j lt
  have head : (fun l => toSpace (Y.col l)) '' .Iio j = Set.range (first Y j j.2.le) := by
    rw [← show Set.range (Fin.castLE j.2.le) = .Iio j from Fin.range_castLE _, ← Set.range_comp]
    rfl
  have answer : gramSchmidt ℝ (fun l => toSpace ((Y.updateCol j y).col l)) j = toSpace v := by
    rw [gramSchmidtVector_eq_projAlong, before, head, Chosen.col_update, ite_eq_left rfl, lifts]
  rw [answer, head]
  exact short.trans_eq (congrArg (K * normalizedDet ·) (chosen.basis_proj hB).2)

theorem meets_extract : Meets ⊤ ⊤ (extract B) n (n * (n + 2) + 1) ⊤ :=
  (Meets.forEach (l := List.finRange n) (f := choose B) (fun _ _ => True) trivial fun _ _ _ _ _ _ =>
    (meets_choose (ans := ⊤) (ok := ⊤) trivial).imp fun _ _ => trivial).le (by simp) (by simp)

variable {m : ℕ} {x : ℝ} (hB : HasIndependentColumns B) (hm : n ≤ m) (hK : 0 ≤ K)
  (hx : ∀ Y (i : Fin n), Chosen (K * x) B Y i → Euclid.normalizedDet (latticeOf (projected B Y i)) ≤ x)
include hB hm

theorem Chosen.inst (h : Chosen R B Y i) : (Hsvp d m K).IsInstance ⟨n - i, projected B Y i⟩ :=
  ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, (h.basis_proj hB).1⟩

include hK hx

/-- With a `K`-HSVP oracle in ranks up to `m ≥ n`, if all projections have normalized determinant at most `x`. -/
private theorem abides_choose (h : Chosen (K * x) B Y i) :
    (choose B i Y).Abides (Hsvp d m K).ans (Hsvp d m K).IsInstance fun Z =>
      Chosen (K * x) B Z (i + 1) ∧ (Answered K B Y i → Answered K B Z (i + 1)) := by
  have round := meets_choose (ans := (Hsvp d m K).ans) (h.inst (K := K) hB hm)
  refine ⟨round.sure.mono ?_, round.asks⟩
  rintro _ ⟨a, answer, rfl⟩
  obtain ⟨v, rfl, mem, ne, le⟩ := answer (h.inst hB hm)
  exact ⟨h.step hB mem ne (le.trans (mul_le_mul_of_nonneg_left (hx Y i h) hK)), (·.step h hB mem le)⟩

private theorem abides_round (u : List (Fin n)) (i v) (Y : RatMatrix d n) (e : List.finRange n = u ++ i :: v)
    (h : Chosen (K * x) B Y u.length) :
    (choose B i Y).Abides (Hsvp d m K).ans (Hsvp d m K).IsInstance fun Z =>
      Chosen (K * x) B Z (u ++ [i]).length ∧ (Answered K B Y u.length → Answered K B Z (u ++ [i]).length) := by
  simpa [List.finRange_eq_append_cons e] using abides_choose hB hm hK hx (List.finRange_eq_append_cons e ▸ h)

private theorem abides_rounds : (extract B).Abides (Hsvp d m K).ans (Hsvp d m K).IsInstance fun Y =>
    Chosen (K * x) B Y n ∧ Answered K B Y n := by
  simpa [extract] using Abides.forEach (fun u Y => Chosen (K * x) B Y u.length ∧ Answered K B Y u.length)
    ⟨.start .., nofun⟩ fun u i v Y e h => (abides_round hB hm hK hx u i v Y e h.1).imp fun _ => .imp_right (· h.2)

theorem abides_extract : (extract B).Abides (Hsvp d m K).ans (Hsvp d m K).IsInstance (Chosen (K * x) B · n) :=
  (abides_rounds hB hm hK hx).imp fun _ => And.left

end

/-! ## Bit lengths and running time -/

section

open Common Alg Matrix

variable {Γ : Ctx} {d n m g g' : Γ.ι → ℕ} {K x : Γ.ι → ℝ} {B : ∀ i, RatMatrix (d i) (n i)}

theorem brisk_reduceBy {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, RatVector (d i)} (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) (ht : Poly Γ t) :
    Brisk Γ ans fun i => reduceBy (B i) (t i) := by
  have := (PolyEnum.of_isBasis hB h).un
  unfold reduceBy
  keep gram : Poly Γ fun i => colGram (B i) := by poly
  keep target : Poly Γ fun i => (colGram (B i))⁻¹ *ᵥ ((B i)ᵀ *ᵥ t i) := by poly
  exact .bind (feas_planeText gram (fun i => gsSq_ne_zero (isBasis_iff_posDef.1 (h i))) target) (.step _ (by poly))

theorem short_hsvp (hg : PBd Γ g) (le : ∀ i, K i ≤ 2 ^ g i) :
    Short Γ (fun i => (Hsvp (d i) (m i) (K i)).IsInstance) fun i => (Hsvp (d i) (m i) (K i)).ans :=
  .of_le ((PBd.const 2).add (pbd_solBd hg.weaken .var)) fun p _ o => by
    obtain ⟨v, rfl, hv⟩ := o p.2.2
    exact Nat.add_le_add_left (Search.Fits.all (fun _ _ => fits_HSVP (le _)) _ v p.2.2 hv) 2

/-- The vectors `y_i` have polynomial size. -/
theorem small_chosen (hn : PolyU Γ n) (hB : Poly Γ B) (hg : PBd Γ g) (pos : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ 2 ^ g i) :
    Small Γ (fun i => RatMatrix (d i) (n i)) fun i Y => ∃ k, Chosen (x i) (B i) Y k := by
  have := hB.enum_of_matrix
  have := Small.pi (.fin hn) (small_latP hB.leafCount (hn.bd.add hg))
  refine (Small.image this (f := fun i (v : Fin (n i) → RatVector (d i)) => (of v)ᵀ) (by poly)).mono ?_
  rintro i Y ⟨k, h⟩
  refine ⟨Y.col, fun j => ⟨mem_latP_iff_qlat.2 (h.mem j), (h.norm_col_le (pos i) j).trans ?_⟩, rfl⟩
  have root_le : √(n i) ≤ 2 ^ n i := Real.sqrt_le_iff.2 ⟨by positivity, mod_cast
    Nat.lt_two_pow_self.le.trans (Nat.le_self_pow two_ne_zero _)⟩
  rw [pow_add]
  exact mul_le_mul root_le (le i) (pos i) (by positivity)

private theorem poly_lift {P : ∀ i, RatMatrix (d i) (n i)} {v : ∀ i, RatVector (d i)} (hn : PolyU Γ n)
    (hB : Poly Γ B) (hP : Poly Γ P) (hv : Poly Γ v) : Poly Γ fun i => B i *ᵥ ratV (intSolve (P i).col (v i)) := by
  have := (Poly.cols (.fin hn) hP).intSolve hv
  poly

/-- The lift `y` is size-reduced and put into its column. -/
private theorem brisk_place {ans : ∀ i, AllowedAnswers (hSig (d i))} {k : Γ.ι → ℕ} {C : ∀ i, RatMatrix (d i) (k i)}
    {j : ∀ i, Fin (n i)} {y : ∀ i, Fin (d i) → ℚ} (hB : Poly Γ B) (hC : Poly Γ C)
    (basis : ∀ i, HasIndependentColumns (C i)) (hj : Poly Γ j) (hy : Poly Γ y) :
    Brisk Γ ans fun i => reduceBy (C i) (y i) >>= fun y => Alg.step [123, 6] ((B i).updateCol (j i) y) := by
  have := hB.enum_of_matrix
  exact .bind (brisk_reduceBy hC basis hy) (.step _ (by poly))

theorem brisk_choose {Y : ∀ i, RatMatrix (d i) (n i)} {j : ∀ i, Fin (n i)} (hn : PolyU Γ n) (hB : Poly Γ B)
    (hY : Poly Γ Y) (hj : Poly Γ j) (hg : PBd Γ g) (le : ∀ i, K i ≤ 2 ^ g i)
    (basis : ∀ i, HasIndependentColumns (headOf (Y i) (j i) (j i).2.le))
    (inst : ∀ i, (Hsvp (d i) (m i) (K i)).IsInstance ⟨n i - j i, projected (B i) (Y i) (j i)⟩) :
    Brisk Γ (fun i => (Hsvp (d i) (m i) (K i)).ans) fun i => choose (B i) (j i) (Y i) := by
  have := hB.enum_of_matrix
  have head : Poly Γ fun i => headOf (Y i) (j i) (j i).2.le := by poly
  have rank : Poly Γ fun i => n i - j i := by poly
  refine .step_let (by poly) (.step_let (by poly) (.bind ((short_hsvp hg le).weaken.weaken.ask
    (rank.weaken.weaken.sigma_mk .var) fun p => p.2.2 ▸ p.1.2.2 ▸ inst p.1.1) (.step_let ?_
      (brisk_place hY.weaken⁺ head.weaken⁺ (fun p => basis p.1.1.1.1) hj.weaken⁺ .var))))
  exact poly_lift hn.weaken⁺ hB.weaken⁺ Poly.var.weaken.weaken (by poly)

theorem brisk_extract (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) (hm : ∀ i, n i ≤ m i) (hg : PBd Γ g)
    (hg' : PBd Γ g') (hK : ∀ i, 0 ≤ K i ∧ K i ≤ 2 ^ g i) (pos : ∀ i, 0 ≤ x i ∧ x i ≤ 2 ^ g' i)
    (hx : ∀ i Y (j : Fin (n i)), Chosen (K i * x i) (B i) Y j →
      Euclid.normalizedDet (latticeOf (projected (B i) Y j)) ≤ x i) :
    Brisk Γ (fun i => (Hsvp (d i) (m i) (K i)).ans) fun i => extract (B i) := by
  have hn := (PolyEnum.of_isBasis hB h).un
  refine .forEach (fun i u Y => Chosen (K i * x i) (B i) Y u.length) (fun _ => .start ..)
    (fun i u j v Y e hY => (abides_round (h i) (hm i) (hK i).1 (hx i) u j v Y e hY).sure.mono fun _ => And.left) ?_
    (PolyEnum.fin hn) (by poly) ?_
  · refine (small_chosen hn hB (hg.add hg') (fun i => mul_nonneg (hK i).1 (pos i).1) fun i => ?_).mono
      fun _ _ ⟨_, _, _, h⟩ => ⟨_, h⟩
    rw [pow_add]
    exact mul_le_mul (hK i).2 (pos i).2 (pos i).1 (by positivity)
  have chosen (p : (Γ.ext (fun i => Fin (n i) × RatMatrix (d i) (n i)) fun i p => ∃ u v, List.finRange (n i) = u ++
      p.1 :: v ∧ Chosen (K i * x i) (B i) p.2 u.length).ι) : Chosen _ (B p.1) p.2.1.2 p.2.1.1 :=
    have ⟨_, _, e, h⟩ := p.2.2; List.finRange_eq_append_cons e ▸ h
  exact brisk_choose hn.weaken hB.weaken Poly.var.snd Poly.var.fst hg.weaken (fun p => (hK p.1).2)
    (fun p => (chosen p).basis _) fun p => (chosen p).inst (h _) (hm _)

end

end QL.HSVP
