/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Store
public import QL.P01.Pair.Prepare.Recover
import QL.P01.Pair.Prepare.Estimates
import QL.Quantum.Stages.Rules.Forms
import QL.Num.Logs.Basic
import QL.Poly.Tactic.Enc.Derive

/-! # The scheme of the preparation for the data of Theorem 34.3; the functions `F` and `F'` on strings -/

public section

namespace QL.Pair

open Crypto Matrix QL.Ket Real

variable {ι : Type} [Fintype ι] {r ν d w : ℕ}

variable {D : Input ι r} {RM : ℝ} {aSq R₁Sq : ℚ}

namespace Input.Data

variable (h : D.Data RM d ν aSq R₁Sq)
include h

/-- `a² Q² ≤ ν`, by (Samples). -/
private theorem mul_ratio_sq_le : aSq * ratio r d ^ 2 ≤ ν := by
  have le_exp : π * aSq / 32 ≤ exp (π * aSq / 32) := by linarith [add_one_le_exp (π * aSq / 32)]
  rw [ratio_sq]
  logs [h.number, h.nine_le, h.a_pos]

/-- Proof of Theorem 34.3, Steps 2 and 3: `ν ≥ 4 r d`, and `d` and `a²` are at most `ν`. -/
theorem le_number : 4 * r * d ≤ ν ∧ d ≤ ν ∧ aSq ≤ ν :=
  ⟨h.four_mul_le_number, by logs [h.four_mul_le_number, h.one_le], by logs [h.mul_ratio_sq_le, h.a_pos]⟩

/-- `s_*² ≤ ν R₁²` -/
theorem radius_sq_le : radius r d (aSq * R₁Sq) ^ 2 ≤ ν * R₁Sq :=
  calc radius r d (aSq * R₁Sq) ^ 2 = (aSq * ratio r d ^ 2 * R₁Sq : ℝ) := by
        rw [radius_eq h.sSq_pos.le, mul_pow, sq_sqrt (mod_cast h.sSq_pos.le), Rat.cast_mul, mul_right_comm]
    _ ≤ ν * R₁Sq := mul_le_mul_of_nonneg_right h.mul_ratio_sq_le (mod_cast h.R₁_pos.le)

end Input.Data

/-! ## Coordinates -/

namespace Input.Ok

variable {R₁Sq RMSq : ℝ} (h : D.Ok R₁Sq RMSq)
include h

omit h in
/-- PAPER. Definition 34.1: the circuits read the coordinates of a vector of `L` with respect to `(e_i)` off the matrix
that they hold. -/
theorem coords_held (h : D.Ok R₁Sq RMSq) {y : ι → ℚ} (hy : y ∈ D.L) : D.held.coords y = intSolve D.e y :=
  funext fun i => congrArg Rat.num (congrFun (h.isBasis_e.coordMap_mulVec h.posDef hy) i)

/-- The rounds end with the reduced representative, whose coordinates are the encoding. -/
theorem coords_planeRounds (y : D.L) :
    D.held.coords ((planeRounds D.S D.held.planes 0 y).getLastD 0) = Cls.code D.S D.e D.e' (quot D.L D.M y) := by
  have := h.latM
  have last : (planeRounds D.S D.held.planes 0 y).getLastD 0 = Cls.rep D.S D.e' (quot D.L D.M y) :=
    (Cls.rep_quot h.posDef h.isBasis_e' h.le_L y).symm
  rw [last, h.coords_held (Cls.rep_mem h.posDef h.isBasis_e' h.le_L _), Cls.code]

omit h in
/-- PAPER. Definition 34.1: a vector of integers is an encoding if and only if the vector with these coordinates is
reduced. -/
theorem encodes_iff (h : D.Ok R₁Sq RMSq) {s : Str r ν} : Encodes D.S D.held s ↔ ∀ i l,
    -(1 / 2) < D.S.bilin (latticePoint D.e (s.1 i)) (D.S.bilin.gramSchmidt D.e' l) ∧
      D.S.bilin (latticePoint D.e (s.1 i)) (D.S.bilin.gramSchmidt D.e' l) ≤ 1 / 2 := by
  have := h.latM
  refine forall_congr' fun i => ⟨fun same => ?_, fun reduced => ?_⟩
  · obtain ⟨mem, reduced⟩ := reducedAt_spec h.posDef h.isBasis_e' 0 (latticePoint D.e (s.1 i))
    have inside := (Submodule.sub_mem_iff_left _ (h.isBasis_e.mem_iff.2 ⟨s.1 i, rfl⟩)).1 (h.le_L mem)
    rw [← h.isBasis_e.latticePoint_intSolve inside, show intSolve D.e _ = s.1 i from same] at reduced
    simpa [IsReducedAt] using reduced
  · have fixed := IsReducedAt.eq h.posDef h.isBasis_e' (c := 0) (y := latticePoint D.e (s.1 i))
      (by simpa [IsReducedAt] using reduced) (by simp)
    exact (congrArg (intSolve D.e) fixed).trans (h.isBasis_e.intSolve_latticePoint _)

end Input.Ok

/-! ## The scheme of the preparation -/

/-- Definition 34.4: classes are encoded as in Definition 34.1; `F` is `Scheme.Ok.toStore`. -/
@[expose, reducible] noncomputable def Input.scheme [Sines] (D : Input ι r) (ν d : ℕ) (sSq : ℚ) : Scheme ι D.V r ν where
  S := D.S
  L := D.L
  Ω := D.Ω
  ψ := quot D.L D.M
  sSq := sSq
  sStar := radius r d sSq
  e := D.e
  base := D.e
  code := Cls.code D.S D.e D.e'
  recover := D.recover sSq

namespace Input.Data

variable (h : D.Data RM d ν aSq R₁Sq)
include h

theorem good [Sines] : (D.scheme ν d (aSq * R₁Sq)).Good where
  posDef := h.posDef
  lat := h.latL
  finite := h.isLevel.1.finite
  mem_e := h.isBasis_e.mem
  mem_base := h.isBasis_e.mem
  decode a y coords := by
    have := h.latM
    have rep_mem : a.rep D.S D.e' ∈ D.L := a.rep_mem h.posDef h.isBasis_e' h.le_L
    obtain rfl : y = ⟨_, rep_mem⟩ := Subtype.ext (coords.trans (h.isBasis_e.latticePoint_intSolve rep_mem))
    exact a.mk_rep h.posDef h.isBasis_e' h.le_L
  data := h.classData
  basis := h.isBasis_e
  four := h.isLevel.2
  distinct := by classical exact h.classData.injOn_label h.isLevel.2

open Classical in
/-- Proof of Theorem 34.3, Step 3: `ϖ_i ≥ s² e^(-π a² / 64)`. -/
theorem le_varpi (i : Fin r) : (aSq * R₁Sq : ℚ) * exp (-π * aSq / 64) ≤ D.varpi (aSq * R₁Sq) i :=
  mul_le_mul_of_nonneg_left (h.estimates.le_rho i) (mod_cast h.sSq_pos.le)

/-- Hence `ν ϖ_i ≥ s²`, as `ν ≥ e^(π a² / 64)` by (Samples). -/
theorem le_mul_varpi (k : Fin r) : ((aSq * R₁Sq : ℚ) : ℝ) ≤ ν * D.varpi (aSq * R₁Sq) k := by
  have samples : exp (π * aSq / 64) ≤ ν := by logs [h.number, h.nine_le, h.a_pos]
  logs [h.le_varpi k, h.sSq_pos]

/-- The number that step (ii) approximates is bounded in terms of `G'` and `s²`. -/
private theorem abs_mean_le (k : Fin r) (G : Matrix (Fin ν) (Fin ν) ℚ) (q : Fin ν → ℚ) (j : Fin ν) :
    |(ν * D.varpi (aSq * R₁Sq) k)⁻¹ * ∑ j', sin (2 * π * q j') * G j' j| ≤
      ((∑ j', ∑ j, |G j' j|) / (aSq * R₁Sq) : ℚ) := by
  have s_pos : (0 : ℝ) < (aSq * R₁Sq : ℚ) := mod_cast h.sSq_pos
  have term_le (j') : |sin (2 * π * q j') * G j' j| ≤ ∑ j, |(G j' j : ℝ)| :=
    calc |sin (2 * π * q j') * G j' j| ≤ 1 * |(G j' j : ℝ)| := by
          rw [abs_mul]
          gcongr
          exact abs_sin_le_one _
      _ ≤ ∑ j, |(G j' j : ℝ)| := by
        rw [one_mul]
        exact Finset.single_le_sum (f := fun j => |(G j' j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  calc |(ν * D.varpi (aSq * R₁Sq) k)⁻¹ * ∑ j', sin (2 * π * q j') * G j' j|
      = |∑ j', sin (2 * π * q j') * G j' j| / (ν * D.varpi (aSq * R₁Sq) k) := by
        rw [abs_mul, abs_inv, abs_of_pos (s_pos.trans_le (h.le_mul_varpi k)), inv_mul_eq_div]
    _ ≤ (∑ j', ∑ j, |(G j' j : ℝ)|) / (aSq * R₁Sq : ℚ) := by
      gcongr
      · exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j' _ => term_le j')
      · exact h.le_mul_varpi k
    _ = ((∑ j', ∑ j, |G j' j|) / (aSq * R₁Sq) : ℚ) := by push_cast; rfl

/-- The numbers `α_j` grow at most linearly with the vectors `y_j`. -/
theorem abs_step_le (k : Fin r) (G : Matrix (Fin ν) (Fin ν) ℚ) {y : Fin ν → ι → ℚ} {A : ℚ} (one_le : 1 ≤ A)
    (hA : ∀ j c, |y j c| ≤ A) (j : Fin ν) {x : ℚ} (near : |x - (ν * D.varpi (aSq * R₁Sq) k)⁻¹ *
      ∑ j', sin (2 * π * (D.S.bilin (y j') (D.S.bilin.gramSchmidt D.e' k) : ℚ)) * G j' j| ≤ 2⁻¹ ^ 3) :
    |(⌈x - D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' k) - 1 / 2⌉ : ℚ)| ≤
      ((∑ j', ∑ j, |G j' j|) / (aSq * R₁Sq) + ∑ k, ∑ c, |(D.S *ᵥ D.S.bilin.gramSchmidt D.e' k) c| + 2) * A := by
  set X := (∑ j', ∑ j, |G j' j|) / (aSq * R₁Sq)
  set W := ∑ k, ∑ c, |(D.S *ᵥ D.S.bilin.gramSchmidt D.e' k) c|
  set mean := (ν * D.varpi (aSq * R₁Sq) k)⁻¹ *
    ∑ j', sin (2 * π * (D.S.bilin (y j') (D.S.bilin.gramSchmidt D.e' k) : ℚ)) * G j' j
  have mean_le : |mean| ≤ X := h.abs_mean_le k G _ j
  have x_le : |x| ≤ X + 1 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    linarith [abs_sub_abs_le_abs_sub (x : ℝ) mean]
  calc |(⌈x - D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' k) - 1 / 2⌉ : ℚ)|
      ≤ |x - D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' k)| + 1 / 2 := abs_ceil_sub_half_le _
    _ ≤ |x| + |D.S.bilin (y j) (D.S.bilin.gramSchmidt D.e' k)| + 1 / 2 := by gcongr; exact abs_sub ..
    _ ≤ X + 1 + W * A + 1 := by
      gcongr
      · exact abs_pair_le_sum_mul (hA j) (zero_le_one.trans one_le) k
      · norm_num
    _ = (X + 2) * 1 + W * A := by ring
    _ ≤ (X + 2) * A + W * A := by gcongr
    _ = (X + W + 2) * A := by ring

/-! ## The functions on strings -/

variable [Sines]

omit [Sines] in
private theorem encode_coe (y : D.L) : encode D.S D.e D.held.planes y = Cls.code D.S D.e D.e' (quot D.L D.M y) :=
  have := h.latM
  congrArg (intSolve D.e) (Cls.rep_quot h.posDef h.isBasis_e' h.le_L y).symm

private theorem encode_lift (c : Fin r → ℤ) :
    encode D.S D.e D.held.planes (latticePoint D.e c) = Cls.code D.S D.e D.e' (quot D.L D.M (h.good.lift c)) :=
  h.encode_coe (h.good.lift c)

/-- The first entries of the strings that occur are encodings. -/
theorem encodes_string (l : Label D.V r ν) : Encodes D.S D.held ((D.scheme ν d (aSq * R₁Sq)).string l) :=
  fun i => (h.encode_lift _).trans (congrArg _ (h.good.ψ_lift (l.cls i)))

/-- The intermediate results in the computation of `F`. -/
theorem forwardRounds_eq (z : Fin ν → Fin r → ℤ) : forwardRounds D.S D.held (aSq * R₁Sq * (r + 2 * d) / 3) z =
    (h.good.parts z).map fun x => (x.1, fun k => planeRounds D.S D.held.planes 0 (x.2 k)) := by
  have := h.latL
  have nonneg : 0 ≤ aSq * R₁Sq * (r + 2 * d) / 3 := by have := h.sSq_pos; positivity
  have test := h.good.tuple_mem_iff h.isBasis_e (q := aSq * R₁Sq * (r + 2 * d) / 3) (by simp [radius]) (z := z)
  rw [max_eq_left nonneg] at test
  rw [forwardRounds, Scheme.Ok.parts]
  split_ifs with mem inside inside
  · let e (k : Fin r) : D.L := ⟨D.e k, h.isBasis_e.mem k⟩
    have vectors : (fun k => latticePoint D.e fun i => hnfTransform (of z)ᵀ i k) = vecs
      (comb e (hnfTransform (of z)ᵀ)) := by
      ext k c
      simp [e, vecs, comb, latticePoint_apply]
    have parts : split r (h.good.tuple z) = (comb e (hnfTransform (of z)ᵀ), hnf (of z)ᵀ) := by
      rw [← split_comb (e := e) h.isBasis_e (Sieve.spans_iff.2 mem.1)]
      exact congrArg _ (funext fun j => Subtype.ext (by simp [Scheme.Ok.lift, e, comb, latticePoint_apply]))
    rw [parts, ← vectors]
    rfl
  · exact (inside (test.2 mem)).elim
  · exact (mem (test.1 inside)).elim
  · rfl

theorem forward_eq (z : Fin ν → Fin r → ℤ) :
    forward D.S D.Ω D.held (aSq * R₁Sq * (r + 2 * d) / 3) z = Scheme.Ok.toStr (h.good.forward z) := by
  rw [forward, h.forwardRounds_eq, Scheme.Ok.parts]
  split_ifs with mem
  · have first (y : ι → ℚ) : (planeRounds D.S D.held.planes 0 y).headD 0 = y := by simp [planeRounds]
    rw [Scheme.Ok.forward, h.good.toStore_of_mem (Y := fun j => h.good.vec (z j)) mem]
    simp only [forwardFrom, Option.map_some, first]
    exact congrArg (fun c => some (c, _)) (funext fun k => h.coords_planeRounds _)
  · rw [Scheme.Ok.forward, h.good.toStore_of_notMem (Y := fun j => h.good.vec (z j)) mem]
    rfl

/-- The vectors `∑ 𝖼_i T_ij`, for the reduced representatives of the classes `𝖼_i`. -/
@[expose] noncomputable def sums (l : Label D.V r ν) : Fin ν → D.L :=
  comb (fun i => h.good.lift (Cls.code D.S D.e D.e' (l.cls i))) l.hnf

theorem quot_sums (l : Label D.V r ν) (j : Fin ν) : quot D.L D.M (h.sums l j) = comb l.cls l.hnf j := by
  have classes : l.cls = quot D.L D.M ∘ fun i => h.good.lift (Cls.code D.S D.e D.e' (l.cls i)) :=
    funext fun i => (h.good.ψ_lift _).symm
  exact congrFun ((map_comb (quot D.L D.M) _ l.hnf).symm.trans (congrArg (comb · l.hnf) classes.symm)) j

/-- The nearest plane algorithm ends with `y_j^0`. -/
theorem getLastD_sums (l : Label D.V r ν) (j : Fin ν) :
    (planeRounds D.S D.held.planes 0 (h.sums l j)).getLastD 0 = (comb l.cls l.hnf j).rep D.S D.e' :=
  have := h.latM
  h.quot_sums l j ▸ (Cls.rep_quot h.posDef h.isBasis_e' h.le_L _).symm

private theorem recoverRounds_string (l : Label D.V r ν) :
    recoverRounds D.S D.held (aSq * R₁Sq) ((D.scheme ν d (aSq * R₁Sq)).string l) =
      (fun j => planeRounds D.S D.held.planes 0 (h.sums l j), D.rounds (aSq * R₁Sq) l) := by
  have vectors (j) : ∑ i, l.hnf i j • latticePoint D.e (Cls.code D.S D.e D.e' (l.cls i)) = h.sums l j := by
    simp [sums, comb, Scheme.Ok.lift]
  simp only [recoverRounds, Scheme.string, vectors, h.getLastD_sums]
  rfl

/-- The intermediate results in the computation of `F'`. -/
theorem backward_fst (l : h.good.Store) : (backward D.S D.held (aSq * R₁Sq) (Scheme.Ok.toStr l)).1 =
    l.elim (fun _ => [], 0, []) fun l =>
      (fun j => planeRounds D.S D.held.planes 0 (h.sums l.1 j), D.rounds (aSq * R₁Sq) l.1) := by
  obtain _ | l := l
  · rfl
  rw [backward, Scheme.Ok.toStr, Option.map_some, Option.filter_some,
    ite_eq_left (decide_eq_true (h.encodes_string _))]
  exact h.recoverRounds_string _

theorem backward_toStr (l : h.good.Store) :
    (backward D.S D.held (aSq * R₁Sq) (Scheme.Ok.toStr l)).2 = h.good.backward l := by
  have last : ((backward D.S D.held (aSq * R₁Sq) (Scheme.Ok.toStr l)).1.2.2.getLastD 0).2 = Scheme.Ok.ofStore l := by
    rw [h.backward_fst]
    cases l <;> rfl
  have mem (j) : Scheme.Ok.ofStore l j ∈ D.L := by
    cases l
    exacts [zero_mem _, h.recover_mem _ _ j]
  funext j
  rw [Scheme.Ok.backward, ← h.coords_held (mem j), ← last, backward]

/-! ## `U_γ` on strings -/

variable {X : Matrix ι ι ℚ} {γ : D.V ≃ₗ[ℤ] D.V} (mem : X ∈ nn D.L D.L) (ind : Induces (quot D.L D.M) X γ)
include mem ind

/-- It extends the action on the basis states that occur. -/
private theorem along_move : (Staged.writes (fun l : h.good.Store => γ • l) id).Along Scheme.Ok.toStr Scheme.Ok.toStr
    (.writes (Pair.move D.S D.held X) id) := by
  have same : Pair.move (ν := ν) D.S D.held X = Scheme.Ok.moveBy
    (fun c => encode D.S D.e D.held.planes (latticePoint D.e c))
      fun c => D.held.coords ((planeRounds D.S D.held.planes 0 (X *ᵥ latticePoint D.e c)).getLastD 0) :=
    funext fun s => by cases s <;> simp only [Pair.move, moveFrom, imagesUnder, Option.map, Option.elim]
  rw [same]
  exact h.good.along_moveBy (γ := γ) (fun a => (h.encode_lift _).trans (congrArg _ (h.good.ψ_lift a)))
    (fun a => (h.coords_planeRounds ⟨_, mem _ (h.good.lift _).2⟩).trans
      (congrArg _ ((ind _ _ rfl).trans (congrArg γ (h.good.ψ_lift a)))))
    fun c => ⟨_, h.encode_lift c⟩

theorem move_toStr (l : h.good.Store) : Pair.move D.S D.held X (Scheme.Ok.toStr l) = Scheme.Ok.toStr (γ • l) := by
  classical
  simpa [funMatrix_apply, eq_comm] using (h.along_move mem ind).mat.eq (γ • l) l

theorem move_eq_toStr_iff {s : Option (Str r ν)} {l : h.good.Store} :
    Pair.move D.S D.held X s = Scheme.Ok.toStr l ↔ s = Scheme.Ok.toStr (γ⁻¹ • l) := by
  classical
  by_cases inside : s ∈ Set.range (Scheme.Ok.toStr (h := h.good.toOk))
  · obtain ⟨l', rfl⟩ := inside
    rw [h.move_toStr mem ind, h.good.toStr_injective.eq_iff, h.good.toStr_injective.eq_iff, eq_inv_smul_iff]
  · refine iff_of_false ?_ fun e => inside ⟨_, e.symm⟩
    simpa [funMatrix_apply, eq_comm] using (h.along_move mem ind).mat.into l s inside

/-- The new string determines the old one. -/
theorem invFun_move_toStr (l : h.good.Store) :
    (Pair.move D.S D.held X).invFun (Scheme.Ok.toStr l) = Scheme.Ok.toStr (γ⁻¹ • l) :=
  (h.move_eq_toStr_iff mem ind).1 (Function.invFun_eq ⟨_, (h.move_eq_toStr_iff mem ind).2 rfl⟩)

end Input.Data

section
variable {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι] {r : ℕ}

/-- The lattices are written by their given bases. -/
@[fields] noncomputable instance : Enc (Input ι r) := ⟨fun D => enc (D.S, D.b, D.b', D.Ω, D.v, D.v')⟩

@[fields] noncomputable instance : Enc (Bases ι r) := ⟨fun b => enc (b.e, b.planes, b.forms)⟩

end

end QL.Pair
