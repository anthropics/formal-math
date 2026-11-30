/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Staged
public import QL.P01.Pair.Prepare.Strings
import QL.Algo.Lattice.Rat.Sizes
import QL.LinAlg.Det.Entries
import QL.P01.Pair.Prepare.Deviation
import QL.P01.Pair.Poly
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic

/-! # Preparation of class states, step 3 (Section 34.4): the data and `F'` are computed in polynomial time -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket Real
open Sieve (permRep)

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] {r d ν : Γ.ι → ℕ} {D : ∀ i, Input (ι i) (r i)} (hD : Poly Γ D)

section
variable {R₁Sq RMSq : Γ.ι → ℝ} (h : ∀ i, (D i).Ok (R₁Sq i) (RMSq i))
include h

open Classical in
private theorem near_L (i) : ZNear (5 * (leafCount (D i).S + leafCount (D i).b)) (D i).L (integerVectors (ι i)) :=
  have := (h i).latL
  (h i).basis.near_std_form (h i).frame.card _

open Classical in
private theorem near_dual (i) :
    ZNear (5 * (leafCount (D i).S + leafCount (D i).b') + (4 * leafCount (D i).S + leafCount (D i).S))
    (sharp (D i).S (D i).M) (integerVectors (ι i)) :=
  have := (h i).latM
  ((h i).basis'.near_std_form (h i).frame.card _).sharp.trans
    (near_sharp_std (h i).posDef (.inv_of_leafCount _) (.of_leafCount _))

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] in
private theorem rep_mem (i) (a : (D i).V) : a.rep (D i).S (D i).e' ∈ (D i).L :=
  have := (h i).latM
  a.rep_mem (h i).posDef (h i).isBasis_e' (h i).le_L

include hD

open Classical in
theorem low_e : Low Γ fun i => of (D i).e :=
  low_shortFrom (hS := by poly) (pos := (h · |>.posDef)) (ha := by poly) (near := near_L h) (hv := by poly)
    (basis := (h · |>.basis)) (frame := (h · |>.frame))

open Classical in
theorem low_e' : Low Γ fun i => of (D i).e' :=
  low_shortFrom (hS := by poly) (pos := (h · |>.posDef)) (ha := by poly) (near := near_dual h) (hv := by poly)
    (basis := (h · |>.isBasis_dual)) (frame := (h · |>.frame'))

/-- Reduced representatives are short. -/
private theorem exists_rep_le : ∃ c, PBd Γ c ∧ ∀ i (a : (D i).V), quad (D i).S (a.rep (D i).S (D i).e') ≤ 2 ^ c i := by
  obtain ⟨c, hc, le⟩ := exists_sum_inv_le (Input.poly_S hD) (Input.poly_v hD).enum_of_fun (low_e' hD h) (h · |>.posDef)
    (h · |>.isBasis_e'.indep)
  refine ⟨c, hc, fun i a => ?_⟩
  have := (h i).latM
  obtain ⟨-, reduced⟩ := reducedAt_spec (h i).posDef (h i).isBasis_e' 0 (Quotient.out a : (D i).L)
  have short := reduced.quad_le (h i).posDef (h i).isBasis_e'
  rw [sub_zero] at short
  exact short.trans ((div_le_div_of_nonneg_right (le i) zero_le_four).trans (div_le_self (by positivity) (by norm_num)))

open Classical in
private theorem low_rep : Low Γ fun i => of fun a : (D i).V => a.rep (D i).S (D i).e' :=
  have ⟨_, hc, le⟩ := exists_rep_le hD h
  low_of_quad_le (Input.poly_S hD) (h · |>.posDef) (by poly) (near_L h) hc (rep_mem h) le

private theorem small_rep : Small Γ (fun i => ι i → ℚ) fun i y => ∃ a : (D i).V, a.rep (D i).S (D i).e' = y := by
  obtain ⟨_, hm, ht⟩ := low_rep hD h
  refine (Small.pi (Input.poly_S hD).enum_of_matrix (.rat hm hm)).mono ?_
  rintro i _ ⟨a, rfl⟩ k
  exact ⟨(ht i).den_le a k, (ht i).abs_le a k⟩

private theorem low_inv : Low Γ fun i => (gramOn (D i).S.bilin (D i).e)⁻¹ :=
  (low_gram (Input.poly_S hD).enum_of_matrix.card_bd (.of_poly (Input.poly_S hD)) (low_e hD h)).inv
    (Input.poly_v hD).enum_of_fun.card_bd

private theorem small_code : Small Γ (fun _ => ℤ) fun i c =>
    ∃ (a : (D i).V) (k : Fin (r i)), c = a.code (D i).S (D i).e (D i).e' k := by
  obtain ⟨_, hc, le⟩ := exists_rep_le hD h
  obtain ⟨_, hm, coord⟩ := exists_coord_le (low_inv hD h) (.two_pow hc) (h · |>.posDef) (h · |>.isBasis_e.indep)
  refine (Small.int_abs_le_two_pow hm).mono ?_
  rintro i _ ⟨a, k, rfl⟩
  refine coord i _ ((congrArg _ ?_).trans_le (le i a)) k
  exact (h i).isBasis_e.latticePoint_intSolve (rep_mem h i a)

variable [∀ i, Enc.Injective (ι i)]

open Classical in
private theorem poly_steps : (Poly Γ fun i => flagFrom (D i).b (D i).v) ∧ ((Poly Γ fun i => flagFrom (D i).b (D i).v) →
    Reducing Γ (fun i => rowsGram (gramOn (D i).S.bilin (D i).b) (flagFrom (D i).b (D i).v)) fun i => (D i).e) :=
  poly_shortFrom (hS := by poly) (pos := (h · |>.posDef)) (ha := by poly) (near := near_L h) (hv := by poly)
    (basis := (h · |>.basis)) (frame := (h · |>.frame)) (he := by poly)

omit h in
/-- The basis of `M^♯` that is dual to the given basis of `M`. -/
theorem poly_dual : Poly Γ fun i => (D i).dual := poly_dualFam (Input.poly_S hD) (Input.poly_b' hD)

section
variable (dual : Poly Γ fun i => (D i).dual)
include dual

open Classical in
private theorem poly_steps' : (Poly Γ fun i => flagFrom (D i).dual (D i).v') ∧
    ((Poly Γ fun i => flagFrom (D i).dual (D i).v') →
      Reducing Γ (fun i => rowsGram (gramOn (D i).S.bilin (D i).dual) (flagFrom (D i).dual (D i).v')) fun i =>
        (D i).e') :=
  poly_shortFrom (hS := by poly) (pos := (h · |>.posDef)) (ha := by poly) (near := near_dual h) (hv := by poly)
    (basis := (h · |>.isBasis_dual)) (frame := (h · |>.frame')) (he := dual)
    (low := low_dualFam (Input.poly_S hD) (Input.poly_b' hD).enum_of_fun (.of_poly (Input.poly_b' hD).matrix_of))

/-- The first step of Lemma A.1, for `L` and for `M^♯`. -/
theorem poly_flags : Poly Γ fun i => (D i).flags (D i).dual := (poly_steps hD h).1.mk (poly_steps' hD h dual).1

variable (flags : Poly Γ fun i => (D i).flags (D i).dual)
include flags

/-- The second step: the Gram-Schmidt coefficients, … -/
theorem poly_coefficients : Poly Γ fun i => (D i).coefficients (D i).dual ((D i).flags (D i).dual) :=
  ((poly_steps hD h).2 flags.fst).coefficients.mk ((poly_steps' hD h dual).2 flags.snd).coefficients

/-- … the matrices of size reduction … -/
theorem poly_reductions (coefficients : Poly Γ fun i => (D i).coefficients (D i).dual ((D i).flags (D i).dual)) :
    Poly Γ fun i => (D i).reductions :=
  ((((poly_steps hD h).2 flags.fst).rows coefficients.fst).mk
    (((poly_steps' hD h dual).2 flags.snd).rows coefficients.snd)).congr fun i => (D i).reductions_eq.symm

/-- … and the bases `(e_i)` and `(e'_i)`. -/
theorem poly_reduced (reductions : Poly Γ fun i => (D i).reductions) : Poly Γ fun i => ((D i).e, (D i).e') :=
  have matrices := reductions.congr fun i => (D i).reductions_eq
  (((poly_steps hD h).2 flags.fst).result matrices.fst).mk (((poly_steps' hD h dual).2 flags.snd).result matrices.snd)

end

/-- The vectors `ẽ'_k` and `n_l`. -/
theorem poly_planes_e' (he' : Poly Γ fun i => (D i).e') : Poly Γ fun i => planes (D i).S (D i).e' :=
  poly_planes (Input.poly_S hD) he' (h · |>.posDef) (Input.poly_v hD).matrix_of.format (low_e' hD h)

theorem poly_forms_e (he : Poly Γ fun i => (D i).e) : Poly Γ fun i => forms (D i).S (D i).e :=
  poly_forms (Input.poly_S hD) he (Input.poly_v hD).enum_of_fun (Input.poly_v hD).matrix_of.format (low_e hD h)

theorem poly_bases : Poly Γ fun i => (D i).held :=
  have dual := poly_dual hD
  have flags := poly_flags hD h dual
  have bases := poly_reduced hD h dual flags (poly_reductions hD h dual flags (poly_coefficients hD h dual flags))
  Bases.poly_of bases.fst (poly_planes_e' hD h bases.snd) (poly_forms_e hD h bases.fst)

variable (hb : Poly Γ fun i => (D i).held)
include hb

/-- The nearest plane algorithm for each member of a family. -/
private theorem poly_family {n : Γ.ι → ℕ} (hn : PolyEnum Γ fun i => Fin (n i)) {y : ∀ i, Fin (n i) → ι i → ℚ}
    (hy : Poly Γ y) : Poly Γ fun i k => planeRounds (D i).S (D i).held.planes 0 (y i k) := by
  have hS : Poly (Γ.all fun i => Fin (n i)) fun p => (D p.1).S := (Input.poly_S hD).weaken
  exact .lam hn (poly_planeRounds hS (Input.poly_v hD).weaken ((low_e' hD h).le Ctx.Le.refl.ext)
    (fun p => (h p.1).posDef) (Bases.poly_planes hb).weaken (.pi_zero hS.enum_of_matrix (.const 0))
    (hy.weaken.app .var))

omit hb [∀ i, Enc.Injective (ι i)] in
/-- The vectors with which the rounds end, if these are reduced representatives. -/
private theorem poly_last {n : Γ.ι → ℕ} {R : ∀ i, Rounds (n i) (ι i)} (hR : Poly Γ R)
    (rep : ∀ i k, ∃ a : (D i).V, a.rep (D i).S (D i).e' = (R i k).getLastD 0) :
    Poly Γ fun i k => (R i k).getLastD 0 := by
  have zero := Poly.pi_zero (Input.poly_S hD).enum_of_matrix (.const (0 : ℚ))
  exact .lam hR.enum_of_fun (((hR.weaken.app .var).list_getLastD zero.weaken).resize_small (small_rep hD h).weaken
    fun p => rep p.1 p.2.1)

omit [∀ i, Enc.Injective (ι i)] h hD in
/-- The coordinates of the members of a family. -/
private theorem poly_coords {n : Γ.ι → ℕ} {y : ∀ i, Fin (n i) → ι i → ℚ} (hy : Poly Γ y) :
    Poly Γ fun i k => (D i).held.coords (y i k) :=
  hy.fun_map (φ := fun i => (D i).held.coords) (((Poly.const 1).mulVec (Bases.poly_forms hb).snd.weaken .var).fun_map
    (φ := fun _ => Rat.num) Poly.var.rat_num)

omit [∀ i, Enc.Injective (ι i)] in
/-- The encodings are read off the rounds `R` for `r` vectors of `L`. -/
private theorem poly_codes {R : ∀ i, Rounds (r i) (ι i)} (hR : Poly Γ R)
    (rounds : ∀ i k, ∃ y : (D i).L, R i k = planeRounds (D i).S (D i).held.planes 0 y) :
    Poly Γ fun i k => (D i).held.coords ((R i k).getLastD 0) := by
  choose y e using rounds
  have lat i := (h i).latM
  have hr := (Input.poly_v hD).enum_of_fun
  have last := poly_last hD h hR fun i k =>
    ⟨_, by rw [e]; exact Cls.rep_quot (h i).posDef (h i).isBasis_e' (h i).le_L (y i k)⟩
  exact (poly_coords hb last).resize_small (.pi hr (.pi hr (small_code hD h))) fun i k l =>
    ⟨_, l, by simp only [e]; exact congrFun ((h i).coords_planeRounds _) l⟩

/-- The test whether a string begins with encodings. -/
private theorem poly_encodes {s : ∀ i, Str (r i) (ν i)} (hs : Poly Γ s) :
    Poly Γ fun i => Encodes (D i).S (D i).held (s i) := by
  have hr := (Input.poly_v hD).enum_of_fun
  have hS := Input.poly_S hD
  have normals : Poly Γ fun i => (D i).S.bilin.gramSchmidt (D i).e' := (Bases.poly_planes hb).fst
  have vectors : Poly Γ fun i k => latticePoint (D i).e ((s i).1 k) := .lam hr
    ((Poly.pi_zero hS.enum_of_matrix (.const (0 : ℚ))).weaken.latPoint_fin (Bases.poly_e hb).weaken
      (hs.fst.weaken.app .var))
  refine vectors.share ?_
  keep vectors
  have reduced {y : ∀ i, Fin (r i) → ι i → ℚ} (hy : Poly Γ y) : Poly Γ fun i => ∀ k l,
      -(1 / 2) < (D i).S.bilin (y i k) ((D i).S.bilin.gramSchmidt (D i).e' l) ∧
        (D i).S.bilin (y i k) ((D i).S.bilin.gramSchmidt (D i).e' l) ≤ 1 / 2 := by poly
  exact (reduced vectors).congr_iff fun i => (h i).encodes_iff.symm

/-- The reduced representative of a class, from its encoding. -/
private theorem poly_rep_of_code {a : ∀ i, (D i).V} (ha : Poly Γ fun i => (a i).code (D i).S (D i).e (D i).e') :
    Poly Γ fun i => (a i).rep (D i).S (D i).e' := by
  have code := ha.resize_small (.pi (Input.poly_v hD).enum_of_fun (small_code hD h)) fun _ k => ⟨_, k, rfl⟩
  have vector := (Poly.pi_zero (Input.poly_S hD).enum_of_matrix (.const 0)).latPoint_fin (Bases.poly_e hb) code
  exact (vector.congr fun i => (h i).isBasis_e.latticePoint_intSolve (rep_mem h i _)).resize_small (small_rep hD h)
    fun _ => ⟨_, rfl⟩

/-- The vectors `∑ 𝖼_i T_ij`, for the reduced representatives of the classes `𝖼_i`. -/
private theorem poly_sums {c : ∀ i, Fin (r i) → (D i).V} {T : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (hν : PolyU Γ ν)
    (hc : Poly Γ fun i k => (c i k).code (D i).S (D i).e (D i).e') (hT : Poly Γ T) :
    Poly Γ fun i j => latticePoint (fun k => (c i k).rep (D i).S (D i).e') ((T i).col j) := by
  have reps : Poly Γ fun i k => (c i k).rep (D i).S (D i).e' :=
    .lam (Input.poly_v hD).enum_of_fun (poly_rep_of_code hD.weaken (fun p => h p.1) hb.weaken (hc.weaken.app .var))
  exact .lam (.fin hν) ((Poly.pi_zero (Input.poly_S hD).enum_of_matrix (.const (0 : ℚ))).weaken.latPoint_fin reps.weaken
    (hT.weaken.col .var))

end

/-- Step (iii), from the numbers `q_j` and `x_j`. -/
private theorem poly_nearest (hν : PolyU Γ ν) {q x : ∀ i, Fin (ν i) → ℚ} (hq : Poly Γ q) (hx : Poly Γ x) :
    Poly Γ fun i j => ⌈x i j - q i j - 1 / 2⌉ := by poly

variable [∀ i, Enc.Injective (ι i)] {RM : Γ.ι → ℝ} {aSq R₁Sq : Γ.ι → ℚ}
  (h : ∀ i, (D i).Data (RM i) (d i) (ν i) (aSq i) (R₁Sq i)) (hb : Poly Γ fun i => (D i).held)
  (hν : PolyU Γ ν) (ha : Poly Γ aSq) (hR : Poly Γ R₁Sq)
include hD h hb ha hR

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] hD hb in
/-- The numbers `ϖ_k` are approximated in polynomial time. -/
private theorem polyA_varpi {k : ∀ i, Fin (r i)}
    (exponent : Poly Γ fun i => quad (D i).S ((D i).S.bilin.gramSchmidt (D i).e' (k i)) * (aSq i * R₁Sq i)) :
    PolyA Γ fun i => app ((D i).varpi (aSq i * R₁Sq i) (k i)) := by
  have rho : PolyA Γ fun i => app
    (exp (-π * (quad (D i).S ((D i).S.bilin.gramSchmidt (D i).e' (k i)) * (aSq i * R₁Sq i) : ℚ))) :=
    (PolyA.pi.neg.mul (.ratCast exponent)).exp_of_nonpos fun i => exp_le_one_iff.1 ((h i).rho_le_one (k i))
  exact PolyA.mul (f := fun i => (aSq i * R₁Sq i : ℚ)) (.ratCast (ha.rat_mul hR)) (g := fun i => exp _) rho

include hν

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] hD hb in
/-- The factor `(ν ϖ_k)⁻¹` in step (ii). -/
private theorem polyA_weight {k : ∀ i, Fin (r i)}
    (exponent : Poly Γ fun i => quad (D i).S ((D i).S.bilin.gramSchmidt (D i).e' (k i)) * (aSq i * R₁Sq i)) :
    PolyA Γ fun i => app (ν i * (D i).varpi (aSq i * R₁Sq i) (k i))⁻¹ :=
  ((PolyA.natCast hν.toPoly).mul (polyA_varpi h ha hR exponent)).inv_of_le (ha.rat_mul hR) (fun i => (h i).sSq_pos)
    fun i => ((h i).le_mul_varpi (k i)).trans (le_abs_self _)

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] hD hb in
/-- Step (ii), from the numbers `q_j` and the exponent in `ϖ_k`. -/
private theorem poly_means {G : ∀ i, Matrix (Fin (ν i)) (Fin (ν i)) ℚ} {q : ∀ i, Fin (ν i) → ℚ} {k : ∀ i, Fin (r i)}
    (hG : Poly Γ G) (hq : Poly Γ q)
    (exponent : Poly Γ fun i => quad (D i).S ((D i).S.bilin.gramSchmidt (D i).e' (k i)) * (aSq i * R₁Sq i)) :
    Poly Γ fun i j =>
      app ((ν i * (D i).varpi (aSq i * R₁Sq i) (k i))⁻¹ * ∑ j', sin (2 * π * q i j') * G i j' j) 3 := by
  poly [polyA_weight]

omit [∀ i, Enc.Injective (ι i)] in
/-- Steps (i) to (iii) of a round. -/
private theorem poly_numbers {G : ∀ i, Matrix (Fin (ν i)) (Fin (ν i)) ℚ} {y : ∀ i, Fin (ν i) → ι i → ℚ}
    {k : ∀ i, Fin (r i)} (hG : Poly Γ G) (hy : Poly Γ y) (hk : Poly Γ k) :
    Poly Γ fun i => roundNumbers (D i).S (D i).held.planes (aSq i * R₁Sq i) (G i) (y i) (k i) := by
  have samples := PolyEnum.fin hν
  have vectors : Poly Γ fun i => (D i).S.bilin.gramSchmidt (D i).e' := (Bases.poly_planes hb).fst
  have products : Poly Γ fun i j => (D i).S.bilin (y i j) ((D i).S.bilin.gramSchmidt (D i).e' (k i)) := by poly
  have exponent : Poly Γ fun i => quad (D i).S ((D i).S.bilin.gramSchmidt (D i).e' (k i)) * (aSq i * R₁Sq i) := by poly
  refine products.share ?_
  keep q
  refine exponent.share ?_
  keep exponent
  exact (poly_means h hν ha hR hG q exponent).share fun x => q.weaken.mk (x.mk (poly_nearest hν.weaken q.weaken x))

omit [∀ i, Enc.Injective (ι i)] in
/-- The states of all rounds. -/
private theorem poly_states {G : ∀ i, Matrix (Fin (ν i)) (Fin (ν i)) ℚ} {y : ∀ i, Fin (ν i) → ι i → ℚ} (hG : Poly Γ G)
    (lowG : Low Γ G) (hy : Poly Γ y) (lowY : Low Γ fun i => of (y i)) :
    Poly Γ fun i =>
      (List.finRange (r i)).scanl (recoverStep (D i).S (D i).held.planes (aSq i * R₁Sq i) (G i)) (0, y i) := by
  have hn : Poly Γ fun i => (D i).S.bilin.dualFamily (D i).e' := (Bases.poly_planes hb).snd
  have samples := PolyEnum.fin hν
  have rank := (Input.poly_v hD).enum_of_fun
  have index := (Input.poly_S hD).enum_of_matrix
  obtain ⟨m, hm, ht⟩ := lowG
  obtain ⟨b, bound, growth⟩ :=
    exists_sum_abs_le (Input.poly_S hD) (Input.poly_v hD) (low_e' hD fun i => (h i).toOk) fun i => (h i).posDef
  have width : Poly Γ fun i => (aSq i * R₁Sq i)⁻¹ := by poly
  have zero : Poly Γ fun i => (0 : (Fin (ν i) → ℚ) × (Fin (ν i) → ℚ) × (Fin (ν i) → ℤ)) :=
    (Poly.pi_zero samples (.const 0)).mk ((Poly.pi_zero samples (.const 0)).mk (.pi_zero samples (.const 0)))
  have numbers := poly_numbers (Γ := Γ.all fun i => Round (ν i) (ι i) × Fin (r i)) hD.weaken (fun p => h p.1) hb.weaken
    hν.weaken ha.weaken hR.weaken hG.weaken Poly.var.fst.snd Poly.var.snd
  refine poly_scanl_shift (α := fun i y k => (roundNumbers (D i).S (D i).held.planes (aSq i * R₁Sq i) (G i) y k).2.2)
    (b := fun i => ν i + (ν i + m i) + leafCount (aSq i * R₁Sq i)⁻¹ + b i + 2) rank
    samples index hy lowY (low_dualFam (by poly) rank (low_e' hD fun i => (h i).toOk)) (by poly)
    (fun i y k A one_le hA j => ((h i).abs_step_le k (G i) one_le hA j (app_spec _ 3)).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans one_le))) zero
    (poly_numbers hD.weaken (fun p => h p.1) hb.weaken hν.weaken ha.weaken hR.weaken hG.weaken Poly.var.fst
      Poly.var.snd)
    (numbers.share fun held => held.mk (have α := held.snd.snd; by poly))
  have total : ∑ j', ∑ j, |G i j' j| ≤ 2 ^ (ν i + (ν i + m i)) := by simpa using sum_sum_abs_le (ht i).abs_le
  have inverse : (aSq i * R₁Sq i)⁻¹ ≤ 2 ^ leafCount (aSq i * R₁Sq i)⁻¹ :=
    (le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl)
  have pos : 0 ≤ (aSq i * R₁Sq i)⁻¹ := inv_nonneg.2 (h i).sSq_pos.le
  have one (n : ℕ) : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  grw [div_eq_mul_inv, total, inverse, growth i, ← pow_add, pow_add _ _ 2, pow_add _ _ (b i)]
  nlinarith [one (b i), one (ν i + (ν i + m i) + leafCount (aSq i * R₁Sq i)⁻¹)]

/-- The rounds that end with the `y_j^0`, then `G'` and the rounds of Definition 34.4. -/
private theorem poly_rounds {l : ∀ i, Label (D i).V (r i) (ν i)}
    (hl : Poly Γ fun i => ((D i).scheme (ν i) (d i) (aSq i * R₁Sq i)).string (l i)) :
    Poly Γ fun i => (fun j => planeRounds (D i).S (D i).held.planes 0 ((h i).sums (l i) j),
      (D i).rounds (aSq i * R₁Sq i) (l i)) := by
  have ok i := (h i).toOk
  have entries : Poly Γ fun i => (fun k => ((l i).cls k).code (D i).S (D i).e (D i).e', (l i).gram, (l i).grams,
    (l i).hnf) := hl
  have rank := (Input.poly_v hD).enum_of_fun.card_bd
  have form : Low Γ fun i => ratM (l i).hnf := (Low.of_poly entries.snd.snd.snd).intCast
  have low := (form.transpose.mul (.of_poly entries.snd.fst) rank).mul form rank
  have products : Poly Γ fun i => (ratM (l i).hnf)ᵀ * (l i).gram * ratM (l i).hnf :=
    low.resize (.const 1) (.fin hν) (.fin hν) (by poly)
  have sums : Poly Γ fun i j => ((h i).sums (l i) j : ι i → ℚ) :=
    (poly_sums hD ok hb hν entries.fst (by poly)).congr fun i => funext fun j => by
      simp [Input.Data.sums, comb, Scheme.Ok.lift, Cls.code, latticePoint_apply fun k => ((l i).cls k).rep _ _,
        fun a => (h i).isBasis_e.latticePoint_intSolve (rep_mem ok i a)]
  refine (poly_family hD ok hb (.fin hν) sums).share ?_
  keep first
  refine products.share ?_
  keep products
  have start := (poly_last hD ok first fun i j => ⟨_, ((h i).getLastD_sums _ j).symm⟩).congr
    fun i => funext ((h i).getLastD_sums _)
  exact first.mk (products.mk (poly_states hD h hb hν ha hR products low start
    ((low_rep hD ok).sub fun _ _ k => ⟨_, k, rfl⟩)))

theorem fast_scheme (hd : Poly Γ d) : Scheme.Fast Γ fun i => (D i).scheme (ν i) (d i) (aSq i * R₁Sq i) where
  S := Input.poly_S hD
  Ω := Input.poly_Ω hD
  star := poly_radius (Input.poly_v hD).enum_of_fun.un.toPoly hd (ha.rat_mul hR)
  rank := (Input.poly_v hD).enum_of_fun.un
  ν := hν
  e := Bases.poly_e hb
  base := Bases.poly_e hb
  baseForm := (Bases.poly_forms hb).fst
  lowBase := low_e hD fun i => (h i).toOk
  lowInv := low_inv hD fun i => (h i).toOk
  codes :=
    let Δ := Γ.ext (fun i => Fin (r i) → ι i → ℚ) fun i y => ∀ k, y k ∈ (D i).L
    have rounds := poly_family (Γ := Δ) hD.weaken (fun p => (h p.1).toOk) hb.weaken
      (Input.poly_v hD).enum_of_fun.weaken .var
    (poly_codes hD.weaken (fun p => (h p.1).toOk) hb.weaken rounds fun p k => ⟨⟨_, p.2.2 k⟩, rfl⟩).congr
      fun p => funext fun k => (h p.1).coords_planeRounds ⟨_, p.2.2 k⟩
  small := small_code hD fun i => (h i).toOk
  mem i := (h i).toOk.recover_mem _
  basis i := (h i).isBasis_e
  basis' i := (h i).isBasis_e

/-- `F'` with its intermediate results. -/
theorem poly_backward {l : ∀ i, (h i).good.Store} (hl : Poly Γ l) :
    Poly Γ fun i => backward (D i).S (D i).held (aSq i * R₁Sq i) (Scheme.Ok.toStr (l i)) := by
  have samples := PolyEnum.fin hν
  have rounds := poly_rounds (Γ := Γ.ext _ fun i x => l i = some x) hD.weaken (fun _ => h _) hb.weaken hν.weaken
    ha.weaken hR.weaken (Poly.var.of_enc fun _ => rfl)
  have blank : Poly Γ fun i => ((fun _ => [], 0, []) : Recovery (ν i) (ι i)) := by poly
  have test := poly_encodes (Γ := Γ.ext _ fun i x => l i = some x) hD.weaken (fun p => (h p.1).toOk) hb.weaken
    (s := fun p => ((D p.1).scheme _ _ _).string p.2.1.1) (Poly.var.of_enc fun _ => rfl)
  have work : Poly Γ fun i => (backward (D i).S (D i).held (aSq i * R₁Sq i) (Scheme.Ok.toStr (l i))).1 :=
    (Poly.optionCases (x := l) (b := fun _ => (fun _ => [], 0, [])) (f := fun i x =>
      if Encodes (D i).S (D i).held (((D i).scheme _ _ _).string x.1) then
        (fun j => planeRounds (D i).S (D i).held.planes 0 ((h i).sums x.1 j), (D i).rounds (aSq i * R₁Sq i) x.1)
      else (fun _ => [], 0, []))
      hl blank.weakenSub (test.ite rounds.weakenSub blank.weaken.weakenSub)).congr fun i => by
      rw [(h i).backward_fst]
      cases l i
      exacts [rfl, ite_eq_left ((h i).encodes_string _)]
  have zero : Poly Γ fun i => (0 : Round (ν i) (ι i)) :=
    ((Poly.pi_zero samples (.const 0)).mk ((Poly.pi_zero samples (.const 0)).mk (.pi_zero samples (.const 0)))).mk
      (.pi_zero samples (.pi_zero (Input.poly_S hD).enum_of_matrix (.const 0)))
  exact work.share fun work => work.mk (poly_coords hb.weaken (work.snd.snd.list_getLastD zero.weaken).snd)

variable (hd : Poly Γ d)
include hd

/-- `T_Y` and the rounds for the members of `B_Y`. -/
theorem poly_forwardRounds {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (hz : Poly Γ z) :
    Poly Γ fun i => forwardRounds (D i).S (D i).held (aSq i * R₁Sq i * (r i + 2 * d i) / 3) (z i) := by
  have F := fast_scheme hD h hb hν ha hR hd
  let Δ := Γ.ext _ fun i x => (h i).good.parts (z i) = some x
  have source (p : Δ.ι) := (h p.1).good.parts_eq_some p.2.2
  have low : Low Δ fun p => of p.2.1.2 := by
    simpa only [fun p => (source p).2] using
      (F.weaken.low_parts (h := fun p : Δ.ι => (h p.1).good.toOk) fun p => (source p).1).1
  have rounds := poly_family (Γ := Δ) hD.weaken (fun p => (h p.1).toOk) hb.weaken (Input.poly_v hD).enum_of_fun.weaken
    (low.sized (.const 1) (Input.poly_v hD).matrix_of.weaken.format Poly.var.snd.matrix_of).rows
  exact ((F.parts F.baseForm hz).option_map (Poly.var.fst.mk rounds)).congr fun i => ((h i).forwardRounds_eq _).symm

/-- `F`, from these intermediate results. -/
theorem poly_forwardFrom {R : ∀ i, Option (Matrix (Fin (r i)) (Fin (ν i)) ℤ × Rounds (r i) (ι i))}
    (held : Poly Γ R)
    (occurs : ∀ i, ∃ z, forwardRounds (D i).S (D i).held (aSq i * R₁Sq i * (r i + 2 * d i) / 3) z = R i) :
    Poly Γ fun i => forwardFrom (D i).S (D i).Ω (D i).held (R i) := by
  have F := fast_scheme hD h hb hν ha hR hd
  let Δ := Γ.ext _ fun i x => R i = some x
  have source (p : Δ.ι) : ∃ z x, (h p.1).good.parts z = some x ∧
      (fun k => planeRounds (D p.1).S (D p.1).held.planes 0 (x.2 k)) = p.2.1.2 := by
    obtain ⟨z, e⟩ := occurs p.1
    obtain ⟨x, parts, e⟩ := Option.map_eq_some_iff.1 (((h p.1).forwardRounds_eq z).symm.trans (e.trans p.2.2))
    exact ⟨z, x, parts, congrArg Prod.snd e⟩
  choose z x parts rounds using source
  have zero := Poly.pi_zero (Input.poly_S hD).enum_of_matrix (.const (0 : ℚ))
  have heads : Poly Δ fun p k => (p.2.1.2 k).headD 0 :=
    Poly.var.snd.fun_map (φ := fun _ => (List.headD · 0)) (Poly.var.list_headD zero.weaken.weaken)
  have codes := poly_codes (Γ := Δ) hD.weaken (fun p => (h p.1).toOk) hb.weaken Poly.var.snd fun p k =>
    ⟨_, by rw [← rounds p, ((h p.1).good.parts_eq_some (parts p)).2]⟩
  have source (p : Δ.ι) := (h p.1).good.parts_eq_some (parts p)
  have low : Low Δ fun p => of fun k => (p.2.1.2 k).headD 0 := by
    simpa [← rounds, planeRounds, fun p => (source p).2] using
      (F.weaken.low_parts (h := fun p : Δ.ι => (h p.1).good.toOk) fun p => (source p).1).1
  have entries := F.weaken.entries
    (low.sized (.const 1) (Input.poly_v hD).matrix_of.weaken.format heads.matrix_of).rows low
  exact held.option_map (codes.mk (entries.fst.mk (entries.snd.mk Poly.var.fst)))

section
variable {X : ∀ i, Matrix (ι i) (ι i) ℚ} {s : ∀ i, Option (Str (r i) (ν i))} (hs : Poly Γ s)
  (occurs : ∀ i, s i ∈ Set.range (Scheme.Ok.toStr (h := (h i).good.toOk)))
include hs occurs
omit hd hν ha hR

omit hD hb hs [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] in
private theorem exists_classes (i) {x} (e : s i = some x) :
    ∃ c : Fin (r i) → (D i).V, (fun k => (c k).code (D i).S (D i).e (D i).e') = x.1 := by
  obtain ⟨l, string⟩ := occurs i
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 (string.trans e)
  exact ⟨l.1.cls, rfl⟩

/-- The rounds for the images of the representatives. -/
theorem poly_imagesUnder (hX : Poly Γ X) : Poly Γ fun i => imagesUnder (D i).S (D i).held (X i) (s i) := by
  have hr := (Input.poly_v hD).enum_of_fun
  refine hX.share ?_
  keep hX
  let Δ := Γ.ext _ fun i x => s i = some x
  choose c codes using fun p : Δ.ι => exists_classes h occurs p.1 p.2.2
  have entry : Poly (Δ.all fun p => Fin (r p.1)) fun p => (c p.1 p.2.1).code (D p.1.1).S (D p.1.1).e (D p.1.1).e' :=
    ((Poly.var.fst.congr fun p => (codes p).symm).weaken.app .var)
  have vector := poly_rep_of_code hD.weaken.weaken (fun p => (h p.1.1).toOk) hb.weaken.weaken entry
  have images : Poly Δ fun p k => X p.1 *ᵥ latticePoint (D p.1).e (p.2.1.1 k) :=
    .lam hr.weaken (((Poly.const 1).mulVec hX.weaken⁺ vector).congr fun p => by
      rw [← codes, ← (h _).isBasis_e.latticePoint_intSolve (rep_mem (fun i => (h i).toOk) ..)]
      rfl)
  refine (Poly.optionCases (b := fun _ _ => [])
    (f := fun i x k => planeRounds (D i).S (D i).held.planes 0 (X i *ᵥ latticePoint (D i).e (x.1 k))) hs
    (.lam hr.weakenSub .nil) (by exact poly_family hD.weaken (fun p => (h p.1).toOk) hb.weaken hr.weaken images)).congr
    fun i => ?_
  cases s i <;> rfl

omit occurs in
/-- The new string, from these rounds. -/
theorem poly_moveFrom (mem : ∀ i, X i ∈ nn (D i).L (D i).L)
    (held : Poly Γ fun i => imagesUnder (D i).S (D i).held (X i) (s i)) :
    Poly Γ fun i => Pair.move (D i).S (D i).held (X i) (s i) := by
  let Δ := Γ.ext _ fun i x => s i = some x
  have codes := poly_codes (Γ := Δ) hD.weaken (fun p => (h p.1).toOk) hb.weaken held.weaken fun p k =>
    ⟨⟨_, mem _ _ ((h p.1).good.lift (p.2.1.1 k)).2⟩, by rw [imagesUnder, p.2.2]; rfl⟩
  have test := poly_encodes (Γ := Δ) hD.weaken (fun p => (h p.1).toOk) hb.weaken .var
  exact hs.option_map (test.ite (codes.mk Poly.var.snd).weakenSub Poly.var.weakenSub)

end

end

end QL.Pair
