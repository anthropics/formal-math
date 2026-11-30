/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Field
public import QL.Algo.Field.Given.Roots
public import QL.Text.Alg.Course.Plain
public import QL.Algo.Field.Roots.Interpolate
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Logs.Basic

/-! # Computation of a rational inner product (Lemma 29.8(b), Definition 29.9)

The conjugates `z_σ = σ(γ)` of the primitive element `γ` and their approximations are those of
`QL/Algo/Field/Given/Roots`. -/

public section

namespace QL.NumberFields

open NumberField Module Matrix Polynomial Roots Alg

section One

variable {K : Type} [Field K] [NumberField K] [Based K] {η : ℚ}

local notation "n" => finrank ℚ K
local notation "γ" => primitive K
local notation "B" => leafCount (primitive K)

local notation "A" => coeffBound (primPoly K) (conjPoly (primitive K))
local notation "𝔮" => precision n B A

/-- The coefficients of `Ẽ_c`. -/
@[expose] noncomputable def indPoly (η : ℚ) (c : Conjugation K) : Fin n → ℚ :=
  lagrangeApprox (primPoly K) (((task n).run (primPoly K, 𝔮 η)).filter (inSet B (conjPoly γ c)))

/-- `ω'_c = Ẽ_c(γ)`. -/
@[expose] noncomputable def indValue (η : ℚ) (c : Conjugation K) : K := ∑ j, (indPoly η c j : K) * γ ^ (j : ℕ)

/-- PAPER. Lemma 29.8, proof of (b), the conjugates of the primitive element `g = γ`: its polynomial is squarefree,
`|z_σ| ≤ 2^B` and `|z_σ - z_σ'| ≥ 2^(-n²(B+1))` for the size `b = B` of `γ`, which is polynomial by
`leafCount_primitive_le`. -/
theorem separating_spec (K : Type) [Field K] [NumberField K] [Based K] :
    let g := candidate K (separating K)
    let b := (enc g).size
    Squarefree (charPoly g) ∧ (∀ σ : K →+* ℂ, ‖σ g‖ ≤ 2 ^ b) ∧
      ∀ σ σ' : K →+* ℂ, σ ≠ σ' → (2 ^ (finrank ℚ K ^ 2 * (b + 1)) : ℝ)⁻¹ ≤ ‖σ g - σ' g‖ :=
  ⟨(squarefree_charpoly_iff _).2 injective_primitive, norm_primitive_le, fun _ _ => le_norm_primitive_sub⟩

/-! ## The precision

`L` is the Lipschitz bound, `δ` and `μ` are the lower bounds for `|z_σ - z_σ'|` and `|f'(z_σ)|`. -/

local notation "L" => ((lip n B A : ℚ) : ℝ)
local notation "δ" => ((2 ^ (n ^ 2 * (B + 1)) : ℝ)⁻¹)
local notation "μ" => ((2 ^ (n ^ 3 * (B + 1)) : ℝ)⁻¹)

@[sign] private theorem one_le_coeffBound : 1 ≤ A := by
  rw [coeffBound, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

private theorem sum_primPoly_le : ∑ i, |(primPoly K i : ℚ)| ≤ A :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

private theorem sum_conjPoly_le (c : Conjugation K) : ∑ j, |conjPoly γ c j| ≤ A :=
  calc ∑ j, |conjPoly γ c j| ≤ ∑ c : Conjugation K, ∑ j, |conjPoly γ c j| :=
        Finset.single_le_sum (f := fun c : Conjugation K => ∑ j, |conjPoly γ c j|) (fun _ _ => by positivity)
          (Finset.mem_univ c)
    _ ≤ A := le_add_of_nonneg_left (by positivity)

@[sign] private theorem one_le_lip_coeffBound : 1 ≤ L := one_le_lip one_le_coeffBound n B

/-- The inequality that defines `precision η`. -/
private theorem precision_spec (h0 : 0 < η) : 8 * n ^ 2 * L ^ 2 * 2 ^ (n * B) * (2 ^ 𝔮 η)⁻¹ ≤ μ ^ 2 * η := by
  have le_two_pow : 8 * n ^ 2 * lip n B A ^ 2 * 2 ^ (n * B) * (2 ^ (n ^ 3 * (B + 1))) ^ 2 / η ≤
      (2 ^ 𝔮 η : ℕ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.lt_size_self _).le)
  rw [div_le_iff₀ h0] at le_two_pow
  field_simp
  exact_mod_cast le_two_pow

/-- The error `2^(-q)` is small against the lower bound `2^(-n³(B+1))` for the `|f'(z_σ)|`. -/
private theorem lip_mul_error_le (h0 : 0 < η) (h1 : η ≤ 1) : 8 * L * (2 ^ 𝔮 η)⁻¹ ≤ μ := by
  logs [precision_spec (K := K) h0, finrank_pos (R := ℚ) (M := K), one_le_lip_coeffBound (K := K)]

/-- The error of the coefficients of `Ẽ_c` that `norm_lagrangeApprox_sub_le` gives is at most `2^(-nB) η / n`. -/
private theorem coeff_error_le (h0 : 0 < η) :
    4 * n * L ^ 2 * (2 ^ 𝔮 η)⁻¹ / μ ^ 2 ≤ (2 ^ (n * B))⁻¹ * η / n := by
  logs [precision_spec (K := K) h0, finrank_pos (R := ℚ) (M := K), one_le_lip_coeffBound (K := K)]

/-! ## The sets `S_c` -/

variable (c : Conjugation K)

/-- `σ ∈ S_c` if and only if `P_c(z_σ)` is the complex conjugate of `z_σ`; otherwise the two numbers are far apart. -/
theorem mem_set_or (σ : K →+* ℂ) : let d := ∑ j, (conjPoly γ c j : ℂ) * σ γ ^ (j : ℕ) - starRingEnd ℂ (σ γ)
    (σ ∈ c.set ↔ d = 0) ∧ (d ≠ 0 → (2 ^ (n ^ 2 * (B + 1)) : ℝ)⁻¹ ≤ ‖d‖) := by
  intro d
  have both_zeros : d = (σ.comp c.1) γ - ((starRingEnd ℂ).comp σ) γ := by
    simpa [d, conjPoly, powerCoords] using congrArg σ (sum_powerCoords (c.1 γ))
  rw [both_zeros, ne_eq, sub_eq_zero, injective_primitive.eq_iff]
  exact ⟨⟨fun h => RingHom.ext h, RingHom.congr_fun⟩, (separating_spec K).2.2 _ _⟩

/-- The number that is tested is close to `P_c(z_σ) - z̄_σ`. -/
private theorem norm_test_sub_le (σ : K →+* ℂ) {w : QI} (hw : ‖w.toC - σ γ‖ ≤ 1) :
    ‖(value (conjPoly γ c) w - star w).toC - (∑ j, (conjPoly γ c j : ℂ) * σ γ ^ (j : ℕ) - starRingEnd ℂ (σ γ))‖ ≤
      2 * L * ‖w.toC - σ γ‖ := by
  have value_le : ‖(value (conjPoly γ c) w).toC - ∑ j, (conjPoly γ c j : ℂ) * σ γ ^ (j : ℕ)‖ ≤ L * ‖w.toC - σ γ‖ :=
    norm_value_sub_le (sum_conjPoly_le c) (norm_primitive_le σ) hw
  have conj_le : ‖starRingEnd ℂ w.toC - starRingEnd ℂ (σ γ)‖ ≤ L * ‖w.toC - σ γ‖ := by
    rw [← map_sub, Complex.norm_conj]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_lip_coeffBound
  rw [map_sub, QI.toC_star, sub_sub_sub_comm]
  exact (norm_sub_le_of_le value_le conj_le).trans_eq (by ring)

private theorem inSet_iff_mem (h0 : 0 < η) (h1 : η ≤ 1) (σ : K →+* ℂ) {w : QI} (hw : ‖w.toC - σ γ‖ ≤ (2 ^ 𝔮 η)⁻¹) :
    inSet B (conjPoly γ c) w ↔ σ ∈ c.set := by
  obtain ⟨mem_iff, far⟩ := mem_set_or c σ
  set d := ∑ j, (conjPoly γ c j : ℂ) * σ γ ^ (j : ℕ) - starRingEnd ℂ (σ γ)
  set t := (value (conjPoly γ c) w - star w).toC
  have test : inSet B (conjPoly γ c) w ↔ ‖t‖ ≤ δ / 2 := by
    rw [inSet, decide_eq_true_eq, QI.sq_le_iff (by positivity)]
    push_cast
    rfl
  have close : ‖t - d‖ ≤ δ / 4 :=
    calc ‖t - d‖ ≤ 2 * L * ‖w.toC - σ γ‖ := norm_test_sub_le c σ (hw.trans (by num))
      _ ≤ 8 * L * (2 ^ 𝔮 η)⁻¹ / 4 := by grw [hw]; exact le_of_eq (by ring)
      _ ≤ μ / 4 := by gcongr; exact lip_mul_error_le h0 h1
      _ ≤ δ / 4 := by gcongr <;> num
  have sep_pos : 0 < δ := by positivity
  rw [test, mem_iff]
  constructor
  · intro small
    by_contra ne
    linarith [far ne, norm_le_norm_add_norm_sub' d t, norm_sub_rev d t]
  · intro zero
    rw [zero, sub_zero] at close
    linarith

/-- PAPER. Lemma 29.8, proof of (b), the sets `S_c`, last clause: they are decided from approximations with `precision`
bits. The clauses before it are `mem_set_or`. -/
theorem inSet_iff {K : Type} [Field K] [NumberField K] [Based K] (c : Conjugation K) {η : ℚ} (h0 : 0 < η) (h1 : η ≤ 1)
    (σ : K →+* ℂ) {w : QI} :
    let g := candidate K (separating K)
    let b := (enc g).size
    ‖w.toC - σ g‖ ≤ (2 ^ precision (finrank ℚ K) b (coeffBound (charCoeffs g) (conjPoly g)) η)⁻¹ →
      (inSet b (conjPoly g c) w ↔ σ ∈ c.set) :=
  inSet_iff_mem c h0 h1 σ

/-! ## The elements `ω_c` -/

open Classical in
/-- The numbers `z_σ`, `σ ∈ S_c`. -/
@[expose] noncomputable def nodes : Multiset ℂ := (Finset.univ.filter (· ∈ c.set)).val.map fun σ => σ γ

/-- The Lagrange interpolation polynomial `E_c`. -/
@[expose] noncomputable def lagrangeSet : ℂ[X] := lagrange ((ofFn _ (primPoly K)).map (Int.castRingHom ℂ)) (nodes c)

private theorem mem_nodes {z : ℂ} : z ∈ nodes c ↔ ∃ σ ∈ c.set, σ γ = z := by simp [nodes]

/-- `E_c(z_σ) = 1_(c,σ)` (proof of Lemma 29.8). -/
theorem eval_lagrangeSet (σ : K →+* ℂ) : (lagrangeSet c).eval (σ γ) = c.ind.ev σ := by
  classical
  set f := (ofFn _ (primPoly K)).map (Int.castRingHom ℂ)
  have roots : f.roots = Finset.univ.val.map fun σ : K →+* ℂ => σ γ := roots_primPoly
  have nodup : f.roots.Nodup := roots ▸ Finset.univ.nodup.map injective_primitive
  have nodes_le : nodes c ≤ f.roots := roots ▸ Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))
  have root : σ γ ∈ f.roots := roots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ σ)
  have node_iff : σ γ ∈ nodes c ↔ σ ∈ c.set := by simp [mem_nodes, injective_primitive.eq_iff]
  rw [lagrangeSet, eval_lagrange nodup nodes_le root, Conjugation.ev_ind]
  simp [node_iff, Set.indicator_apply]

private theorem nodes_conj : (nodes c).map (starRingEnd ℂ) = nodes c := by
  have nodup : (nodes c).Nodup := (Finset.nodup _).map injective_primitive
  have closed {z} (hz : z ∈ nodes c) : starRingEnd ℂ z ∈ nodes c := by
    obtain ⟨σ, hσ, rfl⟩ := (mem_nodes c).1 hz
    exact (mem_nodes c).2 ⟨_, Conjugation.conjugate_mem hσ, rfl⟩
  refine ((nodup.map (starRingEnd ℂ).injective).ext nodup).2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    exact closed hy
  · exact Multiset.mem_map.2 ⟨_, closed hz, Complex.conj_conj z⟩

/-- `E_c` has real coefficients (proof of Lemma 29.8). -/
theorem im_coeff_lagrangeSet (j) : ((lagrangeSet c).coeff j).im = 0 := by
  refine im_coeff_lagrange ?_ (nodes_conj c) j
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int ..

/-- `E_c` has degree less than `n`. -/
theorem degree_lagrangeSet_lt : (lagrangeSet c).degree < n := by
  refine (degree_lagrange_lt ?_).trans_eq ?_ <;> rw [map_primPoly_complex]
  · exact (monic_prod_X_sub_C ..).ne_zero
  · simp [degree_prod, Embeddings.card]

section
variable (h0 : 0 < η) (h1 : η ≤ 1) {w : List QI} {s : List (K →+* ℂ)} (hs : (s : Multiset (K →+* ℂ)) = Finset.univ.val)
  (near : w.Forall₂ (fun (x : QI) (σ : K →+* ℂ) => ‖x.toC - σ (primitive K)‖ ≤
    (2 ^ precision (finrank ℚ K) (leafCount (primitive K)) (coeffBound (primPoly K) (conjPoly (primitive K))) η)⁻¹) s)
include h0 h1 hs near

/-- The approximations that pass the test are those of the numbers `z_σ`, `σ ∈ S_c`. -/
private theorem exists_nodes : ∃ z : List ℂ, (z : Multiset ℂ) = nodes c ∧ z.length ≤ n ∧
    (w.filter (inSet B (conjPoly γ c))).Forall₂ (fun x y => ‖x.toC - y‖ ≤ (2 ^ 𝔮 η)⁻¹) z := by
  classical
  have test (x : QI) (σ : K →+* ℂ) (h : ‖x.toC - σ γ‖ ≤ (2 ^ 𝔮 η)⁻¹) : inSet B (conjPoly γ c) x ↔ σ ∈ c.set :=
    inSet_iff c h0 h1 σ h
  have length : s.length = n := by simpa [Embeddings.card] using congrArg Multiset.card hs
  refine ⟨(s.filter (· ∈ c.set)).map fun σ => σ γ, ?_, ?_, ?_⟩
  · rw [← Multiset.map_coe, ← Multiset.filter_coe, hs, nodes, Finset.filter_val]
  · simpa [← length] using List.length_filter_le ..
  · exact List.forall₂_map_right_iff.2 (List.rel_filter (fun x σ h => by simpa using test x σ h) near)

private theorem norm_coeff_sub_le (j : Fin n) :
    ‖(lagrangeApprox (primPoly K) (w.filter (inSet B (conjPoly γ c))) j : ℂ) - (lagrangeSet c).coeff j‖ ≤
      (2 ^ (n * B) : ℝ)⁻¹ * η / n := by
  obtain ⟨z, hz, length, near⟩ := exists_nodes c h0 h1 hs near
  have le_one : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have small : 2 * L * (2 ^ 𝔮 η)⁻¹ ≤ μ := le_trans (by gcongr; norm_num) (lip_mul_error_le h0 h1)
  have node (y) (hy : y ∈ z) : ∃ σ ∈ c.set, σ γ = y := (mem_nodes c).1 (hz ▸ Multiset.mem_coe.2 hy)
  have norm_le (y) (hy : y ∈ z) : ‖y‖ ≤ 2 ^ B := by
    obtain ⟨σ, -, rfl⟩ := node y hy
    exact norm_primitive_le σ
  have le_derivative (y) (hy : y ∈ z) : μ ≤ ‖(((ofFn _ (primPoly K)).map (Int.castRingHom ℂ)).derivative).eval y‖ := by
    obtain ⟨σ, -, rfl⟩ := node y hy
    exact le_norm_derivative σ
  have real := im_coeff_lagrangeSet c j
  rw [lagrangeSet, ← hz] at real
  rw [lagrangeSet, ← hz]
  calc _ ≤ 4 * n * L ^ 2 * (2 ^ 𝔮 η)⁻¹ / μ ^ 2 :=
        norm_lagrangeApprox_sub_le sum_primPoly_le one_le_coeffBound (by positivity) le_one (by positivity) small
          (near.length_eq.trans_le length) near norm_le le_derivative j real
    _ ≤ _ := coeff_error_le h0

end

/-- PAPER. Lemma 29.8, proof of (b): the polynomial `E = E_c`, and the coefficients of `Ẽ_c` that are computed from
approximations `w` of all `z_σ` with `precision` bits. The reason `|f'(z_σ)| ≥ 2^(-n³(B+1))` is `le_norm_derivative`. -/
theorem exists_lagrange {K : Type} [Field K] [NumberField K] [Based K] (c : Conjugation K) {η : ℚ} (h0 : 0 < η)
    (h1 : η ≤ 1) {w : List QI} {s : List (K →+* ℂ)} (hs : (s : Multiset (K →+* ℂ)) = Finset.univ.val) :
    let g := candidate K (separating K)
    let b := (enc g).size
    let q := precision (finrank ℚ K) b (coeffBound (charCoeffs g) (conjPoly g)) η
    w.Forall₂ (fun x (σ : K →+* ℂ) => ‖x.toC - σ g‖ ≤ (2 ^ q)⁻¹) s →
      ∃ E : ℂ[X], E.degree < finrank ℚ K ∧ (∀ j, (E.coeff j).im = 0) ∧
        (∀ σ : K →+* ℂ, E.eval (σ g) = c.set.indicator 1 σ) ∧
        ∀ j, ‖(lagrangeApprox (charCoeffs g) (w.filter (inSet b (conjPoly g c))) j : ℂ) - E.coeff j‖ ≤
          (2 ^ (finrank ℚ K * b) : ℝ)⁻¹ * η / finrank ℚ K :=
  fun near => ⟨lagrangeSet c, degree_lagrangeSet_lt c, im_coeff_lagrangeSet c,
    fun σ => (eval_lagrangeSet c σ).trans (c.ev_ind σ), norm_coeff_sub_le c h0 h1 hs near⟩

/-- `|σ(ω'_c) - 1_(c,σ)| ≤ η`. -/
theorem norm_indValue_sub_le (h0 : 0 < η) (h1 : η ≤ 1) (σ : K →+* ℂ) : ‖σ (indValue η c) - c.ind.ev σ‖ ≤ η := by
  obtain ⟨s, hs, near⟩ := exists_approx_primitive (K := K) (𝔮 η)
  obtain ⟨E, degree, -, values, close⟩ := exists_lagrange c h0 h1 hs near
  replace values : E.eval (σ γ) = c.ind.ev σ := (values σ).trans (c.ev_ind σ).symm
  replace close (j : Fin n) : ‖(indPoly η c j : ℂ) - E.coeff j‖ ≤ (2 ^ (n * B) : ℝ)⁻¹ * η / n := close j
  have norm_le : ‖σ γ‖ ≤ 2 ^ B := (separating_spec K).2.1 σ
  have pow_le (j : Fin n) : ‖σ γ‖ ^ (j : ℕ) ≤ 2 ^ (n * B) :=
    (pow_le_pow_left₀ (norm_nonneg _) norm_le j).trans (by logs [j.is_le', j * B ≤ n * B])
  have term_le (j : Fin n) : ‖((indPoly η c j : ℂ) - E.coeff j) * σ γ ^ (j : ℕ)‖ ≤ η / n := by
    rw [norm_mul, norm_pow]
    grw [close j, pow_le j]
    exact le_of_eq (by field_simp)
  calc ‖σ (indValue η c) - c.ind.ev σ‖ = ‖∑ j : Fin n, ((indPoly η c j : ℂ) - E.coeff j) * σ γ ^ (j : ℕ)‖ := by
        rw [← values, eval_eq_sum_degreeLTEquiv (mem_degreeLT.2 degree)]
        simp [indValue, sub_mul, degreeLTEquiv]
    _ ≤ ∑ _ : Fin n, (η / n : ℝ) := norm_sum_le_of_le _ fun j _ => term_le j
    _ = η := by simp; field_simp

variable [Enumeration (Conjugation K)]

variable (K η) in
/-- The output of the algorithm of Lemma 29.8(b). -/
@[expose] noncomputable def approxOne : Conjugation K → K :=
  (approxText K η).val

variable (K) in
/-- Definition 29.9: the family `ω`. -/
@[expose] noncomputable def omega : Conjugation K → K := approxOne K (1 / (8 * conjugationCount K))

private theorem plain_formula {S : Interface} : Plain (approxText K η : Alg S _)
    (if conjugationCount K = 1 then fun _ => 1 else fun c => (1 / 2 : ℚ) • (indValue η c + c.1 (indValue η c))) := by
  unfold approxText
  split_ifs
  · exact .step
  · repeat first | exact .step | refine .step_bind ?_

/-- `ω_c = (ω'_c + c(ω'_c)) / 2`, and `ω_c = 1` if `k = 1`. -/
private theorem approxOne_eq : approxOne K η =
    if conjugationCount K = 1 then fun _ => 1 else fun c => (1 / 2 : ℚ) • (indValue η c + c.1 (indValue η c)) :=
  plain_formula.value_eq _

theorem plain_approxText {S : Interface} : Plain (approxText K η : Alg S _) (approxOne K η) :=
  plain_formula.congr approxOne_eq.symm

/-- The algorithm returns `approxOne K η`. -/
theorem sure_approxText {S : Interface} {ans : AllowedAnswers S} : (approxText K η).Sure ans (· = approxOne K η) :=
  fun _ => (plain_approxText.out ..).1

/-- Lemma 29.8(b), last sentence. -/
theorem approxOne_of_unique (hk : conjugationCount K = 1) (c) : approxOne K η c = 1 :=
  congrFun (approxOne_eq.trans (ite_eq_left hk)) c

/-- Lemma 29.8(b): `ω_c ∈ K^c` and `|ω_(c,σ) - 1_(c,σ)| ≤ η` for the output of the algorithm (`sure_approxText`). -/
theorem nearOne_approxOne [GaloisOverReal K] (h0 : 0 < η) (h1 : η ≤ 1 / (8 * conjugationCount K)) :
    NearOne η (embV (approxOne K η)) := by
  rw [approxOne_eq]
  split_ifs with hk
  · have exact : NearOne (K := K) 0 1 := nearOne_one hk
    refine ⟨by simpa [InV] using exact.inV, fun c σ => ?_⟩
    simpa using (exact.near c σ).trans (Rat.cast_nonneg.2 h0.le)
  have hk : 1 ≤ conjugationCount K := one_le_conjCount
  have hη : η ≤ 1 := h1.trans (by num)
  refine ⟨inV_embV.2 fun c => c.mem_fix.2 ?_, fun c σ => ?_⟩
  · rw [map_rat_smul, map_add, c.apply_apply, add_comm]
  set x := indValue η c
  have near : ‖σ x - c.ind.ev σ‖ ≤ η := norm_indValue_sub_le c h0 hη σ
  have near_conj : ‖σ (c.1 x) - c.ind.ev σ‖ ≤ η :=
    Conjugation.ev_comp_of_mem c.ind_mem σ ▸ norm_indValue_sub_le c h0 hη (σ.comp c.1)
  have mean : σ ((1 / 2 : ℚ) • (x + c.1 x)) - c.ind.ev σ = (σ x - c.ind.ev σ + (σ (c.1 x) - c.ind.ev σ)) / 2 := by
    rw [Rat.smul_def, map_mul, map_ratCast, map_add]
    push_cast
    ring
  rw [embV, RealAlgebra.ev_emb, mean, norm_div, Complex.norm_two]
  linarith [norm_add_le_of_le near near_conj]

/-! ## The heights -/

local notation "s" => leafCount (1 : K)

omit [Enumeration (Conjugation K)]

private theorem abs_primPoly_le' (i) : |primPoly K i| ≤ 2 ^ (4 * n * s) := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  refine (abs_primPoly_le i).trans (pow_le_pow_right₀ one_le_two ?_)
  grw [leafCount_primitive_le, hb]
  nlinarith

/-- The coefficients of the `P_c` have polynomially many bits. -/
private theorem htOn_conjPoly : HtOn (14 * n ^ 2 * s) fun q => ∃ c : Conjugation K, ∃ j, q = conjPoly γ c j := by
  refine ((HtOn.elem γ).aut.powerCoords.mono fun _ ⟨c, j, e⟩ => ⟨_, j, ⟨_, c.1, rfl, rfl⟩, e⟩).of_le ?_
  have := Nat.le_mul_of_pos_left s (Nat.pow_pos (finrank_pos (R := ℚ) (M := K)) : 0 < n ^ 2)
  grw [leafCount_primitive_le]
  linarith

private theorem htOn_coeffBound : HtOn (18 * n ^ 2 * s) (· = A) := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  obtain ⟨d, pos, hd, conj⟩ := htOn_conjPoly (K := K)
  have abs {q : ℚ} {M} (h : Tame d M q) : Tame d M |q| := by
    rcases abs_choice q with e | e <;> rw [e]
    exacts [h, h.neg]
  have coeff i : Tame d (2 ^ (14 * n ^ 2 * s)) (primPoly K i : ℚ) := (Tame.intCast _).mono (one_dvd d) (by
    zify
    exact (abs_primPoly_le' i).trans (pow_le_pow_right₀ one_le_two (by rw [ha, hb]; ring_nf; omega)))
  have sum : Tame d _ A := ((Tame.one.mono (one_dvd d) le_rfl).add
    (.sum fun i _ => abs (coeff i))).add (.sum fun c _ => .sum fun j _ => abs (conj _ ⟨c, j, rfl⟩))
  refine .of_tame sum pos (hd.trans (Nat.pow_le_pow_right two_pos (by gcongr; norm_num))) ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  calc _ ≤ (n + 1) ^ 2 * 2 * 2 ^ (14 * n ^ 2 * s) := by
        grw [card_conj_le]
        nlinarith [Nat.two_pow_pos (14 * n ^ 2 * s)]
    _ ≤ (2 ^ n) ^ 2 * 2 * 2 ^ (14 * n ^ 2 * s) := by gcongr; exact Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by rw [ha, hb]; ring_nf; omega)

private theorem precision_le : 𝔮 η ≤ 72 * n ^ 3 * s + leafCount η := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  obtain ⟨_, -, -, tame⟩ := htOn_coeffBound (K := K)
  have bound : A ≤ 2 ^ (18 * n ^ 2 * s) := (le_abs_self _).trans (mod_cast (tame_rat.1 (tame _ rfl)).2)
  have degree : (n + 1 : ℚ) ≤ 2 ^ n := mod_cast Nat.lt_two_pow_self
  have inv : η⁻¹ ≤ 2 ^ leafCount η := by
    rcases le_or_gt η 0 with h | h
    · exact (inv_nonpos.2 h).trans (by positivity)
    · exact inv_le_two_pow_of_leafCount h le_rfl
  have quotient : 8 * n ^ 2 * lip n B A ^ 2 * 2 ^ (n * B) * (2 ^ (n ^ 3 * (B + 1))) ^ 2 / η ≤ (2 ^ (3 +
      n * 2 + (18 * n ^ 2 * s + n * 2 + (B + 1) * n) * 2 + n * B + n ^ 3 * (B + 1) * 2 + leafCount η) : ℕ) := by
    rw [div_eq_mul_inv, lip]
    grw [inv, bound, degree, (le_add_of_nonneg_right zero_le_one).trans degree]
    exact le_of_eq (by push_cast; ring)
  grw [precision, Nat.size_le_size (Nat.ceil_le.2 quotient), Nat.size_pow, leafCount_primitive_le, ha, hb]
  ring_nf
  omega

seal approx in
private theorem length_approx (q : ℕ) : (approx (primPoly K) q).length = n := by
  obtain ⟨l, hl, near⟩ := exists_approx_primitive (K := K) q
  exact near.length_eq.trans (by simpa [Embeddings.card] using congrArg Multiset.card hl)

private theorem htOn_approx_primPoly (q : ℕ) : HtOn (q + 56 * n ^ 3 * s) (· ∈ approx (primPoly K) q) := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  have radius_le : 2 * radius (primPoly K) ≤ 2 ^ (2 + n + 4 * n * s) := by
    have sum := Finset.sum_le_card_nsmul .univ (fun i => (primPoly K i).natAbs) (2 ^ (4 * n * s)) fun i _ => by
      zify
      exact abs_primPoly_le' i
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sum
    have : 0 < 2 ^ n * 2 ^ (4 * n * s) := by positivity
    grw [radius, sum, show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self, pow_add, pow_add, mul_assoc (2 ^ 2)]
    omega
  refine htOn_approx.of_le ?_
  grw [level, Nat.size_le_size radius_le, Nat.size_pow, ha, hb]
  ring_nf
  omega

seal approx in
private theorem htOn_indPoly (c : Conjugation K) :
    HtOn (6 * n ^ 2 * (128 * n ^ 3 * s + leafCount η)) fun q => ∃ j, q = indPoly η c j := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  refine (htOn_lagrangeApprox abs_primPoly_le' ((htOn_approx_primPoly (𝔮 η)).mono fun _ => List.mem_of_mem_filter)
    ((List.length_filter_le ..).trans_eq (length_approx (𝔮 η)))).of_le ?_
  grw [precision_le, ha, hb]
  ring_nf
  omega

private theorem htOn_approxOne [Enumeration (Conjugation K)] (c : Conjugation K) :
    HtOn (7 * n ^ 2 * (128 * n ^ 3 * s + leafCount η)) (· = approxOne K η c) := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  rw [approxOne_eq]
  split
  · exact HtOn.one.of_le (Nat.zero_le _)
  obtain ⟨d, pos, hd, h⟩ := ((htOn_indPoly (η := η) c).ratCast'.dot (ν := Fin n) ((HtOn.elem γ).prod n)
    ((Fintype.card_fin n).trans_le Nat.lt_two_pow_self.le))
  have value := h (indValue η c) ⟨_, _, fun j => ⟨_, ⟨j, rfl⟩, rfl⟩,
    fun j => ⟨.replicate j γ, by simp, by simp, (List.prod_replicate ..).symm⟩, rfl⟩
  have half : Tame 2 1 ((1 / 2 : ℚ) : K) := (Tame.ratCast _).mono (by norm_num) (by norm_num)
  have mean := half.mul (value.add (value.aut c.1))
  simp only [Rat.smul_def]
  refine (HtOn.of_tame mean (by positivity) ((Nat.mul_le_mul_left _ hd).trans_eq (pow_succ' ..).symm)
    (by rw [one_mul, pow_succ 2, mul_two])).of_le ?_
  grw [leafCount_primitive_le, ha, hb]
  ring_nf
  omega

/-- The family has polynomially many bits; the powers of `n` are absorbed, as `8 n⁴ ≤ s`. -/
private theorem leafCount_approxOne_le [Enumeration (Conjugation K)] :
    leafCount (approxOne K η) ≤ leafCount (Enumeration.list : List (Conjugation K)) +
      8 * s * (16 * s ^ 2 + leafCount η) := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  have fourth := Described.dim_pow_four_le (1 : K)
  have family := leafCount_fun_le _ fun c => (htOn_approxOne (K := K) (η := η) c).leafCount_le_dim rfl
  grw [family, Enumeration.card_eq, card_conj_le]
  refine Nat.add_le_add_left ?_ _
  calc n * (2 * s + 6 * n * (7 * n ^ 2 * (128 * n ^ 3 * s + leafCount η) + 1))
      ≤ 8 * (8 * n ^ 4) * (2 * (8 * n ^ 4) * s * 8 + leafCount η) := by
        rw [ha, hb]
        ring_nf
        omega
    _ ≤ _ := by grw [fourth]; exact le_of_eq (by ring)

omit [Based K] in
private theorem leafCount_error_le [GaloisOverReal K] :
    leafCount (1 / (8 * conjugationCount K) : ℚ) ≤ 4 * (3 + n) + 2 * 0 + 8 := by
  have count : conjugationCount K ≤ n := conjCount_le
  have pos : 1 ≤ conjugationCount K := one_le_conjCount
  refine leafCount_rat_le_of_le (k := 0) ((Rat.den_le_of_mul_eq (d := 8 * conjugationCount K) (z := 1) (by omega)
    (by push_cast; exact mul_one_div_cancel (by positivity))).trans ?_) ?_
  all_goals logs

theorem htOn_omega [Enumeration (Conjugation K)] [GaloisOverReal K] :
    HtOn (n ^ 2 * (144 * s ^ 2)) fun x => ∃ c, x = omega K c := by
  obtain ⟨a, b, ha, hb⟩ := exists_degree_eq_succ K
  refine ((HtOn.biUnion (l := Finset.univ.toList) fun c _ => htOn_approxOne c).mono
    fun _ ⟨c, e⟩ => ⟨c, by simp, e⟩).of_le ?_
  calc _ ≤ n ^ 2 * (144 * (8 * n ^ 4) * s) := by
        grw [Finset.length_toList, Finset.card_univ, card_conj_le, leafCount_error_le, ha, hb]
        ring_nf
        omega
    _ ≤ _ := by grw [Described.dim_pow_four_le (1 : K)]; exact le_of_eq (by ring)

end One

/-! ## The time -/

section Time

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
  [∀ i, Enumeration (Conjugation (K i))] {η : Γ.ι → ℚ}

/-- The sets `S_c`; the bound in the test is computed once. -/
private theorem poly_sets {d B : Γ.ι → ℕ} {P : ∀ i, Conjugation (K i) → Fin (d i) → ℚ} {z : Γ.ι → List QI}
    (hd : PolyU Γ d) (hB : PolyU Γ B) (hP : Poly Γ P) (hz : Poly Γ z) :
    Poly Γ fun i c => (z i).filter (inSet (B i) (P i c)) := by
  have bound : Poly Γ fun i => ((2 ^ (d i ^ 2 * (B i + 1)) : ℚ)⁻¹ / 2) ^ 2 := by poly
  refine bound.share ?_
  keep bound
  have test : Poly ((Γ.all fun i => Conjugation (K i)).ext (fun _ => QI) fun p w => w ∈ z p.1)
      fun p => (value (P p.1.1 p.1.2.1) p.2.1 - star p.2.1).sq := by poly
  exact .lam hP.enum_of_fun (hz.weaken.list_filter (test.rat_le bound.weaken.weaken).decide)

@[poly] private theorem un_precision {d B : Γ.ι → ℕ} {A : Γ.ι → ℚ} (hd : PolyU Γ d) (hB : PolyU Γ B) (hA : Poly Γ A)
    (hη : Poly Γ η) : PolyU Γ fun i => precision (d i) (B i) (A i) (η i) :=
  Poly.un_size (by poly)

variable (h1 : Poly Γ fun i => (1 : K i))
include h1

section
variable {x : ∀ i, K i} (hk : PolyEnum Γ fun i => Conjugation (K i)) (powers : Poly Γ fun i => powerMat (x i))
include hk powers

/-- The polynomials `P_c`; the matrix of the powers is inverted once. -/
private theorem poly_conjPoly (hx : Poly Γ x) : Poly Γ fun i => conjPoly (x i) :=
  powers.matrix_inv.share fun inverse => .lam hk.weaken
    (.mulVec (.const 1) inverse.weaken (TableAlg.poly_coord (poly_conj_apply h1.weaken⁺ .var hx.weaken⁺)))

/-- The values `Ẽ_c(x)`, from the coordinates of the powers of `x`. -/
private theorem poly_values {E : ∀ i, Conjugation (K i) → Fin (finrank ℚ (K i)) → ℚ} (hE : Poly Γ E) :
    Poly Γ fun i c => ∑ j, (E i c j : K i) * x i ^ (j : ℕ) := by
  refine .lam hk ((poly_elt h1.weaken (.mulVec (.const 1) powers.weaken (hE.weaken.app .var))).congr fun p => ?_)
  rw [powerMat_mulVec, elt_coordQ]

end

private derive_poly coeffBound

/-- The elements `(ω'_c + c(ω'_c)) / 2`. -/
private theorem poly_means {x : ∀ i, Conjugation (K i) → K i} (hx : Poly Γ x) :
    Poly Γ fun i (c : Conjugation (K i)) => (1 / 2 : ℚ) • (x i c + c.1 (x i c)) := by
  have hk := hx.enum_of_fun
  poly

/-- Lemma 29.8(b): the time of the algorithm. -/
theorem feas_approxText [Pace] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hk : PolyEnum Γ fun i => Conjugation (K i)) (hη : Poly Γ η) : Feas Γ ans fun i => approxText (K i) (η i) := by
  refine .resize_sure (.ite (by poly) (by poly) ?_) (.of_le (P := fun i => (· = approxOne (K i) (η i)))
    (by poly [hk.leafCount]) fun _ _ e => e ▸ leafCount_approxOne_le) fun _ => sure_approxText
  enter several
  keep index := poly_separating h1
  keep element : Poly Γ fun i => candidate (K i) (separating (K i)) := poly_primitive_of h1 index
  keep coeffs := poly_charCoeffs h1 element
  refine .share (poly_powerMat element) ?_
  keep powers
  keep conj := poly_conjPoly h1 hk powers element
  keep zeros := by poly
  keep sets := poly_sets (un_degree h1) element.un_leafCount conj zeros
  keep lagrange := .lam hk (poly_lagrangeApprox coeffs.weaken (sets.weaken.app .var))
  keep values := poly_values h1 hk powers lagrange
  exact .step _ (poly_means h1 values)

end Time

/-- The family `ω` has the properties that Definition 29.9 asks. -/
theorem isOmega_omega {K : Type} [Field K] [NumberField K] [GaloisOverReal K] [Based K] [Enumeration (Conjugation K)] :
    IsOmega (embV (omega K)) := by
  simpa [IsOmega, omega] using nearOne_approxOne (K := K) (η := 1 / (8 * conjugationCount K)) (by positivity) le_rfl

/-- The family `ω` is computed first; the rest of the algorithm reads it. -/
theorem feas_after_omega {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
    [∀ i, Enumeration (Conjugation (K i))] {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S} {β : Γ.ι → Type}
    [∀ i, Enc (β i)] {t : ∀ i, (Conjugation (K i) → K i) → Alg S (β i)} (h1 : Poly Γ fun i => (1 : K i))
    (hk : PolyEnum Γ fun i => Conjugation (K i))
    (h : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → (Poly Δ fun j => omega (K (φ j))) →
      Feas Δ (fun _ => ans) fun j => t (φ j) (omega (K (φ j)))) :
    Feas Γ (fun _ => ans) fun i => (approxText (K i) (1 / (8 * conjugationCount (K i)))).bind (t i) :=
  .bind_share (feas_approxText h1 hk (by poly)) (fun _ => sure_approxText) (h Ctx.Le.refl.ext)

/-- `b_ω(x, x) ≤ 9/8 ‖x‖² ≤ 9/8 n ‖x‖_∞²`, and `‖x‖_∞ ≤ 2^m`. -/
theorem traceForm_omega_le {K : Type} [Field K] [NumberField K] [GaloisOverReal K] [Based K]
    [Enumeration (Conjugation K)] {x : K} {m : ℕ} (h : HtOn m (· = x)) :
    traceForm (omega K) x x ≤ 2 ^ (finrank ℚ K + 2 * m + 1) := by
  obtain ⟨_, -, -, tame⟩ := h
  have norm : canonicalNorm x ≤ √(finrank ℚ K) * 2 ^ m :=
    canonicalNorm_le_sqrt_mul fun v => (norm_le_house x _).trans (mod_cast (tame x rfl).nrm)
  rw [← Rat.cast_le (K := ℝ)]
  calc (traceForm (omega K) x x : ℝ) ≤ 9 / 8 * (√(finrank ℚ K) * 2 ^ m) ^ 2 := by
        grw [(isOmega_omega.traceForm_bounds x).2, norm]
    _ ≤ _ := by logs [finrank_pos (R := ℚ) (M := K)]

end QL.NumberFields
