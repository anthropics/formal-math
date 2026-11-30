/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.Accuracy
public import QL.P03.Decoding.Advice
public import QL.P03.PartOne.Bridge
public import QL.P03.Quotient.Run
import QL.Data.Matrix.Definite
import QL.Algo.Lattice.Routines
import QL.P03.Quotient.Gaussian
import QL.P03.Estimate.ReduceTime
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Rat.Reduce
import QL.Data.ZModule.Vectors
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Matrix.Inverse
public import QL.Run.Inside.Det

/-! # Paper 3, Theorem 5.1: the choice of `ζ`; preprocessing in finite precision -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Matrix Real Euclid Alg

/-! ## Symmetric Gaussian elimination -/

section
variable {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ)

/-- The basis after the pivots in `u`. -/
@[expose] def elimAfter (u : List (Fin k)) : Fin k → Fin k → ℚ := u.foldl (elimStep A) fun j => Pi.single j 1

variable {A} {v : Fin k → Fin k → ℚ} {a : Fin k}

private theorem elimAfter_concat (u : List (Fin k)) (a : Fin k) :
    elimAfter A (u ++ [a]) = elimStep A (elimAfter A u) a := by
  simp [elimAfter]

private theorem quad_sub_smul (hA : A.IsSymm) (x y : Fin k → ℚ) (c : ℚ) :
    quad A (x - c • y) = quad A x - 2 * c * A.bilin y x + c ^ 2 * quad A y := by
  rw [quad_sub hA, quad_smul_vec, map_smul, hA.bilin_comm x y, smul_eq_mul]
  ring

private theorem quad_negAt (hA : A.IsSymm) {x} (h : negAt A v a = some x) : quad A x < 0 := by
  unfold negAt at h
  split_ifs at h with neg
  · exact Option.some.inj h ▸ neg
  · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨zero, ne⟩ : quad A (v a) = 0 ∧ A.bilin (v a) (v j) ≠ 0 := by simpa using List.find?_some hj
    rw [quad_sub_smul hA, zero, mul_right_comm, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ne)]
    linarith

private theorem of_negAt (h : negAt A v a = none) :
    0 ≤ quad A (v a) ∧ (quad A (v a) = 0 → ∀ j, A.bilin (v a) (v j) = 0) := by
  unfold negAt at h
  split_ifs at h with neg
  refine ⟨not_lt.1 neg, fun zero j => ?_⟩
  simpa [zero] using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) j (List.mem_finRange j)

/-- A step with a nonnegative pivot splits off a nonnegative square. -/
private theorem quad_elimStep_le (hA : A.IsSymm) (h : 0 ≤ quad A (v a)) (x : Fin k → ℚ) :
    quad A (∑ j, x j • elimStep A v a j) ≤ quad A (∑ j, x j • v j) := by
  have split : ∑ j, x j • elimStep A v a j =
      ∑ j, x j • v j - (A.bilin (v a) (∑ j, x j • v j) / quad A (v a)) • v a := by
    simp only [elimStep, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, bilin_apply, mulVec_sum,
      dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  rw [split, quad_sub_smul hA]
  generalize A.bilin (v a) _ = y
  rcases h.eq_or_lt with zero | pos
  · simp [← zero]
  · have square : y / quad A (v a) * y = (y / quad A (v a)) ^ 2 * quad A (v a) := by field_simp
    nlinarith [mul_nonneg (sq_nonneg (y / quad A (v a))) h]

/-- While no vector is found, the rows of the pivots vanish and the form splits off squares. -/
private theorem elimAfter_spec (hA : A.IsSymm) (u : List (Fin k))
    (h : ∀ s a t, u = s ++ a :: t → negAt A (elimAfter A s) a = none) :
    (∀ a ∈ u, ∀ j, A.bilin (elimAfter A u a) (elimAfter A u j) = 0) ∧
      ∀ x : Fin k → ℚ, quad A (∑ j, x j • elimAfter A u j) ≤ quad A x := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨nofun, fun x => le_of_eq (congrArg _ (by ext; simp [elimAfter, Finset.sum_apply, Pi.single_apply]))⟩
  | append_singleton u a ih =>
    obtain ⟨rows, le⟩ := ih fun s b t e => h s b (t ++ [a]) (by simp [e])
    obtain ⟨nonneg, row⟩ := of_negAt (h u a [] rfl)
    rw [elimAfter_concat]
    generalize elimAfter A u = v at *
    refine ⟨fun b hb j => ?_, fun x => (quad_elimStep_le hA nonneg x).trans (le x)⟩
    rcases List.mem_append.1 hb with hb | hb
    · simp [elimStep, map_sub, map_smul, hA.bilin_comm (v a) (v b), rows b hb]
    · obtain rfl := List.mem_singleton.1 hb
      by_cases zero : quad A (v b) = 0
      · simp [elimStep, zero, row zero]
      · have pivot : elimStep A v b b = 0 := by simp [elimStep, bilin_self, zero]
        simp [pivot]

/-- No vector has been found at the pivots in `u`, and `v` is the basis after them. -/
private def Eliminated (A : Matrix (Fin k) (Fin k) ℚ) (u : List (Fin k)) (v : Fin k → Fin k → ℚ) : Prop :=
  v = elimAfter A u ∧ ∀ s a t, u = s ++ a :: t → negAt A (elimAfter A s) a = none

private theorem Eliminated.nil : Eliminated A [] fun j => Pi.single j 1 := ⟨rfl, by simp⟩

private theorem Eliminated.step {u} (h : Eliminated A u v) {S : Interface} {ans : AllowedAnswers S} {l} :
    (Alg.step l ((negAt A v a).elim (.inl (elimStep A v a)) .inr)).Sure ans
      (Sum.elim (Eliminated A (u ++ [a])) fun x => negAt A v a = some x) := by
  obtain ⟨rfl, before⟩ := h
  refine .step ?_
  cases found : negAt A (elimAfter A u) a with
  | some x => rfl
  | none =>
    refine ⟨(elimAfter_concat ..).symm, fun s b t e => ?_⟩
    obtain rfl | ⟨t, c, rfl⟩ := t.eq_nil_or_concat
    · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' e rfl
      exact found
    · exact before s b t (List.append_inj' (t₁ := [a]) (t₂ := [c]) (by simpa using e) rfl).1

theorem asks_eliminate {S : Interface} {ans : AllowedAnswers S} {ok} : (eliminate A).Asks ans ok :=
  .bind (.forEachUntil ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => .step) fun _ _ => .pure

/-- If the form is not positive semidefinite, the elimination finds a vector at which it is negative. -/
theorem sure_eliminate (hA : A.IsSymm) (h : ¬A.PosSemidef) {S : Interface} {ans : AllowedAnswers S} :
    (eliminate A).Sure ans (quad A · < 0) := by
  refine .bind (.forEachUntil (P := (quad A · < 0)) (Eliminated A) .nil fun u a _ v _ hu => hu.step.mono ?_) ?_
  · rintro (_ | _) found
    exacts [found, quad_negAt hA found]
  rintro (v | x) out
  · obtain ⟨rows, le⟩ := elimAfter_spec hA (List.finRange k) out.2
    have zero (x : Fin k → ℚ) : quad A (∑ j, x j • elimAfter A (List.finRange k) j) = 0 := by
      simp only [quad_apply, mulVec_sum, dotProduct_sum, sum_dotProduct, mulVec_smul, dotProduct_smul, smul_dotProduct]
      exact Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _
        (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (rows i (List.mem_finRange i) j))
    exact (h (.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian, IsSymm] using hA)
      fun x => (zero x).ge.trans (le x))).elim
  · exact .pure out

/-- The rows of `A` in `S` and those of the identity matrix outside `S`. -/
private def mixed (A : Matrix (Fin k) (Fin k) ℚ) (S : Finset (Fin k)) : Matrix (Fin k) (Fin k) ℚ :=
  of fun r c => if r ∈ S then A r c else if r = c then 1 else 0

private theorem mixed_mulVec (S : Finset (Fin k)) (x : Fin k → ℚ) (r) :
    (mixed A S *ᵥ x) r = if r ∈ S then (A *ᵥ x) r else x r := by
  by_cases h : r ∈ S <;> simp [mixed, mulVec, dotProduct, h]

/-- The sizes: the basis vectors solve linear systems with rows of `A` and of the identity matrix. -/
private theorem exists_mixed (u : List (Fin k)) : ∃ S, (∀ x, mixed A S *ᵥ x = 0 → x = 0) ∧
    ∀ j r, (mixed A S *ᵥ elimAfter A u j) r = if r ∈ S then 0 else if r = j then 1 else 0 := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨∅, fun x h => funext fun r => by simpa [mixed_mulVec] using congrFun h r,
      fun j r => by simp [mixed_mulVec, elimAfter, Pi.single_apply]⟩
  | append_singleton u a ih =>
    obtain ⟨S, inj, h⟩ := ih
    rw [elimAfter_concat]
    generalize elimAfter A u = v at *
    by_cases zero : quad A (v a) = 0
    · exact ⟨S, inj, by simpa [elimStep, zero] using h⟩
    simp only [mixed_mulVec] at h
    have inside j r (hr : r ∈ S) : (A *ᵥ v j) r = 0 := by simpa [hr] using h j r
    have outside j r (hr : r ∉ S) : v j r = if r = j then 1 else 0 := by simpa [hr] using h j r
    have bilin_eq (x : Fin k → ℚ) (hx : ∀ r ∈ S, (A *ᵥ x) r = 0) :
        A.bilin (v a) x = if a ∈ S then 0 else (A *ᵥ x) a := by
      rw [bilin_apply, dotProduct, Finset.sum_eq_single a (fun r _ ne => ?_) (by simp)]
      · split_ifs with ha <;> simp [ha, hx, outside]
      · by_cases hr : r ∈ S <;> simp [hr, hx, outside, ne]
    have new : a ∉ S := fun ha => zero (by simpa [ha, bilin_self] using bilin_eq _ (inside a))
    simp only [new, ite_false] at bilin_eq
    have pivot : (A *ᵥ v a) a = quad A (v a) := (bilin_eq _ (inside a)).symm
    refine ⟨insert a S, fun x hx => ?_, fun j r => ?_⟩
    · have hx r := (mixed_mulVec _ x r).symm.trans (congrFun hx r)
      have multiple : x - x a • v a = 0 := by
        refine inj _ (funext fun r => ?_)
        rw [mixed_mulVec]
        by_cases hr : r ∈ S
        · simpa [hr, mulVec_sub, mulVec_smul, inside] using hx r
        · by_cases e : r = a
          · simp [e, new, outside]
          · simpa [hr, e, outside] using hx r
      have row := hx a
      rw [sub_eq_zero.1 multiple] at row ⊢
      simp_all [mulVec_smul]
    · rw [mixed_mulVec, elimStep, bilin_eq _ (inside j)]
      by_cases e : r = a
      · simp [e, mulVec_sub, mulVec_smul, pivot, zero]
      · by_cases hr : r ∈ S <;> simp [e, hr, mulVec_sub, mulVec_smul, inside, outside]

private theorem exists_elimAfter_eq (u : List (Fin k)) :
    ∃ S, elimAfter A u = fun j => (mixed A S)⁻¹ *ᵥ fun r => if r ∈ S then 0 else if r = j then 1 else 0 := by
  obtain ⟨S, inj, h⟩ := exists_mixed (A := A) u
  have unit : IsUnit (mixed A S) :=
    mulVec_injective_iff_isUnit.1 fun x y e => sub_eq_zero.1 (inj _ (by rw [mulVec_sub, e, sub_self]))
  refine ⟨S, funext fun j => ?_⟩
  rw [← funext (h j), inv_mulVec_cancel _ ((isUnit_iff_isUnit_det _).1 unit)]

end

section
variable {Γ : Ctx} {k : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ}

derive_poly negAt elimStep

@[poly] theorem feas_eliminate {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} (hk : PolyEnum Γ fun i => Fin (k i)) (h : Poly Γ A) : Feas Γ ans fun i => eliminate (A i) := by
  have sets : Small Γ (fun i => Finset (Fin (k i))) fun _ _ => True :=
    .of_le hk.leafCount fun _ _ _ => leafCount_finset_le_enum _
  refine .bind (.forEachUntil (fun i => Eliminated (A i)) (fun _ => .nil) (fun _ _ _ _ _ _ _ hu => hu.step _)
    ((sets.image (f := fun i S j => (mixed (A i) S)⁻¹ *ᵥ fun r => if r ∈ S then 0 else if r = j then 1 else 0)
      (by poly [mixed])).mono ?_) (by poly) (by poly) (.step _ (by poly))) (.pure (by poly))
  rintro i _ ⟨u, -, -, rfl, -⟩
  simpa [elimAfter] using exists_elimAfter_eq u

end

/-! ## The vector `𝐰` -/

section
variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ)

derive_poly scaleFor

theorem feas_choose {Γ : Ctx} {n k : Γ.ι → ℕ} {τ2 δ : Γ.ι → ℚ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ}
    {g : ∀ i, List (Fin (k i) → ℚ)} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} (hn : PolyU Γ n) (hτ : Poly Γ τ2) (hδ : Poly Γ δ) (hG : Poly Γ G) (hg : Poly Γ g)
    (h₀ : PolyU Γ fun i => hZero (n i) (τ2 i) (δ i)) : Feas Γ ans fun i => choose (n i) (τ2 i) (δ i) (G i) (g i) := by
  have hk := hG.enum_of_matrix
  have form : Poly Γ fun i => testForm (n i) (δ i) (G i) (g i) :=
    (checkS.poly hg hk.un).matrix_sub (.smul_matrix (by poly) hG)
  poly [choose]

theorem asks_choose {S : Interface} {ans : AllowedAnswers S} {ok k G} {g : List (Fin k → ℚ)} :
    (choose n τ2 δ G g).Asks ans ok := by
  refine .step_bind (.step_bind ?_)
  split
  exacts [.pure, .bind asks_eliminate fun _ _ => .step_bind (.step_bind .pure)]

variable {B τ2 δ} {ψ : Rep ℚ n} {g : List (Fin ψ.k → ℚ)}

/-- The matrix of the test for `θ' = 0.9 θ`. -/
private theorem testForm_eq (G) : testForm n δ G g =
    checkS (List.ofFn fun i : Fin g.length => g[i]) - (0.9 * theta n δ) ^ 2 • G := by
  rw [testForm, mul_pow, show (List.ofFn fun i : Fin g.length => g[i]) = g from List.ofFn_getElem]
  norm_num

private theorem quad_testForm (hd : Data B τ2) (hψ : ψ.Valid) (x : ψ.V B τ2) :
    quad ((testForm n δ (ψ.gram B τ2)⁻¹ g).map (Rat.castHom ℝ)) (Sp.co x) =
      ‖rowMap (ψ.rows B τ2 g) x‖ ^ 2 - (0.9 * (theta n δ : ℚ) * ‖x‖) ^ 2 := by
  rw [testForm_eq, Rep.quad_checkS_sub hd hψ, Rat.cast_mul, Rat.cast_ofScientific]

private theorem scaleFor_mem {c : ℚ} (hc : 0 < c) : (scaleFor c ^ 2 * c : ℝ) ∈ Set.Icc 0.46 0.49 := by
  have root_pos : 0 < √(c : ℝ) := by positivity
  have root_le : √c ≤ 2 ^ ⌈c⌉₊.size := sqrt_le_iff.2 ⟨by positivity,
    le_trans (mod_cast Nat.le_two_pow_size_ceil c) (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)⟩
  have near : |scaleFor c - √0.475 / √c| ≤ 2⁻¹ ^ (⌈c⌉₊.size + 8) := by
    simpa [scaleFor, rootMul, sqrt_div (show (0 : ℝ) ≤ 0.475 by norm_num)]
      using app_spec (((1 : ℚ) : ℝ) * √((0.475 / c : ℚ) : ℝ)) (⌈c⌉₊.size + 8)
  have near' : |scaleFor c * √c - √0.475| ≤ 1 / 256 := by
    rw [← div_mul_cancel₀ √0.475 root_pos.ne', ← sub_mul, abs_mul, abs_of_pos root_pos]
    grw [near, root_le, add_comm, half_pow_add]
    norm_num
  have lower : 0.689 ≤ √0.475 := le_sqrt_of_sq_le (by norm_num)
  have upper : √0.475 ≤ 0.69 := sqrt_le_iff.2 (by norm_num)
  rw [← sq_sqrt (show (0 : ℝ) ≤ c by positivity), ← mul_pow]
  obtain ⟨_, _⟩ := abs_le.1 near'
  constructor <;> nlinarith

private theorem abs_roundVec_sub_le (h : ℕ) {k : ℕ} (x : Fin k → ℚ) (i) : |(roundVec h x i : ℝ) - x i| ≤ (2 ^ h)⁻¹ := by
  have bound : |roundVec h x i - x i| ≤ (2 ^ h)⁻¹ := (abs_nearPlaces_sub_le h (x i)).trans (by logs)
  simpa using (Rat.cast_le (K := ℝ)).2 bound

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} {g : Fin m → V}

/-- `‖Ĝ‖ ≤ √m / 2` -/
private theorem norm_rowMap_le (h : ∀ i, ‖g i‖ ≤ 1 / 2) (x : V) : ‖rowMap g x‖ ≤ 1 / 2 * √m * ‖x‖ := by
  have entry (i) : rowMap g x i ^ 2 ≤ (1 / 2 * ‖x‖) ^ 2 := by
    grw [← sq_abs, rowMap_apply, abs_real_inner_le_norm, h i]
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [EuclideanSpace.real_norm_sq_eq, Finset.sum_le_card_nsmul _ _ _ fun i _ => entry i, mul_right_comm, mul_pow _ √m,
    sq_sqrt m.cast_nonneg]
  simp [mul_comm]

/-- From `ζ₀` to `ζ`, with `ε₀ = θ / (8 √M) < 0.005`. -/
private theorem perturb (h : ∀ i, ‖g i‖ ≤ 1 / 2) {θ M : ℝ} (hθ : θ ∈ Set.Ioc 0 (1 / 9)) (hM : 8 ≤ M) (hm : m ≤ M)
    {ζ ζ₀ : V} (norm₀ : ‖ζ₀‖ ^ 2 ∈ Set.Icc 0.46 0.49) (short₀ : ‖rowMap g ζ₀‖ < 0.9 * θ * ‖ζ₀‖)
    (near : ‖ζ - ζ₀‖ ≤ θ / (8 * √M) * ‖ζ₀‖) : 0.45 ≤ ‖ζ‖ ^ 2 ∧ ‖ζ‖ ^ 2 ≤ 0.5 ∧ ‖rowMap g ζ‖ < θ * ‖ζ‖ := by
  obtain ⟨θ_pos, θ_le⟩ := hθ
  obtain ⟨lower, upper⟩ := norm₀
  have root : 2.8 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have large : 0.6 ≤ ‖ζ₀‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have image : ‖rowMap g ζ‖ - ‖rowMap g ζ₀‖ ≤ θ / 16 * ‖ζ₀‖ :=
    calc _ ≤ ‖rowMap g (ζ - ζ₀)‖ := map_sub (rowMap g) ζ ζ₀ ▸ norm_sub_norm_le ..
      _ ≤ 1 / 2 * √M * (θ / (8 * √M) * ‖ζ₀‖) := by grw [norm_rowMap_le h, hm, near]
      _ = _ := by field_simp; norm_num
  have small : θ / (8 * √M) < 0.005 := by grw [θ_le, ← root]; norm_num
  generalize θ / (8 * √M) = ε₀ at near small
  grw [← abs_norm_sub_norm_le, abs_le] at near
  obtain ⟨below, above⟩ : (1 - ε₀) * ‖ζ₀‖ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ (1 + ε₀) * ‖ζ₀‖ := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · calc 0.45 ≤ (1 - 0.005) ^ 2 * 0.46 := by norm_num
      _ ≤ ((1 - 0.005) * ‖ζ₀‖) ^ 2 := by grw [mul_pow, lower]
      _ ≤ ‖ζ‖ ^ 2 := by
          gcongr
          grw [← below, small]
  · calc ‖ζ‖ ^ 2 ≤ ((1 + 0.005) * ‖ζ₀‖) ^ 2 := by
          gcongr
          grw [above, small]
      _ ≤ (1 + 0.005) ^ 2 * 0.49 := by grw [mul_pow, upper]
      _ ≤ 0.5 := by norm_num
  · calc ‖rowMap g ζ‖ ≤ (0.9 * θ + θ / 16) * ‖ζ₀‖ := by linarith
      _ < θ * (1 - ε₀) * ‖ζ₀‖ := by gcongr; nlinarith
      _ ≤ θ * ‖ζ‖ := by grw [mul_assoc, below]

end

/-- The vector `ζ₀ = τ s x₀`. -/
private theorem scaled_spec (hd : Data B τ2) (hr : Range n δ) (hψ : ψ.Valid)
    {x₀} (neg : quad (testForm n δ (ψ.gram B τ2)⁻¹ g) x₀ < 0)
    {ζ₀} (hζ : ζ₀ = ψ.zeta B τ2 (scaleFor (τ2 * quad (ψ.gram B τ2)⁻¹ x₀) • x₀)) :
    ‖ζ₀‖ ^ 2 ∈ Set.Icc 0.46 0.49 ∧ ‖rowMap (ψ.rows B τ2 g) ζ₀‖ < 0.9 * (theta n δ : ℚ) * ‖ζ₀‖ := by
  have short : ‖rowMap (ψ.rows B τ2 g) (ψ.zeta B τ2 x₀)‖ < 0.9 * (theta n δ : ℚ) * ‖ψ.zeta B τ2 x₀‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (sub_neg.1 ((quad_testForm hd hψ _).symm.trans_lt ?_))
    rw [Rep.zeta, Sp.co_of, quad_smul_vec]
    exact mul_neg_of_pos_of_neg (pow_pos hd.sqrt_pos 2)
      ((quad_map (Rat.castHom ℝ) ..).trans_lt (Rat.cast_lt_zero.2 neg))
  have pos : 0 < ‖ψ.zeta B τ2 x₀‖ := norm_pos_iff.2 fun zero => by simp [zero] at short
  have normSq := Rep.normSq_zeta hd hψ x₀
  generalize τ2 * quad (ψ.gram B τ2)⁻¹ x₀ = c at *
  have mem := scaleFor_mem (c := c) (Rat.cast_pos.1 ((pow_pos pos 2).trans_eq normSq))
  obtain rfl : ζ₀ = (scaleFor c : ℝ) • ψ.zeta B τ2 x₀ := by
    rw [hζ, Rep.zeta, Rep.zeta, ← map_smul, smul_comm]
    simp [Pi.smul_def]
  have ne : 0 < ‖(scaleFor c : ℝ)‖ := norm_pos_iff.2 fun zero => by norm_num [zero] at mem
  refine ⟨by rwa [norm_smul, mul_pow, normSq, norm_eq_abs, sq_abs, re_rat], ?_⟩
  rw [map_smul, norm_smul, norm_smul, mul_left_comm]
  gcongr

/-- `‖ζ - ζ₀‖ ≤ 2^(2n) τ √k 2^(-h₀)` -/
private theorem norm_zeta_roundVec_sub_le (hd : Data B τ2) (hψ : ψ.Valid) {y}
    (he : EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ y) (h : ℕ) (x : Fin ψ.k → ℚ) :
    ‖ψ.zeta B τ2 (roundVec h x) - ψ.zeta B τ2 x‖ ≤ 2 ^ (2 * n) * √τ2 * √ψ.k * (2 ^ h)⁻¹ := by
  have pd := Rep.posDef_G hd hψ
  have entry j : Sp.co (ψ.zeta B τ2 (roundVec h x) - ψ.zeta B τ2 x) j ^ 2 ≤ (√τ2 * (2 ^ h)⁻¹) ^ 2 := by
    simp only [Rep.zeta, map_sub, Sp.co_of, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, re_rat, ← mul_sub, mul_pow]
    grw [← sq_abs (_ - _), abs_roundVec_sub_le]
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [Sp.normSq_eq pd, he.quad_inv_le pd (by positivity), Finset.sum_le_card_nsmul _ _ _ fun j _ => entry j,
    Finset.card_fin, nsmul_eq_mul]
  simp only [mul_pow, sq_sqrt ψ.k.cast_nonneg]
  exact le_of_eq (by ring)

/-- `2^(2n) τ √k 2^(-h₀) ≤ ε₀ ‖ζ₀‖` for `ε₀ = θ / (8 √m̄)`, by the choice of `h₀`. -/
private theorem rounding_le (hr : Range n δ) {x : ℝ} (large : 0.6 ≤ x) :
    2 ^ (2 * n) * √τ2 * √ψ.k * (2 ^ hZero n τ2 δ)⁻¹ ≤ (theta n δ : ℚ) / (8 * √(mbar n δ)) * x := by
  have θ_pos : (0 : ℝ) < (theta n δ : ℚ) := hr.re_theta_pos
  have hM : (8 : ℝ) ≤ mbar n δ := mod_cast hr.eight_le_mbar
  have hn : (0 : ℝ) < n := mod_cast hr.one_le
  have rank : √ψ.k ≤ √n := sqrt_le_sqrt (mod_cast ψ.le)
  grw [rank, sqrt_le_two_pow_hTau, ← hr.le_two_pow_hZero, ← large, sqrt_mul hn.le]
  simp only [pow_add]
  field_simp
  norm_num

/-- The step «The choice of ζ»; `‖ζ - ζ₀‖ ≤ ε₀ ‖ζ₀‖` by the lower bound of Lemma 11.1 and the choice of `h₀`. -/
theorem sure_choose (hd : Data B τ2) (hr : Range n δ) (hψ : ψ.Valid) {y} (he : EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ y)
    (hg : g.length ≤ mbar n δ) (hg' : ∀ x ∈ g, ‖ψ.row B τ2 x‖ ≤ 1 / 2) {S : Interface} {ans : AllowedAnswers S} :
    (choose n τ2 δ (ψ.gram B τ2)⁻¹ g).Sure ans fun o =>
      chooseAns B τ2 δ ⟨ψ, (ψ.gram B τ2)⁻¹, g⟩ o ∧ ∀ w ∈ o, Dyadic (hZero n τ2 δ) w := by
  have θ_pos : (0 : ℝ) < (theta n δ : ℚ) := hr.re_theta_pos
  refine .step_bind (.step_bind ?_)
  split <;> rename_i hA <;> simp only [decide_eq_true_eq] at hA
  · have expands := (Rep.posSemidef_checkS_sub_iff hd hψ _ (by positivity [hr.theta_pos])).1 (testForm_eq _ ▸ hA)
    rw [Rat.cast_mul, Rat.cast_ofScientific] at expands
    exact .pure ⟨expands, nofun⟩
  have symm : (testForm n δ (ψ.gram B τ2)⁻¹ g).IsSymm := testForm_eq _ ▸ Rep.isSymm_checkS_sub hd hψ ..
  refine .bind (sure_eliminate symm hA) fun x₀ neg => .step_bind (.step_bind (.pure
    ⟨?_, by rintro _ ⟨⟩ j; exact ⟨_, rfl⟩⟩))
  obtain ⟨norm₀, short₀⟩ := scaled_spec hd hr hψ neg rfl
  have hM : (8 : ℝ) ≤ mbar n δ := mod_cast hr.eight_le_mbar
  refine perturb (fun i => hg' _ (List.getElem_mem _)) ⟨θ_pos, hr.re_theta_le⟩ hM (mod_cast hg) norm₀ short₀ ?_
  have large := le_of_sq_le_sq (a := 0.6) (le_trans (by norm_num) norm₀.1) (norm_nonneg _)
  exact (norm_zeta_roundVec_sub_le hd hψ he ..).trans (rounding_le hr large)

end

/-! ## Theorem 5.1 (a) and (b): preprocessing in finite precision -/

variable {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ ε : ℚ)

/-- A short vector of `L*` or a good string. -/
@[expose] def PrepGood (D : Grid p n → PMF Bool) : PrepOut n p → Prop
  | none => False
  | some (.inl d) => ShortDual B (√(kappa n δ) / √τ2) d
  | some (.inr s) => s.Good D

/-- The string is formed from the input. -/
@[expose] def PrepFrom : PrepOut n p → Prop
  | some (.inr s) => s.B = B ∧ s.τ2 = τ2 ∧ s.δ = δ
  | _ => True

/-- A bound that is polynomial in `n`, `1/δ` and `log (1/ε)`. -/
@[expose] def prepRuns (n : ℕ) (δ ε : ℚ) : ℕ := decodeRuns n δ * (1 + ⌈1 / ε⌉₊.size)

/-- The bound of (11.3), `O(n^7 δ⁻¹ ℓ^(3/2) (ℓ + log (1/ε)))`. -/
@[expose] noncomputable def prepCalls (n : ℕ) (δ ε : ℚ) : ℝ :=
  10 ^ 12 * n ^ 7 / δ * ell n δ ^ (3 / 2 : ℝ) * (ell n δ + log (1 / ε))

/-- The hypotheses on the input. -/
@[sign] structure Input : Prop where
  data : Data B τ2
  range : Range n δ
  pos : 0 < ε
  lt_one : ε < 1

variable {B τ2 δ ε} {D : Grid p n → PMF Bool} {hn : 0 < n}

private theorem lllAns_lllRat (hd : Data B τ2) (ψ : Rep ℚ n) : lllAns B τ2 ψ (lllRat (ψ.gram B τ2))ᵀ := by
  intro h
  have pd := Rep.posDef_gram hd h
  obtain ⟨unit, red⟩ := lllRat_spec pd
  have gram : (ψ.change (lllRat (ψ.gram B τ2))ᵀ).gram B τ2 = rowsGram (ψ.gram B τ2) (lllRat (ψ.gram B τ2)) :=
    (Rep.gram_change _).trans (rowsGram_eq ..).symm
  refine lllAns_of_isLLL hd h (by rwa [det_transpose]) (by rw [Rep.G, gram]; exact isLLL_map_ratCast.2 red)
    (fun i => ?_) h
  have : Nonempty (Fin ψ.k) := ⟨ψ.first⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖)
  rw [maxGramSchmidtNorm, ← hj, Rep.normSq_gs hd h, Rep.G, gsSq_map, gram]
  refine re_le_re.2 (gsSq_lllRat_le pd (fun l => re_le_re.1 ?_) i)
  rw [← Rep.normSq_gs hd h, ← Rep.normSq_gs hd h, hj]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ l) 2

theorem Input.errs (h : Input B τ2 δ ε) : Errs (prepErr n δ) (prepProb n δ ε) := by
  have θ_pos := h.range.theta_pos
  have ε_pos := h.pos
  have root : (1 : ℚ) ≤ sqrtUp (mbar n δ) := mod_cast sqrtUp_pos _
  have count : (1 : ℚ) ≤ (bigN n + 1) * mbar n δ := mod_cast Nat.mul_pos (bigN n).succ_pos h.range.mbar_le.1
  refine ⟨by unfold prepErr; positivity, ?_, by unfold prepProb; positivity,
    (div_le_self ε_pos.le count).trans_lt h.lt_one⟩
  exact (div_le_self θ_pos.le (by linarith)).trans (h.range.theta_le.trans (by norm_num))

theorem prep_from {ans} : (prep B τ2 δ ε p hn).Sure ans (PrepFrom B τ2 δ) := by
  refine .bind (P := ⊤) (fun _ _ => trivial) ?_
  rintro (_ | _ | _) -
  exacts [.step trivial, .step trivial, .step ⟨rfl, rfl, rfl⟩]

/-- The rows that are appended to `W` consist of multiples of `2^(-h₀)`. -/
private theorem Input.sure_answer (h : Input B τ2 δ ε) {ans} (q)
    (o : (reduce B τ2 δ (hSq n δ) hn).Asked (dyadicAns B τ2 δ (hZero n τ2 δ)) q) :
    (prepAnswer B τ2 δ ε q).Sure ans (dyadicAns B τ2 δ (hZero n τ2 δ) q) := by
  replace o := reduce_asks q o
  obtain (ψ | ⟨ψ, g⟩) | q := q
  · have pos := Rep.posDef_gram h.data (AtStep2.valid (o.mono dyadicAns_le))
    exact .bind (sure_lllText pos) fun _ e => .pure (e ▸ lllAns_lllRat h.data ψ)
  · refine .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => ?_
    obtain ⟨s, R, r, e⟩ := o
    dsimp only at s R r e
    obtain rfl : g = ((ψ.gram B τ2)⁻¹, R.map (·.2)) := e
    obtain ⟨valid, red, pro⟩ := (s.mono dyadicAns_le).profile h.data
    obtain ⟨length, rows⟩ := length_lt_mbar h.data h.range valid (reach_mono dyadicAns_le r)
    exact sure_choose h.data h.range valid (eigenIn_of_profile h.data h.range.params valid red pro)
      (by simpa using length.le) (List.forall_mem_map.2 fun x hx => (rows x hx).2.2)
  · exact fun _ _ => trivial

/-- In every run, the output is an advice string, if it is not a vector or `⊥`. -/
theorem Input.prep_formed (h : Input B τ2 δ ε) {ans} :
    (prep B τ2 δ ε p hn).Sure ans fun o => ∀ s, o = some (.inr s) → s.Formed := by
  refine (reduce_out.subst_asked h.sure_answer).bind fun x out => .step ?_
  obtain _ | _ | x := x <;> rintro s ⟨⟩
  exact ⟨h.data, h.range, ((out.1.mono dyadicAns_le).profile h.data).1⟩

/-- So (Bounded size) holds whenever step 4 is reached. -/
private theorem Input.site (h : Input B τ2 δ ε) {ψ}
    (s : AtStep4 B τ2 δ (hSq n δ) hn (dyadicAns B τ2 δ (hZero n τ2 δ)) ψ) :
    Site B τ2 (bigJ n δ) (hRep B τ2 δ) ψ :=
  ⟨h.data, s.bounded h.data h.range.params, h.range.bigJ_spec.1⟩

/-- The error bound lies between `θ / (800 √m̄)` and `θ / (400 √m̄)`. -/
private theorem prepErr_mem (hr : Range n δ) : (prepErr n δ : ℝ) ∈
    Set.Icc ((theta n δ : ℚ) / (800 * √(mbar n δ))) ((theta n δ : ℚ) / (400 * √(mbar n δ))) := by
  obtain ⟨lower, upper⟩ := sqrtUp_spec hr.mbar_le.1
  constructor <;> logs [prepErr, hr.theta_pos, hr.mbar_le.1]

variable (B τ2 δ D) in
/-- The runs with dyadic vectors `𝐰` and accurate estimates. -/
private def accurateAns : AllowedAnswers (redSig ℚ n) := fun q x =>
  dyadicAns B τ2 δ (hZero n τ2 δ) q x ∧ goodAns B τ2 δ (accOf B D) q x

/-- The step «The output»: Proposition 8.8 (b) applies to these runs, and `H ≤ √κ` by (11.1). -/
private theorem Input.good (h : Input B τ2 δ ε) (hadv : δ ≤ advantage B p √τ2 D) {x}
    (o : (reduce B τ2 δ (hSq n δ) hn).Out (accurateAns B τ2 δ D) x) :
    PrepGood B τ2 δ D (x.map (Sum.map id fun x => ⟨B, τ2, δ, x.1, x.2⟩)) := by
  have good := reduce_good h.data h.range.params (isAcceptOn_accOf h.data.unit D)
    (hadv.trans_eq (adv_accFn_eq_advantage (isBasis_iff.2 h.data.unit) ..).symm) x (o.mono fun _ _ => And.right)
  have out := reduce_out x (o.mono fun _ _ => And.left)
  obtain _ | d | x := x
  · exact good
  · obtain ⟨mem, ne, short⟩ := good
    have H_le : √(re (hSq n δ)) ≤ √(kappa n δ) := sqrt_le_sqrt (by simpa using re_le_re.2 h.range.hSq_le_kappa)
    exact ⟨mem, fun zero => ne (by ext; simp [show d = 0 from zero, vecK]),
      short.le.trans (div_le_div_of_nonneg_right H_le (sqrt_nonneg _))⟩
  · obtain ⟨-, red, pro⟩ := (out.1.mono dyadicAns_le).profile h.data
    obtain ⟨-, adv, system, length⟩ := good
    exact ⟨h.data, h.range, adv, pro, (h.site out.1).bounded, red, system, length⟩

private theorem exists_accurate (h : Input B τ2 δ ε) (a : Vec (Fin n) → ℝ) {q : (estSig ℚ n).Query}
    (valid : q.1.Valid) :
    ∃ x, accurate B τ2 δ a q x := by
  have pd := Rep.posDef_G h.data valid
  let F : (Fin q.1.k → ℝ) →ₗ[ℝ] q.1.V B τ2 := (Sp.of _).toLinearMap ∘ₗ (q.1.G B τ2).mulVecLin
  have onto : Function.Surjective F :=
    (Sp.of _).surjective.comp (mulVec_surjective_iff_isUnit.2 pd.isUnit)
  have dense := onto.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast)
    F.continuous_of_finiteDimensional
  have pos : 0 < re (theta n δ) / (400 * √(mbar n δ)) := by
    have := h.range.re_theta_pos
    have := h.range.mbar_le.1
    positivity
  obtain ⟨x, near⟩ := Metric.denseRange_iff.1 dense (grd (q.1.acc B τ2 a) (q.1.zeta B τ2 q.2)) _ pos
  exact ⟨x, (norm_sub_rev ..).trans_le ((dist_eq_norm ..).ge.trans near.le)⟩

/-- There is a run with dyadic vectors and accurate estimates, so a short vector or a good string exists. -/
theorem Input.exists_prepGood (h : Input B τ2 δ ε)
    (hadv : δ ≤ advantage B p √τ2 D) : ∃ o, PrepGood B τ2 δ D o := by
  have finite := ne_top_of_le_ne_top (by finiteness) ((events_mono (ans := anyAns B τ2 δ)
    fun q x o => dyadicAns_le q x (Laws.ans_on.1 o : accurateAns B τ2 δ D q x).1).trans
      (reduce_events (hn := h.range.one_le) h.data h.range.params))
  refine (exists_out_on one_ne_zero (fun q asked => ?_) finite).elim fun _ out => ⟨_, h.good hadv out⟩
  have asked := asked.mono fun _ _ => And.left
  obtain (ψ | ⟨ψ, G, g⟩) | q := q
  · exact ⟨_, lllAns_lllRat h.data ψ, lllAns_lllRat h.data ψ⟩
  · have brisk : Brisk (.of Unit) (S := fun _ => meanSig n) (fun _ => ⊤) fun _ => choose n τ2 δ G g :=
      feas_choose (.un_const n) (.const τ2) (.const δ) (.const G) (.const g) (.un_const _)
    obtain ⟨o, out⟩ := exists_out_on one_ne_zero (fun _ _ => ⟨(0 : ℚ), trivial⟩) (brisk.events_ne_top ())
    have dyadic := h.sure_answer _ asked o ⟨(), out_tick, out⟩
    exact ⟨o, dyadic, dyadic.1⟩
  · obtain ⟨x, near⟩ := exists_accurate h (accOf B D) ((reduce_asks _ asked).1.inStep3.mono dyadicAns_le).valid
    exact ⟨x, trivial, near⟩

/-- Only the estimates can fail. -/
private theorem Input.prob_answer (h : Input B τ2 δ ε) (q)
    (o : (reduce B τ2 δ (hSq n δ) hn).Asked (dyadicAns B τ2 δ (hZero n τ2 δ)) q) :
    (prepAnswer B τ2 δ ε q).prob (meanTask p D).laws (¬accurateAns B τ2 δ D q ·) ≤
      (ENNReal.ofReal (prepProb n δ ε) • cntEst) q := by
  have sure := h.sure_answer (ans := (meanTask p D).laws.ans) q o
  obtain (q | q) | q := q
  · exact (prob_eq_zero (sure.mono fun _ a => not_not.2 ⟨a, a⟩)).trans_le zero_le
  · exact (prob_eq_zero (sure.mono fun _ a => not_not.2 ⟨a, a.1⟩)).trans_le zero_le
  · obtain ⟨s, R, -, ⟨lower, upper, -⟩, -⟩ := reduce_asks _ o
    refine (prob_mono fun g _ hg => ?_).trans
      (((rowEst_spec h.errs).2 D (h.site s) ⟨lower, upper⟩).trans_eq (mul_one _).symm)
    exact (prepErr_mem h.range).2.trans_lt (not_le.1 fun near => hg ⟨trivial, near⟩)

/-- The count of Proposition 8.8 (a) holds in every run. -/
private theorem Input.count_le (h : Input B τ2 δ ε) {ans} (le : ∀ q x, ans q x → anyAns B τ2 δ q x) :
    (reduce B τ2 δ (hSq n δ) hn).wp ((Laws.on ans).fn cntEst) 0 0 ≤ ((bigN n + 1) * mbar n δ : ℕ) :=
  (wp_mono_laws (L := .on ans) (L' := .on (anyAns B τ2 δ)) (fun q _ hμ x hx => le q x (hμ x hx)) le_rfl le_rfl).trans
    (mod_cast reduce_cntEst h.data h.range.params)

/-- P03 Theorem 5.1, part (a), for the first algorithm and its quantum variant: each of at most `(N + 1) m̄` estimates
fails with probability at most `ε / ((N + 1) m̄)`. -/
theorem prep_prob (h : Input B τ2 δ ε) (hadv : δ ≤ advantage B p √τ2 D) :
    (prep B τ2 δ ε p hn).prob (meanTask p D).laws (¬PrepGood B τ2 δ D ·) ≤ .ofReal ε := by
  refine (prob_subst_le_total (ok := (reduce B τ2 δ (hSq n δ) hn).Asked (accurateAns B τ2 δ D))
    (fun q o => h.prob_answer q (o.mono fun _ _ => And.left)) (fun _ o => o) fun _ => h.good hadv).trans ?_
  have rows : (mbar n δ : ℝ) ≠ 0 := mod_cast Nat.one_le_iff_ne_zero.1 h.range.mbar_le.1
  grw [wp_smul_price_le, h.count_le fun q x o => dyadicAns_le q x o.1, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (mod_cast h.errs.pos'.le), prepProb]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]

/-! ### The numbers of runs and of calls -/

private theorem bigN_le (hr : Range n δ) : (bigN n + 1 : ℝ) ≤ 4 * n ^ 2 := by logs [hr.one_le, bigN]

/-- `1 / ε = O((n ℓ)^(1/2) n² / δ)` for the error bound. -/
private theorem inv_prepErr_le (hr : Range n δ) : (prepErr n δ : ℝ)⁻¹ ≤ 50400 * (√n * √(ell n δ)) * (n ^ 2 / δ) := by
  have root : √(mbar n δ) ≤ 7 * (√n * √(ell n δ)) := by logs [hr.mbar_le.2, hr.ell_pos]
  logs [(prepErr_mem hr).1, theta, hr.pos, hr.one_le, hr.mbar_le.1]

namespace Input

variable (h : Input B τ2 δ ε)
include h

@[sign] private theorem log_nonneg : 0 ≤ log (1 / ε : ℝ) :=
  Real.log_nonneg (one_le_one_div (mod_cast h.pos) (mod_cast h.lt_one.le))

/-- The logarithm in Proposition 11.4 is `O(ℓ + log (1/ε))` for the error probability `ε / ((N + 1) m̄)`. -/
private theorem log_le {k : ℕ} (h₀ : 0 < k) (hk : k ≤ n) :
    log (2 * k / prepProb n δ ε : ℝ) ≤ 10 * (ell n δ + log (1 / ε)) := by
  have dim : log (2 * n) ≤ ell n δ := by logs [h.range.pos, h.range.le_one, h.range.one_le, ell]
  have quot : (2 * k / prepProb n δ ε : ℝ) ≤ 20 * (2 * n) ^ 4 * ell n δ / ε := by
    logs [bigN_le h.range, h.range.mbar_le.2, h.range.ell_pos, h.pos, prepProb]
  calc _ ≤ log (20 * (2 * n) ^ 4 * ell n δ / ε) := by logs [h.errs.pos']
    _ ≤ _ := by logs [h.range.ell_pos, h.range.one_le, h.range.log_two_le_ell, h.log_nonneg, h.pos]

/-- The number of runs is polynomial in `n`, `1/δ` and `log (1/ε)` (the print gives no exponent). -/
private theorem runs_le : ((bigN n + 1) * mbar n δ : ℕ) *
    (80 * n ^ 2 * (prepErr n δ : ℝ)⁻¹ ^ 2 * (10 * (ell n δ + log (1 / ε)))) ≤ prepRuns n δ ε := by
  have hr := h.range
  have err_pos : (0 : ℝ) < prepErr n δ := mod_cast h.errs.pos
  have hn : (1 : ℝ) ≤ n := mod_cast hr.one_le
  have inv_le : 1 / (δ : ℝ) ≤ ⌈1 / δ⌉₊ := mod_cast Nat.le_ceil (1 / δ)
  have one_le : (1 : ℝ) ≤ ⌈1 / δ⌉₊ := mod_cast Nat.ceil_pos.2 (one_div_pos.2 hr.pos)
  have ell_pos := hr.ell_pos
  have log_nonneg := h.log_nonneg
  have log_le : log (1 / ε) ≤ ⌈1 / ε⌉₊.size := by logs [h.pos]
  have ell_le : ell n δ ≤ 2 * (n * ⌈1 / δ⌉₊) :=
    (log_le_self (by positivity)).trans (by rw [mul_div_assoc, div_eq_mul_one_div]; gcongr)
  push_cast
  grw [prepRuns, decodeRuns, inv_prepErr_le hr, bigN_le hr, hr.mbar_le.2, log_le, mul_pow, mul_pow, mul_pow,
    sq_sqrt n.cast_nonneg, sq_sqrt ell_pos.le, div_eq_mul_one_div, inv_le]
  push_cast
  generalize (⌈1 / δ⌉₊ : ℝ) = d at *
  generalize (⌈1 / ε⌉₊.size : ℝ) = z at *
  have dim : n ≤ n * d := le_mul_of_one_le_right (by positivity) one_le
  have one_le' : (1 : ℝ) ≤ n * d := hn.trans dim
  have hz := log_nonneg.trans log_le
  have sum_le : ell n δ + z ≤ 2 * (n * d) * (1 + z) := by nlinarith
  logs

/-- The equation in (11.3). -/
private theorem calls_le : ((bigN n + 1) * mbar n δ : ℕ) *
    (740 * n * √n * (prepErr n δ : ℝ)⁻¹ * (10 * (ell n δ + log (1 / ε)))) ≤ prepCalls n δ ε := by
  have hr := h.range
  have ell_pos := hr.ell_pos
  rw [prepCalls, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ell_pos, rpow_one, ← sqrt_eq_rpow]
  calc _ ≤ 10 ^ 12 * (n ^ 2 * (n * ell n δ) * (n * √n) * (√n * √(ell n δ) * (n ^ 2 / δ)) *
          (ell n δ + log (1 / ε))) := by
        push_cast
        grw [inv_prepErr_le hr, bigN_le hr, hr.mbar_le.2, ← show (160 * 7400 * 50400 : ℝ) ≤ 10 ^ 12 by norm_num]
        exact le_of_eq (by ring)
    _ = 10 ^ 12 * (n ^ 6 * √n ^ 2 / δ * (ell n δ * √(ell n δ)) * (ell n δ + log (1 / ε))) := by ring
    _ = _ := by
        rw [sq_sqrt n.cast_nonneg]
        ring

end Input

/-- P03 (11.3), and the number of runs: there are at most `(N + 1) m̄` estimates, as the counts of Proposition 8.8 (a)
hold in every run; each is counted with `n` in place of `k`. -/
theorem uses_prep (h : Input B τ2 δ ε) :
    Uses (prep B τ2 δ ε p hn) (rowErr n (prepErr n δ)) (prepRuns n δ ε) (prepCalls n δ ε) := by
  refine ((Uses.subst (h.count_le dyadicAns_le) h.sure_answer ?_).step _).mono h.runs_le h.calls_le
  rintro ((q | q) | ⟨ψ, w⟩) -
  · exact .silent (.bind .none fun _ _ => .pure)
  · exact .silent (.bind (fun _ asked => (not_asked_tick asked).elim) fun _ _ => asks_choose τ2 δ)
  have log := h.log_le ψ.pos ψ.le
  have log_nonneg := h.errs.log_nonneg ψ.k
  have err_pos : (0 : ℝ) < prepErr n δ := mod_cast h.errs.pos
  refine ((rowEst_spec h.errs).1 n ψ.le).mono ?_ ?_ <;> rw [cntEst, ENNReal.toReal_one, one_mul]
  · grw [log, div_eq_mul_inv, inv_pow, ψ.le]
    linarith
  · grw [log, div_eq_mul_inv, ψ.le]
    linarith

/-! ### The string -/

namespace Str.Good

variable {s : Str n p} (h : s.Good D)
include h

/-- `det Γ = (det M_ψ)² ≤ 1.0005 (2 J²)^k ≤ κ^(2k)` by Corollary 10.4, whose hypothesis (10.1) holds by (11.1). -/
private theorem det_le : (s.ψ.G s.B s.τ2).det ≤ (s.κ ^ s.ψ.k) ^ 2 := by
  have pd := Rep.posDef_G h.data h.bounded.valid
  have hJ : (1 : ℝ) ≤ s.J := mod_cast h.fineJ.one_le
  have covol := (covol_le_of_system (Sp.finrank_eq.symm ▸ s.ψ.pos) (Sp.spans_c pd) h.system h.range.re_theta_pos
    ((Sp.dual_c pd).symm ▸ h.isAcceptOn) h.fineJ).1
  rw [Sp.covol_c pd, Sp.finrank_eq, sqrt_le_iff] at covol
  calc _ ≤ 1.0005 * (2 * s.J ^ 2 : ℝ) ^ s.ψ.k := by
        grw [covol.2, mul_pow, ← pow_mul, pow_mul', mul_pow √2, sq_sqrt two_pos.le]
        gcongr
        norm_num
    _ ≤ ((2 * s.J) ^ s.ψ.k) ^ 2 := by logs [s.ψ.pos]
    _ ≤ _ := by
        gcongr
        simp [Str.κ, kappa]

/-- `τ^k det L' ≤ det M_ψ`, by (Domination). -/
private theorem nd_le : normalizedDet (s.ψ.sub s.B) ≤ s.κ / √s.τ2 := by
  have indep := Rep.linearIndependent_d h.data h.bounded.valid
  have pd := Rep.posDef_G h.data h.bounded.valid
  have hτ : 0 < √(s.τ2 : ℝ) := h.data.sqrt_pos
  have rank : latticeRank (s.ψ.sub s.B) = s.ψ.k :=
    (finrank_span_eq_card (indep.restrict_scalars' ℤ)).trans (Fintype.card_fin _)
  have dominated : √s.τ2 ^ s.ψ.k * covolume (s.ψ.sub s.B) ≤ covolume (s.ψ.M s.B s.τ2) :=
    (Rep.domination h.data h.bounded.valid).2
  have covol_le : covolume (s.ψ.sub s.B) ≤ (s.κ / √s.τ2) ^ s.ψ.k := by
    rw [div_pow, le_div_iff₀' (by positivity)]
    exact dominated.trans ((Sp.covol_c pd).trans_le (sqrt_le_iff.2 ⟨by positivity, h.det_le⟩))
  rw [normalizedDet, rank, ← pow_rpow_inv_natCast (x := s.κ / √s.τ2) (by positivity) s.ψ.pos.ne']
  exact rpow_le_rpow (isLat_span indep).covol_pos.le covol_le (by positivity)

/-- The step «Part (b)», in the coordinates of `ψ`; the printed form is `position` in `PartOne/Classical`. -/
theorem position :
    LinearIndependent ℝ (s.ψ.d s.B) ∧ IsSaturated (s.ψ.sub s.B) (dual (latK s.B)) ∧ s.Γ.PosDef ∧
      (∀ x : Fin s.ψ.k → ℤ, √s.τ2 * ‖∑ j, x j • s.ψ.d s.B j‖ ≤ √(quad s.Γ fun j => x j : ℚ)) ∧
      s.Γ.det ≤ s.κ ^ (2 * s.ψ.k) ∧ normalizedDet (s.ψ.sub s.B) ≤ s.κ / √s.τ2 ∧
      ∃ a : ℂ, HasSum (fun x : {x : Fin s.ψ.k → ℤ // x ≠ 0} =>
        coef (latK s.B) (accOf s.B D) (∑ j, x.1 j • s.ψ.d s.B j) *
        exp (-π * (quad s.Γ fun j => x.1 j : ℚ))) a ∧ s.δ / 2 ≤ ‖a‖ := by
  have valid := h.bounded.valid
  have cast (x : Fin s.ψ.k → ℤ) : quad (s.ψ.G s.B s.τ2) (fun j => x j) = (quad s.Γ fun j => x j : ℚ) :=
    (congrArg _ (by simp [funext_iff])).trans (quad_map re s.Γ fun j => x j)
  obtain ⟨g, rep⟩ := Rep.exists_represents h.data valid
  refine ⟨Rep.linearIndependent_d h.data valid, rep.sub ▸ g.sat, Rep.posDef_gram h.data valid,
    fun x => ?_, ?_, h.nd_le, ?_⟩
  · have dom := (Rep.domination h.data valid).1 fun j => x j
    simp only [Int.cast_smul_eq_zsmul ℝ _ (s.ψ.d ..)] at dom
    exact dom.trans (le_sqrt_of_sq_le (by rw [← Sp.row_eq_sum, Sp.normSq_row (Rep.posDef_G h.data valid), cast]))
  · rw [← Rat.cast_le (K := ℝ), pow_mul']
    push_cast
    exact h.det_le
  · have sum := hasSum_ite_sub_hasSum (Rep.frame h.data valid (isAcceptOn_accOf h.data.unit D)).2.2.1 0
    rw [← hasSum_subtype_iff_of_support_subset (s := {x | x ≠ 0}) fun x hx zero => hx (ite_eq_left zero)] at sum
    refine ⟨_, sum.congr_fun fun x => ?_, ?_⟩
    · simp only [Function.comp_apply, ite_eq_right x.2, cast]
    · have adv : _ ≤ |_ - mean (latK s.B) _| := h.adv
      simpa [coef_zero, quad_apply, ← Complex.ofReal_sub] using adv

end Str.Good

/-! ### Time and sizes -/

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ ε : Γ.ι → ℚ} {hn : ∀ i, 0 < n i}

derive_poly prepErr prepProb

variable (hB : Poly Γ B) (hτ : Poly Γ τ2) (hδ : Poly Γ δ) (hε : Poly Γ ε) (hp : PolyU Γ p)
  (h : ∀ i, Input (B i) (τ2 i) (δ i) (ε i))
include hB hτ hδ hε h

private theorem brisk_reduce (hH : Poly Γ fun i => hSq (n i) (δ i)) (inverse : Poly Γ fun i => (B i)⁻¹ᵀ) :
    Brisk Γ (fun i q x => fineAns (B i) (τ2 i) (δ i) q x ∧ (prepAnswer (B i) (τ2 i) (δ i) (ε i) q).Out meanAns x)
    fun i => reduce (B i) (τ2 i) (δ i) (hSq (n i) (δ i)) (hn i) := by
  have range i := (h i).range
  have size : PBd Γ fun i => (bigJ (n i) (δ i)).size := .size (by poly)
  have err : LogBd Γ fun i => prepErr (n i) (δ i) := .of_poly (by poly)
  have err' : LogBd Γ fun i => prepProb (n i) (δ i) (ε i) := .of_poly (by poly)
  refine Feas.brisk (feas_reduce hB hτ hδ inverse (fun i => (h i).data) range hH (fun _ _ _ => And.left)
    (fun i _ _ valid ⟨_, _, o, e⟩ => e.trans (congrArg _ (sure_lllText (Rep.posDef_gram (h i).data valid) _ o)))
    ((small_rowEst hB.enum_of_matrix.un.bd.weaken.weaken (by poly) size.weaken.weaken err.weaken.weaken
      err'.weaken.weaken (fun p => (h _).site p.1.2.2) fun p => (h _).errs).mono fun _ _ => And.right))
    ⟨fun i => (bigN (n i) + 1) * (n i + 2 + 3 * mbar (n i) (δ i)), by poly, fun i => ?_⟩
  exact (events_mono fun q x o => dyadicAns_le q x (Laws.ans_on.1 o).1).trans
    (mod_cast reduce_events (h i).data (h i).range.params)

include hp in
/-- The step «Running time»: the classical computations; the output has polynomial size in every run. The numbers `H²`,
`J`, `h₀`, `h_ψ`, the errors of the estimates and the matrix `B^(-T)` are computed once. -/
theorem brisk_prep : Brisk Γ (fun _ => meanAns) fun i => prep (B i) (τ2 i) (δ i) (ε i) (p i) (hn i) := by
  have range i := (h i).range
  have h₀ : Poly Γ fun i => UnaryNumber.mk (hZero (n i) (τ2 i) (δ i)) := by poly
  have hH : Poly Γ fun i => hSq (n i) (δ i) := by poly
  have hJ : Poly Γ fun i => UnaryNumber.mk (bigJ (n i) (δ i)) := by poly
  have hh : Poly Γ fun i => UnaryNumber.mk (hRep (B i) (τ2 i) (δ i)) := hPsi.polyU (by poly) h₀ (by poly)
  have err : Poly Γ fun i => prepErr (n i) (δ i) := by poly
  have err' : Poly Γ fun i => prepProb (n i) (δ i) (ε i) := by poly
  have inverse : Poly Γ fun i => (B i)⁻¹ᵀ := (Poly.matrix_inv hB).transpose_sq
  refine .bind ((brisk_reduce hB hτ hδ hε h hH inverse).subst
    (Feas.query_add (h := fun i => prepAnswer (B i) (τ2 i) (δ i) (ε i)) (ans := fun _ => meanAns)
      (Feas.query_add (h := fun i q => prepAnswer (B i) (τ2 i) (δ i) (ε i) (.inl q)) (ans := fun _ => meanAns) ?_ ?_)
        ?_)
    (fun i q o x o' => ⟨(h i).sure_answer q (o.mono fun _ _ => And.left) x o', o'⟩)
    (by rintro _ ((_ | _) | _) <;> trivial)) (by poly)
  · refine .bind (feas_lllText (Rep.poly_gram_of_inv (by poly) (by poly) (by poly) (by exact inverse.weaken))
      fun p => Rep.posDef_gram (h _).data ?_) (.pure Poly.var.transpose_sq)
    exact AtStep2.valid (reduce_asks _ (p.2.2.mono fun q x o => dyadicAns_le q x o.1))
  · exact .bind .tick (feas_choose (by poly) (by poly) (by poly) (by poly) (by poly) h₀.weaken.weaken)
  · refine rowEst.brisk (by poly) (by poly) hJ.weaken hh.weaken (PolyT.hd Poly.var) (PolyT.tl Poly.var) err.weaken
      err'.weaken (fun p => (h _).site (hn := hn _) ?_) fun p => (h _).errs
    exact (reduce_asks _ (p.2.2.mono fun _ _ => And.left)).1

end QL.P03
