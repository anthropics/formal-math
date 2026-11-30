/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Lemmas.Tools
public import QL.Gauss.Continuous.Coord
public import QL.Analysis.Matrix.Measurable
public import QL.Num.Special.Exp
public import QL.LinAlg.Gram.Schur
public import QL.LinAlg.Positive.Interlacing
import QL.LinAlg.Matrix.Select

/-! # Paper 4, Section 2: the notation; Schur complements

An operator on a Euclidean space is given by its Gram matrix in a basis (the sans-serif letters of Appendix A.2); for
an orthonormal basis this is its matrix. `A ≤ B` is the Loewner order. The compression to the span of some basis
vectors is a submatrix; after a change of basis `E` it is `E * Ω * Eᵀ`. -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## The notation -/

variable {ι κ : Type}

/-! ### Matrices -/

section
variable {ρ 𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] (A B : Matrix ι κ 𝕜)

theorem re_zero : re (0 : Matrix ι κ 𝕜) = 0 := Matrix.map_zero _ (map_zero _)
theorem re_one [DecidableEq ι] : re (1 : Matrix ι ι 𝕜) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem re_add : re (A + B) = re A + re B := by ext; simp [re]
theorem re_sub : re (A - B) = re A - re B := by ext; simp [re]
theorem re_transpose : re Aᵀ = (re A)ᵀ := rfl
theorem re_mul [Fintype κ] (C : Matrix κ ρ 𝕜) : re (A * C) = re A * re C := Matrix.map_mul
theorem re_intCast (T : Matrix ι κ ℤ) : re (T.map ((↑) : ℤ → 𝕜)) = T.map (↑) := by ext; simp [re]

theorem re_mul_transpose [Fintype κ] (C : Matrix ρ κ 𝕜) : re (A * Cᵀ) = re A * (re C)ᵀ := re_mul A Cᵀ

theorem re_intCast_mul [Fintype ι] (T : Matrix ρ ι ℤ) (A : Matrix ι κ 𝕜) : re (T.map (↑) * A) = T.map (↑) * re A := by
  rw [re_mul, re_intCast]

theorem re_rowsGram [Fintype ι] (G : Matrix ι ι 𝕜) (T : Matrix ρ ι ℤ) :
    re (rowsGram G T) = T.map (↑) * re G * (T.map (↑))ᵀ := by
  rw [← re_intCast (𝕜 := 𝕜), ← re_mul, ← re_mul_transpose]
  exact congrArg re (rowsGram_eq G T)

theorem re_smul_left (c : 𝕜) (A : Matrix ι κ 𝕜) : re (c • A) = algebraMap 𝕜 ℝ c • re A := by ext; simp [re]

theorem re_inv_smul (d : 𝕜) (A : Matrix ι κ 𝕜) : re (d⁻¹ • A) = (algebraMap 𝕜 ℝ d)⁻¹ • re A := by
  rw [re_smul_left, map_inv₀]

theorem isSymm_re {A : Matrix ι ι 𝕜} : (re A).IsSymm ↔ A.IsSymm := by
  simp [IsSymm, ← Matrix.ext_iff, re]

theorem re_inv [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) : re A⁻¹ = (re A)⁻¹ :=
  (Matrix.inv_map_ringHom (algebraMap 𝕜 ℝ) A).symm

theorem isUnit_det_re [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (h : IsUnit A.det) : IsUnit (re A).det :=
  (algebraMap 𝕜 ℝ).map_det A ▸ h.map _

end

theorem re_apply (A : Matrix ι κ ℚ) (i j) : re A i j = A i j := rfl
theorem re_smul (c : ℚ) (A : Matrix ι κ ℚ) : re (c • A) = (c : ℝ) • re A := by ext; simp [re]

theorem re_diagonal [DecidableEq ι] (d : ι → ℚ) : re (diagonal d) = diagonal fun i => (d i : ℝ) :=
  diagonal_map (map_zero _)

theorem quad_re [Fintype ι] (G : Matrix ι ι ℚ) (z : ι → ℤ) : quad (re G) (fun i => z i) = quad G (ratV z) :=
  (congrArg _ (by ext; simp)).trans (quad_map (Rat.castHom ℝ) G (ratV z))

theorem gsSq_re {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) : gsSq (re G) j = gsSq G j :=
  gsSq_map (algebraMap ℚ ℝ) G j

theorem Par.cut_le {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] (P : Par) {f : ℕ} (βsq : Fin f → 𝕜) : P.cut βsq ≤ f :=
  Nat.sInf_le fun i h => absurd i.2 h.not_gt

section
variable [Fintype ι] [Fintype κ]

theorem frobIp_trace (x y : Matrix ι κ ℝ) : frobIp x y = (xᵀ * y).trace := by
  simp only [frobIp, vec, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm

theorem frob_sq_eq (x : Matrix ι κ ℝ) : frob x ^ 2 = frobIp x x := by rw [frobIp_trace, frob_sq_eq_trace]

theorem abs_frobIp_le (x y : Matrix ι κ ℝ) : |frobIp x y| ≤ frob x * frob y := by
  simpa [frobIp_trace] using abs_trace_mul_le xᵀ y

theorem frob_eq_norm₂ (x : Matrix ι κ ℝ) : frob x = norm₂ (vec x) := rfl

theorem posSemidef_smul_vecMulVec {c : ℝ} (hc : 0 ≤ c) (z : ι → ℝ) : (c • vecMulVec z z).PosSemidef := by
  simpa using (posSemidef_vecMulVec_self_star z).smul hc

/-- The span of the eigenvectors with eigenvalues in `s`, as the statements write it. -/
theorem finrank_span_eigenvectors (A : Matrix ι ι ℝ) (s : Set ℝ) :
    Module.finrank ℝ (Submodule.span ℝ {v | ∃ μ ∈ s, A *ᵥ v = μ • v}) = eigCount A s := by
  rw [eigCount, eigenSpan_eq_span]

variable [DecidableEq ι] [DecidableEq κ]

theorem transpose_sqrt (A : Matrix ι ι ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isSymm

theorem inv_sqrt_mul_transpose {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ᵀ = A⁻¹ := by
  rw [transpose_nonsing_inv, ← Matrix.mul_inv_rev, transpose_sqrt, CFC.sqrt_mul_sqrt_self A hA.nonneg]

theorem inv_sqrt_conj {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ᵀ = 1 := by
  rw [← congrArg (_ * · * _) hA.posSemidef.sqrt_mul_transpose, nonsing_inv_mul_cancel_left _ _ hA.isUnit_det_sqrt,
    ← transpose_mul, nonsing_inv_mul _ hA.isUnit_det_sqrt, transpose_one]

end

/-! ### Distributions -/

/-- A matrix with independent rows with distribution `D_√H`, which is `normalVec H` (covariance `H / (2π)`). -/
@[expose] noncomputable def rows [Fintype ι] [DecidableEq ι] (ρ : Type) [Fintype ρ] (H : Matrix ι ι ℝ) :
    Measure (Matrix ρ ι ℝ) :=
  (Measure.pi fun _ : ρ => normalVec H).map Matrix.of

/-! ### Lattices -/

variable [Fintype ι] [DecidableEq ι]

/-- The minimum normalized determinant of `ℤ^ι` with the norm `w ↦ (wᵀ G w)^(1/2)`. -/
@[expose] noncomputable def dminG (G : Matrix ι ι ℝ) : ℝ := minNormalizedDet (rowLat (CFC.sqrt G))

/-! ## Section 2.3: Schur complements -/

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι'] [DecidableEq κ']

/-- PAPER. P04 Section 2.3: `S_X S_X' = S_(X + X')`. -/
theorem shear_mul (X X' : Matrix ι κ ℝ) : shear X * shear X' = shear (X + X') := shear_mul_shear X X'

/-- PAPER. P04 (2.2): the block LDL decomposition exists and is unique. -/
theorem ldl {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) :
    Ω = shear (regr Ω) * fromBlocks Ω.toBlocks₁₁ 0 0 (schurComplement Ω) * (shear (regr Ω))ᵀ ∧
    ∀ X A D, Ω = shear X * fromBlocks A 0 0 D * (shear X)ᵀ → A = Ω.toBlocks₁₁ ∧ X = regr Ω ∧ D = schurComplement Ω :=
  have unit := (hΩ.submatrix Sum.inl_injective).isUnit_det
  ⟨eq_shear_conj hΩ.isSymm unit, fun _ _ _ => eq_of_shear_conj unit⟩

/-- PAPER. P04 Section 2.3: `Sch_i(Ω)` is the Schur complement `Ω♭` of (2.2), if `𝒱_i` is `𝒱₂`. -/
theorem sch_inr {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) : sch Sum.inr Ω = schurComplement Ω :=
  sch_inr_eq_schurComplement hΩ.isSymm (hΩ.submatrix Sum.inl_injective).isUnit_det hΩ.isUnit_det

/-- PAPER. P04 (2.3) for Gram matrices (Appendix A.2); for operators: `Printed.isLeast_schur`. -/
theorem res_min {e : κ → ι} (he : e.Injective) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (w : κ → ℝ) :
    IsLeast {x | ∃ v : ι → ℝ, v ∘ e = w ∧ x = quad Ω v} (quad (sch e Ω) w) := isLeast_sch he hΩ w

/-- PAPER. P04 Lemma 2.6, part (a), for Gram matrices (Appendix A.2); the block `𝒱_i` has the coordinates `e _`. For
operators: `Printed.schur_mono`. -/
theorem res_mono {e : κ → ι} (he : e.Injective) {Ω Ω' : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (h : Ω ≤ Ω') :
    sch e Ω ≤ sch e Ω' :=
  (le_sch_iff he (hΩ.of_le h) (posDef_sch he hΩ).isSymm).2 fun v =>
    (quad_sch_le he hΩ v).trans (quad_mono h v)

/-- PAPER. P04 Lemma 2.6, part (b), for Gram matrices (Appendix A.2). The rows of `E` are a basis of the subspace; those
with the indices `e' _` belong to the block `i`, the others lie in `⨁_(j ≠ i) 𝒱_j`. For operators:
`Printed.schur_compress`. -/
theorem res_drop {e : κ → ι} (he : e.Injective) {e' : κ' → ι'} (he' : e'.Injective) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (E : Matrix ι' ι ℝ) (hE : Function.Injective fun v => v ᵥ* E)
    (others : ∀ a ∉ Set.range e', ∀ b, E a (e b) = 0) :
    E.submatrix e' e * sch e Ω * (E.submatrix e' e)ᵀ ≤ sch e' (E * Ω * Eᵀ) ∧
    ((∀ u : ι → ℝ, u ∘ e = 0 → ∃ v : ι' → ℝ, v ∘ e' = 0 ∧ v ᵥ* E = u) →
      E.submatrix e' e * sch e Ω * (E.submatrix e' e)ᵀ = sch e' (E * Ω * Eᵀ)) := by
  have hΩ' := hΩ.conj hE
  have hs := (posDef_sch he hΩ).isSymm.conj (E.submatrix e' e)
  have key (v : ι' → ℝ) : (v ∘ e') ᵥ* E.submatrix e' e = (v ᵥ* E) ∘ e := by
    ext b
    exact Matrix.dotProduct_comp he' v fun a ha => others a ha b
  have le : E.submatrix e' e * sch e Ω * (E.submatrix e' e)ᵀ ≤ sch e' (E * Ω * Eᵀ) :=
    (le_sch_iff he' hΩ' hs).2 fun v => by rw [quad_mul_mul, quad_mul_mul, key]; exact quad_sch_le he hΩ _
  refine ⟨le, fun h => le.antisymm (le_of_quad (posDef_sch he' hΩ').isSymm hs fun w => ?_)⟩
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : ι' → ℝ, v₀ ∘ e' = w := ⟨_, Function.extend_comp he' w 0⟩
  obtain ⟨u, hu, e⟩ := (res_min he hΩ ((v₀ ∘ e') ᵥ* E.submatrix e' e)).1
  obtain ⟨v, hv, ev⟩ := h (u - v₀ ᵥ* E) (by rw [Pi.sub_comp, hu, key, sub_self])
  have := quad_sch_le he' hΩ' (v₀ + v)
  rwa [quad_mul_mul, add_vecMul, ev, add_sub_cancel, Pi.add_comp, hv, add_zero, ← e, ← quad_mul_mul] at this

omit [DecidableEq ι] in
private theorem bdd {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {α : Type} (f : α → ι → ℝ) :
    BddBelow (Set.range fun u => quad G (f u)) := ⟨0, by rintro _ ⟨u, rfl⟩; exact Matrix.PosSemidef.quad_nonneg hG _⟩

theorem distSq_le {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {s : Set ι} (a : ι) {u : ι → ℝ} (hu : ∀ b ∉ s, u b = 0) :
    distSq G s a ≤ quad G (Pi.single a 1 + u) :=
  ciInf_le (bdd hG fun u : {u : ι → ℝ // ∀ b ∉ s, u b = 0} => Pi.single a 1 + u.1) ⟨u, hu⟩

theorem le_distSq {G : Matrix ι ι ℝ} {s : Set ι} {a : ι} {c : ℝ}
    (h : ∀ u : ι → ℝ, (∀ b ∉ s, u b = 0) → c ≤ quad G (Pi.single a 1 + u)) : c ≤ distSq G s a :=
  haveI : Nonempty {u : ι → ℝ // ∀ b ∉ s, u b = 0} := ⟨⟨0, fun _ _ => rfl⟩⟩
  le_ciInf fun u => h u.1 u.2

/-- A distance does not decrease if the norm is replaced by a larger one or the subspace by a smaller one. -/
theorem distSq_mono {G G' : Matrix ι ι ℝ} (hG : G.PosSemidef) (h : G ≤ G') {s s' : Set ι} (hs : s' ⊆ s) (a : ι) :
    distSq G s a ≤ distSq G' s' a :=
  le_distSq fun _ hu => (distSq_le hG a fun b hb => hu b fun hb' => hb (hs hb')).trans (quad_mono h _)

theorem distSq_le_mul {G G' : Matrix ι ι ℝ} (hG : G.PosSemidef) {c : ℝ} (hc : 0 < c) (h : G ≤ c • G') (s : Set ι)
    (a : ι) :
    distSq G s a ≤ c * distSq G' s a :=
  (div_le_iff₀' hc).1 <| le_distSq fun _ hu => (div_le_iff₀' hc).2 <|
    (distSq_le hG a hu).trans ((quad_mono h _).trans_eq (by simp))

/-- A distance within a block of coordinates. -/
theorem distSq_block {e : κ → ι} (he : e.Injective) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (s : Set κ) (a : κ) :
    distSq (G.submatrix e e) s a = distSq G (e '' s) (e a) := by
  have one : (Pi.single (e a) 1 : ι → ℝ) ∘ e = Pi.single a 1 := by ext b; simp [Pi.single_apply, he.eq_iff]
  have out {u : ι → ℝ} (hu : ∀ b ∉ e '' s, u b = 0) : ∀ b ∉ Set.range e, (Pi.single (e a) 1 + u : ι → ℝ) b = 0 :=
    fun b hb => by rw [Pi.add_apply, hu b fun h => hb (Set.image_subset_range _ _ h),
      Pi.single_eq_of_ne fun h => hb ⟨a, h.symm⟩, add_zero]
  refine le_antisymm (le_distSq fun u hu => ?_) (le_distSq fun u hu => ?_)
  · rw [← bilin_self, ← Matrix.bilin_submatrix he G (out hu) (out hu), bilin_self, Pi.add_comp, one]
    exact distSq_le (hG.submatrix e) a fun b hb => hu _ (by simpa [he.eq_iff])
  · have hu' : ∀ b ∉ e '' s, Function.extend e u 0 b = 0 := fun b hb => by
      by_cases h : ∃ c, e c = b
      · obtain ⟨c, rfl⟩ := h
        rw [he.extend_apply, hu c fun hc => hb ⟨c, hc, rfl⟩]
      · exact Function.extend_apply' _ _ _ h
    rw [← one, ← Function.extend_comp he u 0, ← Pi.add_comp, ← bilin_self,
      Matrix.bilin_submatrix he G (out hu') (out hu')]
    exact distSq_le hG _ hu'

/-- The distance in the norm of a Schur complement. -/
theorem distSq_sch {e : κ → ι} (he : e.Injective) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (s : Set κ) (a : κ) :
    distSq (sch e Ω) s a = distSq Ω (e '' s ∪ (Set.range e)ᶜ) (e a) := by
  have one : (Pi.single (e a) 1 : ι → ℝ) ∘ e = Pi.single a 1 := by ext b; simp [Pi.single_apply, he.eq_iff]
  refine le_antisymm (le_distSq fun u hu => ?_) (le_distSq fun u hu => ?_)
  · refine (distSq_le (posDef_sch he hΩ).posSemidef a (u := u ∘ e) fun b hb => hu _ (by simpa [he.eq_iff])).trans ?_
    rw [← one, ← Pi.add_comp]
    exact quad_sch_le he hΩ _
  · obtain ⟨v, hv, ev⟩ := (res_min he hΩ (Pi.single a 1 + u)).1
    rw [ev, ← add_sub_cancel (Pi.single (e a) 1) v]
    refine distSq_le hΩ.posSemidef _ fun b hb => ?_
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hb
    obtain ⟨hb, c, rfl⟩ := hb
    have component : v (e c) = (Pi.single a 1 : κ → ℝ) c + u c := congrFun hv c
    rw [Pi.sub_apply, component, hu c fun hc => hb ⟨c, hc, rfl⟩, add_zero, ← one, Function.comp_apply, sub_self]

/-! ## Measurability of the operations on matrices -/

variable {α ι κ : Type} [MeasurableSpace α]

@[fun_prop] theorem measurable_vec {f : α → Matrix ι κ ℝ} (hf : Measurable f) : Measurable fun a => vec (f a) :=
  .of_eval fun _ => hf.eval_matrix

@[fun_prop] theorem measurable_ofPairs {f : α → ι × κ → ℝ} (hf : Measurable f) :
    Measurable fun a => Matrix.ofPairs (f a) :=
  .of_eval_matrix _ fun _ _ => hf.eval

variable [DecidableEq ι]

@[fun_prop] theorem measurable_shear [DecidableEq κ] {f : α → Matrix ι κ ℝ} (hf : Measurable f) :
    Measurable fun a => shear (f a) := by unfold shear; fun_prop

variable [Fintype ι]

@[fun_prop] theorem measurable_sch [Fintype κ] [DecidableEq κ] (e : κ → ι) {f : α → Matrix ι ι ℝ} (hf : Measurable f) :
    Measurable fun a => sch e (f a) := by unfold sch; fun_prop

@[fun_prop] theorem measurable_regr {f : α → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hf : Measurable f) :
    Measurable fun a => regr (f a) := by unfold regr; fun_prop

@[fun_prop] theorem measurable_schurComplement {f : α → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hf : Measurable f) :
    Measurable fun a => schurComplement (f a) := by unfold schurComplement; fun_prop

end QL.P04
