/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
public import QL.LinAlg.Form.Integer
public import QL.Quantum.Built.Prepare.Regev.Basic
import QL.Gauss.Form.Ball
import QL.LinAlg.Gram.Schmidt
import QL.Num.Logs.Basic
import QL.Gauss.Form.SamplingInstance
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Lemmas.Forms.Embedding
public import QL.LinAlg.Positive.Relative
import QL.LinAlg.Matrix.Inverse

/-! # Discrete Gaussians on the dual lattice; widths that suffice for an integral form

`Λ = ℤ^ι` in the basis `(e_i)`. `G` is the Gram matrix of the integral form `b`, `H` that of the inner product `⟨·,·⟩`;
the operator `A` with `b(y, y') = ⟨y, A y'⟩` has the matrix `H⁻¹ G`, and `‖A‖ ≤ a` says that `a H - G` is positive
semidefinite. -/

public section

namespace QL.Sampler

open Matrix

/-! ## Discrete Gaussians on the dual lattice; change of the inner product (Definition 1.3, Lemmas 7.1, 9.6(b)) -/

section Change

variable {ι : Type} [Fintype ι]

/-- The integers `⟨y, e_i⟩` that represent `y`. -/
@[expose] noncomputable def ints {H : Matrix ι ι ℝ} (y : sharp H) : ι → ℤ := y.2.choose

theorem cast_ints {H : Matrix ι ι ℝ} (y : sharp H) (i : ι) : (ints y i : ℝ) = (H *ᵥ y.1) i :=
  (congrFun y.2.choose_spec i).symm

private theorem ints_eq {H : Matrix ι ι ℝ} {y : sharp H} {η : ι → ℤ} (h : H *ᵥ y.1 = fun i => (η i : ℝ)) : ints y = η :=
  funext fun i => Int.cast_injective (α := ℝ) (by rw [cast_ints, h])

private theorem smul_mulVec_smul {H : Matrix ι ι ℝ} {a : ℝ} (ha : a ≠ 0) (y : ι → ℝ) :
    (a • H) *ᵥ (a⁻¹ • y) = H *ᵥ y := by
  rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ ha]

/-- PAPER. Theorem 1.4 (c): `Σ` is positive definite and symmetric with respect to `b` if and only if the matrix `G Σ`
is positive definite. -/
theorem posDef_mul_iff_pair {F : Type} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F]
    {G Sg : Matrix ι ι F} (hG : G.PosDef) : (G * Sg).PosDef ↔
      (∀ y y', G.bilin y (Sg *ᵥ y') = G.bilin (Sg *ᵥ y) y') ∧ ∀ y ≠ 0, 0 < G.bilin y (Sg *ᵥ y) := by
  classical
  have pair_mul (y y') : G.bilin y (Sg *ᵥ y') = (G * Sg).bilin y y' := by rw [bilin_apply, bilin_apply, mulVec_mulVec]
  simp only [posDef_iff_quad, hG.isSymm.bilin_comm (Sg *ᵥ _), pair_mul, bilin_self]
  refine and_congr_left' ⟨fun h y y' => h.bilin_comm .., fun h => IsSymm.ext fun i j => ?_⟩
  simpa [bilin_apply] using h (Pi.single j 1) (Pi.single i 1)

variable [DecidableEq ι] {G H Sg : Matrix ι ι ℝ}

theorem ints_bijective (hH : H.PosDef) : Function.Bijective (ints (H := H)) := by
  have hu := hH.isUnit_det
  refine ⟨fun y y' h => Subtype.ext (mulVec_injective_of_isUnit hH.isUnit (funext fun i => ?_)), fun η => ?_⟩
  · rw [← cast_ints, ← cast_ints, h]
  · have e : H *ᵥ H⁻¹ *ᵥ (fun i => (η i : ℝ)) = fun i => (η i : ℝ) := by
      rw [mulVec_inv_cancel H hu]
    exact ⟨⟨_, η, e⟩, ints_eq e⟩

private theorem map_ints (hH : H.PosDef) {S : Matrix ι ι ℝ} (hS : S.PosDef) {c : ι → ℝ} {q : sharp H → ℝ}
    (h : ∀ y, q y = quad S⁻¹ (H *ᵥ (y.1 - c))) : (gaussianLaw q).map ints = dualLaw S (H *ᵥ c) := by
  rw [show q = fun y => quad S⁻¹ fun i => ints y i - (H *ᵥ c) i from funext fun y => by
    simp only [h, cast_ints, mulVec_sub]; rfl]
  exact gaussianLaw_map_equiv (.ofBijective _ (ints_bijective hH)) (gaussSummable_form hS.inv _)

/-- For `S = b(Σ ·, ·)`, the value of `S⁻¹` at `b(y, ·)` is `b(y, Σ⁻¹ y)`. -/
theorem quad_inv_mul {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    {G Sg : Matrix ι ι F} (hG : G.PosDef) (v : ι → F) : quad (G * Sg)⁻¹ (G *ᵥ v) = G.bilin v (Sg⁻¹ *ᵥ v) := by
  rw [quad_apply, mulVec_mulVec, Matrix.mul_inv_rev, nonsing_inv_mul_cancel_right _ _ hG.isUnit_det,
    dotProduct_comm, hG.isSymm.bilin_comm, bilin_apply]

theorem summable_sharp (hG : G.PosDef) (hS : (G * Sg).PosDef) (c : ι → ℝ) :
    GaussSummable fun y : sharp G => G.bilin (y.1 - c) (Sg⁻¹ *ᵥ (y.1 - c)) := by
  simp only [← quad_inv_mul hG]
  simpa only [Equiv.ofBijective_apply, cast_ints, ← Pi.sub_def, ← mulVec_sub] using
    (gaussSummable_equiv (.ofBijective _ (ints_bijective hG))).2 (gaussSummable_form hS.inv (G *ᵥ c))

/-- Proof of 9.6 (b): the map `y ↦ b(y, ·)` identifies `D_{L♯,√Σ,c'}` with `D_{L^∨,√S,c}` for `S = b(Σ ·, ·)` and
`c = b(c', ·)`. -/
theorem map_ints_sharpLaw (hG : G.PosDef) (hS : (G * Sg).PosDef) (c : ι → ℝ) :
    (sharpLaw G Sg c).map ints = dualLaw (G * Sg) (G *ᵥ c) := by
  exact map_ints hG hS fun _ => (quad_inv_mul hG _).symm

/-- The squared norm of `y - c` from the integers that represent `y`. -/
private theorem quad_eq_ints (hH : H.PosDef) (c : ι → ℝ) (y : sharp H) :
    quad H (y.1 - c) = quad H⁻¹ fun i => ints y i - (H *ᵥ c) i := by
  have := quad_inv_mul (Sg := 1) hH (y.1 - c)
  rw [mul_one, inv_one, one_mulVec, bilin_self, mulVec_sub] at this
  simp only [← this, cast_ints]
  rfl

theorem gaussSummable_ints (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    GaussSummable fun n : ι → ℤ => quad H⁻¹ (fun i => n i - c i) / s ^ 2 := by
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using
    gaussSummable_form (hH.inv.smul (inv_pos.2 (pow_pos hs 2))) c

private theorem summable_width (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    GaussSummable fun y : sharp H => quad H (y.1 - c) / s ^ 2 := by
  simpa only [quad_eq_ints hH, GaussSummable, Function.comp_def] using
    (gaussSummable_ints hH hs (H *ᵥ c)).comp_injective (ints_bijective hH).1

/-- `D_{Λ*,s,c}` on the integers `⟨y, e_i⟩`. -/
private theorem map_ints_width (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    (widthLaw H s c).map ints = gaussianLaw fun n : ι → ℤ => quad H⁻¹ (fun i => n i - (H *ᵥ c) i) / s ^ 2 := by
  simp only [widthLaw, quad_eq_ints hH]
  exact gaussianLaw_map_equiv (.ofBijective _ (ints_bijective hH)) (gaussSummable_ints hH hs _)

/-! ### The operator `A` and Lemma 7.1 -/

variable {A : Matrix ι ι ℝ}

/-- PAPER. Section 7.1: there is exactly one operator `A`, with the matrix `H⁻¹ G`. -/
theorem isQuot_iff (hH : H.PosDef) : IsQuot G H A ↔ A = H⁻¹ * G := by
  have unit : IsUnit H.det := hH.isUnit_det
  constructor
  · intro h
    have entry (i j) : G i j = (H * A) i j := by
      simpa [bilin_apply, mul_apply, mulVec, dotProduct, Pi.single_apply] using h (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.ext entry, nonsing_inv_mul_cancel_left _ _ unit]
  · rintro rfl y y'
    rw [bilin_apply, bilin_apply, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ unit]

/-- PAPER. Section 7.1: `A` is symmetric and positive definite with respect to both forms. -/
theorem IsQuot.posDef (hA : IsQuot G H A) (hG : G.PosDef) (hH : H.PosDef) : ∀ F ∈ ({G, H} : Set (Matrix ι ι ℝ)),
    (∀ y y', F.bilin y (A *ᵥ y') = F.bilin (A *ᵥ y) y') ∧ ∀ y ≠ 0, 0 < F.bilin y (A *ᵥ y) := by
  obtain rfl := (isQuot_iff hH).1 hA
  rintro _ (rfl | rfl)
  · refine (posDef_mul_iff_pair hG).1 ?_
    simpa [hG.isSymm.eq, Matrix.mul_assoc]
      using hH.inv.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hG.isUnit)
  · refine (posDef_mul_iff_pair hH).1 ?_
    rwa [mul_nonsing_inv_cancel_left _ _ hH.isUnit_det]

omit [DecidableEq ι] in
/-- Proof of 7.1 (a): `b(y', x) = ⟨A y', x⟩` for all `x`. -/
private theorem IsQuot.mulVec_mulVec (hA : IsQuot G H A) (y : ι → ℝ) : H *ᵥ A *ᵥ y = G *ᵥ y := by
  classical
  exact funext fun i => by simpa [bilin_apply] using (hA (Pi.single i 1) y).symm

omit [DecidableEq ι] in
/-- Proof of 7.1 (a): `A y' ∈ Λ*` if and only if `y' ∈ Λ♯`. -/
private theorem IsQuot.mem_sharp_iff (hA : IsQuot G H A) {y : ι → ℝ} : A *ᵥ y ∈ sharp H ↔ y ∈ sharp G :=
  exists_congr fun _ => by rw [hA.mulVec_mulVec]

/-- PAPER. Lemma 7.1 (a); `b` need not be integral. -/
theorem lem_change_operator (hA : IsQuot G H A) (hG : G.PosDef) (hH : H.PosDef) :
    Set.BijOn (A *ᵥ ·) (sharp G) (sharp H) ∧
      (∀ y' i, H.bilin (A *ᵥ y') (Pi.single i 1) = G.bilin y' (Pi.single i 1)) ∧
      ∀ c' s, 0 < s → (sharpLaw G (s ^ 2 • A⁻¹) c').map (A *ᵥ ·.1) = (widthLaw H s (A *ᵥ c')).map (·.1) := by
  have products (y' x) : H.bilin (A *ᵥ y') x = G.bilin y' x := by
    rw [hH.isSymm.bilin_comm, ← hA, hG.isSymm.bilin_comm]
  have unit : IsUnit A := by
    rw [(isQuot_iff hH).1 hA]
    exact hH.inv.isUnit.mul hG.isUnit
  have bij : Set.BijOn (A *ᵥ ·) (sharp G) (sharp H) :=
    ⟨fun _ => hA.mem_sharp_iff.2, (mulVec_injective_of_isUnit unit).injOn, fun y hy =>
      have ⟨y', e⟩ := mulVec_surjective_iff_isUnit.2 unit y
      ⟨y', hA.mem_sharp_iff.1 (e ▸ hy), e⟩⟩
  refine ⟨bij, fun _ _ => products .., fun c' s hs => ?_⟩
  have norm (y') : quad H (A *ᵥ y' - A *ᵥ c') = G.bilin (y' - c') (A *ᵥ (y' - c')) := by
    rw [← mulVec_sub, ← bilin_self, products]
  have shape_inv : (s ^ 2 • A⁻¹)⁻¹ = (s ^ 2)⁻¹ • A := by
    rw [Matrix.inv_smul_of_ne (by positivity), nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 unit)]
  rw [widthLaw, ← gaussianLaw_map_equiv (bij.equiv _) (summable_width hH hs _), sharpLaw, PMF.map_comp]
  refine congrArg₂ _ rfl (congrArg _ (funext fun y => ?_))
  rw [shape_inv, smul_mulVec, map_smul, ← norm, div_eq_inv_mul]
  rfl

section
omit [DecidableEq ι]
variable {a : ℝ} (ha : a ≠ 0)
include ha

private theorem smul_mem_sharp_iff {y : ι → ℝ} : a⁻¹ • y ∈ sharp (a • H) ↔ y ∈ sharp H := by
  simp only [sharp, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    smul_mulVec_smul ha]

/-- The map `y ↦ a⁻¹ y` onto the dual with respect to `a ⟨·,·⟩`. -/
@[expose] noncomputable def shrink : sharp H ≃ sharp (a • H) where
  toFun y := ⟨a⁻¹ • y.1, by exact (smul_mem_sharp_iff ha).2 y.2⟩
  invFun y := ⟨a • y.1, by exact (smul_mem_sharp_iff ha).1 (by simp [inv_smul_smul₀ ha])⟩
  left_inv _ := Subtype.ext (smul_inv_smul₀ ha _)
  right_inv _ := Subtype.ext (inv_smul_smul₀ ha _)

theorem ints_shrink (y : sharp H) : ints (shrink ha y) = ints y :=
  ints_eq ((smul_mulVec_smul ha _).trans (funext fun i => (cast_ints y i).symm))

end

/-- PAPER. Lemma 7.1 (b); `b` need not be integral. -/
theorem lem_change_scale (hH : H.PosDef) {s : ℝ} (hs : 0 < s) :
    (∀ G A, IsQuot G H A → IsQuot G (s ^ 2 • H) ((s ^ 2)⁻¹ • A)) ∧
      (sharp (s ^ 2 • H) : Set (ι → ℝ)) = ((s ^ 2)⁻¹ • ·) '' sharp H ∧
      (∀ c, (widthLaw H s c).map ((s ^ 2)⁻¹ • ·.1) = (widthLaw (s ^ 2 • H) 1 ((s ^ 2)⁻¹ • c)).map (·.1)) ∧
      ∀ y i, H.bilin y (Pi.single i 1) = (s ^ 2 • H).bilin ((s ^ 2)⁻¹ • y) (Pi.single i 1) := by
  have ne : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  refine ⟨fun G A hA y y' => ?_, Set.ext fun y => ⟨fun hy => ?_, ?_⟩, fun c => ?_, fun y i => ?_⟩
  · rw [hA, bilin_apply, bilin_apply, smul_mulVec (s ^ 2)⁻¹, smul_mulVec_smul ne]
  · exact ⟨_, ((shrink ne).symm ⟨y, hy⟩).2, inv_smul_smul₀ ne y⟩
  · rintro ⟨y, hy, rfl⟩
    exact (shrink ne ⟨y, hy⟩).2
  · rw [widthLaw, widthLaw, ← gaussianLaw_map_equiv (shrink ne) (summable_width (hH.smul (pow_pos hs 2)) one_pos _),
      PMF.map_comp]
    refine congrArg₂ _ rfl (congrArg _ (funext fun y => ?_))
    rw [shrink, Equiv.coe_fn_mk, ← smul_sub, quad_smul_vec, map_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [bilin_apply, bilin_apply, smul_mulVec, smul_dotProduct, dotProduct_smul, inv_smul_smul₀ ne]

/-- The integers `⟨y, e_i⟩`, read off the vector `y`. -/
private theorem map_ints_eq (hH : H.PosDef) (μ : PMF (sharp H)) :
    μ.map ints = (μ.map (·.1)).map fun y i => ⌊H.bilin y (Pi.single i 1)⌋ := by
  rw [PMF.map_comp]
  refine congrArg (PMF.map · μ) (funext fun y => funext fun i => ?_)
  rw [Function.comp, hH.isSymm.bilin_comm, bilin_apply, single_one_dotProduct, ← cast_ints, Int.floor_intCast]

/-- By 7.1 (a), the two distributions agree on the integers `b(y', e_i) = ⟨A y', e_i⟩`. -/
theorem IsQuot.map_ints (hA : IsQuot G H A) (hG : G.PosDef) (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c' : ι → ℝ) :
    (sharpLaw G (s ^ 2 • A⁻¹) c').map ints = (widthLaw H s (A *ᵥ c')).map ints := by
  obtain ⟨-, products, image⟩ := lem_change_operator hA hG hH
  rw [map_ints_eq hH, ← image c' s hs, map_ints_eq hG, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, products]

/-- The discrete Gaussian for `a b`, `Σ`, `c` is that for `b`, `a Σ`, `a c`, as `a b(y' - c, Σ⁻¹ (y' - c)) = b(y - a c,
(a Σ)⁻¹ (y - a c))` for `y = a y'`. -/
theorem map_shrink_symm (hG : G.PosDef) (hS : (G * Sg).PosDef) {a : ℝ} (ha : 0 < a) (c : ι → ℝ) :
    (sharpLaw (a • G) Sg c).map (shrink ha.ne').symm = sharpLaw G (a • Sg) (a • c) := by
  rw [sharpLaw, sharpLaw,
    ← gaussianLaw_map_equiv (shrink ha.ne').symm (summable_sharp hG (by simpa using hS.smul ha) (a • c))]
  simp only [shrink, Equiv.coe_fn_symm_mk, ← smul_sub, Matrix.inv_smul_of_ne ha.ne', bilin_apply, smul_mulVec,
    mulVec_smul, smul_inv_smul₀ ha.ne', dotProduct_smul, smul_dotProduct]

/-- By 7.1 (b), `D_{Λ*,s,c}` on the integers `⟨y, e_i⟩` is the law of width `1` for `s² ⟨·,·⟩`. -/
theorem map_ints_widthLaw (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    (widthLaw H s c).map ints = dualLaw (s ^ 2 • H) (H *ᵥ c) :=
  have ⟨_, _, image, products⟩ := lem_change_scale hH hs
  calc (widthLaw H s c).map ints = (widthLaw (s ^ 2 • H) 1 ((s ^ 2)⁻¹ • c)).map ints := by
        rw [map_ints_eq (hH.smul (pow_pos hs 2)), ← image, map_ints_eq hH, PMF.map_comp, PMF.map_comp]
        simp only [Function.comp_def, products]
    _ = dualLaw (s ^ 2 • H) (H *ᵥ c) := by
        simp only [map_ints_width (hH.smul (pow_pos hs 2)) one_pos, smul_mulVec_smul (pow_pos hs 2).ne', one_pow,
          div_one]
        rfl

/-- The same with the probabilities written out; `c` are the numbers `⟨c, e_i⟩`. -/
theorem dualLaw_smul (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    dualLaw (s ^ 2 • H) c = gaussianLaw fun n : ι → ℤ => quad H⁻¹ (fun i => n i - c i) / s ^ 2 := by
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 hH.isUnit c
  rw [← map_ints_widthLaw hH hs, map_ints_width hH hs]

end Change

/-! ## Widths that suffice for an integral form (Lemma 7.2, Lemma 9.6(a)) -/

open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(Tr A)^(1/2) + (2 x ‖A‖)^(1/2) ≤ (2π)^(1/2) s`. Condition (7.1) is the case `x = 2 log(8/ε)`, and (Width) of
Theorem 1.4 is (7.1) for `H = G Σ`, `s = 1`. -/
@[expose] def Width (G H : Matrix ι ι ℝ) (s x : ℝ) : Prop :=
  ∃ a, (a • H - G).PosSemidef ∧ √(H⁻¹ * G).trace + √(2 * x * a) ≤ √(2 * π) * s

variable {G : Matrix ι ι ℤ} {H : Matrix ι ι ℝ} {s x ε : ℝ}

theorem posDef_realM {ι : Type} [Fintype ι] {G : Matrix ι ι ℤ} (hG : Matrix.PosDef G) : (realM G).PosDef := by
  classical
  convert Matrix.posDef_map_ratCast_iff.2 hG.map_intCast using 1
  ext i j
  simp

/-- The condition is kept by the scaling of 7.1 (b): the trace and the norm of `A` are multiplied by `s⁻²`. -/
theorem Width.scale' {G : Matrix ι ι ℝ} {c : ℝ} (h : Width G H (c * s) x) (hH : H.PosDef) (hs : 0 < s) :
    Width G (s ^ 2 • H) (c * 1) x := by
  obtain ⟨a, ha, h⟩ := h
  have operator : (s ^ 2 • H)⁻¹ * G = (s ^ 2)⁻¹ • (H⁻¹ * G) :=
    ((isQuot_iff (hH.smul (pow_pos hs 2))).1 ((lem_change_scale hH hs).1 G _ ((isQuot_iff hH).2 rfl))).symm
  have trace_eq : ((s ^ 2 • H)⁻¹ * G).trace = (s ^ 2)⁻¹ * (H⁻¹ * G).trace := by rw [operator, trace_smul, smul_eq_mul]
  have norm_le : (((s ^ 2)⁻¹ * a) • s ^ 2 • H - G).PosSemidef := by
    rwa [smul_smul, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨_, norm_le, ?_⟩
  rw [trace_eq, mul_left_comm, sqrt_mul (by positivity), sqrt_mul (by positivity),
    sqrt_inv, sqrt_sq hs.le, ← mul_add, inv_mul_le_iff₀ hs]
  linarith

theorem Width.scale {G : Matrix ι ι ℝ} (h : Width G H s x) (hH : H.PosDef) (hs : 0 < s) :
    Width G (s ^ 2 • H) 1 x := by
  simpa using Width.scale' (c := 1) (by simpa) hH hs

/-- For `A = 1`. -/
theorem width_self {G : Matrix ι ι ℝ} (hG : G.PosDef) (h : √(Fintype.card ι) + √(2 * x) ≤ √(2 * π) * s) :
    Width G G s x := by
  exact ⟨1, by simpa using PosSemidef.zero, by simpa [nonsing_inv_mul G hG.isUnit_det] using h⟩

section
variable {G : Matrix ι ι ℝ}

/-- `‖A‖`, the largest eigenvalue of `A = H⁻¹ G`. -/
@[expose] noncomputable def topEigen (G H : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ (H⁻¹ * G))

private theorem topEigen_eq {P : Matrix ι ι ℝ} {a : ι → ℝ} (d : SimDiag H G P a) :
    topEigen G H = sSup (Set.range a) := by
  rw [topEigen, d.spectrum_inv_mul]

/-- `b(y, y) ≤ ‖A‖ ‖y‖²`. -/
theorem posSemidef_topEigen_smul_sub (hG : G.PosDef) (hH : H.PosDef) : (topEigen G H • H - G).PosSemidef := by
  obtain ⟨P, c, d⟩ := exists_simDiag hH hG.isHermitian
  rw [topEigen_eq d]
  exact (d.le_smul_iff _).2 fun i => le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- `‖A‖ ≤ Tr A`. -/
theorem topEigen_le_trace (hG : G.PosDef) (hH : H.PosDef) : topEigen G H ≤ (H⁻¹ * G).trace := by
  obtain ⟨P, c, d⟩ := exists_simDiag hH hG.isHermitian
  rw [topEigen_eq d, d.trace_inv_mul]
  exact Real.sSup_le (Set.forall_mem_range.2 fun i =>
    Finset.single_le_sum (fun k _ => d.nonneg hG.posSemidef k) (Finset.mem_univ i))
    (Finset.sum_nonneg fun k _ => d.nonneg hG.posSemidef k)

/-- `Width` is the printed inequality. -/
theorem width_iff (hG : G.PosDef) (hH : H.PosDef) (hx : 0 ≤ x) :
    Width G H s x ↔ √(H⁻¹ * G).trace + √(2 * x * topEigen G H) ≤ √(2 * π) * s := by
  refine ⟨fun ⟨a, ha, h⟩ => le_trans (add_le_add_right ?_ _) h, fun h => ⟨_, posSemidef_topEigen_smul_sub hG hH, h⟩⟩
  obtain ⟨P, c, d⟩ := exists_simDiag hH hG.isHermitian
  rw [topEigen_eq d]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Set.range_eq_empty]
  · gcongr
    exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 ((d.le_smul_iff a).1 ha))

end

/-- The bound for `‖A‖` may be taken positive. -/
private theorem Width.pos {G : Matrix ι ι ℝ} (h : Width G H 1 x) (hG : G.PosDef) (hH : H.PosDef) (hx : 0 < x) :
    ∃ a, 0 < a ∧ (a • H - G).PosSemidef ∧ √(H⁻¹ * G).trace + √(2 * x * a) ≤ √(2 * π) * 1 := by
  obtain ⟨a, ha, h⟩ := h
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · refine ⟨π / x, by positivity, Subsingleton.elim 0 (_ - G) ▸ .zero, ?_⟩
    simp [show 2 * x * (π / x) = 2 * π by field_simp]
  · have := ha.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨a, by nlinarith [hG.diag_pos (i := i), hH.diag_pos (i := i)], ha, h⟩

/-- A lattice `L` with `L_ℝ = Λ_ℝ` has a basis, the columns of `P`. -/
private theorem exists_coords (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (P : Matrix ι ι ℝ) (e : (ι → ℤ) ≃ L), IsUnit P ∧ ∀ k, (e k).1 = P *ᵥ fun i => (k i : ℝ) := by
  obtain b : Module.Basis ι ℤ L := IsZLattice.basis L
  refine ⟨(of fun i => (b i).1)ᵀ, b.equivFun.symm.toEquiv, ?_, fun k => ?_⟩
  · rw [isUnit_transpose, ← linearIndependent_rows_iff_isUnit]
    convert (b.ofZLatticeBasis ℝ L).linearIndependent using 1
    exact funext fun i => (b.ofZLatticeBasis_apply ℝ L i).symm
  · ext j
    simp [mulVec, dotProduct, mul_comm]

/-- `D_{L,1/(2s)}` in the coordinates of a basis of `L`. -/
theorem pr_lattice_eq (hH : H.PosDef) (hs : 0 < s) {L : Submodule ℤ (ι → ℝ)} {P : Matrix ι ι ℝ} {e : (ι → ℤ) ≃ L}
    (hP : IsUnit P) (he : ∀ k, (e k).1 = P *ᵥ fun i => (k i : ℝ)) (p : (ι → ℝ) → Prop) :
    (gaussianLaw fun z : L => quad H z / (1 / (2 * s)) ^ 2).prob {z | p z} =
      (formLaw ((4 : ℝ) • (Pᵀ * (s ^ 2 • H) * P)) 0).prob {k | p (P *ᵥ fun i => (k i : ℝ))} := by
  have exponent : (fun k : ι → ℤ => quad H (e k).1 / (1 / (2 * s)) ^ 2) =
      fun k => quad ((4 : ℝ) • (Pᵀ * (s ^ 2 • H) * P)) fun i => k i - (0 : ι → ℝ) i := by
    funext k
    simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, quad_conj, Pi.zero_apply, sub_zero]
    field
  have pos := ((hH.smul (pow_pos hs 2)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hP)).smul
    (four_pos (α := ℝ))
  have summable : GaussSummable fun z : L => quad H z / (1 / (2 * s)) ^ 2 :=
    (gaussSummable_equiv e).1 (exponent ▸ gaussSummable_form pos 0)
  rw [pr_gaussianLaw_equiv e summable, exponent]
  simp only [formLaw, Set.preimage_ofPred_eq, he]

section
variable {A : Matrix ι ι ℝ}

/-- Proof of 7.2: for `S = s² ⟨·,·⟩` we have `Tr(S⁻¹ b) = s⁻² Tr A` and `‖S⁻¹ b‖ = s⁻² ‖A‖`, so the hypothesis is that
of Lemma A.5 for `λ₀ = 1`. -/
private theorem exists_conc (hG : Matrix.PosDef G) (hH : H.PosDef) (hA : IsQuot (realM G) H A) (hs : 0 < s) (hx : 1 ≤ x)
    (h : √A.trace + √(2 * x * sSup (spectrum ℝ A)) ≤ √(2 * π) * s) : ∃ a, 0 < a ∧
      (a • s ^ 2 • H - realM G).PosSemidef ∧ √((s ^ 2 • H)⁻¹ * realM G).trace + √(2 * x * a) ≤ √(2 * π) * 1 := by
  obtain rfl := (isQuot_iff hH).1 hA
  exact (((width_iff (posDef_realM hG) hH (by linarith)).2 h).scale hH hs).pos (posDef_realM hG)
    (hH.smul (pow_pos hs 2)) (by linarith)

/-- PAPER. Lemma 7.2 (a); `‖A‖` is the largest eigenvalue. -/
theorem lem_width_ball (hG : Matrix.PosDef G) (hH : H.PosDef) (hA : IsQuot (realM G) H A) (hs : 0 < s) (hx : 1 ≤ x)
    (h : √A.trace + √(2 * x * sSup (spectrum ℝ A)) ≤ √(2 * π) * s) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (gaussianLaw fun z : L => quad H z / (1 / (2 * s)) ^ 2).prob {z | 1 / 4 ≤ quad (realM G) z} ≤ exp (-x) := by
  obtain ⟨a, pos, norm_le, conc⟩ := exists_conc hG hH hA hs hx h
  obtain ⟨P, e, hP, he⟩ := exists_coords L
  have det := (isUnit_iff_isUnit_det P).1 hP
  have tail := formLaw_ball_tail (S := Pᵀ * (s ^ 2 • H) * P) (B := Pᵀ * realM G * P)
    ((hH.smul (pow_pos hs 2)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hP))
    ((posDef_realM hG).posSemidef.conjTranspose_mul_mul_same P) (le_of_eq ?_) pos ?_ (by linarith) conc one_half_pos
  · rw [pr_lattice_eq hH hs hP he fun z => 1 / 4 ≤ quad (realM G) z]
    simp only [quad_conj] at tail
    rwa [show ((1 / 2 : ℝ) ^ 2)⁻¹ = 4 by norm_num, show (1 / 2 * 1 : ℝ) ^ 2 = 1 / 4 by ring] at tail
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ det, ← Matrix.mul_assoc,
      nonsing_inv_mul_cancel_right Pᵀ _ (by simpa using det)]
  · convert norm_le.conjTranspose_mul_mul_same P using 1
    simp [Matrix.mul_sub, Matrix.sub_mul]

/-- PAPER. Lemma 7.2 (b); `‖A‖` is the largest eigenvalue. -/
theorem lem_width_mass (hG : Matrix.PosDef G) (hH : H.PosDef) (hA : IsQuot (realM G) H A) (hs : 0 < s) (hx : 1 ≤ x)
    (h : √A.trace + √(2 * x * sSup (spectrum ℝ A)) ≤ √(2 * π) * s) :
    (gaussianSum fun y : {y : ι → ℤ // y ≠ 0} => quad H (fun i => y.1 i) / (1 / s) ^ 2) ≤ 2 * exp (-x) := by
  obtain ⟨a, pos, norm_le, conc⟩ := exists_conc hG hH hA hs hx h
  have hS := hH.smul (pow_pos hs 2)
  have integral (y : ι → ℤ) (hy : y ≠ 0) : 1 ^ 2 ≤ quad (realM G) fun i => (y i : ℝ) := by
    refine le_of_le_of_eq ?_ (quad_map (Int.castRingHom ℝ) G y).symm
    rw [eq_intCast]
    exact_mod_cast hG.quad_pos hy
  have mass := formMass_sub_one_le hS (posDef_realM hG).posSemidef le_rfl pos norm_le hx integral conc
  simpa [formMass_zero_sub_one hS, map_smul, mul_comm] using mass

end

/-- Lemma 7.2 (b), in the form in which it is used. -/
theorem Width.mass (h : Width (realM G) H s x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hs : 0 < s) (hx : 1 ≤ x) :
    formMass (s ^ 2 • H) 0 - 1 ≤ 2 * exp (-x) := by
  have mass := lem_width_mass hG hH ((isQuot_iff hH).2 rfl) hs hx
    ((width_iff (posDef_realM hG) hH (by linarith)).1 h)
  simpa [formMass_zero_sub_one (hH.smul (pow_pos hs 2)), map_smul, mul_comm] using mass

/-- Proof of 9.6 (a): `ℓ = log(2/ε) ≥ log 8`, and `log(8/ε) = ℓ + log 4 ≤ (5/3) ℓ`. -/
private theorem log_eight_div_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) :
    log 8 ≤ log (2 / ε) ∧ log (8 / ε) ≤ 5 / 3 * log (2 / ε) := by
  have h8 : log 8 ≤ log (2 / ε) := by logs
  have e : log (8 / ε) = log (2 / ε) + log 4 := by logs
  have ratio : log 4 = 2 / 3 * log 8 := by logs
  exact ⟨h8, by linarith only [h8, e, ratio]⟩

/-- Proof of 9.6 (a): `(4ℓ)^(-1/2) + (5/3)^(1/2) < 1.64` for `ℓ ≥ log 8`. -/
private theorem sqrt_add_sqrt_lt {l : ℝ} (hl : log 8 ≤ l) : √(1 / (4 * l)) + √(5 / 3) < 1.64 := by interval

/-- Lemma 9.6 (a): the condition on a sampling instance implies (Width). As `‖Σ⁻¹‖ ≤ Tr Σ⁻¹ ≤ 1/(4ℓ)`, the left-hand
side of (Width) is at most `(4ℓ)^(-1/2) + (5/3)^(1/2)`. -/
theorem width_of_trace_le {G S : Matrix ι ι ℝ} (hG : G.PosDef) (hS : S.PosDef) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4)
    (h : (S⁻¹ * G).trace ≤ 1 / (4 * log (2 / ε))) : Width G S 1 (2 * log (8 / ε)) := by
  obtain ⟨h8, h2⟩ := log_eight_div_le h0 h1
  have hl : 0 < log (2 / ε) := (log_pos (by norm_num)).trans_le h8
  have ht := Matrix.trace_inv_mul_nonneg hS hG.posSemidef
  have norm_le_trace : ((S⁻¹ * G).trace • S - G).PosSemidef := Matrix.le_trace_smul hS hG.posSemidef
  have second_term_le : √(2 * (2 * log (8 / ε)) * (S⁻¹ * G).trace) ≤ √(5 / 3) := sqrt_le_sqrt <|
    calc _ ≤ 2 * (2 * (5 / 3 * log (2 / ε))) * (1 / (4 * log (2 / ε))) := by gcongr
      _ = _ := by field_simp; norm_num
  have right_side : 1.64 < √(2 * π) := lt_sqrt_of_sq_lt (by linarith [pi_gt_three])
  refine ⟨_, norm_le_trace, le_of_lt ?_⟩
  calc _ ≤ √(1 / (4 * log (2 / ε))) + √(5 / 3) := add_le_add (sqrt_le_sqrt h) second_term_le
    _ < 1.64 := sqrt_add_sqrt_lt h8
    _ < √(2 * π) * 1 := right_side.trans_eq (mul_one _).symm

/-! ## The printed forms of the width condition and of the target (7.3, 1.4 (c), 9.6 (a)) -/

variable {G S : Matrix ι ι ℝ}

/-- Condition (7.1) is `Width` for `x = 2 log (8/ε)`. -/
theorem width_log_iff {ε : ℝ} (hG : G.PosDef) (hH : H.PosDef) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    Width G H s (2 * log (8 / ε)) ↔ √(H⁻¹ * G).trace + √(4 * log (8 / ε) * topEigen G H) ≤ √(2 * π) * s := by
  have : 0 ≤ log (8 / ε) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rw [width_iff hG hH (by positivity), ← mul_assoc 2, show (2 : ℝ) * 2 = 4 by norm_num]

/-- For Lemma 9.6 (a): `G Σ = S` for the matrix `G⁻¹ S` of the operator `Σ` with `S(x, y) = b(Σ x, y)`. -/
theorem mul_inv_mul (hG : G.PosDef) (S : Matrix ι ι ℝ) : G * (G⁻¹ * S) = S :=
  mul_nonsing_inv_cancel_left _ _ hG.isUnit_det

/-- In Theorem 1.4 (c) the operator `A` is `Σ⁻¹`. -/
theorem inv_mul_mul {Sg : Matrix ι ι ℝ} (hG : G.PosDef) : (G * Sg)⁻¹ * G = Sg⁻¹ := by
  rw [Matrix.mul_inv_rev, nonsing_inv_mul_cancel_right _ _ hG.isUnit_det]

/-- Theorem 1.4 (c), proof: (Width) is condition (7.1) for `⟨y, y'⟩ = b(y, Σ y')` and `s = 1`. -/
theorem widthCond_iff {Sg : Matrix ι ι ℝ} {ε : ℝ} (hG : G.PosDef) (hS : (G * Sg).PosDef) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    WidthCond Sg ε ↔ Width G (G * Sg) 1 (2 * log (8 / ε)) := by
  rw [width_log_iff hG hS h0 h1, topEigen, inv_mul_mul hG, mul_one, WidthCond]

/-- A condition of this form for `Σ = s²` is a lower bound for `s`. -/
theorem scalar_le_iff [Nonempty ι] {w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    √(s ^ 2 • (1 : Matrix ι ι ℝ))⁻¹.trace + √(x * sSup (spectrum ℝ (s ^ 2 • (1 : Matrix ι ι ℝ))⁻¹)) ≤ w ↔
      (√(Fintype.card ι) + √x) / w ≤ s := by
  have e : (s ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) = algebraMap ℝ _ (s ^ 2)⁻¹ := (Algebra.algebraMap_eq_smul_one _).symm
  rw [Matrix.inv_smul_of_ne (by positivity), inv_one, trace_smul, trace_one, e, spectrum.scalar_eq, csSup_singleton,
    smul_eq_mul, mul_comm (s ^ 2)⁻¹]
  simp only [← div_eq_mul_inv, sqrt_div' _ (sq_nonneg s), sqrt_sq hs.le, ← add_div]
  exact div_le_comm₀ hs hw

/-- Lemma 9.6 (b) for a sampling instance. -/
theorem map_ints_sharpLaw_inv (hG : G.PosDef) (hS : S.PosDef) (c : ι → ℝ) :
    (sharpLaw G (G⁻¹ * S) (G⁻¹ *ᵥ c)).map ints = dualLaw S c := by
  rw [map_ints_sharpLaw hG (by rwa [mul_inv_mul hG]), mul_inv_mul hG, mulVec_inv_cancel _ hG.isUnit_det]

variable {I : SamplingInstance}

theorem isForm_of_valid (h : I.Valid) : Matrix.PosDef I.b :=
  posDef_map_intCast_iff.1 <| posDef_map_ratCast_iff.1 (by convert h.posDef_b using 1; ext; simp)

/-- Lemma 9.6 (a). -/
theorem width_of_valid (h : I.Valid) : Width (realM I.b) I.SR 1 (2 * log (8 / I.eps)) :=
  width_of_trace_le h.posDef_b h.posDef_S (by linarith [I.le_eps]) I.eps_le h.trace_le

end QL.Sampler
