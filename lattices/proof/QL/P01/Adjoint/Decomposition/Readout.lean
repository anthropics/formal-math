/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Gamma
public import QL.P01.Pair.Poly
import QL.P01.Adjoint.Chains.Series
public import QL.P01.Pair.PolyReduced
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.LinAlg.Form.Schwarz

/-! # Part 2 of the circuit of Theorem 36.3: from elements of `Γ(𝔮)` to isometries -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

section
variable {ι : Type} [Fintype ι] {r : ℕ} (S : Matrix ι ι ℚ) (e e' : Fin r → ι → ℚ)
  [DecidableEq ι] (L : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (q : Submodule ℤ (Matrix ι ι ℚ))

/-- `c_i`, for the basis `(e_i)`. -/
abbrev centerAt (y : Fin r → ι → ℚ) (i : Fin r) : ι → ℚ := centerBy (gsCoeffs S e) (S.bilin.gramSchmidt y) i

/-- The vectors `y_i`, for the bases `(e_i)` and `(e'_i)`. -/
@[expose] noncomputable def images (a : Fin r → ι → ℚ) (i : Fin r) : ι → ℚ :=
  (imageRounds S (gsCoeffs S e) (planes S e') a i).2

/-- The vectors `c_i`, `ỹ_i`, `y_i` for `γ = 1 + X̄`. -/
@[expose] noncomputable def vectorsOf (X : Matrix ι ι ℚ) : Fin r → Image ι :=
  imageRounds S (gsCoeffs S e) (planes S e') fun i => (1 + X) *ᵥ e i

/-- The maps `h` for the list of the `γ = 1 + X̄`. -/
@[expose] noncomputable def candidates (l : List (Matrix ι ι ℚ)) : List (Matrix ι ι ℚ) :=
  (l.map (vectorsOf S e e')).map fun s => mapOf (coordMap S e) fun i => (s i).2

open Classical in
/-- Part 2 for this list. -/
@[expose] noncomputable def isometries (l : List (Matrix ι ι ℚ)) : List (Matrix ι ι ℚ) :=
  (candidates S e e' l).filter (Retains S L Ω q)

variable {S e e' L Ω q} {N M : Submodule ℤ (ι → ℚ)} {κ : ℕ}

private theorem foldl_update {α : Type} {F : (Fin r → α) → Fin r → α}
    (hF : ∀ y y' i, (∀ j < i, y j = y' j) → F y i = F y' i) {l : List (Fin r)} (hl : l.Pairwise (· < ·))
    (y₀ y : Fin r → α) (hy : y = l.foldl (fun y i => Function.update y i (F y i)) y₀) :
    (∀ i ∈ l, y i = F y i) ∧ ∀ i ∉ l, y i = y₀ i := by
  induction l generalizing y₀ with
  | nil => simp [hy]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨h, h'⟩ := ih hl (Function.update y₀ a (F y₀ a)) hy
    have out (i) (hi : i ∉ a :: l) : y i = y₀ i := by
      rw [h' i (List.not_mem_of_not_mem_cons hi), Function.update_of_ne (List.ne_of_not_mem_cons hi)]
    refine ⟨List.forall_mem_cons.2 ⟨?_, h⟩, out⟩
    rw [h' a fun h => (ha a h).false, Function.update_self]
    exact hF _ _ _ fun j hj => (out j fun h => hj.not_ge ((List.mem_cons.1 h).elim Eq.ge fun h => (ha j h).le)).symm

section
omit [DecidableEq ι]

private theorem imageAt_congr {m : Matrix (Fin r) (Fin r) ℚ} {p : Planes ι r} {g g' : Fin r → ι → ℚ} {i : Fin r}
    (h : ∀ j < i, g j = g' j) (a : ι → ℚ) : imageAt S m p g i a = imageAt S m p g' i a := by
  have center : centerBy m g i = centerBy m g' i := Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Iio.1 hj)]
  have component (y) : orthogonalTo S g i y = orthogonalTo S g' i y :=
    congrArg _ (Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Iio.1 hj)])
  simp only [imageAt, center, component]

private theorem imageRounds_fixed {m : Matrix (Fin r) (Fin r) ℚ} {p : Planes ι r} (a : Fin r → ι → ℚ) (i : Fin r) :
    imageRounds S m p a i = imageAt S m p (fun j => (imageRounds S m p a j).1.2) i (a i) :=
  (foldl_update (F := fun s i => imageAt S m p (fun j => (s j).1.2) i (a i))
    (fun _ _ _ h => imageAt_congr (fun j hj => congrArg (·.1.2) (h j hj)) _)
    (List.pairwise_lt_finRange r) _ _ rfl).1 i (List.mem_finRange i)

/-- A round gives its final values from a state that holds the earlier rounds. -/
private theorem imageAt_held {m : Matrix (Fin r) (Fin r) ℚ} {p : Planes ι r} {a : Fin r → ι → ℚ} {u v : List (Fin r)}
    {i : Fin r} (split : List.finRange r = u ++ i :: v) {s : Fin r → Image ι}
    (h : ∀ j, s j = if j ∈ u then imageRounds S m p a j else (((0, []), 0), 0)) :
    imageAt S m p (fun j => (s j).1.2) i (a i) = imageRounds S m p a i := by
  have later : ∀ j ∈ v, i < j := (List.pairwise_cons.1 (List.pairwise_append.1
    (split ▸ List.pairwise_lt_finRange r)).2.1).1
  have earlier (j) (hj : j < i) : j ∈ u := by
    simpa [hj.ne, mt (later j) hj.not_gt] using (congrArg (j ∈ ·) split).mp (List.mem_finRange j)
  rw [imageRounds_fixed]
  exact imageAt_congr (fun j hj => by rw [h, ite_eq_left (earlier j hj)]) _

/-- The held vectors `ỹ_j` are the Gram-Schmidt vectors of the `y_j`. -/
private theorem held_eq_gs (a : Fin r → ι → ℚ) (i : Fin r) :
    (imageRounds S (gsCoeffs S e) (planes S e') a i).1.2 = S.bilin.gramSchmidt (images S e e' a) i := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  rw [LinearMap.BilinForm.gramSchmidt_eq, images, imageRounds_fixed, imageAt_congr ih]
  rfl

private theorem images_eq (a : Fin r → ι → ℚ) (i : Fin r) :
    images S e e' a i = reducedAt S e' (centerAt S e (images S e e' a) i) (a i) := by
  rw [images, imageRounds_fixed, imageAt_congr fun j _ => held_eq_gs a j]
  rfl

/-- The recursion determines the `y_i`. -/
private theorem imageRounds_unique {a y : Fin r → ι → ℚ} (h : ∀ i, reducedAt S e' (centerAt S e y i) (a i) = y i)
    (i : Fin r) : imageRounds S (gsCoeffs S e) (planes S e') a i =
      (((centerAt S e y i, planeRounds S (planes S e') (centerAt S e y i) (a i)), S.bilin.gramSchmidt y i), y i) := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  rw [imageRounds_fixed, imageAt_congr fun j hj => congrArg (·.1.2) (ih j hj), LinearMap.BilinForm.gramSchmidt_eq y,
    ← h i]
  rfl

private theorem images_unique {a y : Fin r → ι → ℚ} (h : ∀ i, reducedAt S e' (centerAt S e y i) (a i) = y i) :
    images S e e' a = y :=
  funext fun i => congrArg (·.2) (imageRounds_unique h i)

theorem mapOf_mulVec (hS : S.PosDef) (he : LinearIndependent ℚ e) (y : Fin r → ι → ℚ) (i : Fin r) :
    mapOf (coordMap S e) y *ᵥ e i = y i := by
  have dual (l) : coordMap S e l ⬝ᵥ e i = if l = i then 1 else 0 := by
    rw [← pair_dualFam hS he, bilin_apply, dotProduct_mulVec, LinearMap.BilinForm.dualFamily_bilin, coordMap,
      ← Matrix.mul_assoc]
    rfl
  simp [mapOf, sum_mulVec, vecMulVec_mulVec, dual]

/-- The `y_i` depend only on the classes. -/
theorem images_congr (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ) {a a' : Fin r → ι → ℚ}
    (h : ∀ i, a i - a' i ∈ M) : images S e e' a = images S e e' a' := by
  refine images_unique fun i => ?_
  have := reducedAt_spec hS he' (centerAt S e (images S e e' a') i) (a' i)
  rw [← images_eq] at this
  exact this.2.eq hS he' (by simpa using sub_mem this.1 (h i))

/-- Step 2 of the proof: `y_i = h e_i` for an isometry `h`. -/
theorem images_isometry (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ)
    (short : ∀ i l, quad S (S.bilin.gramSchmidt e i) * quad S (S.bilin.gramSchmidt e' l) < 1 / 4) {g : Matrix ι ι ℚ}
    (hg : gᵀ * S * g = S) :
    images S e e' (fun i => g *ᵥ e i) = fun i => g *ᵥ e i := by
  refine images_unique fun i => IsReducedAt.eq hS he' (fun l => ?_) (by simp)
  have orthogonalized (j) : S.bilin.gramSchmidt (fun i => g *ᵥ e i) j = g *ᵥ S.bilin.gramSchmidt e j := gs_mulVec hg ..
  have difference : g *ᵥ e i - centerAt S e (fun i => g *ᵥ e i) i = g *ᵥ S.bilin.gramSchmidt e i := by
    simp only [LinearMap.BilinForm.gramSchmidt_eq e i, centerBy, gsCoeffs, of_apply, orthogonalized, mulVec_sub,
      bilin_self, mulVec_sum, mulVec_smul]
  have sq_lt : S.bilin (g *ᵥ e i - centerAt S e (fun i => g *ᵥ e i) i) (S.bilin.gramSchmidt e' l) ^ 2 < (1 / 2) ^ 2 :=
    calc _ ≤ quad S (g *ᵥ S.bilin.gramSchmidt e i) * quad S (S.bilin.gramSchmidt e' l) :=
      difference ▸ bilin_sq_le hS.posSemidef ..
      _ = quad S (S.bilin.gramSchmidt e i) * quad S (S.bilin.gramSchmidt e' l) := by rw [← quad_conj, hg]
      _ < 1 / 4 := short i l
      _ = _ := by norm_num
  exact (abs_lt_of_sq_lt_sq' sq_lt (by norm_num)).imp_right le_of_lt

/-- Step 3 of the proof: `‖y_i‖ ≤ B₀ + (1/2) ∑ j < i, ‖y_j‖`, from `‖y_i - c_i‖ ≤ B₀`, `|𝗆_ij| ≤ 1/2` and
`‖ỹ_j‖ ≤ ‖y_j‖`. -/
private theorem norm_step (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ)
    (red : IsSizeReduced (gramOn S.bilin e)) (y : Fin r → ι → ℚ) (i : Fin r) (a : ι → ℚ) :
    √(quad S (reducedAt S e' (centerAt S e y i) a) : ℚ) ≤
      1 / 2 * √(∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹ : ℚ) + 1 / 2 * ∑ j ∈ Finset.Iio i, √(quad S (y j) : ℚ) := by
  obtain ⟨φ, _, emb⟩ := RatLat.exists_emb (ι → ℚ) hS
  set c := centerAt S e y i
  have near : ‖φ (reducedAt S e' c a - c)‖ ≤ 1 / 2 * √(∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹ : ℚ) := by
    refine (emb.norm_eq _).trans_le
      ((Real.sqrt_le_sqrt (Rat.cast_le.2 ((reducedAt_spec hS he' c a).2.quad_le hS he'))).trans_eq ?_)
    rw [Rat.cast_div, Real.sqrt_div' _ (by norm_num), show ((4 : ℚ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring
  have coefficient (j) (hj : j < i) : ‖(gsCoeffs S e i j : ℝ)‖ ≤ 1 / 2 := by
    rw [gsCoeffs, of_apply, ← bilin_self, LinearMap.BilinForm.apply_gramSchmidt_div hS.isSymm.bilin_comm _ hj]
    simpa [Real.norm_eq_abs, -Rat.norm_cast_real] using (Rat.cast_le (K := ℝ)).2 (red i j)
  have component (j) : ‖φ (S.bilin.gramSchmidt y j)‖ ≤ ‖φ (y j)‖ := emb.norm_le_iff.2 (quad_gs_le hS y j)
  have center : ‖φ c‖ ≤ 1 / 2 * ∑ j ∈ Finset.Iio i, √(quad S (y j) : ℚ) := by
    rw [Finset.mul_sum, show c = ∑ j ∈ Finset.Iio i, gsCoeffs S e i j • S.bilin.gramSchmidt y j from rfl, map_sum]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [RatLat.map_qsmul, norm_smul, ← emb.norm_eq]
    exact mul_le_mul (coefficient j (Finset.mem_Iio.1 hj)) (component j) (by positivity) (by norm_num)
  rw [← sub_add_cancel (reducedAt S e' c a) c, ← emb.norm_eq, map_add]
  exact (norm_add_le ..).trans (add_le_add near center)

/-- Step 3 of the proof: the step of the induction for `‖y_i‖ ≤ B₀ (3/2)^(i-1)`. -/
private theorem quad_step (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ)
    (red : IsSizeReduced (gramOn S.bilin e)) {y : Fin r → ι → ℚ} {i : Fin r} (a : ι → ℚ)
    (h : ∀ j < i, quad S (y j) ≤ (∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹) / 4 * (9 / 4) ^ j.1) :
    quad S (reducedAt S e' (centerAt S e y i) a) ≤ (∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹) / 4 * (9 / 4) ^ i.1 :=
      by
  have step := norm_step hS he' red y i a
  have nn : (0 : ℝ) ≤ (∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹ : ℚ) :=
    mod_cast Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Matrix.PosSemidef.quad_nonneg hS.posSemidef _)
  generalize ∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹ = B at *
  have key (x : ℚ) (k : ℕ) : x ≤ B / 4 * (9 / 4) ^ k ↔ √x ≤ 1 / 2 * √B * (3 / 2) ^ k := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt nn, ← pow_mul, mul_comm k, pow_mul,
      ← Rat.cast_le (K := ℝ)]
    push_cast
    exact iff_of_eq (congrArg _ (by ring))
  have geometric : ∑ j ∈ Finset.Iio i, (3 / 2 : ℝ) ^ j.1 = ((3 / 2) ^ i.1 - 1) / (3 / 2 - 1) := by
    rw [← geom_sum_eq (by norm_num), ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    rfl
  rw [key]
  calc _ ≤ _ := step
    _ ≤ 1 / 2 * √B + 1 / 2 * ∑ j ∈ Finset.Iio i, 1 / 2 * √B * (3 / 2) ^ j.1 := by
        gcongr with j hj
        exact (key _ _).1 (h j (Finset.mem_Iio.1 hj))
    _ = _ := by
        rw [← Finset.mul_sum, geometric]
        ring

/-- Step 3 of the proof: `‖y_i‖ ≤ B₀ (3/2)^(i-1)`. -/
theorem quad_images_le (hS : S.PosDef) [M.IsLattice ℚ] (he' : IsBasis e' (sharp S M) ℚ)
    (red : IsSizeReduced (gramOn S.bilin e)) (a : Fin r → ι → ℚ) (i : Fin r) :
    quad S (images S e e' a i) ≤ (∑ l, (quad S (S.bilin.gramSchmidt e' l))⁻¹) / 4 * (9 / 4) ^ i.1 := by
  induction i using WellFoundedLT.induction with | ind i ih => exact images_eq a i ▸ quad_step hS he' red _ ih

omit [Fintype ι] in
private theorem mapOf_eq (C : Matrix (Fin r) ι ℚ) (y : Fin r → ι → ℚ) : (of y)ᵀ * C = mapOf C y := by
  ext j k
  simp [mapOf, Matrix.sum_apply, vecMulVec_apply, mul_apply]

end

private theorem moved_mem (he : IsBasis e L ℚ) {X : Matrix ι ι ℚ} (hX : X ∈ nn L L) (j : Fin r) :
    (1 + X) *ᵥ e j ∈ L := by
  rw [add_mulVec, one_mulVec]
  exact add_mem (he.mem j) (hX _ (he.mem j))

/-- PAPER. Proof of Theorem 36.3, part 2: the test holds if and only if `h ∈ O(L; 𝔮)`. -/
theorem retains_iff (hS : S.PosDef) [L.IsLattice ℚ] {h : Matrix ι ι ℚ} :
    Retains S L Ω q h ↔ ∃ g ∈ OrthQ S L Ω q, g.1 = h := by
  refine ⟨fun ⟨iso, respects, mem⟩ => ?_, fun ⟨g, hg, e⟩ => e ▸ ⟨hg.1.1, hg.1.2, hg.2⟩⟩
  obtain ⟨g, left, right⟩ := iso.exists_inv hS
  exact ⟨⟨h, g, right, left⟩, ⟨⟨iso, respects⟩, mem⟩, rfl⟩

theorem allIn_isometries (hS : S.PosDef) [L.IsLattice ℚ] (l : List (Matrix ι ι ℚ)) :
    AllIn (isometries S e e' L Ω q l) (OrthQ S L Ω q) :=
  fun _ hx => (retains_iff hS).1 (by simpa using (List.mem_filter.1 hx).2)

variable (h : Setup S L N Ω q κ) (he : IsBasis e L ℚ) (he' : IsBasis e' (sharp S ((2 : ℤ) ^ κ • N)) ℚ)
  (short : ∀ i l, quad S (S.bilin.gramSchmidt e i) * quad S (S.bilin.gramSchmidt e' l) < 1 / 4)
include he he' short

private theorem Setup.mapOf_images {X : Matrix ι ι ℚ} (hX : X ∈ q) {g}
    (e₁ : Gam.of L ((2 : ℤ) ^ κ • N) q X = h.barHom g) :
    mapOf (coordMap S e) (images S e e' fun i => (1 + X) *ᵥ e i) = g.1.1 := by
  have := h.pair.latL
  have := h.latM
  obtain ⟨Y, hY, eY⟩ := (h.of_eq_iff hX g.2.2).1 e₁
  rw [images_congr h.pair.posDef he' (a' := fun i => g.1.1 *ᵥ e i) fun i => ⟨Y *ᵥ e i, hY.1 _ (he.mem i), ?_⟩,
    images_isometry h.pair.posDef he' short g.2.1.1.form]
  · exact toLin'.injective (LinearMap.ext_on_range he.span_eq_top (mapOf_mulVec h.pair.posDef he.indep _))
  · rw [← sub_mulVec, show 1 + X - g.1.1 = X - (g.1.1 - 1) by abel, ← eY]
    exact (smul_mulVec ..).symm

/-- If the `1 + X̄` lie in the image `H` of `O(L; 𝔮)` and generate it, the output generates `O(L; 𝔮)`, as `h ↦ h̄` is
injective by 35.3 (c). -/
theorem Setup.generates_isometries {l : List (Matrix ι ι ℚ)} (hl : ∀ X ∈ l, X ∈ q)
    (gen : Subgroup.closure {g | g ∈ l.map (Gam.of L ((2 : ℤ) ^ κ • N) q)} = h.barHom.range) :
    Generates (isometries S e e' L Ω q l) (OrthQ S L Ω q) := by
  have := h.pair.latL
  refine congrArg SetLike.coe (le_antisymm (b := orthQ h.pair Ω h.mul_le) ((Subgroup.closure_le _).2 fun g hg => ?_)
    fun g hg => ?_)
  · obtain ⟨g', hg', e⟩ := allIn_isometries h.pair.posDef l _ hg
    exact Units.ext e ▸ hg'
  · have : h.barHom.range ≤ (Subgroup.comap (orthQ h.pair Ω h.mul_le).subtype
        (.closure {g | g.1 ∈ isometries S e e' L Ω q l})).map h.barHom := by
      refine gen.ge.trans ((Subgroup.closure_le _).2 fun γ hγ => ?_)
      obtain ⟨g, eg⟩ := gen.le (Subgroup.subset_closure hγ)
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hγ
      refine ⟨g, Subgroup.subset_closure (List.mem_filter.2 ⟨?_, ?_⟩), eg⟩
      · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hX, h.mapOf_images he he' short (hl X hX) eg.symm⟩
      · exact (@decide_eq_true_iff _ (_)).2 ((retains_iff h.pair.posDef).2 ⟨g.1, g.2, rfl⟩)
    obtain ⟨g', hg', e⟩ := this ⟨⟨g, hg⟩, rfl⟩
    rwa [h.embedding.2.1.1 e] at hg'

end

section
variable {ι : Type} [Fintype ι] {r a b g g' c : ℕ} {S : Matrix ι ι ℚ} {e y : Fin r → ι → ℚ}

private theorem digits_entry {μ ν : Type} {m : ℕ} {A : Matrix μ ν ℚ} (h : Ht m A) (j k) : LogHeightLE (m + m) (A j k) :=
  .of_abs_le (h.den_le j k) (h.abs_le j k)

private theorem digits_gsCoeffs (hS : Ht a S) (he : Ht b (of e))
    (hg : ∀ j, Ht g (of fun _ : Unit => S.bilin.gramSchmidt e j))
    (k j : Fin r) : LogHeightLE (4 * (a + 2 * (b + g + Fintype.card ι))) (gsCoeffs S e k j) := by
  have both : Ht (b + g) (of ![e k, S.bilin.gramSchmidt e j]) :=
    (HtOn.union he (hg j)).ht (Fin.forall_fin_two.2 ⟨fun c => .inl ⟨k, c, rfl⟩, fun c => .inr ⟨(), c, rfl⟩⟩)
  have entry (i l) := gramOn_apply S.bilin ![e k, S.bilin.gramSchmidt e j] i l ▸ digits_entry (hS.gram both) i l
  exact ((entry 0 1).mul (entry 1 1).inv).mono (by omega)

private theorem digits_centerAt (coefficients : ∀ k j, LogHeightLE c (gsCoeffs S e k j))
    (hg' : ∀ j, Ht g' (of fun _ : Unit => S.bilin.gramSchmidt y j)) (k : Fin r) (l : ι) :
    LogHeightLE (r * (c + 2 * g' + 1)) (centerAt S e y k l) := by
  rw [centerAt, centerBy, Finset.sum_apply]
  exact (LogHeightLE.sum (m := c + 2 * g') fun j _ => ((coefficients k j).mul (digits_entry (hg' j) () l)).mono
    (by omega)).mono (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin r)))

end

/-- The members of a family with short entries, and the zero vector. -/
private theorem small_members {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {r c : Γ.ι → ℕ}
    {y : ∀ i, Fin (r i) → ι i → ℚ} (hι : PolyEnum Γ ι) (hc : PBd Γ c) (digits : ∀ i j l, LogHeightLE (c i) (y i j l)) :
    Small Γ _ fun i x => x = 0 ∨ ∃ j, x = y i j :=
  (Small.pi hι (.rat hc hc)).mono <| by
    rintro i _ (rfl | ⟨j, rfl⟩) l
    exacts [⟨Nat.one_le_two_pow, by simp⟩, ⟨(digits i j l).den, (digits i j l).abs_le⟩]

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {r : Γ.ι → ℕ} {S : ∀ i, Matrix (ι i) (ι i) ℚ}
  {e e' : ∀ i, Fin (r i) → ι i → ℚ} {L M : ∀ i, Submodule ℤ (ι i → ℚ)} {Ω : ∀ i, List (List (Matrix (ι i) (ι i) ℚ))}
  {q : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)}
  {v : ∀ i, Fin (r i) → ι i → ℚ} (hS : Poly Γ S) (hv : Poly Γ v) (he : Poly Γ e) (low : Low Γ fun i => of (e i))
  (pos : ∀ i, (S i).PosDef)
include hS hv he low pos

section
omit [∀ i, DecidableEq (ι i)]

omit [∀ i, Enc.Injective (ι i)] he in
private theorem exists_digits_gsCoeffs : ∃ c, PBd Γ c ∧ ∀ i k j, LogHeightLE (c i) (gsCoeffs (S i) (e i) k j) := by
  have hr := hv.enum_of_fun
  have card := hS.enum_of_matrix.card_bd
  obtain ⟨_, ha, ht⟩ := low
  exact ⟨_, by poly, fun i => digits_gsCoeffs (.of_leafCount (S i)) (ht i) (Ht.gs (pos i) (.of_leafCount _) (ht i))⟩

/-- The coefficients `𝗆_ij`. -/
theorem poly_gsCoeffs : Poly Γ fun i => gsCoeffs (S i) (e i) := by
  have hr := hv.enum_of_fun
  obtain ⟨c, hc, digits⟩ := exists_digits_gsCoeffs hS hv low pos
  refine Poly.resize_small ?_ ((Format.of_enum hr hr).small (.rat hc hc)) fun i k j =>
    ⟨(digits i k j).den, (digits i k j).abs_le⟩
  have vectors := poly_gs hS he pos hv.matrix_of.format low
  refine vectors.share ?_
  keep vectors
  poly [gsCoeffs]

omit [∀ i, Enc.Injective (ι i)] he in
/-- The centers for families of height `m`. -/
private theorem exists_digits_centerAt {m : Γ.ι → ℕ} (hm : PBd Γ m) : ∃ c, PBd Γ c ∧
    ∀ i (y : Fin (r i) → ι i → ℚ), Ht (m i) (of y) → ∀ k l, LogHeightLE (c i) (centerAt (S i) (e i) y k l) := by
  have hr := hv.enum_of_fun
  have card := hS.enum_of_matrix.card_bd
  obtain ⟨c, hc, digits⟩ := exists_digits_gsCoeffs hS hv low pos
  exact ⟨_, by poly, fun i y hy => digits_centerAt (digits i) (Ht.gs (pos i) (.of_leafCount _) hy)⟩

end

section
variable {g : ∀ i, Fin (r i) → ι i → ℚ} {k : ∀ i, Fin (r i)}
omit [∀ i, DecidableEq (ι i)] hv he low pos

omit [∀ i, Fintype (ι i)] hS in
private theorem poly_centerBy {m : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hm : Poly Γ m) (hg : Poly Γ g)
    (hk : Poly Γ k) (hι : PolyEnum Γ ι) : Poly Γ fun i => centerBy (m i) (g i) (k i) := by
  poly [centerBy]

private theorem poly_orthogonalTo {y : ∀ i, ι i → ℚ} (hg : Poly Γ g) (hk : Poly Γ k) (hy : Poly Γ y) :
    Poly Γ fun i => orthogonalTo (S i) (g i) (k i) (y i) := by
  have hι := hS.enum_of_matrix
  poly [orthogonalTo]

end

variable (low' : Low Γ fun i => of (e' i)) (hL : Poly Γ L) [∀ i, (L i).IsLattice ℚ]
  [∀ i, (M i).IsLattice ℚ] (le : ∀ i, M i ≤ L i) (basis : ∀ i, IsBasis (e i) (L i) ℚ)
  (red : ∀ i, IsSizeReduced (gramOn (S i).bilin (e i))) (basis' : ∀ i, IsBasis (e' i) (sharp (S i) (M i)) ℚ)
include low' hL le basis red basis'

omit he low basis [∀ i, Enc.Injective (ι i)] in
/-- Step 3 of the proof: the vectors `y_i` lie in `L` and are short, so they have small height. -/
private theorem exists_ht_of_mem : ∃ m, PBd Γ m ∧ ∀ i (a : Fin (r i) → ι i → ℚ), (∀ j, a j ∈ L i) →
    Ht (m i) (of (images (S i) (e i) (e' i) a)) := by
  have hr := hv.enum_of_fun
  obtain ⟨c, hc, sum_le⟩ := exists_sum_inv_le hS hr low' pos (basis' · |>.indep)
  refine ⟨_, by poly, fun i a mem =>
    ht_of_quad_le (c := c i + 2 * r i) (pos i) (near_std (L i)) (.inv_of_leafCount (S i))
    (fun j => ?_) fun j => (quad_images_le (pos i) (basis' i) (red i) _ j).trans ?_⟩
  · rw [images_eq]
    exact (Submodule.sub_mem_iff_left _ (mem j)).1 (le i (reducedAt_spec (pos i) (basis' i) _ _).1)
  rw [pow_add, pow_mul]
  gcongr
  · exact (div_le_div_of_nonneg_right (sum_le i) zero_le_four).trans (div_le_self (by positivity) (by norm_num))
  · exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) j.2.le)

omit [∀ i, DecidableEq (ι i)] [∀ i, (L i).IsLattice ℚ] [∀ i, (M i).IsLattice ℚ] he low hL le basis red basis' in
/-- One round, whose three vectors are short. -/
private theorem poly_imageAt {m : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hm : Poly Γ m)
    (hp : Poly Γ fun i => planes (S i) (e' i)) {g : ∀ i, Fin (r i) → ι i → ℚ} (hg : Poly Γ g) {k : ∀ i, Fin (r i)}
    (hk : Poly Γ k) {a : ∀ i, ι i → ℚ} (ha : Poly Γ a) {P₁ P₂ P₃ : ∀ i, (ι i → ℚ) → Prop} (centers : Small Γ _ P₁)
    (components : Small Γ _ P₂) (vectors : Small Γ _ P₃)
    (short : ∀ i, let x := imageAt (S i) (m i) (planes (S i) (e' i)) (g i) (k i) (a i)
      P₁ i x.1.1.1 ∧ P₂ i x.1.2 ∧ P₃ i x.2) :
    Poly Γ fun i => imageAt (S i) (m i) (planes (S i) (e' i)) (g i) (k i) (a i) := by
  have hι := hS.enum_of_matrix
  refine hg.share ?_
  keep hg
  refine ((poly_centerBy hm hg hk hι).resize_small centers fun i => (short i).1).share ?_
  keep center
  refine (poly_planeRounds hS hv low' pos hp center ha).share ?_
  keep rounds
  refine ((rounds.list_getLastD (.pi_zero hι (.const 0))).resize_small vectors fun i => (short i).2.2).share ?_
  keep vector
  exact ((center.mk rounds).mk
    ((poly_orthogonalTo hS hg hk vector).resize_small components fun i => (short i).2.1)).mk vector

omit he basis in
private theorem poly_imageRounds (coeffs : Poly Γ fun i => gsCoeffs (S i) (e i))
    (hp : Poly Γ fun i => planes (S i) (e' i)) {a : ∀ i, Fin (r i) → ι i → ℚ} (ha : Poly Γ a)
    (mem : ∀ i j, a i j ∈ L i) :
    Poly Γ fun i => imageRounds (S i) (gsCoeffs (S i) (e i)) (planes (S i) (e' i)) (a i) := by
  have hr := hv.enum_of_fun
  have hι := hS.enum_of_matrix
  obtain ⟨m, hm, ht⟩ := exists_ht_of_mem hS hv pos low' hL le red basis'
  let y i := images (S i) (e i) (e' i) (a i)
  have height i : Ht (m i) (of (y i)) := ht i _ (mem i)
  obtain ⟨c, hc, digits⟩ := exists_digits_centerAt hS hv low pos hm
  obtain ⟨g, hg, orthogonal⟩ : ∃ g, PBd Γ g ∧ ∀ i j, Ht (g i) (of fun _ : Unit => (S i).bilin.gramSchmidt (y i) j) :=
    have card := hι.card_bd
    ⟨_, by poly, fun i => Ht.gs (pos i) (.of_leafCount _) (height i)⟩
  let last i := imageRounds (S i) (gsCoeffs (S i) (e i)) (planes (S i) (e' i)) (a i)
  have centers := small_members hι hc fun i => digits i _ (height i)
  have components := small_members hι (hg.add hg) fun i j => digits_entry (orthogonal i j) ()
  have vectors := small_members hι (hm.add hm) fun i => digits_entry (height i)
  have final i := imageRounds_unique fun j => (images_eq (S := S i) (e := e i) (e' := e' i) (a i) j).symm
  have zero := Poly.pi_zero hι (.const (0 : ℚ))
  have starts : Small Γ _ fun i x => ∃ j, x = a i j :=
    .of_le ha.leafCount fun i _ ⟨j, e⟩ => e ▸ leafCount_apply_le (a i) j
  have rounds := (centers.prod starts).image (f := fun i x => planeRounds (S i) (planes (S i) (e' i)) x.1 x.2)
    (poly_planeRounds hS.weaken hv.weaken (low'.le Ctx.Le.refl.ext) (fun _ => pos _) hp.weaken Poly.var.fst
      Poly.var.snd)
  let blank i : Image (ι i) := (((0, []), 0), 0)
  have empty : Poly Γ blank := ((zero.mk .nil).mk zero).mk zero
  refine Poly.foldl_inv (fun i u s => ∀ j, s j = if j ∈ u then last i j else blank i) hr
    (.lam hr empty.weaken) (by simp [blank]) (fun i u j v s split h k => ?_)
    ((Small.pi hr (((centers.prod (rounds.or empty.fst.fst.snd.small)).prod components).prod vectors)).mono
      fun i s ⟨u, _, h⟩ j => ?_) ?_
  · rw [Function.update_apply, imageAt_held split h, h]
    split <;> simp [*, last]
  · simp only [h, last, final]
    split
    exacts [⟨⟨⟨.inr ⟨j, rfl⟩, .inl ⟨(_, _), ⟨.inr ⟨j, rfl⟩, j, rfl⟩, rfl⟩⟩, .inr ⟨j, rfl⟩⟩, .inr ⟨j, rfl⟩⟩,
      ⟨⟨⟨.inl rfl, .inr rfl⟩, .inl rfl⟩, .inl rfl⟩]
  let Δ := Γ.ext (fun i => (Fin (r i) → Image (ι i)) × Fin (r i)) fun i p =>
    ∃ u v, List.finRange (r i) = u ++ p.2 :: v ∧ ∀ j, p.1 j = if j ∈ u then last i j else blank i
  have round (p : Δ.ι) := p.2.2.elim fun _ h => h.elim fun _ h => (imageAt_held h.1 h.2).trans (final _ _)
  have state : Poly Δ fun p => p.2.1.1 := Poly.var.fst
  have index : Poly Δ fun p => p.2.1.2 := Poly.var.snd
  have held : Poly Δ fun p j => (p.2.1.1 j).1.2 := state.fun_map (φ := fun _ => Prod.snd ∘ Prod.fst) Poly.var.fst.snd
  exact state.update index (poly_imageAt hS.weaken hv.weaken (fun _ => pos _) (low'.le Ctx.Le.refl.ext) coeffs.weaken
    hp.weaken held index (ha.weaken.app index) centers.weaken components.weaken vectors.weaken
    fun p => round p ▸ ⟨.inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩)

variable {l : ∀ i, List (Matrix (ι i) (ι i) ℚ)} (mem : ∀ i, ∀ X ∈ l i, X ∈ nn (L i) (L i))
include mem

/-- The vectors `c_i`, `ỹ_i`, `y_i`, for matrices `X` that map `L` into itself. The family `v`, which shows the format,
and the height `m` of the `X` serve the exponents only: `e` and the length of `l` would do. -/
theorem poly_vectors (coeffs : Poly Γ fun i => gsCoeffs (S i) (e i)) (hp : Poly Γ fun i => planes (S i) (e' i))
    (hl : Poly Γ l) {m : Γ.ι → ℕ} (hm : PBd Γ m) (ht : ∀ i, ∀ X ∈ l i, Ht (m i) X) :
    Poly Γ fun i => (l i).map (vectorsOf (S i) (e i) (e' i)) := by
  have hr := he.enum_of_fun
  have hι := hS.enum_of_matrix
  have members : Small Γ _ fun i X => X ∈ l i :=
    (Small.matrix hι hι (.rat hm hm)).mono fun i X hX j k => ⟨(ht i X hX).den_le j k, (ht i X hX).abs_le j k⟩
  have member : Poly (Γ.ext _ fun i X => X ∈ l i) fun p => p.2.1 := Poly.var.resize_small members.weaken fun p => p.2.2
  have moved : Poly (Γ.ext _ fun i X => X ∈ l i) fun p j => (1 + p.2.1) *ᵥ e p.1 j :=
    (((Poly.const 1).matrix_one hι.weaken).matrix_add member).share fun γ =>
      .lam hr.weaken⁺ ((Poly.const 1).mulVec γ.weaken (he.weaken.weaken.weaken.app .var))
  exact hl.list_map (moved.share fun moved => poly_imageRounds hS.weaken⁺ hv.weaken⁺ (low.le Ctx.Le.refl.ext⁺)
    (fun _ => pos _) (low'.le Ctx.Le.refl.ext⁺) hL.weaken⁺ (fun _ => le _) (fun _ => red _)
    (fun _ => basis' _) coeffs.weaken⁺ hp.weaken⁺ moved fun p => moved_mem (basis _) (mem _ _ p.1.2.2))

omit he low [∀ i, Enc.Injective (ι i)] in
private theorem exists_ht_vectors :
    ∃ m, PBd Γ m ∧ ∀ i, ∀ s ∈ (l i).map (vectorsOf (S i) (e i) (e' i)), Ht (m i) (of fun j => (s j).2) :=
  have ⟨m, hm, ht⟩ := exists_ht_of_mem hS hv pos low' hL le red basis'
  ⟨m, hm, fun i => List.forall_mem_map.2 fun X hX => ht i _ (moved_mem (basis i) (mem i X hX))⟩

omit he [∀ i, Enc.Injective (ι i)] in
private theorem small_candidates : Small Γ _ fun i h => h ∈ candidates (S i) (e i) (e' i) (l i) := by
  have hr := hv.enum_of_fun
  obtain ⟨m, hm, ht⟩ := exists_ht_vectors hS hv pos low' hL le basis red basis' mem
  have card := hS.enum_of_matrix.card_bd
  obtain ⟨d, hd, htd⟩ :=
    ((low_gram card (.of_poly hS) low).inv hr.card_bd).mul (low.mul (.of_poly hS) card) hr.card_bd
  have bound := (hm.add hd).add (PBd.lg hr.card_bd)
  have height i s (hs : s ∈ (l i).map (vectorsOf (S i) (e i) (e' i))) :=
    mapOf_eq (coordMap (S i) (e i)) _ ▸ (ht i s hs).transpose.mul_of_le (htd i) (Nat.lt_size_self _).le
  exact (Small.matrix hS.enum_of_matrix hS.enum_of_matrix (.rat bound bound)).mono fun i =>
    List.forall_mem_map.2 fun s hs j k => ⟨(height i s hs).den_le j k, (height i s hs).abs_le j k⟩

omit he in
/-- The matrices `h` with `h e_i = y_i`, from the list of the vectors. -/
theorem poly_candidates (coords : Poly Γ fun i => coordMap (S i) (e i))
    (vectors : Poly Γ fun i => (l i).map (vectorsOf (S i) (e i) (e' i))) :
    Poly Γ fun i => candidates (S i) (e i) (e' i) (l i) := by
  have hι := hS.enum_of_matrix
  have rows : Poly (Γ.ext _ fun i s => s ∈ (l i).map (vectorsOf (S i) (e i) (e' i))) fun p => of fun j => (p.2.1 j).2 :=
    (Poly.var.fun_map (φ := fun _ => Prod.snd) Poly.var.snd).matrix_of
  have product := ((Poly.const 1).matrix_mul hι.weaken (.transpose hι.weaken rows) coords.weaken).congr
    fun p => mapOf_eq _ _
  exact vectors.list_map (product.resize_small
    (small_candidates hS hv low pos low' hL le basis red basis' mem).weaken fun p => List.mem_map_of_mem p.2.2)

omit he in
/-- The test, on the list of the matrices `h`. -/
theorem poly_retained (hΩ : Poly Γ Ω) (hq : Poly Γ q) (fg : ∀ i, (q i).FG)
    (maps : Poly Γ fun i => candidates (S i) (e i) (e' i) (l i)) :
    Poly Γ fun i => isometries (S i) (e i) (e' i) (L i) (endStr (Ω i)) (q i) (l i) := by
  have small := small_candidates hS hv low pos low' hL le basis red basis' mem
  classical
  have lat i : (L i).FG := Submodule.IsLattice.fg
  refine maps.list_filter (Poly.decide ((Poly.var.resize_small small.weaken fun p => p.2.2).share fun h => ?_))
  have isometry := poly_isIsometry hS.weaken.weaken hL.weaken.weaken hS.weaken.weaken hL.weaken.weaken h (lat ·.1.1)
    (lat ·.1.1)
  have respects := poly_respects hS.enum_of_matrix.weaken.weaken h hΩ.weaken.weaken hΩ.weaken.weaken
  have congruent := Poly.zmem
    (h.matrix_sub ((Poly.const 1).matrix_one hS.weaken.weaken.enum_of_matrix)) hq.weaken.weaken (fg ·.1.1)
  exact isometry.and' (respects.and' congruent)

end QL.Pair
