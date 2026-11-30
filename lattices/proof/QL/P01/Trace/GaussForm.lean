/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Trace.Space
public import QL.P01.Trace.GaussMatrix
import Mathlib.Probability.ProductMeasure
import QL.Num.Logs.Basic

/-! # Proof of Lemma 29.11, Step 3: places of `K^c`, a Gaussian vector in `V`, the matrix `H_g = H' + H''` -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module RealAlgebra MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate Matrix.Norms.L2Operator Classical NNReal

variable {K : Type} [Field K] [NumberField K]

namespace Conjugation

variable (c : Conjugation K)

/-- The Archimedean place of `K^c` that `σ` defines. -/
@[expose] noncomputable def place (σ : K →+* ℂ) : InfinitePlace c.fix := .mk (σ.comp (algebraMap c.fix K))

private theorem res_eq_iff (σ ρ : K →+* ℂ) :
    σ.comp (algebraMap c.fix K) = ρ.comp (algebraMap c.fix K) ↔ ρ = σ ∨ ρ = σ.comp c.1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨τ, rfl⟩ := exists_comp_symm_eq_of_comp_eq (k := c.fix) σ ρ h
    exact (c.aut_cases τ.symm).imp (fun h => RingHom.ext fun x => congrArg σ (h x))
      fun h => RingHom.ext fun x => congrArg σ (h x)
  · rintro (rfl | rfl)
    exacts [rfl, RingHom.ext fun x => congrArg σ (c.mem_fix.1 x.2).symm]

/-- Proof of 29.11, Step 3: the Archimedean places of `K^c` correspond to the sets `{σ, σ c, conj σ, (conj σ) c}`. -/
theorem places : Function.Surjective c.place ∧ ∀ σ ρ : K →+* ℂ, c.place σ = c.place ρ ↔
    ρ ∈ ({σ, σ.comp c.1, conjugate σ, (conjugate σ).comp c.1} : Set (K →+* ℂ)) := by
  refine ⟨fun v => ?_, fun σ ρ => ?_⟩
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
    exact ⟨w.embedding, (InfinitePlace.comap_mk ..).symm.trans (by rw [w.mk_embedding])⟩
  · rw [place, place, InfinitePlace.mk_eq_iff, res_eq_iff]
    exact (or_congr_right (c.res_eq_iff (conjugate σ) ρ)).trans or_assoc

private theorem finrank_fixR {c : Conjugation K} : finrank ℝ c.fixR = finrank ℚ c.fix := by
  rw [← finrank_realAlgebra, ← LinearMap.finrank_range_of_inj (f := (map (algebraMap c.fix K)).toLinearMap) ?_]
  · rw [le_antisymm (a := LinearMap.range _) ?_ fun _ => exists_map_eq]
    rintro _ ⟨z, rfl⟩
    exact ext_ev fun σ => by simp [← (c.res_eq_iff σ _).2 (.inr rfl)]
  · exact (injective_iff_map_eq_zero _).2 fun z e => by
      simpa [show map _ z = 0 from e, finrank_pos.ne'] using norm_sq_map (K := K) z

variable {c} {θ : RealAlgebra K} (hθ : θ ∈ c.fixR)
include hθ

private theorem im_eq_zero {σ} (h : (c.place σ).IsReal) : (θ.ev σ).im = 0 := by
  obtain ⟨z, rfl⟩ := exists_map_eq hθ
  rw [ev_map, ← Complex.conj_eq_iff_im, ← ev_conjugate, isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 h)]

private theorem norm_sq_div {r : InfinitePlace c.fix → K →+* ℂ} (hr : ∀ w, c.place (r w) = w) :
    ‖θ‖ ^ 2 / c.deg = ∑ w, w.mult * ‖θ.ev (r w)‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := exists_map_eq hθ
  rw [norm_sq_map, ← deg, mul_div_cancel_left₀ _ (Nat.cast_pos.2 c.deg_pos).ne', norm_sq]
  exact Finset.sum_congr rfl fun w _ => by rw [ev_map, norm_ev, show InfinitePlace.mk _ = w from hr w]

end Conjugation

/-- The pairs of an element `c` and an Archimedean place of `K^c`. -/
abbrev Slot (K : Type) [Field K] [NumberField K] : Type := (c : Conjugation K) × InfinitePlace c.fix

/-- For each `c` and each Archimedean place of `K^c`, `r` chooses one `σ` in the corresponding set. -/
@[expose] def IsChoice (r : Slot K → K →+* ℂ) : Prop := ∀ j : Slot K, j.1.place (r j) = j.2

theorem exists_isChoice : ∃ r : Slot K → K →+* ℂ, IsChoice r :=
  ⟨fun j => (j.1.places.1 j.2).choose, fun j => (j.1.places.1 j.2).choose_spec⟩

/-- The real coordinates `z`, or `√2 Re z` and `√2 Im z`. -/
private noncomputable def vec (m : ℕ) (z : ℂ) (i : Fin m) : ℝ := √m * if (i : ℕ) = 0 then z.re else z.im

private noncomputable def unvec {m : ℕ} (x : Fin m → ℝ) : ℂ := (∑ i, x i * if (i : ℕ) = 0 then 1 else Complex.I) / √m

private theorem vec_spec {m : ℕ} {z : ℂ} (h : m = 1 ∧ z.im = 0 ∨ m = 2) :
    ∑ i, vec m z i ^ 2 = m * ‖z‖ ^ 2 ∧ unvec (vec m z) = z := by
  rcases h with ⟨rfl, h⟩ | rfl
  · simp [vec, unvec, Complex.sq_norm, Complex.normSq_apply, Complex.ext_iff, h, ← sq]
  · refine ⟨by simp [vec, Complex.sq_norm, Complex.normSq_apply, mul_pow, ← sq, mul_add], ?_⟩
    simp [vec, unvec, mul_assoc, ← mul_add]

section Components

variable [GaloisOverReal K] {r : Slot K → K →+* ℂ}

private theorem slot_cases (hr : IsChoice r) (θ : VNorm K) (j : Slot K) :
    j.2.mult = 1 ∧ ((θ.val j.1).ev (r j)).im = 0 ∨ j.2.mult = 2 :=
  (mult_cases j.2).imp (fun h => ⟨h.2, Conjugation.im_eq_zero (θ.inV _) (hr j ▸ h.1)⟩) And.right

/-- The real coordinates of `V`. -/
private noncomputable def coords (hr : IsChoice r) : VNorm K →ₗᵢ[ℝ] EuclideanSpace ℝ ((j : Slot K) × Fin j.2.mult) where
  toFun θ := .toLp 2 fun p => vec _ ((θ.val p.1.1).ev (r p.1)) p.2
  map_add' x y := by
    ext p
    simp only [vec, map_add, Pi.add_apply, PiLp.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' a x := by
    ext p
    simp only [vec, map_smul, Pi.smul_apply, PiLp.smul_apply]
    split_ifs <;> simp [mul_left_comm]
  norm_map' θ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [VNorm.norm_sq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fintype.sum_sigma, vsq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Conjugation.norm_sq_div (θ.inV c) fun w => hr ⟨c, w⟩]
    exact Finset.sum_congr rfl fun w _ => (vec_spec (slot_cases hr θ ⟨c, w⟩)).1

variable (hr : IsChoice r)
include hr

private theorem hasLaw_vec : HasLaw (fun (g : VNorm K) (j : Slot K) => vec j.2.mult ((g.val j.1).ev (r j)))
    (.pi fun _ => .pi fun _ => gaussianReal 0 1) (stdGaussian _) := by
  let f := (coords hr).toLinearIsometryEquiv <| (finrank_pi_fintype ℝ).trans <| by
    simp [Conjugation.finrank_fixR, Fintype.sum_sigma, ← InfinitePlace.sum_mult_eq]
  have isometry : HasLaw f (stdGaussian _) (stdGaussian _) := ⟨f.continuous.aemeasurable, stdGaussian_map f⟩
  have coordinates : HasLaw WithLp.ofLp (.pi fun _ => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ((j : Slot K) × Fin j.2.mult))) :=
    ⟨by fun_prop, by rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id⟩
  have grouped := Measure.infinitePi_map_piCurry fun (j : Slot K) (_ : Fin j.2.mult) => gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at grouped
  exact HasLaw.comp ⟨(MeasurableEquiv.measurable _).aemeasurable, grouped⟩ (coordinates.comp isometry)

/-- Proof of 29.11, Step 3: the components `g_(c,σ)` that correspond to distinct pairs of an element `c` and a place of
`K^c` are independent; their laws at the real and at the complex places. -/
theorem components : iIndepFun (fun (j : Slot K) (g : VNorm K) => (g.val j.1).ev (r j)) (stdGaussian _) ∧ ∀ j : Slot K,
    (j.2.IsReal → (∀ g : VNorm K, ((g.val j.1).ev (r j)).im = 0) ∧
      HasLaw (fun g : VNorm K => ((g.val j.1).ev (r j)).re) (gaussianReal 0 1) (stdGaussian _)) ∧
    (j.2.IsComplex → IndepFun (fun g : VNorm K => ((g.val j.1).ev (r j)).re) (fun g => ((g.val j.1).ev (r j)).im)
      (stdGaussian _) ∧ HasLaw (fun g : VNorm K => ((g.val j.1).ev (r j)).re) (gaussianReal 0 2⁻¹) (stdGaussian _) ∧
      HasLaw (fun g : VNorm K => ((g.val j.1).ev (r j)).im) (gaussianReal 0 2⁻¹) (stdGaussian _)) := by
  have all := hasLaw_vec hr
  have slot (j : Slot K) :=
    (measurePreserving_eval (fun j : Slot K => .pi fun _ : Fin j.2.mult => gaussianReal 0 1) j).hasLaw.comp all
  have coordinate (j : Slot K) (i) :=
    (measurePreserving_eval (fun _ : Fin j.2.mult => gaussianReal 0 1) i).hasLaw.comp (slot j)
  refine ⟨?_, fun j => ⟨fun h => ⟨fun g => Conjugation.im_eq_zero (g.inV _) (hr j ▸ h), ?_⟩, fun h => ?_⟩⟩
  · convert ((iIndepFun_iff_hasLaw_pi_pi slot).2 all).comp (fun j => unvec) fun j => by unfold unvec; fun_prop with j g
    exact (vec_spec (slot_cases hr g j)).2.symm
  · simpa [Function.comp_def, vec, h.mult_eq_one] using coordinate j ⟨0, j.2.mult_pos⟩
  · have independent :=
      ((iIndepFun_iff_hasLaw_pi_pi (coordinate j)).2 (slot j)).comp (fun _ => (· / √2)) fun _ => by fun_prop
    have scaled (i) := gaussianReal_div_const (coordinate j i) √2
    have hm := h.mult_eq_two
    have half : (1 : NNReal) / .mk (√2 ^ 2) (sq_nonneg _) = 2⁻¹ := by ext; simp
    simp only [half, zero_div] at scaled
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.comp_def, vec, hm] using independent.indepFun (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    · simpa [Function.comp_def, vec, hm] using scaled ⟨0, by omega⟩
    · simpa [Function.comp_def, vec, hm] using scaled ⟨1, by omega⟩

end Components

/-- The positions `(π_c(σ), σ)` and `(σ, π_c(σ))` for the chosen pairs `(c, σ)` at the places in `A`. -/
@[expose] def positions (r : Slot K → K →+* ℂ) (A : Set (Slot K)) : Set ((K →+* ℂ) × (K →+* ℂ)) :=
  {p | ∃ j ∈ A, p = (j.1.perm (r j), r j) ∨ p = (r j, j.1.perm (r j))}

/-- The matrix that agrees with `H` at the positions in `S` and is `0` elsewhere. -/
@[expose] noncomputable def partOn {ι : Type} (S : Set (ι × ι)) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  .of fun ρ σ => if (ρ, σ) ∈ S then H ρ σ else 0

variable {r : Slot K → K →+* ℂ} {A : Set (Slot K)}

private theorem swap_mem {ρ σ} (h : (ρ, σ) ∈ positions r A) : (σ, ρ) ∈ positions r A := by
  obtain ⟨j, hj, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩ := h
  exacts [⟨j, hj, .inr rfl⟩, ⟨j, hj, .inl rfl⟩]

/-- With `σ` also `σ c` is a choice. -/
theorem IsChoice.comp (hr : IsChoice r) : IsChoice fun j => (r j).comp j.1.1 :=
  fun j => ((j.1.places.2 _ _).2 (.inr (.inl rfl))).symm.trans (hr j)

variable [GaloisOverReal K]

/-- Proof of 29.11, Step 3: `z = θ_(c,σ) = θ_(c,σ c)` is the entry of `H_θ` at the positions `(π_c(σ), σ)` and `(conj σ,
σ c)`, and `conj z` is the entry at the two transposed positions. -/
theorem hermMat_positions {θ : Conjugation K → RealAlgebra K} (hθ : InV θ) (c : Conjugation K) (σ : K →+* ℂ) :
    (θ c).ev (σ.comp c.1) = (θ c).ev σ ∧ hermMat θ (c.perm σ) σ = (θ c).ev σ ∧
      hermMat θ (conjugate σ) (σ.comp c.1) = (θ c).ev σ ∧ hermMat θ σ (c.perm σ) = conj ((θ c).ev σ) ∧
      hermMat θ (σ.comp c.1) (conjugate σ) = conj ((θ c).ev σ) := by
  obtain ⟨herm, entry, -⟩ := trace_matrix hθ
  have fixed := Conjugation.ev_comp_of_mem (hθ c) σ
  have second : hermMat θ (conjugate σ) (σ.comp c.1) = (θ c).ev σ := by
    rw [← fixed, ← entry, Conjugation.perm, c.comp_comp]
  exact ⟨fixed, entry .., second, by rw [← herm.apply, entry]; rfl, by rw [← herm.apply, second]; rfl⟩

/-- The chosen pairs `(c, σ)` with `σ c ≠ σ` and `conj σ ≠ σ`. -/
@[expose] def split (r : Slot K → K →+* ℂ) : Set (Slot K) := {j | (r j).comp j.1.1 ≠ r j ∧ conjugate (r j) ≠ r j}

/-- The position `(conj σ, σ c)` is one of those of `H'` exactly if `σ c = σ` or `conj σ = σ`. -/
private theorem notMem_positions_iff (hr : IsChoice r) (j : Slot K) :
    (j.1.perm ((r j).comp j.1.1), (r j).comp j.1.1) ∉ positions r .univ ↔ j ∈ split r := by
  obtain ⟨c, w⟩ := j
  have perm_comp (σ : K →+* ℂ) : c.perm (σ.comp c.1) = conjugate σ := by rw [Conjugation.perm, c.comp_comp]
  have same {w' σ} (e : r ⟨c, w'⟩ = σ) (near : c.place (r ⟨c, w⟩) = c.place σ) : σ = r ⟨c, w⟩ := by
    obtain rfl : w' = w := (hr ⟨c, w'⟩).symm.trans (e ▸ near.symm.trans (hr ⟨c, w⟩))
    exact e.symm
  rw [split, Set.mem_ofPred_eq, ← not_or, not_iff_not]
  constructor
  · rintro ⟨⟨c', w'⟩, -, e | e⟩ <;> obtain ⟨row, col⟩ := Prod.ext_iff.1 e <;> dsimp only at row col
    · obtain rfl : c = c' := conjugations.injective _ (row.trans (congrArg _ col.symm))
      exact .inl (same col.symm ((c.places.2 ..).2 (by simp)))
    · obtain rfl : c = c' := conjugations.injective (r ⟨c', w'⟩)
        (((congrArg c.perm row).symm.trans (conjugations.involutive c _)).trans col)
      exact .inr (same (row.symm.trans (perm_comp _)) ((c.places.2 ..).2 (by simp)))
  · rintro (e | e)
    · exact ⟨⟨c, w⟩, trivial, .inl (by rw [e])⟩
    · refine ⟨⟨c, w⟩, trivial, .inr (Prod.ext ((perm_comp _).trans e) ?_)⟩
      exact ((congrArg c.perm ((perm_comp _).trans e)).symm.trans (conjugations.involutive c _)).symm

/-- Proof of 29.11, Step 3: `H'' = H_θ - H'` agrees with `H_θ` at the positions `(π_c(σ c), σ c)` and `(σ c, π_c(σ c))`
for the chosen pairs `(c, σ)` with `σ c ≠ σ` and `conj σ ≠ σ`, and is `0` elsewhere. -/
theorem hermMat_sub_partOn (hr : IsChoice r) {θ : Conjugation K → RealAlgebra K} (hθ : InV θ) :
    hermMat θ - partOn (positions r .univ) (hermMat θ) =
      partOn (positions (fun j => (r j).comp j.1.1) (split r)) (hermMat θ) := by
  ext ρ σ
  simp only [partOn, Matrix.sub_apply, Matrix.of_apply]
  split_ifs with first second second
  · obtain ⟨j, hj, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩ := second
    exacts [((notMem_positions_iff hr j).2 hj first).elim, ((notMem_positions_iff hr j).2 hj (swap_mem first)).elim]
  · exact sub_self _
  · exact sub_zero _
  refine (sub_zero _).trans ((trace_matrix hθ).eq_zero _ _ fun c e => ?_)
  subst e
  have e := (c.places.2 _ σ).1 (hr ⟨c, c.place σ⟩)
  generalize c.place σ = w at e
  rcases e with rfl | rfl | e | rfl
  · exact first ⟨⟨c, w⟩, trivial, .inl rfl⟩
  · exact second ⟨⟨c, w⟩, (notMem_positions_iff hr _).1 first, .inl rfl⟩
  · obtain rfl : σ = c.perm ((r ⟨c, w⟩).comp c.1) := by rw [e, Conjugation.perm, c.comp_comp]
    rw [conjugations.involutive c] at first second
    exact second ⟨⟨c, w⟩, (notMem_positions_iff hr _).1 fun e => first (swap_mem e), .inr rfl⟩
  · exact first ⟨⟨c, w⟩, trivial, .inr (Prod.ext (conjugations.involutive c _) rfl)⟩

private theorem card_row (ρ) : Finset.card {σ | (ρ, σ) ∈ positions r A} ≤ conjugationCount K := by
  rw [conjCount_eq]
  refine (Finset.card_le_card fun σ hσ => ?_).trans (Finset.card_image_le (f := fun c : Conjugation K => c.perm ρ))
  obtain ⟨j, -, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩ := (Finset.mem_filter.1 hσ).2
  exacts [Finset.mem_image.2 ⟨j.1, Finset.mem_univ _, conjugations.involutive j.1 _⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)]

private noncomputable def hermLin : VNorm K →ₗ[ℝ] Matrix (K →+* ℂ) (K →+* ℂ) ℂ where
  toFun g := hermMat g.val
  map_add' x y := by
    ext
    simp only [hermMat, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  map_smul' a x := by
    ext
    simp only [hermMat, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

private theorem measurable_partOn (S ρ σ) : Measurable fun g : VNorm K => partOn S (hermMat g.val) ρ σ := by
  simp only [partOn, Matrix.of_apply]
  split_ifs
  · exact (LinearMap.continuous_of_finiteDimensional (Matrix.entryLinearMap ℝ ℂ ρ σ ∘ₗ hermLin)).measurable
  · exact measurable_const

variable (hr : IsChoice r) (A)
include hr

/-- Proof of 29.11, Step 3: `H'` and `H''` are Hermitian, with independent entries on and above the diagonal (the rows
are numbered by `pos`) and at most `k` nonzero entries in each row. -/
theorem partOn_spec {pos : (K →+* ℂ) → ℕ} (hpos : Function.Injective pos) :
    (∀ g : VNorm K, (partOn (positions r A) (hermMat g.val)).IsHermitian) ∧
    iIndepFun (fun (p : {p : (K →+* ℂ) × (K →+* ℂ) // pos p.1 ≤ pos p.2}) (g : VNorm K) =>
      partOn (positions r A) (hermMat g.val) p.1.1 p.1.2) (stdGaussian _) ∧
    ∀ (g : VNorm K) ρ, Finset.card {σ | partOn (positions r A) (hermMat g.val) ρ σ ≠ 0} ≤ conjugationCount K := by
  refine ⟨fun g => .ext fun ρ σ => ?_, Dev.iIndepFun_of_zero {p | p.1 ∈ positions r A} ?_ fun p hp => ?_,
    fun g ρ => (Finset.card_le_card fun σ hσ => ?_).trans (card_row (r := r) (A := A) ρ)⟩
  · simp only [partOn, Matrix.of_apply]
    by_cases h : (ρ, σ) ∈ positions r A
    · rw [ite_eq_left h, ite_eq_left (swap_mem h), (trace_matrix g.inV).isHermitian.apply]
    · rw [ite_eq_right h, ite_eq_right fun e => h (swap_mem e), star_zero]
  · choose j _ hj using fun p : {p : {p : (K →+* ℂ) × (K →+* ℂ) // pos p.1 ≤ pos p.2} | p.1 ∈ positions r A} => p.2
    have inj : Function.Injective j := fun p q e => by
      have hp := p.1.2
      have hq := q.1.2
      refine Subtype.ext (Subtype.ext ?_)
      rcases hj p with a | a <;> rcases hj q with b | b <;> rw [a, e] at hp ⊢ <;> rw [b] at hq ⊢
      · exact Prod.ext (hpos (hp.antisymm hq)) (hpos (hq.antisymm hp))
      · exact Prod.ext (hpos (hp.antisymm hq)) (hpos (hq.antisymm hp))
    convert ((components hr).1.precomp inj).comp (fun p z => if p.1.1 = ((j p).1.perm (r (j p)), r (j p)) then z
      else conj z)
      fun p => by split_ifs <;> fun_prop with p g
    obtain ⟨-, entry, -, transposed, -⟩ := hermMat_positions g.inV (j p).1 (r (j p))
    refine (ite_eq_left (show (p.1.1.1, p.1.1.2) ∈ positions r A from p.2)).trans ?_
    rw [Function.comp_apply]
    split_ifs with h
    · rw [h, entry]
    · rw [(hj p).resolve_left h, transposed]
  · exact funext fun g => ite_eq_right hp
  · by_contra h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h hσ
    exact hσ (ite_eq_right h)

/-- Proof of 29.11, Step 3: the real and the imaginary parts of the entries of `H'` and `H''` are centered Gaussian; the
variances are at most `1` and add up to at most `k` in each row and column. -/
theorem partOn_laws : ∃ v v', Dev.Variances (conjugationCount K) v ∧ Dev.Variances (conjugationCount K) v' ∧ ∀ ρ σ,
    HasLaw (fun g : VNorm K => (partOn (positions r A) (hermMat g.val) ρ σ).re) (gaussianReal 0 (v ρ σ))
    (stdGaussian _) ∧
    HasLaw (fun g : VNorm K => (partOn (positions r A) (hermMat g.val) ρ σ).im) (gaussianReal 0 (v' ρ σ))
    (stdGaussian _) := by
  have zero : HasLaw (fun _ : VNorm K => (0 : ℝ)) (gaussianReal 0 0) (stdGaussian _) :=
    gaussianReal_zero_var 0 ▸ hasLaw_dirac_iff.2 .rfl
  have slot (j : Slot K) : ∃ v v' : ℝ≥0, v ≤ 1 ∧ v' ≤ 1 ∧
      HasLaw (fun g : VNorm K => ((g.val j.1).ev (r j)).re) (gaussianReal 0 v) (stdGaussian _) ∧
      HasLaw (fun g : VNorm K => ((g.val j.1).ev (r j)).im) (gaussianReal 0 v') (stdGaussian _) := by
    obtain ⟨real, complex⟩ := (components hr).2 j
    rcases j.2.isReal_or_isComplex with h | h
    · exact ⟨1, 0, le_rfl, zero_le, (real h).2, by simpa only [(real h).1] using zero⟩
    · exact ⟨_, _, by norm_num, by norm_num, (complex h).2⟩
  have entries (ρ σ) : ∃ v v' : ℝ≥0, (v ≤ if (ρ, σ) ∈ positions r A then 1 else 0) ∧
      (v' ≤ if (ρ, σ) ∈ positions r A then 1 else 0) ∧
      HasLaw (fun g : VNorm K => (partOn (positions r A) (hermMat g.val) ρ σ).re) (gaussianReal 0 v) (stdGaussian _) ∧
      HasLaw (fun g : VNorm K => (partOn (positions r A) (hermMat g.val) ρ σ).im) (gaussianReal 0 v')
        (stdGaussian _) := by
    simp only [partOn, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨j, -, h⟩ := h
      obtain ⟨v, v', a, b, re, im⟩ := slot j
      refine ⟨v, v', a, b, ?_⟩
      obtain ⟨⟨⟩⟩ | ⟨⟨⟩⟩ := h
      · simpa only [fun g : VNorm K => (hermMat_positions g.inV j.1 (r j)).2.1] using ⟨re, im⟩
      · simp only [fun g : VNorm K => (hermMat_positions g.inV j.1 (r j)).2.2.2.1, Complex.conj_re, Complex.conj_im]
        exact ⟨re, by simpa only [neg_zero, Pi.neg_def] using gaussianReal_neg im⟩
    · exact ⟨0, 0, le_rfl, le_rfl, zero, zero⟩
  choose v v' a b h using entries
  have variances {v : (K →+* ℂ) → (K →+* ℂ) → ℝ≥0} (a : ∀ ρ σ, v ρ σ ≤ if (ρ, σ) ∈ positions r A then 1 else 0) :
      Dev.Variances (conjugationCount K) v := by
    have row {v : (K →+* ℂ) → ℝ≥0} (ρ) (a : ∀ σ, v σ ≤ if (ρ, σ) ∈ positions r A then 1 else 0) :
        ∑ σ, (v σ : ℝ) ≤ conjugationCount K := by
      have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => a σ
      rw [Finset.sum_boole] at this
      exact_mod_cast this.trans (Nat.cast_le.2 (card_row ρ))
    exact ⟨fun ρ σ => (a ρ σ).trans (by split_ifs <;> simp), fun ρ => row ρ (a ρ),
      fun σ => row σ fun ρ => (a ρ σ).trans_eq (if_congr ⟨swap_mem, swap_mem⟩ rfl rfl)⟩
  exact ⟨v, v', variances a, variances b, h⟩

/-- Proof of 29.11, Step 3: the expected operator norms of `H'` and `H''` are at most `C (k^(1/2) + (log 2n)^(1/2))`. -/
theorem norm_partOn : ∫⁻ g : VNorm K, .ofReal ‖partOn (positions r A) (hermMat g.val)‖ ∂stdGaussian _ ≤
    .ofReal (39 * (√(conjugationCount K) + √(log (2 * finrank ℚ K)))) := by
  have hpos := Fin.val_injective.comp (Fintype.equivFin (K →+* ℂ)).injective
  obtain ⟨hermitian, independent, -⟩ := partOn_spec A hr hpos
  obtain ⟨v, v', hv, hv', laws⟩ := partOn_laws A hr
  refine (Dev.norm_hermitian hpos (measurable_partOn _) hermitian independent (fun ρ σ => (laws ρ σ).1) hv
    (fun ρ σ _ => (laws ρ σ).2) hv').trans (ENNReal.ofReal_le_ofReal ?_)
  have degree_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [Embeddings.card, mul_add]
  gcongr
  · norm_num
  · linarith

omit hr in
/-- Proof of 29.11, Step 3: `E ‖H_g‖ ≤ C (k + lg 2n)^(1/2)`. -/
theorem norm_hermMat : ∫⁻ g : VNorm K, .ofReal ‖hermMat g.val‖ ∂stdGaussian _ ≤
    .ofReal (104 * √(conjugationCount K + logb 2 (2 * finrank ℚ K))) := by
  obtain ⟨r, hr⟩ := exists_isChoice (K := K)
  have one_le : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by have := finrank_pos (R := ℚ) (M := K); omega)
  have log_le : log (2 * finrank ℚ K) ≤ 7 / 10 * logb 2 (2 * finrank ℚ K) := by logs
  have roots_le :
      √(conjugationCount K) + √(log (2 * finrank ℚ K)) ≤ 4 / 3 * √(conjugationCount K + logb 2 (2 * finrank ℚ K)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (add_nonneg (by positivity) (logb_nonneg one_lt_two one_le)), add_sq, sq_sqrt (by positivity),
      sq_sqrt (log_nonneg one_le)]
    nlinarith [sq_nonneg (7 * √(conjugationCount K) - 9 * √(log (2 * finrank ℚ K))), sq_sqrt (log_nonneg one_le),
      sq_sqrt (conjugationCount K).cast_nonneg, log_nonneg one_le]
  calc _ ≤ ∫⁻ g : VNorm K, .ofReal ‖partOn (positions r .univ) (hermMat g.val)‖ +
        .ofReal ‖partOn (positions (fun j => (r j).comp j.1.1) (split r)) (hermMat g.val)‖ ∂stdGaussian _ :=
        lintegral_mono fun g => by
          rw [← hermMat_sub_partOn hr g.inV, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_le_insert' ..)
    _ ≤ _ := (lintegral_add_left (Dev.measurable_norm (measurable_partOn _)).ennreal_ofReal _).trans_le
        (add_le_add (norm_partOn _ hr) (norm_partOn _ hr.comp))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end QL.NumberFields
