/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Basic
public import QL.NumberField.Cyclo.Canonical
public import QL.P01.Lemmas.LatticeOver
import QL.P01.Claims.Lattices.Examples
import QL.P01.Claims.Numbers.Radii
import QL.Lattice.Module.Ideals
import QL.NumberField.RealSubfield.Integers

/-! # Modules in `K^ℓ` and fractional ideals as module lattices (text of Sections 9.2 and 11.2); Remark 24.10 -/

public section

namespace QL.Text

open Euclid Module Polynomial

variable {n : ℕ} {ι : Type} [NeZero n]

/-- `K^ι → ℝ^(ι × n)`, by coefficients. -/
@[expose] noncomputable def embedK : (ι → Negacyclic ℚ n) →+ EuclideanSpace ℝ (ι × Fin n) where
  toFun z := WithLp.toLp 2 fun p => ((z p.1).coefficients p.2 : ℝ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- An `R`-submodule of `K^ι` with the Euclidean norm of the vector of coefficients. -/
@[expose]
noncomputable def fieldLat (M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℚ n)) :
    Submodule ℤ (EuclideanSpace ℝ (ι × Fin n)) :=
  (M.toAddSubgroup.map embedK).toIntSubmodule

theorem embedK_injective : Function.Injective (embedK : (ι → Negacyclic ℚ n) → _) := by
  exact fun x y h => funext fun i => Negacyclic.ext fun j => Rat.cast_injective (α := ℝ) congr($h (i, j))

variable [Fintype ι]

/-- Text after Definition 9.3: the norm of the vector of coefficients is `n^(-1/2)` times the norm induced by the
canonical embedding; `K` has `n` embeddings into `ℂ`. -/
theorem norm_embedK (z : ι → Negacyclic ℚ n) : Nat.card (Negacyclic ℚ n →+* ℂ) = n ∧
    ‖embedK z‖ = (n : ℝ) ^ (-1 / 2 : ℝ) * √(∑ i, ∑ᶠ σ : Negacyclic ℚ n →+* ℂ, ‖σ (z i)‖ ^ 2) := by
  refine ⟨card_embeddings, ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  simp only [finsum_norm_sq, ← Finset.mul_sum]
  rw [Real.sqrt_mul hn.le, ← mul_assoc, Real.sqrt_eq_rpow n, ← Real.rpow_add hn, EuclideanSpace.norm_eq]
  norm_num [embedK, Fintype.sum_prod_type, -Rat.norm_cast_real]

/-- `ζ` acts as the shift. -/
theorem embedK_zeta_smul (z : ι → Negacyclic ℚ n) : embedK (zeta ℤ n • z) = zetaVec ι n (embedK z) := by
  ext ⟨i, j⟩
  simp [embedK, zetaVec_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, Negacyclic.coefficients_zeta_mul,
    apply_ite Rat.cast]

/-- A finitely generated module has a common denominator. -/
private theorem exists_le_modLat {M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℚ n)} (hM : M.FG) :
    ∃ d : ℤ, d ≠ 0 ∧ fieldLat M ≤ modLat (fun _ => (d : ℝ)⁻¹) ⊤ := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨⟨d, hd⟩, clears⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × ι × Fin n => (p.1.1 p.2.1).coefficients p.2.2
  choose c hc using clears
  have integral {z} (hz : z ∈ Submodule.span (Negacyclic ℤ n) (s : Set (ι → Negacyclic ℚ n))) (i) :
      ∃ r, Negacyclic.toRat r = d • z i := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      refine ⟨ofCoefficients fun j => c (⟨x, hx⟩, i, j), Negacyclic.ext fun j => ?_⟩
      rw [Negacyclic.coefficients_map, Negacyclic.coefficients_ofCoefficients, map_zsmul]
      exact hc (⟨x, hx⟩, i, j)
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' => exact h.elim fun r hr => h'.elim fun r' hr' => ⟨r + r', by simp [hr, hr']⟩
    | smul a _ _ h => exact h.elim fun r hr => ⟨a * r, by rw [map_mul, hr, mul_smul_comm]; rfl⟩
  have h0 := nonZeroDivisors.ne_zero hd
  refine ⟨d, h0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  choose r hr using integral hz
  refine ⟨r, trivial, PiLp.ext fun p => ?_⟩
  have : (Negacyclic.toRat (r p.1)).coefficients p.2 = (r p.1).coefficients p.2 := Negacyclic.coefficients_map ..
  rw [hr, map_zsmul] at this
  rw [embedVec_apply, ← Rat.cast_intCast (α := ℝ) ((r p.1).coefficients p.2), ← this]
  simp [embedK, h0]

variable {a : ℕ}

private theorem isModLat_div {M : Submodule (Negacyclic ℤ (2 ^ a)) (ι → Negacyclic ℚ (2 ^ a))} (hM : M.FG) :
    IsModLat (2 ^ a) (latticeRank (fieldLat M) / 2 ^ a) (fieldLat M) (zetaVec ι _) ∧
      latticeRank (fieldLat M) ≤
      Fintype.card ι * 2 ^ a := by
  obtain ⟨d, h0, le⟩ := exists_le_modLat hM
  have h := isModLat_modLat (a := a) (w := fun _ : ι => (d : ℝ)⁻¹) (by simp [h0]) (M := ⊤) (by simp)
  refine ⟨h.sub (h.isSubmod_of_le le ?_), h.rk_eq ▸ h.isLat.rk_mono le⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, M.smul_mem (zeta ℤ _) hz, embedK_zeta_smul z⟩

/-- Text after Definition 9.3: the finitely generated `R`-modules `M ⊆ K^ℓ` are module lattices. -/
theorem isModLat_fieldLat {M : Submodule (Negacyclic ℤ (2 ^ a)) (ι → Negacyclic ℚ (2 ^ a))} (hM : M.FG) :
    (∃ k, IsModLat (2 ^ a) k (fieldLat M) (zetaVec ι _)) ∧ IsRational (fieldLat M) := by
  refine ⟨⟨_, (isModLat_div hM).1⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
  exact ⟨∑ p : ι × Fin _, (y p.1).coefficients p.2 * (x p.1).coefficients p.2, by simp [PiLp.inner_apply, embedK]⟩

/-- PAPER. Text after Definition 9.3: `R^k` is isometric to `ℤ^(k n)`, and its canonical filtration is `0 ⊊ R^k`. -/
theorem free_module {n : ℕ} [NeZero n] [Nonempty ι] :
    (∀ x, x ∈ modLat (n := n) (fun _ : ι => 1) ⊤ ↔ ∀ p, ∃ z : ℤ, x p = z) ∧
      IsCanonical (modLat (n := n) (fun _ : ι => 1) ⊤) (fun i => if i = 0 then ⊥ else modLat (fun _ => 1) ⊤)
      1 := by
  have h (x) : x ∈ modLat (n := n) (fun _ : ι => 1) ⊤ ↔ ∀ p, ∃ z : ℤ, x p = z := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨z, -, rfl⟩ p
      exact ⟨_, one_mul _⟩
    · choose z hz using h
      exact ⟨fun i => ofCoefficients fun j => z (i, j), trivial, PiLp.ext fun p => by simp [hz]⟩
  refine ⟨h, filtration_of_semistable ?_⟩
  let b := EuclideanSpace.basisFun (ι × Fin n) ℝ
  have e : modLat (n := n) (fun _ : ι => 1) ⊤ = .span ℤ (.range b) := by
    ext x
    rw [h]
    exact ((Basis.mem_span_iff_repr_mem ℤ b.toBasis x).trans
      (forall_congr' fun _ => exists_congr fun _ => eq_comm)).symm
  exact e ▸ (semistable_span b.orthonormal.2 one_pos b.orthonormal.1).2.2.1

/-- Section 11.2, "Ideals": the fractional ideals of `K`, that is, the finitely generated `R`-submodules `I ≠ 0`, are
module lattices of rank one. -/
theorem isModLat_ideal {I : Submodule (Negacyclic ℤ (2 ^ a)) (Unit → Negacyclic ℚ (2 ^ a))} (hI : I.FG) (h0 : I ≠ ⊥) :
    IsModLat (2 ^ a) 1 (fieldLat I) (zetaVec Unit _) := by
  obtain ⟨h, le⟩ := isModLat_div hI
  have h1 : latticeRank (fieldLat I) ≠ 0 := mt h.isLat.rk_eq_zero_iff.1 fun e => h0 (eq_bot_iff.2 fun z hz =>
    embedK_injective ((e.le ⟨z, hz, rfl⟩).trans (map_zero _).symm))
  have h2 := h.rk_eq
  generalize latticeRank (fieldLat I) / 2 ^ a = k at h h2
  rw [h2, Fintype.card_unit] at le
  obtain rfl : k = 1 :=
    le_antisymm (Nat.le_of_mul_le_mul_right le h.pos) (Nat.pos_of_ne_zero fun e => h1 (by simp [h2, e]))
  exact h

/-- By Lemma 15.7: for `n ≥ 2` a module lattice of rank one is a lattice of rank two over `𝒪_{n/2}`. -/
theorem rk_of_rank_one {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (one : IsModLat (2 ^ a) 1 Λ ζ) (ha : 1 ≤ a) {k : ℕ} {κ : Type} [Fintype κ]
    {M : HermitianLattice (EN k) κ} {φ} (h : IsLatticeOver (2 ^ a) Λ ζ M φ) : 2 ^ k = 2 ^ a / 2 ∧ M.rank = 2 := by
  have hk : a = k + 1 := by
    have := h.level
    rw [halfLog, Nat.log_pow one_lt_two] at this
    omega
  rw [(h.rk_eq one).1]
  subst hk
  simp [pow_succ]

/-- For a fractional ideal of `K` the lattice over `𝒪_{n/2}` exists. -/
theorem exists_rk_ideal {I : Submodule (Negacyclic ℤ (2 ^ (a + 1))) (Unit → Negacyclic ℚ (2 ^ (a + 1)))} (hI : I.FG)
    (h0 : I ≠ ⊥) :
    ∃ (k δ : ℕ) (M : HermitianLattice (EN k) (Fin δ)) (φ : _), k = a ∧
      IsLatticeOver (2 ^ (a + 1)) (fieldLat I) (zetaVec Unit _) M φ ∧ M.rank = 2 :=
  have ⟨M, φ, h⟩ := exists_isLatticeOver (isModLat_ideal hI h0)
  ⟨_, _, M, φ, by simp [halfLog, Nat.log_pow], h, (rk_of_rank_one (isModLat_ideal hI h0) (by omega) h).2⟩

/-- PAPER. Remark 24.10, second sentence: `U = 𝒪₂ = ℤ[√2]` with the metric `x²` has rank one and is semistable over
`𝒪₂`; its Euclidean lattice, the image under `φ`, has the Gram matrix `diag(1, 2)` in the basis `1, √2` and is not
semistable. -/
theorem ringTwo_not_semistable : let U : HermitianLattice (EN 1) Unit := .free .std
    theta 1 1 ^ 2 = 2 ∧ (∀ x, x ∈ U.carrierModule ↔ ∃ a b : ℤ, x () = a + b * theta 1 1) ∧ U.rank = 1 ∧ U.Semistable ∧
      (Matrix.of fun i j : Fin 2 => U.metric.inner (fun _ => theta 1 i) fun _ => theta 1 j) = .diagonal ![1, 2] ∧
      ∃ φ : _ →+ EuclideanSpace ℝ (Place (EN 1) × Unit),
        (∀ x, ‖φ x‖ = √(U.metric.inner x x)) ∧ ¬Semistable (imageZ φ U.carrierModule) := by
  intro U
  have square : theta 1 1 ^ 2 = 2 := by
    rw [theta_one_sq, theta_of_ne _ two_ne_zero, show cheb 1 (2 : ℕ) = 0 from cheb_pow 1, zero_add]
  have rank : U.rank = 1 := U.rk_eq_card
  have over : U.metric.Over 1 := fun v => by simp [U, HermitianLattice.free, HermitianLattice.ofIdeals, Metric.std]
  have gram_eq (i j : Fin 2) : U.metric.inner (fun _ => theta 1 i) (fun _ => theta 1 j) =
      Matrix.diagonal ![1, 2] i j := by
    have := tr_theta_mul 1 i j
    rw [over.inner_eq, Matrix.one_mulVec, dotProduct, Fintype.sum_unique, this]
    fin_cases i <;> fin_cases j <;> simp [thetaSq]
  refine ⟨square, fun x => ?_, rank, U.degree.semistableOn_of_rk bot_le (U.degree.rk_bot ▸ rank),
    Matrix.ext gram_eq, _, U.metric.realizes_emb, fun hs : Semistable (U.metric.euclid U.carrierModule) => ?_⟩
  · rw [HermitianLattice.mem_free, Unique.forall_iff]
    refine ⟨fun h => ?_,
      fun ⟨a, b, e⟩ => e ▸ (isIntegral_intCast a).add ((isIntegral_intCast b).mul (isIntegral_theta 1 1))⟩
    choose z hz using isIntegral_iff_coord.1 h
    refine ⟨z (0 : Fin 2), z (1 : Fin 2), (ofCoord_coord _).symm.trans ?_⟩
    refine (Fin.sum_univ_two fun j => coord (x ()) j • theta 1 j).trans ?_
    simp [hz, Int.cast_smul_eq_zsmul]
  · have mem : (fun _ => theta 1 0) ∈ U.carrierModule := HermitianLattice.mem_free.2 fun _ => isIntegral_theta 1 0
    have norm_one : ‖U.metric.emb fun _ => theta 1 0‖ = 1 := by
      rw [Metric.norm_emb, Metric.norm, show U.metric.inner (fun _ => theta 1 0) (fun _ => theta 1 0) = _ from
        gram_eq 0 0]
      simp
    have : extendedMinNormalizedDet U.euclid ≤ .ofReal ‖U.metric.emb fun _ => theta 1 0‖ :=
      ndMin_le_norm (U.metric.realizes_emb.apply_mem_imageZ.2 mem) (norm_pos_iff.1 (norm_one ▸ one_pos))
    rw [hs.ndMin_eq, norm_one, U.metric.nd_euclid U.finitelyGenerated
      (mt moduleRank_eq_zero_iff.2 (rank.trans_ne one_ne_zero)),
      ENNReal.ofReal_le_ofReal_iff zero_le_one, Metric.submoduleSlope, show U.metric.degree U.carrierModule = 0 by
        exact (HermitianLattice.deg_free (E := EN 1) (ι := Unit) .std).trans (by simp [Metric.std])] at this
    have constant : 1 < cDict 1 := Real.one_lt_rpow one_lt_two (by norm_num)
    simp at this
    linarith

end QL.Text
