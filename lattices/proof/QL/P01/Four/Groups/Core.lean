/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Rows
public import QL.P01.Adjoint.Chains.Adapted
import Mathlib.Data.Nat.Prime.Int
import QL.Data.Matrix.Basic
import QL.P01.Adjoint.Chains.Chain
import QL.P01.Pair.Integral
import QL.P01.Adjoint.Chains.Ring

/-! # The decomposition `𝔯 = 𝔠 ⊕ 𝔟` (Section 37.2) -/

public section

namespace QL.Four

open Matrix QL.Pair
open scoped Pointwise

section Ring
variable {A : Type} [Ring A]

theorem mem_ctilde {r : Submodule ℤ A} {X : A} :
    X ∈ ctilde r ↔ X ∈ r ∧ ∀ Y ∈ r, X * Y ∈ (2 : ℤ) • r ∧ Y * X ∈ (2 : ℤ) • r := Iff.rfl

theorem two_smul_le_ctilde {r : Submodule ℤ A} (h : r * r ≤ r) : (2 : ℤ) • r ≤ ctilde r := fun _ hX =>
  have ideal : Adjoint.IsIdeal r ((2 : ℤ) • r) := ⟨Submodule.smul_le_self_of_tower .., Adjoint.mul_smul_le h le_rfl 2⟩
  ⟨ideal.le hX, fun _ hY => ⟨ideal.mul_mem_right hX hY, ideal.mul_mem_left hY hX⟩⟩

variable {c b : ℕ} {r : Submodule ℤ A} {x : Fin c → A} {x' : Fin b → A} {i j i' j' : ℕ}

theorem aa_mono (hi : i ≤ i') (hj : j ≤ j') : aa x x' i' j' ≤ aa x x' i j :=
  sup_le_sup (pow_smul_anti hi) (pow_smul_anti hj)

theorem two_smul_aa : (2 : ℤ) • aa x x' i j = aa x x' (i + 1) (j + 1) := by
  simp only [aa, Submodule.smul_sup', smul_smul, pow_succ']

namespace IsCore

variable (h : IsCore r x x')
include h

theorem sup_eq : Submodule.span ℤ (Set.range x) ⊔ Submodule.span ℤ (Set.range x') = r := by
  rw [← h.span, ← Submodule.span_union]
  congr 1
  ext
  simp [← finSumFinEquiv.exists_congr_right]

theorem fg : r.FG := h.span ▸ Submodule.fg_span (Set.finite_range _)

theorem span_le_ctilde : Submodule.span ℤ (Set.range x) ≤ ctilde r :=
  Submodule.span_le.2 (Set.range_subset_iff.2 h.mem)

theorem aa_self (i : ℕ) : aa x x' i i = (2 ^ i : ℤ) • r := by
  rw [aa, ← Submodule.smul_sup', h.sup_eq]

/-- Membership in `𝔞(i, j)`, in coordinates. -/
theorem sum_mem_aa_iff (u : Fin c → ℤ) (u' : Fin b → ℤ) :
    ∑ t, u t • x t + ∑ t, u' t • x' t ∈ aa x x' i j ↔ (∀ t, 2 ^ i ∣ u t) ∧ ∀ t, 2 ^ j ∣ u' t := by
  refine ⟨fun hu => ?_, fun ⟨hu, hu'⟩ => ?_⟩
  · obtain ⟨_, ⟨_, ha, rfl⟩, _, ⟨_, hb, rfl⟩, e⟩ := Submodule.mem_sup.1 hu
    obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ha
    obtain ⟨v', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hb
    have := h.indep.fintypeLinearCombination_injective (a₁ := Fin.append u u')
      (a₂ := Fin.append (2 ^ i • v) (2 ^ j • v'))
      (by simpa [Fintype.linearCombination_apply, Fin.sum_univ_add, Finset.mul_sum, mul_assoc] using e.symm)
    exact ⟨fun t => ⟨v t, by simpa using congrFun this (t.castAdd _)⟩,
      fun t => ⟨v' t, by simpa using congrFun this (t.natAdd _)⟩⟩
  · choose v hv using hu
    choose v' hv' using hu'
    simp only [hv, hv', mul_smul, ← Finset.smul_sum]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem_pointwise_smul _ _ _ ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨v, rfl⟩))
      (Submodule.smul_mem_pointwise_smul _ _ _ ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨v', rfl⟩))

omit h in
/-- PAPER. Section 37.1: `𝔯 = 𝔠 ⊕ 𝔟`, where `𝔠` and `𝔟` have the ranks `μ_c` and `μ_b`. That the products of elements of
`𝔠` with elements of `𝔯` lie in `2𝔯` is a part of Lemma 37.3 (a). -/
theorem direct (h : IsCore r x x') :
    Submodule.span ℤ (Set.range x) ⊔ Submodule.span ℤ (Set.range x') = r ∧
      Disjoint (Submodule.span ℤ (Set.range x)) (Submodule.span ℤ (Set.range x')) ∧
      Module.finrank ℤ (Submodule.span ℤ (Set.range x)) = c ∧
      Module.finrank ℤ (Submodule.span ℤ (Set.range x')) = b := by
  have both : LinearIndependent ℤ (Sum.elim x x') := by
    convert h.indep.comp _ finSumFinEquiv.injective using 1
    ext (t | t) <;> simp
  obtain ⟨first, second, disjoint⟩ := linearIndependent_sum.1 both
  exact ⟨h.sup_eq, disjoint, (finrank_span_eq_card first).trans (Fintype.card_fin c),
    (finrank_span_eq_card second).trans (Fintype.card_fin b)⟩

omit h in
/-- PAPER. Definition 37.1: the bound `dim 𝔯/𝔠̃ ≤ μ_b` follows from the basis. -/
theorem dimTwo_le (h : IsCore r x x') : dimTwo r (ctilde r) ≤ b := by
  have le : Submodule.span ℤ (Set.range x') ≤ r := le_sup_right.trans h.sup_eq.le
  refine (dimTwo_le_iff h.fg (two_smul_le_ctilde h.mul_le) fun _ h => h.1).2
    ⟨x', fun t => le (Submodule.subset_span ⟨t, rfl⟩), (sup_le le fun _ h => (mem_ctilde.1 h).1).antisymm ?_⟩
  rw [sup_comm]
  exact h.sup_eq.ge.trans (sup_le_sup_right h.span_le_ctilde _)

/-- 37.3 (a): `𝔯 𝔠 + 𝔠 𝔯 ⊆ 2 𝔯`. -/
theorem mul_c_le : r * Submodule.span ℤ (Set.range x) ⊔ Submodule.span ℤ (Set.range x) * r ≤ (2 : ℤ) • r :=
  sup_le (Submodule.mul_le.2 fun _ hY _ hX => ((h.span_le_ctilde hX).2 _ hY).2)
    (Submodule.mul_le.2 fun _ hX _ hY => ((h.span_le_ctilde hX).2 _ hY).1)

/-- 37.3 (a): `2𝔯 𝔞(i, j) + 𝔞(i, j) 2𝔯 ⊆ 2^min(i+2, j+1) 𝔯`. -/
theorem mul_aa_le (i j : ℕ) : ((2 : ℤ) • r) * aa x x' i j ⊔ aa x x' i j * ((2 : ℤ) • r) ≤
    (2 ^ min (i + 2) (j + 1) : ℤ) • r := by
  have le : Submodule.span ℤ (Set.range x') ≤ r := le_sup_right.trans h.sup_eq.le
  have hc {P} (hP : P ≤ (2 : ℤ) • r) : (2 ^ i * 2 : ℤ) • P ≤ (2 ^ min (i + 2) (j + 1) : ℤ) • r :=
    (smul_mono_right _ hP).trans (by rw [smul_smul, ← pow_succ, ← pow_succ]; exact pow_smul_anti (min_le_left ..))
  have hb {P} (hP : P ≤ r) : (2 ^ j * 2 : ℤ) • P ≤ (2 ^ min (i + 2) (j + 1) : ℤ) • r :=
    (smul_mono_right _ hP).trans (by rw [← pow_succ]; exact pow_smul_anti (min_le_right ..))
  simp only [aa, Submodule.mul_sup, Submodule.sup_mul, smul_mul_smul_comm, mul_comm (2 : ℤ)]
  exact sup_le (sup_le (hc (le_sup_left.trans h.mul_c_le)) (hb ((mul_le_mul_right le _).trans h.mul_le)))
    (sup_le (hc (le_sup_right.trans h.mul_c_le)) (hb ((mul_le_mul_left le _).trans h.mul_le)))

end IsCore

/-! ## A basis as in Definition 37.1 is computed -/

/-- PAPER. After Definition 37.1: let `U T V`, with `T` in Smith normal form, be the matrix of a basis of `𝔠̃` with
respect to a basis `y` of `𝔯`. The rows of `V` give a basis as in the definition: the diagonal entries `2` of `T` come
last, and there are at most `μ_b` of them. That `𝔠̃` is computed in polynomial time is `Poly.ctilde`. -/
theorem isCore_of_isSmith {y : Fin (c + b) → A} {U T V : Matrix (Fin (c + b)) (Fin (c + b)) ℤ} (mul_le : r * r ≤ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hdim : dimTwo r (ctilde r) ≤ b) (indep : LinearIndependent ℤ y)
    (span : Submodule.span ℤ (Set.range y) = r)
    (span' : Submodule.span ℤ (Set.range fun t => latticePoint y ((U * T * V) t)) = ctilde r) (hU : IsUnit U.det)
    (hT : IsSmith T) (hV : IsUnit V.det) :
    IsCore r (fun t => latticePoint y (V (t.castAdd b))) fun t => latticePoint y (V (t.natAdd c)) := by
  have h := adapted_of_isSmith indep span span' (two_smul_le_ctilde mul_le) hU hT hV
  refine ⟨mul_le, hb, hc, Fin.append_castAdd_natAdd (f := fun t => latticePoint y (V t)) ▸ h.indep,
    Fin.append_castAdd_natAdd (f := fun t => latticePoint y (V t)) ▸ h.span, fun t => ?_⟩
  refine h.span_smul.le (Submodule.subset_span ⟨t.castAdd b, ?_⟩)
  refine (congrArg (· • _) ((h.eps _).resolve_right fun two => ?_)).trans (one_smul ..)
  have last : Finset.Ici (t.castAdd b) ⊆ Finset.univ.filter fun s => (T s s).toNat = 2 := by
    intro s hs
    have dvd := hT.dvd _ _ s s rfl rfl (Finset.mem_Ici.1 hs)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (h.eps s).resolve_left fun one => ?_⟩
    rw [show T (t.castAdd b) (t.castAdd b) = 2 by omega] at dvd
    omega
  have few := (Finset.card_le_card last).trans (h.dimTwo_eq.ge.trans hdim)
  rw [Fin.card_Ici, Fin.val_castAdd] at few
  omega

variable [ZGen A] [LawfulZGen A]

/-- The basis `x₁, …, x'₁, …` of Definition 37.1: a basis of `𝔯` that is adapted to `𝔠̃`. -/
@[expose] noncomputable def coreBasis (D : ℕ) (r : Submodule ℤ A) : Fin D → A := adaptedBasis D r (ctilde r)

/-- The elements `x_t` of the computed basis. -/
@[expose] noncomputable def coreC (c b : ℕ) (r : Submodule ℤ A) (t : Fin c) : A := coreBasis (c + b) r (t.castAdd b)

/-- The elements `x'_t` of the computed basis. -/
@[expose] noncomputable def coreB (c b : ℕ) (r : Submodule ℤ A) (t : Fin b) : A := coreBasis (c + b) r (t.natAdd c)

theorem isCore_coreBasis (hr : r.FG) (mul_le : r * r ≤ r) (hb : 1 ≤ b) (hc : 1 ≤ c) (hD : Module.finrank ℤ r = c + b)
    (hdim : dimTwo r (ctilde r) ≤ b) : IsCore r (coreC c b r) (coreB c b r) := by
  have h : Adaptable (c + b) r (ctilde r) := ⟨hr, hD, fun _ h => (mem_ctilde.1 h).1, two_smul_le_ctilde mul_le⟩
  obtain ⟨hU, hT, hV, e⟩ := smith_spec (relMat (c + b) r (ctilde r))
  refine isCore_of_isSmith mul_le hb hc hdim (linearIndependent_rankBasis hr hD) (span_rankBasis hr hD.le)
    (.trans ?_ (span_rankBasis (hr.of_le h.le) h.finrank_lower.le)) hU hT hV
  exact congrArg (Submodule.span ℤ <| Set.range ·)
    (funext fun t => (congrArg (latticePoint _ <| · t) e).trans (h.latPoint_relMat t))

end Ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}

/-- PAPER. Definition 37.1: there is such a basis if `dim 𝔯/𝔠̃ ≤ μ_b < D`. -/
theorem exists_isCore {r : Submodule ℤ (Matrix ι ι ℚ)} (hr : r.FG) (mul_le : r * r ≤ r) {c b : ℕ} (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hD : Module.finrank ℤ r = c + b) (hdim : dimTwo r (ctilde r) ≤ b) :
    ∃ (x : Fin c → Matrix ι ι ℚ) (x' : Fin b → Matrix ι ι ℚ), IsCore r x x' := by
  let : Enumeration ι := .ofEquiv _ (Fintype.equivFin ι).symm
  let : QCoord (Matrix ι ι ℚ) := (inferInstance : QCoord (ι → ι → ℚ))
  exact ⟨_, _, isCore_coreBasis hr mul_le hb hc hD hdim⟩

/-- The columns of `P` form a basis of `L`, and those of `P A` one of `N`. -/
private theorem exists_bases (h : IsPair S N L) : ∃ (P : Matrix ι ι ℚ) (A : Matrix ι ι ℤ), IsUnit P.det ∧ A.det ≠ 0 ∧
    (∀ y, y ∈ L ↔ ∃ z, P *ᵥ ratV z = y) ∧ ∀ y, y ∈ N ↔ ∃ z, P *ᵥ ratV (A *ᵥ z) = y := by
  obtain ⟨P, hP, rfl, integral⟩ := exists_columns h.latL
  obtain ⟨P', hP', rfl, -⟩ := exists_columns h.latN
  obtain ⟨A, rfl⟩ := integral P' h.le
  refine ⟨P, A, hP, (det_map_ne_zero Int.cast_injective).1 (right_ne_zero_of_mul (det_mul P _ ▸ hP'.ne_zero)),
    fun y => ?_, fun y => ?_⟩
  all_goals simp only [mem_act, mem_integerVectors_iff_ratV, castVec_mulVec, mulVec_mulVec, exists_exists_eq_and]

private theorem kZero_eq {P : Matrix ι ι ℚ} {d : ι → ℤ} (hP : IsUnit P.det) (hL : ∀ y, y ∈ L ↔ ∃ z, P *ᵥ ratV z = y)
    (hN : ∀ y, y ∈ N ↔ ∃ z, P *ᵥ ratV (d * z) = y) : kZero L N = (Finset.univ.filter fun i => ¬2 ∣ d i).card := by
  let φ : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    ⟨⟨fun z => P *ᵥ ratV (d * z), fun _ _ => by rw [← mulVec_add]; congr; ext; simp [ratV, mul_add]⟩,
      fun c _ => by rw [← mulVec_smul]; exact congrArg (P *ᵥ ·) (by ext; simp [ratV, mul_left_comm])⟩
  have inj := (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hP)).comp ratV_injective
  rw [← dimTwo_range (A := (2 : ℤ) • L) φ, show LinearMap.range φ = N from Submodule.ext fun y => (hN y).symm, kZero,
    dimTwo, dimTwo, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]
  intro u
  have two (z : ι → ℤ) : (2 : ℤ) • P *ᵥ ratV z = P *ᵥ ratV (2 • z) := by
    rw [← mulVec_smul]
    congr
    ext
    simp [ratV]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← or_iff_not_imp_left, ← Int.prime_two.dvd_mul]
  refine ⟨fun ⟨y, hy, e⟩ t => ?_, fun h => ?_⟩
  · obtain ⟨z, rfl⟩ := (hL y).1 hy
    exact ⟨z t, (congrFun (inj ((two z).symm.trans e)) t).symm.trans (by simp)⟩
  · choose z hz using h
    exact ⟨_, (hL _).2 ⟨z, rfl⟩, (two z).trans (congrArg (P *ᵥ ratV ·) (funext fun t => by simp [hz]))⟩

omit [DecidableEq ι] in
theorem kZero_le (h : IsPair S N L) : kZero L N ≤ Fintype.card ι := h.dimTwo_le_card

section Units
variable {P : Matrix ι ι ℚ} {d : ι → ℤ}

/-- The map `(x_ij) ↦ ∑ x_ij E_ij`, where `E_ij` maps `l_j` to `d_i l_i` and the other columns `l_t` of `P` to `0`. -/
private noncomputable def unitSum (P : Matrix ι ι ℚ) (d : ι → ℤ) : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℚ where
  toFun u := P * ratM (diagonal d * u) * P⁻¹
  map_add' _ _ := by simp only [mul_add, add_mul, Matrix.map_add _ (map_add _)]
  map_smul' c _ := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
    exact congrArg (P * · * P⁻¹) (by ext; simp [-zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ])

variable (hP : IsUnit P.det)
include hP

private theorem unitSum_mul_right (u) : unitSum P d u * P = P * ratM (diagonal d * u) :=
  nonsing_inv_mul_cancel_right _ _ hP

private theorem unitSum_injective (hd : ∀ i, d i ≠ 0) : Function.Injective (unitSum P d) := by
  refine fun u v e => Matrix.ext fun i j => mul_left_cancel₀ (hd i) ?_
  have scaled : diagonal d * u = diagonal d * v :=
    (Matrix.map_injective Int.cast_injective) (((isUnit_iff_isUnit_det _).2 hP).mul_left_cancel
    ((unitSum_mul_right hP u).symm.trans (e ▸ unitSum_mul_right hP v)))
  simpa only [diagonal_mul] using Matrix.ext_iff.2 scaled i j

/-- The `E_ij` span `𝔫`. -/
private theorem range_unitSum (hL : ∀ y, y ∈ L ↔ ∃ z, P *ᵥ ratV z = y) (hN : ∀ y, y ∈ N ↔ ∃ z, P *ᵥ ratV (d * z) = y) :
    LinearMap.range (unitSum P d) = nn L N := by
  refine Submodule.ext fun X => ⟨fun ⟨u, e⟩ y hy => ?_, fun hX => ?_⟩
  · obtain ⟨z, rfl⟩ := (hL y).1 hy
    refine (hN _).2 ⟨u *ᵥ z, ?_⟩
    rw [← e, mulVec_mulVec, unitSum_mul_right hP, ← mulVec_mulVec, ← castVec_mulVec, ← mulVec_mulVec]
    congr
    ext
    simp [mulVec_diagonal]
  · choose u hu using fun j => (hN _).1 (hX _ ((hL _).2 ⟨Pi.single j 1, rfl⟩))
    refine ⟨(of u)ᵀ, ((isUnit_iff_isUnit_det _).2 hP).mul_right_cancel
      ((unitSum_mul_right hP _).trans (Matrix.ext fun i j => ?_))⟩
    have := congrFun (hu j) i
    rw [castVec_single, map_one, mulVec_mulVec, mulVec_single_one] at this
    simpa [mul_apply (M := P), mulVec, dotProduct, ratV] using this

private theorem unitSum_mul (u v) : unitSum P d u * unitSum P d v = unitSum P d (u * diagonal d * v) := by
  refine ((isUnit_iff_isUnit_det _).2 hP).mul_right_cancel ?_
  rw [Matrix.mul_assoc, unitSum_mul_right hP, ← Matrix.mul_assoc, unitSum_mul_right hP, unitSum_mul_right hP,
    Matrix.mul_assoc, ← Matrix.map_mul]
  simp only [Matrix.mul_assoc]

/-- `X = ∑ x_ij E_ij` lies in `𝔠̃` if and only if all `d_i x_ij` and `d_j x_ij` are even. -/
private theorem unitSum_mem_ctilde (hd : ∀ i, d i ≠ 0) (x : Matrix ι ι ℤ) :
    unitSum P d x ∈ ctilde (LinearMap.range (unitSum P d)) ↔ ∀ i j, 2 ∣ d i * x i j ∧ 2 ∣ d j * x i j := by
  set Φ := unitSum P d
  have mul (u v) : Φ u * Φ v = Φ (u * diagonal d * v) := unitSum_mul hP u v
  have two (u) : Φ u ∈ (2 : ℤ) • LinearMap.range Φ ↔ ∀ i j, 2 ∣ u i j := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨_, ⟨v, rfl⟩, e⟩ i j
      exact ⟨v i j, (congrFun₂ (unitSum_injective hP hd ((map_smul Φ 2 v).trans e)) i j).symm⟩
    · choose v hv using h
      exact ⟨_, ⟨of v, rfl⟩, (map_smul Φ 2 _).symm.trans (congrArg Φ (Matrix.ext fun i j => (hv i j).symm))⟩
  let E (i j : ι) := Φ (single i j 1)
  have sum (u) : Φ u = ∑ i, ∑ j, u i j • E i j := by
    conv_lhs => rw [matrix_eq_sum_single u]
    simp only [map_sum, E, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have EE (i s t j) : E i s * E t j = if s = t then d s • E i j else 0 := by
    rw [mul, show single i s 1 * diagonal d = single i s (d s) by ext; simp [single_apply, mul_diagonal]; grind]
    split_ifs with e
    · rw [e, single_mul_single_same, ← map_smul, smul_single]; simp
    · rw [single_mul_single_of_ne _ _ _ _ e, map_zero]
  have XE (u s t) : Φ u * E s t = d s • ∑ i, u i s • E i t := by
    simp only [sum u, Finset.sum_mul, smul_mul_assoc, EE, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.smul_sum, smul_comm (d s)]
  have EX (u s t) : E s t * Φ u = d t • ∑ j, u t j • E s j := by
    rw [sum u, Finset.sum_comm]
    simp only [Finset.mul_sum, mul_smul_comm, EE, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.smul_sum, smul_comm (d t)]
  have col (c : ℤ) (a : ι → ℤ) (t) : c • ∑ i, a i • E i t ∈ (2 : ℤ) • LinearMap.range Φ ↔ ∀ i, 2 ∣ c * a i := by
    simp only [E, ← map_smul, ← map_sum, two]
    exact forall_congr' fun i => ⟨fun h => by simpa [Matrix.sum_apply, single_apply] using h t,
      fun h j => by by_cases e : t = j <;> simp [Matrix.sum_apply, single_apply, e, h]⟩
  have row (c : ℤ) (a : ι → ℤ) (s) : c • ∑ j, a j • E s j ∈ (2 : ℤ) • LinearMap.range Φ ↔ ∀ j, 2 ∣ c * a j := by
    simp only [E, ← map_smul, ← map_sum, two]
    rw [forall_comm]
    exact forall_congr' fun j => ⟨fun h => by simpa [Matrix.sum_apply, single_apply] using h s,
      fun h i => by by_cases e : s = i <;> simp [Matrix.sum_apply, single_apply, e, h]⟩
  simp only [mem_ctilde, LinearMap.mem_range, exists_apply_eq_apply, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun h i j => ⟨(row ..).1 (EX _ i i ▸ (h _).2) j, (col ..).1 (XE _ j j ▸ (h _).1) i⟩, fun h v => ?_⟩
  simp only [sum v, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, XE, EX]
  exact ⟨sum_mem fun s _ => sum_mem fun t _ => Submodule.smul_mem _ _ ((col ..).2 fun i => (h i s).2),
    sum_mem fun s _ => sum_mem fun t _ => Submodule.smul_mem _ _ ((row ..).2 fun j => (h t j).1)⟩

/-- The proof of Lemma 37.2 for a basis `(l_i)` of `L`, the columns of `P`, such that the `d_i l_i` form a basis of `N`;
`s` is the set of the `i` with odd `d_i`. -/
private theorem dimTwo_ctilde_eq (hd : ∀ i, d i ≠ 0)
    (hL : ∀ y, y ∈ L ↔ ∃ z, P *ᵥ ratV z = y) (hN : ∀ y, y ∈ N ↔ ∃ z, P *ᵥ ratV (d * z) = y) {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ ¬2 ∣ d i) :
    dimTwo (rr L N []) (ctilde (rr L N [])) = s.card * (2 * Fintype.card ι - s.card) := by
  let e := (LinearEquiv.curry ℤ ℤ ι ι).trans (ofLinearEquiv ℤ)
  rw [rr_nil, ← range_unitSum hP hL hN]
  refine (congrArg (dimTwo · (ctilde (LinearMap.range (unitSum P d)))) (e.range_comp (unitSum P d)).symm).trans
    ((dimTwo_range _ (s ×ˢ Finset.univ ∪ Finset.univ ×ˢ s) fun u => ?_).trans ?_)
  · have even_iff (i j : ι) : (¬2 ∣ d i ∨ ¬2 ∣ d j → 2 ∣ e u i j) ↔ 2 ∣ d i * e u i j ∧ 2 ∣ d j * e u i j := by
      simp only [Int.prime_two.dvd_mul]; tauto
    exact (unitSum_mem_ctilde hP hd (e u)).trans (by simp [← even_iff, hs]; rfl)
  · have := Finset.card_union_add_card_inter (s ×ˢ (Finset.univ : Finset ι)) (Finset.univ ×ˢ s)
    simp only [Finset.product_inter_product, Finset.inter_univ, Finset.univ_inter, Finset.card_product,
      Finset.card_univ] at this
    rw [Nat.mul_sub]
    exact Nat.eq_sub_of_add_eq (this.trans (by ring))

end Units

/-- The Smith normal form: a basis `(l_i)` of `L`, the columns of `P` in the order `e`, and positive integers
`d₁ ∣ ⋯ ∣ d_r` such that the `d_i l_i` form a basis of `N`. -/
private theorem exists_chain (h : IsPair S N L) (e : ι ≃ Fin (Fintype.card ι)) : ∃ (P : Matrix ι ι ℚ) (d : ι → ℤ),
    IsUnit P.det ∧ (∀ i, 0 < d i) ∧ (∀ i j, e i ≤ e j → d i ∣ d j) ∧
      (∀ y, y ∈ L ↔ ∃ z, P *ᵥ ratV z = y) ∧ ∀ y, y ∈ N ↔ ∃ z, P *ᵥ ratV (d * z) = y := by
  obtain ⟨P, A, hP, hA, hL, hN⟩ := exists_bases h
  obtain ⟨hU, hT, hV, eq⟩ := Smith.square_spec ((det_submatrix_equiv_self e.symm A).trans_ne hA)
  generalize Smith.square _ = s at hU hT hV eq
  obtain ⟨U, T, V⟩ := s
  have diag : T.submatrix e e = diagonal fun i => T (e i) (e i) := Matrix.ext fun i j => by
    obtain rfl | ne := eq_or_ne i j
    exacts [(diagonal_apply_eq ..).symm,
      (hT.zero _ _ (Fin.val_ne_of_ne (e.injective.ne ne))).trans (diagonal_apply_ne _ ne).symm]
  have eq' : A = U.submatrix e e * diagonal (fun i => T (e i) (e i)) * V.submatrix e e := by
    rw [← diag, submatrix_mul_equiv, submatrix_mul_equiv, eq]; simp
  have onto {W : Matrix (Fin _) (Fin _) ℤ} (hW : IsUnit W.det) : Function.Surjective (W.submatrix e e).mulVec :=
    mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by rwa [det_submatrix_equiv_self]))
  have ne i : T (e i) (e i) ≠ 0 := by
    rw [eq', det_mul, det_mul, det_diagonal] at hA
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hA)) i (Finset.mem_univ _)
  have mul (d z : ι → ℤ) : d * z = diagonal d *ᵥ z := funext fun i => (mulVec_diagonal ..).symm
  refine ⟨P * ratM (U.submatrix e e), fun i => T (e i) (e i), ?_, fun i => (hT.nonneg ..).lt_of_ne' (ne i),
    fun i j => hT.dvd _ _ _ _ rfl rfl, fun y => ?_, fun y => ?_⟩
  · rw [det_mul]
    exact hP.mul ((det_map_ne_zero Int.cast_injective).2 (by simpa [det_submatrix_equiv_self] using hU.ne_zero)).isUnit
  · simp only [hL, ← mulVec_mulVec, ← castVec_mulVec]
    exact (onto hU).exists
  · simp only [hN, mul, eq', ← mulVec_mulVec, ← castVec_mulVec]
    exact ((onto hV).exists (p := fun z => P *ᵥ ratV (U.submatrix e e *ᵥ diagonal _ *ᵥ z) = y)).symm

omit [DecidableEq ι] in
/-- Hence `d_i` is odd if and only if `i ≤ k₀`. -/
private theorem odd_iff {e : ι ≃ Fin (Fintype.card ι)} {d : ι → ℤ} (dvd : ∀ i j, e i ≤ e j → d i ∣ d j) (i : ι) :
    ¬2 ∣ d i ↔ (e i).1 < (Finset.univ.filter fun i => ¬2 ∣ d i).card := by
  refine ⟨fun h => ?_, fun h two => h.not_ge ?_⟩
  · refine (Fin.card_Iic (e i)).ge.trans (Finset.card_le_card_of_injOn e.symm (fun j hj => ?_) e.symm.injective.injOn)
    simpa using mt (dvd_trans · (dvd _ _ (by simpa using hj))) h
  · refine (Finset.card_le_card_of_injOn e (fun j hj => ?_) e.injective.injOn).trans (Fin.card_Iio (e i)).le
    have hj : ¬2 ∣ d j := by simpa using hj
    exact Finset.mem_Iio.2 (not_le.1 fun le => hj (two.trans (dvd _ _ le)))

/-- PAPER. Lemma 37.2. -/
theorem dimTwo_ctilde_nil (h : IsPair S N L) :
    dimTwo (rr L N []) (ctilde (rr L N [])) = kZero L N * (2 * Fintype.card ι - kZero L N) := by
  obtain ⟨P, d, hP, pos, dvd, hL, hN⟩ := exists_chain h (Fintype.equivFin ι)
  have k := kZero_eq hP hL hN
  have hs i : i ∈ (Finset.univ.filter fun i => (Fintype.equivFin ι i).1 < kZero L N) ↔ ¬2 ∣ d i := by
    rw [Finset.mem_filter_univ, k, odd_iff dvd]
  have card : (Finset.univ.filter fun i => (Fintype.equivFin ι i).1 < kZero L N).card = kZero L N :=
    (congrArg _ (Finset.ext fun i => by rw [hs, Finset.mem_filter_univ])).trans k.symm
  rw [dimTwo_ctilde_eq hP (fun i => (pos i).ne') hL hN hs, card]

end QL.Four
