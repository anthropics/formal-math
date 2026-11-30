/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GIVP
public import QL.Data.Height.Matrix
public import QL.Run.Texts.Ask
public import QL.Algo.Lattice.Data.Basis
import QL.Data.Sizes.Rules
import QL.Prob.Test.Solvers
import QL.Lattice.Euclid.Short.Minima

/-! # Solutions have polynomial size

One bound `solBd g` serves all lattice problems with approximation factor at most `2^g`. -/

public section

namespace QL.Common

open Matrix Euclid
open scoped ENNReal

variable {I : Type} {O : I → Type} [∀ x, Enc (O x)] {A : Search I O} {bd : I → ℕ} {x : I}

variable {d n m g : ℕ} {γ : ℝ}

/-- The size of a vector with entries at most `2^g` of a lattice with a basis of size `b`. -/
@[expose] def vecBd (b g : ℕ) : ℕ := b * (4 * b + 2 * g + 9)

section
variable {Γ : Ctx} {b g : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}

@[poly] theorem polyU_solBd (hg : PolyU Γ g) (hx : Poly Γ x) : PolyU Γ fun i => solBd (g i) (x i) := by
  unfold solBd; poly
@[poly] theorem pbd_vecBd (hb : PBd Γ b) (hg : PBd Γ g) : PBd Γ fun i => vecBd (b i) (g i) := by poly [vecBd]
@[poly] theorem pbd_solBd (hg : PBd Γ g) (hx : PBd Γ fun i => leafCount (x i)) :
    PBd Γ fun i => solBd (g i) (x i) := by poly [solBd]

end

theorem vecBd_mono {b b' g g' : ℕ} (hb : b ≤ b') (hg : g ≤ g') : vecBd b g ≤ vecBd b' g' := by unfold vecBd; gcongr

theorem solBd_mono {α β : Type} [Enc α] [Enc β] {x : α} {y : β} {g g' : ℕ} (hg : g ≤ g')
    (h : leafCount x ≤ leafCount y) :
    solBd g x ≤ solBd g' y := by unfold solBd; gcongr

theorem two_le_solBd {α : Type} [Enc α] (g : ℕ) (x : α) : 2 ≤ solBd g x :=
  le_trans (by decide) (Nat.le_mul_of_pos_right 32 (pow_pos (Nat.add_pos_left (enc x).size_pos _) _))

section
variable {B : RatMatrix d n} {v : RatVector d}

/-- A common denominator of all vectors of the lattice. -/
theorem exists_den_latP (B : RatMatrix d n) : ∃ e : ℕ, 0 < e ∧ e ≤ 2 ^ leafCount B ∧
    ∀ v, toSpace v ∈ latticeOf B → ∀ i, ∃ z : ℤ, e * v i = z := by
  obtain ⟨e, h0, he, h⟩ := ht_rat.1 (Ht.of_leafCount B)
  choose z hz using fun i j => (h i j).1
  refine ⟨e, h0, he, fun v hv i => ?_⟩
  obtain ⟨y, rfl⟩ := mem_latP.1 hv
  exact ⟨∑ j, z i j * y j, by simp [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, hz]⟩

theorem HasIndependentColumns.rank_le_leafCount (h : HasIndependentColumns B) : n ≤ leafCount B :=
  h.le.trans (dim_le_leafCount B.row)

theorem leafCount_le_vecBd (hv : toSpace v ∈ latticeOf B) (h : ∀ i, |v i| ≤ 2 ^ g) :
    leafCount v ≤ vecBd (leafCount B) g := by
  obtain ⟨e, h0, he, hz⟩ := exists_den_latP B
  have := leafCount_fun_le v fun i => leafCount_rat_le_of_le
    (have ⟨_, hz⟩ := hz v hv i; (Rat.den_le_of_mul_eq h0 hz).trans he) (h i)
  have h1 : leafCount (Enumeration.list : List (Fin d)) ≤ leafCount B := leafCount_enum_le B.row
  have h2 := Nat.mul_le_mul_right (4 * leafCount B + 2 * g + 8)
    (show Enumeration.card (Fin d) ≤ leafCount B from (card_lt_leafCount B.row).le)
  rw [vecBd, Nat.mul_succ]; omega

theorem leafCount_le_vecBd_of_norm (hv : toSpace v ∈ latticeOf B) (h : ‖toSpace v‖ ≤ 2 ^ g) :
    leafCount v ≤ vecBd (leafCount B) g :=
  leafCount_le_vecBd hv fun i => by exact_mod_cast (abs_le_norm_pt v i).trans h

private theorem norm_pt_le_of_le {b : ℕ} (hd : d ≤ b) (h : ∀ i, leafCount (v i) ≤ b) : ‖toSpace v‖ ≤ 2 ^ (2 * b) := by
  refine (norm_pt_le_sum v).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ b) fun i _ => ?_).trans ?_)
  · exact_mod_cast rat_abs_le_of_leafCount (h i)
  · rw [Finset.card_fin, nsmul_eq_mul, two_mul, pow_add]
    gcongr; exact_mod_cast hd.trans b.lt_two_pow_self.le

theorem norm_pt_le_leafCount (v : RatVector d) : ‖toSpace v‖ ≤ 2 ^ (2 * leafCount v) :=
  norm_pt_le_of_le (dim_le_leafCount v) fun i => leafCount_apply_le v i

theorem norm_col_le_leafCount (B : RatMatrix d n) (j) :
    ‖toSpace (B.col j)‖ ≤ 2 ^ (2 * leafCount B) :=
  norm_pt_le_of_le (dim_le_leafCount B.row) fun i => leafCount_entry_le B i j

/-- A nonzero lattice vector is not too short. -/
theorem inv_le_norm_pt (hv : toSpace v ∈ latticeOf B) (h0 : v ≠ 0) :
    (2 ^ leafCount B : ℝ)⁻¹ ≤ ‖toSpace v‖ := by
  obtain ⟨e, he0, he, hz⟩ := exists_den_latP B
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨z, hz⟩ := hz v hv i
  have h1 : (1 : ℝ) ≤ e * |(v i : ℝ)| := by
    have : z ≠ 0 := by rintro rfl; simp [he0.ne', show v i ≠ 0 from hi] at hz
    rw [← Nat.abs_cast, ← abs_mul]
    exact_mod_cast hz ▸ (by exact_mod_cast Int.one_le_abs this : (1 : ℚ) ≤ |(z : ℚ)|)
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h1.trans (mul_le_mul (by exact_mod_cast he) (abs_le_norm_pt v i) (abs_nonneg _) (by positivity))

theorem HasIndependentColumns.lam_le_leafCount (h : HasIndependentColumns B) {j : ℕ} (hj : j ≤ n) :
    successiveMinimum (latticeOf B) j ≤ 2 ^ (2 * leafCount B) :=
  h.lam_le hj (by positivity) (norm_col_le_leafCount B)

theorem HasIndependentColumns.inv_le_lam (h : HasIndependentColumns B) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) :
    (2 ^ leafCount B : ℝ)⁻¹ ≤ successiveMinimum (latticeOf B) j := by
  obtain ⟨v, hv, h0, e⟩ := h.exists_shortest (h1.trans hj)
  exact ((inv_le_norm_pt hv h0).trans_eq e).trans (lam_mono (isLat_latP B) h1 (hj.trans h.rk_latP.ge))

theorem HasIndependentColumns.nd_le_leafCount (h : HasIndependentColumns B) :
    Euclid.normalizedDet (latticeOf B) ≤ 2 ^ (2 * leafCount B) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [Euclid.normalizedDet, h.rk_latP, Nat.cast_zero, _root_.inv_zero, Real.rpow_zero]
    exact one_le_pow₀ one_le_two
  · exact h.nd_le hn (norm_col_le_leafCount B)

/-- Lattice vectors of bounded norm are small. -/
theorem small_latP {Γ : Ctx} {d n g : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)}
    (hB : PBd Γ fun i => leafCount (B i)) (hg : PBd Γ g) :
    Small Γ (fun i => RatVector (d i)) fun i v => toSpace v ∈ latticeOf (B i) ∧
      ‖toSpace v‖ ≤ 2 ^ g i := by
  size [leafCount_le_vecBd_of_norm]

private theorem mul_le {a : ℝ} {b : ℕ} (hγ : γ ≤ 2 ^ g) (h0 : 0 ≤ a) (h : a ≤ 2 ^ b) : γ * a ≤ 2 ^ (g + b) := by
  rw [pow_add]; exact mul_le_mul hγ h h0 (by positivity)

private theorem vecBd_le {b s : ℕ} (h1 : 1 ≤ s) (hb : b ≤ s) (hg : g ≤ 5 * s) : vecBd b g ≤ 23 * s ^ 2 :=
  (vecBd_mono hb hg).trans (by unfold vecBd; nlinarith)

theorem vecBd_le_solBd {α : Type} [Enc α] {x : α} {b G : ℕ} (hx : b ≤ leafCount x) (hG : G ≤ g + 2 * leafCount x + 2) :
    vecBd b G ≤ solBd g x := by
  have h1 : 1 ≤ leafCount x := BinaryTree.size_pos _
  refine (vecBd_le (s := leafCount x + g) (by omega) (by omega) (by omega)).trans ?_
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

private theorem le_solBd_of_le {α : Type} [Enc α] {x : α} {G : ℕ} (hx : leafCount B ≤ leafCount x)
    (hv : toSpace v ∈ latticeOf B) (h : ‖toSpace v‖ ≤ 2 ^ G) (hG : G ≤ g + 2 * leafCount x + 2) :
    leafCount v ≤ solBd g x :=
  (leafCount_le_vecBd_of_norm hv h).trans (vecBd_le_solBd hx hG)

theorem le_solBd {α : Type} [Enc α] {x : α} (hx : leafCount B ≤ leafCount x) (hv : toSpace v ∈ latticeOf B)
    (h : ‖toSpace v‖ ≤ 2 ^ (g + 2 * leafCount B)) : leafCount v ≤ solBd g x := le_solBd_of_le hx hv h (by omega)

private theorem le_solBd' {α : Type} [Enc α] {x : α} {t : RatVector d} {y : EuclideanSpace ℝ (Fin d)} {a : ℝ}
    (hx : leafCount B ≤ leafCount x) (ht : leafCount t ≤ leafCount x) (hγ : γ ≤ 2 ^ g)
    (hv : toSpace v ∈ latticeOf B) (hy : y = 0 ∨ ∃ j, y = toSpace (B.col j)) (h0 : 0 ≤ a)
    (ha : a ≤ ‖y - toSpace t‖) (h : ‖toSpace v - toSpace t‖ ≤ γ * a) : leafCount v ≤ solBd g x := by
  have h1 : ‖toSpace t‖ ≤ 2 ^ (2 * leafCount x) := (norm_pt_le_leafCount t).trans (by gcongr; exact one_le_two)
  have h2 : ‖y‖ ≤ 2 ^ (2 * leafCount x) := by
    obtain rfl | ⟨j, rfl⟩ := hy
    · rw [norm_zero]; positivity
    · exact (norm_col_le_leafCount B j).trans (by gcongr; exact one_le_two)
  have h3 := h.trans
    (mul_le hγ h0 (b := 2 * leafCount x + 1)
      (by linarith [norm_sub_le y (toSpace t), pow_succ (2 : ℝ) (2 * leafCount x)]))
  have h4 : (2 : ℝ) ^ (2 * leafCount x) ≤ 2 ^ (g + (2 * leafCount x + 1)) := pow_le_pow_right₀ one_le_two (by omega)
  exact le_solBd_of_le (G := g + (2 * leafCount x + 1) + 1) hx hv
    (by linarith [norm_le_norm_add_norm_sub' (toSpace v) (toSpace t), pow_succ (2 : ℝ) (g + (2 * leafCount x + 1))])
      le_rfl

theorem le_solBd_fun {u : Fin n → RatVector d} (hB : HasIndependentColumns B)
    (hu : ∀ i, toSpace (u i) ∈ latticeOf B) (h : ∀ i, ‖toSpace (u i)‖ ≤ 2 ^ (g + 2 * leafCount B)) :
    leafCount u ≤ solBd g B := by
  have h1 : 1 ≤ leafCount B := BinaryTree.size_pos _
  have h2 := leafCount_fun_le u fun i => (leafCount_le_vecBd_of_norm (hu i) (h i)).trans
    (vecBd_le (s := leafCount B + g) (by omega) (by omega) (by omega))
  have h3 : leafCount (Enumeration.list : List (Fin n)) ≤ leafCount B :=
    (leafCount_finRange_mono hB.le).trans (leafCount_enum_le B.row)
  have h4 := Nat.mul_le_mul_right (23 * (leafCount B + g) ^ 2) (hB.rank_le_leafCount.trans (Nat.le_add_right _ g))
  have h5 := Nat.le_self_pow three_ne_zero (leafCount B + g)
  rw [Enumeration.card_fin] at h2
  unfold solBd; nlinarith

theorem fits_SVP (hγ : γ ≤ 2 ^ g) : (SVPIn n γ d).Fits (solBd g) := fun B _ hB hv =>
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun e => by
    subst e
    obtain ⟨z, e⟩ := mem_latP.1 hv.1
    exact hv.2.1 (by simp [e])
  le_solBd le_rfl hv.1 (hv.2.2.trans (mul_le hγ (lam_nonneg ..) (hB.lam_le_leafCount hn)))
theorem fits_CVP (hγ : γ ≤ 2 ^ g) : (CVPIn n γ d).Fits (solBd g) := fun _ _ _ hv =>
  le_solBd' (Nat.le_add_right ..) (Nat.le_add_left ..) hγ hv.1 (.inl rfl)
    (distanceTo_nonneg ..) (distanceTo_le (zero_mem _) _) hv.2

end

theorem fits_GIVP {φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ}
    (h : ∀ B : RatMatrix d n, HasIndependentColumns B → γ * φ (latticeOf B) ≤ 2 ^ (g + 2 * leafCount B)) :
    (GIVP n γ φ d).Fits (solBd g) := fun B _ hB hv =>
  le_solBd_fun hB hv.1.1 fun i => (hv.2 i).trans (h B hB)
theorem fits_SIVP (hγ : γ ≤ 2 ^ g) : (SIVP n γ d).Fits (solBd g) :=
  fits_GIVP (φ := (successiveMinimum · n)) fun _ hB => mul_le hγ (lam_nonneg ..) (hB.lam_le_leafCount le_rfl)
theorem fits_SMP (hγ : γ ≤ 2 ^ g) : (SMPIn n γ d).Fits (solBd g) := fun _ _ hB hv =>
  le_solBd_fun hB hv.1.1 fun i => (hv.2 i).trans (mul_le hγ (lam_nonneg ..) (hB.lam_le_leafCount i.2))
theorem fits_SAP (hγ : γ ≤ 2 ^ g) : (SAPIn n γ d).Fits (solBd g) := fun x v hx hv => by
  obtain ⟨j, hj⟩ : ∃ j, toSpace (x.1.col j) ∉ Submodule.span ℝ (toSpace '' {v | v ∈ x.2}) := not_forall.1 fun h =>
    hx.2 (latP_le_iff (L := (Submodule.span ℝ _).restrictScalars ℤ).2 h)
  exact le_solBd (Nat.le_add_right ..) hv.1.1 ((hv.2 _ ⟨col_mem_latP _ j, hj⟩).trans
    (mul_le hγ (norm_nonneg _) (norm_col_le_leafCount _ j)))
theorem fits_HSVP (hγ : γ ≤ 2 ^ g) : (HSVPIn n γ d).Fits (solBd g) := fun B _ hB hv =>
  le_solBd le_rfl hv.1 (hv.2.2.trans (mul_le hγ (isLat_latP B).nd_pos.le hB.nd_le_leafCount))
theorem fits_uSVP : (uSVPIn n γ d).Fits (solBd g) := fun x y hx => fits_SVP (one_le_pow₀ one_le_two) x y hx.1
theorem fits_BDD {a : ℝ} : (BDDIn n a d).Fits (solBd g) := fun x y hx => fits_CVP (one_le_pow₀ one_le_two) x y hx.1

/-- Decision problems. -/
theorem fits_bool (A : Search I fun _ => Bool) (h : ∀ x, 2 ≤ bd x) : A.Fits bd :=
  fun x y _ _ => (leafCount_bool_le y).trans (h x)

theorem Search.Fits.all {κ : Type} {I : κ → Type} {O : ∀ k, I k → Type} [Enc κ] [∀ k, Enc (I k)] [∀ k x, Enc (O k x)]
    {K : κ → Prop} {A : ∀ k, Search (I k) (O k)} (h : ∀ k, K k → (A k).Fits (solBd g)) :
    (Search.all K A).Fits (solBd g) :=
  fun x y hx hy => (h x.1 hx.1 x.2 y hx.2 hy).trans (solBd_mono le_rfl (Nat.le_add_left ..))

theorem leafCount_ints_le {z : Fin m → ℤ} (h : ∀ j, |z j| ≤ 2 ^ g) :
    leafCount z ≤ 3 * (m * m) + 1 + m * (2 * g + 5) := by
  size

end QL.Common
