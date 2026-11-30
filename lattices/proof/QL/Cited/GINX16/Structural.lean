/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GINX16.Unbalanced
import QL.LinAlg.Form.Integer
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Routines
import QL.Algo.Lattice.Rat.Sizes
import QL.Run.Inside.Det
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Positive.Factor
import QL.Lattice.Reduce.Reduced
import QL.Analysis.Operator.Form
import QL.Comb.List.Split

/-! # [GINX16], Section 4.3: structural lattice reduction (Algorithm 4, Theorem 4.4 under its second condition) -/

public section

namespace QL.GINX16

open InnerProductSpace (gramSchmidt)
open Euclid Matrix Finset P02 Alg

variable {r n : ℕ}

/-! ## Line 4: the target `ℓ` -/

section
variable {y : Fin r → ℝ} {s : ℕ} {ν ν' : ℝ} {j : Fin r}

/-- Only the norms that are at least `ν` count in `δ_ν`. -/
private theorem pow_mul_defect (hν : 0 < ν) {T : Finset (Fin r)} (mem : ∀ a, a ∈ T ↔ s ≤ a.1 ∧ ν ≤ y a) :
    ν ^ #T * defect y s ν = ∏ a ∈ T, y a := by
  have inside (a) (ha : a ∈ T) : ν * max 1 (y a / ν) = y a := by
    rw [max_eq_right ((one_le_div hν).2 ((mem a).1 ha).2), mul_div_cancel₀ _ hν.ne']
  have outside (a : Fin r) (hs : s ≤ a) (ha : a ∉ T) : max 1 (y a / ν) = 1 :=
    max_eq_left ((div_le_one hν).2 (le_of_not_ge fun h => ha ((mem a).2 ⟨hs, h⟩)))
  have restrict : ∏ a ∈ T, max 1 (y a / ν) = defect y s ν :=
    prod_subset (fun a ha => by simpa using ((mem a).1 ha).1) fun a ha => outside a (by simpa using ha)
  rw [← restrict, ← prod_const, ← prod_mul_distrib, prod_congr rfl inside]

/-- Up to the largest norm of the block, `ν δ_ν` decreases. -/
private theorem mul_defect_anti (pos : ∀ j, 0 < y j) (hν : 0 < ν) (le : ν ≤ ν') (hj : s ≤ j) (reaches : ν' ≤ y j) :
    ν' * defect y s ν' ≤ ν * defect y s ν := by
  have split {x} (hx : 0 < x) (h : x ≤ y j) :
      x * defect y s x = y j * ∏ l ∈ ({l | s ≤ l.1} : Finset _).erase j, max 1 (y l / x) := by
    rw [defect, ← mul_prod_erase _ _ (a := j) (by simpa), max_eq_right ((one_le_div hx).2 h), ← mul_assoc,
      mul_div_cancel₀ _ hx.ne']
  rw [split (hν.trans_le le) reaches, split hν (le.trans reaches)]
  gcongr with l
  exacts [(pos j).le, (pos l).le]

end

/-- What line 4 asks of the target `ℓ`, for the norms `y` of the block from `s` on. -/
structure IsTarget (y : Fin r → ℝ) (s : ℕ) (σ Q ℓ : ℝ) : Prop where
  isLeast : IsLeast {ν | σ ≤ ν ∧ ν * defect y s ν ≤ Q} ℓ
  le_norm : ∃ j : Fin r, s ≤ j ∧ ℓ ≤ y j
  eq_or_tight : ℓ = σ ∨ ℓ * defect y s ℓ = Q

section
variable {y : Fin r → ℝ} {s : ℕ} {σ Q : ℝ} (pos : ∀ j, 0 < y j) (hσ : 0 < σ) {j₀ : Fin r} (le : s ≤ j₀) (big : σ ≤ y j₀)
  (top : ∀ j : Fin r, s ≤ j → y j ≤ Q)
include pos hσ le big top

/-- Line 4: the least number `ℓ ≥ σ` with `ℓ δ_ℓ ≤ Q` exists; it is at most the largest norm of the block. -/
theorem target_spec : IsTarget y s σ Q (target y s σ Q) := by
  have cont : ContinuousOn (fun ν => ν * defect y s ν) (Set.Ici σ) :=
    continuousOn_id.mul (continuousOn_finsetProd _ fun l _ => .sup continuousOn_const
      (continuousOn_const.div continuousOn_id fun ν hν => (hσ.trans_le hν).ne'))
  obtain ⟨j, hj, maximal⟩ := exists_max_image {l : Fin r | s ≤ l.1} y ⟨j₀, by simpa⟩
  simp only [mem_filter, mem_univ, true_and] at hj maximal
  have mem : σ ≤ y j ∧ y j * defect y s (y j) ≤ Q :=
    ⟨big.trans (maximal j₀ le),
      (mul_le_of_le_one_right (pos j).le ((defect_eq_one (pos j)).2 maximal)).trans (top j hj)⟩
  have least : IsLeast {ν | σ ≤ ν ∧ ν * defect y s ν ≤ Q} (target y s σ Q) :=
    (cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).isLeast_csInf ⟨_, mem⟩ ⟨σ, fun _ h => h.1⟩
  refine ⟨least, ⟨j, hj, least.2 mem⟩, (le_total (σ * defect y s σ) Q).imp
    (fun fits => (least.2 ⟨le_rfl, fits⟩).antisymm least.1.1) fun over => ?_⟩
  obtain ⟨ν, between, tight⟩ :=
    intermediate_value_Icc' least.1.1 (cont.mono Set.Icc_subset_Ici_self) ⟨least.1.2, over⟩
  exact between.2.antisymm (least.2 ⟨between.1, tight.le⟩) ▸ tight

omit le big top in
private theorem IsTarget.le_iff {ℓ ν : ℝ} (h : IsTarget y s σ Q ℓ) {j : Fin r} (hj : s ≤ j) (reaches : ν ≤ y j) :
    ℓ ≤ ν ↔ σ ≤ ν ∧ ν * defect y s ν ≤ Q :=
  ⟨fun le => ⟨h.isLeast.1.1.trans le,
    (mul_defect_anti pos (hσ.trans_le h.isLeast.1.1) le hj reaches).trans h.isLeast.1.2⟩, fun fits => h.isLeast.2 fits⟩

omit pos le big in
/-- If `ℓ > σ`, then at least two norms of the block reach `ℓ`: otherwise `ν δ_ν ≤ Q` for some `ν < ℓ`. -/
private theorem IsTarget.two_le_card {ℓ : ℝ} (h : IsTarget y s σ Q ℓ) (ne : ℓ ≠ σ) :
    2 ≤ #{l : Fin r | s ≤ l.1 ∧ ℓ ≤ y l} := by
  by_contra! few
  obtain ⟨j, hj, reaches⟩ := h.le_norm
  have short (l : Fin r) (hl : s ≤ l) (other : l ≠ j) : y l < ℓ := lt_of_not_ge fun long =>
    other (card_le_one.1 (Nat.le_of_lt_succ few) l (by simp [hl, long]) j (by simp [hj, reaches]))
  let T : Finset ℝ := insert σ {x ∈ univ.image y | x < ℓ}
  let ν := T.max' (insert_nonempty ..)
  have ge : σ ≤ ν := le_max' _ _ (mem_insert_self ..)
  have lt : ν < ℓ := (max'_lt_iff ..).2 fun x hx => by
    obtain rfl | hx := mem_insert.1 hx
    exacts [h.isLeast.1.1.lt_of_ne' ne, (mem_filter.1 hx).2]
  have ν_pos := hσ.trans_le ge
  have single : defect y s ν = max 1 (y j / ν) := by
    refine prod_eq_single_of_mem j (by simpa) fun l hl other => max_eq_left ((div_le_one ν_pos).2 ?_)
    exact le_max' _ _ (by simp [T, short l (by simpa using hl) other])
  refine lt.not_ge (h.isLeast.2 ⟨ge, ?_⟩)
  rw [single, max_eq_right ((one_le_div ν_pos).2 (lt.le.trans reaches)), mul_div_cancel₀ _ ν_pos.ne']
  exact top j hj

end

/-- The pair `p` holds `ℓ` as in paper 3, Remark 18.7: `p = (j, ℓ^(2j))` with `1 ≤ j`, and `j < n` if `n ≥ 2`. -/
structure Holds (n : ℕ) (p : ℕ × ℚ) (ℓ : ℝ) : Prop where
  one_le : 1 ≤ p.1
  lt : p.1 < max n 2
  pos : 0 < ℓ
  pow_eq : ℓ ^ (2 * p.1) = p.2

theorem Holds.root_eq {p ℓ} (h : Holds n p ℓ) : root p = ℓ := by
  have one_le := h.one_le
  rw [root, ← h.pow_eq, Real.pow_rpow_inv_natCast h.pos.le (by omega)]

/-- Line 4 records `(j, ℓ^(2j))`. -/
theorem holds_targetPower {B : Fin r → ℚ} {s : ℕ} {σ Q : ℚ} (pos : ∀ j, 0 < B j) (hσ : (0 : ℝ) < σ) {j₀ : Fin r}
    (le : s ≤ j₀) (big : σ ≤ norms B j₀) (top : ∀ j : Fin r, s ≤ j → norms B j ≤ Q) :
    Holds r (targetPower B s σ Q) (target (norms B) s σ Q) := by
  have spec := target_spec (fun j => norms_pos (pos j)) hσ le big top
  have hQ : (0 : ℝ) < Q := (norms_pos (pos j₀)).trans_le (top j₀ le)
  simp only [targetPower]
  generalize target (norms B) s σ Q = ℓ at spec ⊢
  have ℓ_pos := hσ.trans_le spec.isLeast.1.1
  split
  · exact ⟨le_rfl, by omega, ℓ_pos, by simp [*]⟩
  rename_i ne
  have product := pow_mul_defect (y := norms B) (s := s) ℓ_pos (T := {l | s ≤ l.1 ∧ ℓ ≤ norms B l}) (by simp)
  obtain ⟨m, card⟩ := Nat.exists_eq_add_of_le' (spec.two_le_card hσ top ne)
  generalize ({l | s ≤ l.1 ∧ ℓ ≤ norms B l} : Finset (Fin r)) = long at product card ⊢
  have card_le : #long ≤ r := by simpa using card_le_univ long
  refine ⟨by omega, by omega, ℓ_pos, ?_⟩
  have solves : ℓ ^ (m + 1) * Q = ∏ l ∈ long, norms B l := by
    rw [← spec.eq_or_tight.resolve_left ne, ← product, card]
    ring
  have squares : ∏ l ∈ long, (B l : ℝ) = (∏ l ∈ long, norms B l) ^ 2 := by simp only [← prod_pow, norms_sq (pos _)]
  push_cast
  rw [squares, ← solves, card, eq_div_iff (by positivity), show m + 2 - 1 = m + 1 from rfl]
  ring

/-! ## The overlattice, and the quotient `L̄ / L` -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} {b y : Fin r → F}

/-- The map `φ` takes the first `k` coefficients in the basis `y` modulo `q_1, …, q_k`; it is onto with kernel `L`. -/
structure IsLabel (L : Submodule ℤ F) (y : Fin r → F) (le : k ≤ r) (q : Fin k → ℕ)
    (φ : spannedLattice y →+ ∀ i, ZMod (q i)) :
    Prop where
  surjective : Function.Surjective φ
  eq_zero_iff : ∀ v, φ v = 0 ↔ v.1 ∈ L
  apply_sum : ∀ (x : Fin r → ℤ) h i, φ ⟨∑ j, (x j : ℝ) • y j, h⟩ i = x (i.castLE le)

/-- The first `k` members of a basis are divided by `q_1, …, q_k`: the overlattice, and the map to
`ℤ_(q_1) × ⋯ × ℤ_(q_k)` that takes the first `k` coefficients ([GINX16] Theorem 4.4, last sentence, by the map in the
proof of Proposition 4.5). -/
theorem exists_label (hb : LinearIndependent ℝ b) (le : k ≤ r) {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (e : ∀ j, y j = (if h : j.1 < k then (q ⟨j, h⟩ : ℝ)⁻¹ else 1) • b j) :
    LinearIndependent ℝ y ∧ spannedLattice b ≤ spannedLattice y ∧ ∃ φ, IsLabel (spannedLattice b) y le q φ := by
  let d (j : Fin r) : ℕ := if h : j.1 < k then q ⟨j, h⟩ else 1
  have d_ne (j) : (d j : ℝ) ≠ 0 := by
    unfold d
    split <;> simp [(hq _).ne']
  have divided (j) : y j = (d j : ℝ)⁻¹ • b j := by
    unfold d
    rw [e]
    split <;> simp
  have multiple (j) : b j = (d j : ℝ) • y j := by rw [divided, smul_inv_smul₀ (d_ne j)]
  have hy : LinearIndependent ℝ y := funext divided ▸ hb.units_smul fun j => .mk0 _ (inv_ne_zero (d_ne j))
  have lat_le : spannedLattice b ≤ spannedLattice y := by
    rw [spannedLattice, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [multiple, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (mem_spannedLattice_self y j) _
  have scaled (z : Fin r → ℤ) : ∑ j, (z j : ℝ) • b j = ∑ j, ((d j * z j : ℤ) : ℝ) • y j := by
    simp [multiple, smul_smul, mul_comm]
  have mem_iff (x : Fin r → ℤ) : ∑ j, (x j : ℝ) • y j ∈ spannedLattice b ↔ ∀ j, (d j : ℤ) ∣ x j := by
    simp only [mem_spannedLattice, scaled]
    refine ⟨fun ⟨z, eq⟩ j => ⟨z j, mod_cast (Fintype.linearIndependent_iffₛ.1 hy _ _ eq j).symm⟩, fun dvd => ?_⟩
    choose z eq using dvd
    exact ⟨z, by simp only [eq]⟩
  have dvd_iff (x : Fin r → ℤ) : (∀ j, (d j : ℤ) ∣ x j) ↔ ∀ i, (q i : ℤ) ∣ x (i.castLE le) := by
    refine ⟨fun dvd i => by simpa [d] using dvd (i.castLE le), fun dvd j => ?_⟩
    unfold d
    split
    exacts [dvd ⟨j, ‹_›⟩, one_dvd _]
  let coords : spannedLattice y ≃ₗ[ℤ] (Fin r → ℤ) := (isBasis_spannedLattice hy).toBasis.equivFun
  have coe_symm (x) : (coords.symm x : F) = ∑ j, (x j : ℝ) • y j := by
    simp only [coords, Euclid.coe_equivFun_symm, IsBasis.coe_toBasis]
  let φ : spannedLattice y →+ ∀ i, ZMod (q i) :=
    ⟨⟨fun v i => coords v (i.castLE le), by ext; simp⟩, fun _ _ => by ext; simp⟩
  have φ_symm (x) (i) : φ (coords.symm x) i = x (i.castLE le) := by simp [φ]
  refine ⟨hy, lat_le, φ, fun a => ?_, fun v => ?_, fun x h i => ?_⟩
  · exact ⟨coords.symm fun j => if h : j.1 < k then (a ⟨j, h⟩).cast else 0, funext fun i => by simp [φ_symm]⟩
  · obtain ⟨x, rfl⟩ := coords.symm.surjective v
    simp only [coe_symm, mem_iff, dvd_iff, funext_iff, φ_symm, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [← φ_symm, show coords.symm x = ⟨_, h⟩ from Subtype.ext (coe_symm x)]

end

/-! ## Theorem 4.4 -/

/-- The second condition of Theorem 4.4; the order `q_1 ≥ ⋯ ≥ q_k` is not needed. -/
structure Fits (B : List (QVec n)) (σ : ℚ) (qs : List ℕ) : Prop where
  indep : Indep B
  pos : 0 < σ
  le : qs.length ≤ B.length
  card : B.length.descFactorial qs.length * ∏ i, max 1 (‖gramSchmidt ℝ (fam B) i‖ / σ) ≤ qs.prod
  top : ∀ i < qs.length, maxGramSchmidtNorm (fam B) / σ ≤ qs.getD i 1 / (B.length - i : ℕ)

/-- The conclusion of Theorem 4.4 on the basis `C` of the lattice and the basis `B̄ = divide qs C`. -/
structure IsStructural (B : List (QVec n)) (σ : ℚ) (qs : List ℕ) (C : List (QVec n)) : Prop where
  indep : Indep C
  latL_eq : latL C = latL B
  length_eq : C.length = B.length
  indep_divide : Indep (divide qs C)
  gsMax_divide_le : maxGramSchmidtNorm (fam (divide qs C)) ≤ σ
  over : latL B ≤ latL (divide qs C)
  quotient : Nonempty ((latL (divide qs C) ⧸ (latL B).submoduleOf (latL (divide qs C))) ≃+
    ∀ i : Fin qs.length, ZMod qs[i])

variable {B : List (QVec n)} {σ : ℚ} {qs : List ℕ}

/-- The second condition for the group `ℤ_q^k`. -/
theorem fits_replicate {k q : ℕ} (indep : Indep B) (pos : 0 < σ) (le : k ≤ B.length)
    (card : B.length.descFactorial k * ∏ i, max 1 (‖gramSchmidt ℝ (fam B) i‖ / σ) ≤ q ^ k)
    (top : ∀ i < k, maxGramSchmidtNorm (fam B) / σ ≤ q / (B.length - i : ℕ)) : Fits B σ (.replicate k q) where
  indep := indep
  pos := pos
  le := by simpa
  card := by simpa
  top i hi := by
    rw [List.length_replicate] at hi
    simpa [hi] using top i hi

private theorem fam_divide (qs : List ℕ) (C : List (QVec n)) (j) :
    fam (divide qs C) j = (qs.getD j 1 : ℝ)⁻¹ • fam C (j.cast List.length_mapIdx) := by
  refine (congrArg toSpace (List.getElem_mapIdx ..)).trans ((toSpace_smul ..).trans ?_)
  rw [Rat.cast_inv, Rat.cast_natCast]
  rfl

/-- `L̄ ⊇ L` and `L̄ / L ≃ G`. -/
private theorem over_divide {C : List (QVec n)} (indep : Indep C) (le : qs.length ≤ C.length) (pos : ∀ q ∈ qs, 0 < q) :
    latL C ≤ latL (divide qs C) ∧ Nonempty ((latL (divide qs C) ⧸ (latL C).submoduleOf (latL (divide qs C))) ≃+
      ∀ i : Fin qs.length, ZMod qs[i]) := by
  have length_eq : (divide qs C).length = C.length := List.length_mapIdx
  have divided (j) : fam (divide qs C) j =
      (if hj : j.1 < qs.length then (qs[j.1] : ℝ)⁻¹ else 1) • fam C (j.cast length_eq) := by
    refine (fam_divide ..).trans (congrArg (· • _) ?_)
    split <;> simp [*]
  obtain ⟨-, over, _, label⟩ :=
    exists_label ((linearIndependent_equiv (finCongr length_eq)).2 indep) (le.trans_eq length_eq.symm)
    (fun i => pos _ (List.getElem_mem i.2)) divided
  rw [show latL C = spannedLattice (fam C ∘ finCongr length_eq) from
    (spannedLattice_comp_of_surjective _ (finCongr _).surjective).symm]
  exact ⟨over, ⟨QuotientAddGroup.liftEquiv _ label.surjective (AddSubgroup.ext fun v => (label.eq_zero_iff v).symm)⟩⟩

private theorem gsSq_sizeRed {G : Matrix (Fin r) (Fin r) ℚ} {U : Matrix (Fin r) (Fin r) ℤ} (h : (rowsGram G U).PosDef) :
    gsSq (rowsGram G (sizeRed (rowsGram G U) * U)) = gsSq (rowsGram G U) := by
  rw [rowsGram_mul]
  exact funext (QL.gsSq_sizeRed (gsSq_ne_zero h))

private theorem len_sizeRed {G : Matrix (Fin r) (Fin r) ℚ} {U : Matrix (Fin r) (Fin r) ℤ} (h : (rowsGram G U).PosDef) :
    len (rowsGram G (sizeRed (rowsGram G U) * U)) = len (rowsGram G U) := congrArg norms (gsSq_sizeRed h)

/-- The invariant (17) at the beginning of round `i`, and `‖C_[i,n]^*‖ ≤ ‖B^*‖`. -/
private structure Reached (B : List (QVec n)) (σ : ℚ) (qs : List ℕ) (i : ℕ)
    (U : Matrix (Fin B.length) (Fin B.length) ℤ) : Prop where
  det : IsUnit U.det
  done : ∀ j : Fin B.length, j < i → len (rowsGram (gramL B) U) j ≤ qs.getD j 1 * σ
  top : ∀ j : Fin B.length, i ≤ j → len (rowsGram (gramL B) U) j ≤ maxGramSchmidtNorm (fam B)
  defect_le : defect (len (rowsGram (gramL B) U)) i σ ≤ 1 ∨
    defect (len (rowsGram (gramL B) U)) i σ ≤ ∏ j ∈ Ico i qs.length, (qs.getD j 1 : ℝ) / (B.length - j : ℕ)

namespace Fits

variable (h : Fits B σ qs) {i : ℕ} {U : Matrix (Fin B.length) (Fin B.length) ℤ}
include h

private theorem cast_pos : (0 : ℝ) < σ := mod_cast h.pos

theorem q_pos (i) : 0 < qs.getD i 1 := by
  obtain hi | hi := lt_or_ge i qs.length
  · have ratio_pos : 0 < maxGramSchmidtNorm (fam B) / σ :=
      div_pos (Euclid.maxGramSchmidtNorm_pos h.indep (by have := h.le; omega)) h.cast_pos
    refine Nat.pos_of_ne_zero fun zero => (ratio_pos.trans_le (h.top i hi)).ne ?_
    rw [zero, Nat.cast_zero, zero_div]
  · simp [hi]

private theorem posDef_rowsGram (det : IsUnit U.det) : (rowsGram (gramL B) U).PosDef :=
  QL.posDef_rowsGram h.indep.posDef det.ne_zero

private theorem reached_zero : Reached B σ qs 0 1 := by
  have norms : len (rowsGram (gramL B) 1) = fun j => ‖gramSchmidt ℝ (fam B) j‖ := funext fun j => by
    rw [rowsGram_one, len, GINX16.norms, h.indep.isGram.gsSq_eq, Real.sqrt_sq (norm_nonneg _)]
  have prod_eq (l : List ℕ) : l.prod = ∏ j ∈ range l.length, l.getD j 1 := by
    induction l <;> simp_all [prod_range_succ', mul_comm]
  refine ⟨by simp, by simp, fun j _ => norms ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm .., .inr (norms ▸ ?_)⟩
  have quotient : ∏ j ∈ Ico 0 qs.length, (qs.getD j 1 : ℝ) / (B.length - j : ℕ) =
      qs.prod / B.length.descFactorial qs.length := by
    rw [prod_div_distrib, ← range_eq_Ico, prod_eq, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod]
  rw [quotient, le_div_iff₀' (mod_cast Nat.descFactorial_pos.2 h.le)]
  simpa [defect] using h.card

private theorem reached_sizeRed (H : Reached B σ qs i U) : Reached B σ qs i (sizeRed (rowsGram (gramL B) U) * U) := by
  have same := (len_sizeRed (h.posDef_rowsGram H.det)).symm
  exact ⟨by simpa [det_sizeRed] using H.det, same ▸ H.done, same ▸ H.top, same ▸ H.defect_le⟩

section
variable (hi : i < qs.length) {j₀ : Fin B.length} (hj₀ : i ≤ j₀) (long : σ < len (rowsGram (gramL B) U) j₀)
include hi

private theorem len_le (H : Reached B σ qs i U) (l : Fin B.length) (hl : i ≤ l) :
    len (rowsGram (gramL B) U) l ≤ qs.getD i 1 * σ / (B.length - i : ℕ) := by
  rw [mul_div_right_comm, ← div_le_iff₀ h.cast_pos]
  exact (div_le_div_of_nonneg_right (H.top l hl) h.cast_pos.le).trans (h.top i hi)

include hj₀ long

private theorem isTarget (H : Reached B σ qs i U) :
    IsTarget (len (rowsGram (gramL B) U)) i σ (qs.getD i 1 * σ / (B.length - i : ℕ))
      (target (len (rowsGram (gramL B) U)) i σ (qs.getD i 1 * σ / (B.length - i : ℕ))) :=
  target_spec (len_pos (h.posDef_rowsGram H.det)) h.cast_pos hj₀ long.le (h.len_le hi H)

private theorem holds (H : Reached B σ qs i U) :
    Holds B.length (targetPower (gsSq (rowsGram (gramL B) U)) i σ (qs.getD i 1 * σ / (B.length - i : ℕ)))
      (target (len (rowsGram (gramL B) U)) i σ (qs.getD i 1 * σ / (B.length - i : ℕ))) := by
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using
    holds_targetPower (Q := qs.getD i 1 * σ / (B.length - i : ℕ)) (gsSq_pos (h.posDef_rowsGram H.det)) h.cast_pos hj₀
      long.le (mod_cast h.len_le hi H)

/-- Lines 5 and 6. -/
private theorem meets_unbal {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}
    (H : Reached B σ qs i U) {ℓ : ℝ}
    (hℓ : IsTarget (len (rowsGram (gramL B) U)) i σ (qs.getD i 1 * σ / (B.length - i : ℕ)) ℓ) :
    (unbal (rowsGram (gramL B) U) ℓ i).Meets ans ok 0 (B.length + 1) fun V => Reached B σ qs (i + 1) (V * U) := by
  have hσ := h.cast_pos
  obtain ⟨⟨⟨ge, fits⟩, -⟩, ⟨l, hl, le⟩, eq_or_tight⟩ := hℓ
  have defect_le := H.defect_le.resolve_left fun le_one => long.not_ge ((defect_eq_one hσ).1 le_one j₀ hj₀)
  lift i to Fin B.length using hi.trans_le h.le
  have rank_pos : (0 : ℝ) < (B.length - i : ℕ) := mod_cast Nat.sub_pos_of_lt i.2
  refine (GINX16.meets_unbal (h.posDef_rowsGram H.det) (hσ.trans_le ge) i).imp ?_
  rintro V ⟨det, -, before, up, after, low, defect_mem⟩
  rw [← rowsGram_mul] at before up after low defect_mem
  refine { det := det_mul _ U ▸ det.mul H.det, done := ?done, top := ?top, defect_le := ?defect_le }
  case top => exact fun j hj => (after j hj).trans (le.trans (H.top l hl))
  case done =>
    intro j hj
    obtain eq | lt := (Nat.le_of_lt_succ hj).eq_or_lt
    · obtain rfl : j = i := Fin.ext eq
      calc _ ≤ (B.length - j) * ℓ * defect (len (rowsGram (gramL B) U)) j ℓ := up
        _ = ℓ * defect (len (rowsGram (gramL B) U)) j ℓ * (B.length - j : ℕ) := by
          rw [Nat.cast_sub j.2.le]
          ring
        _ ≤ qs.getD j 1 * σ := (le_div_iff₀ rank_pos).1 fits
    · exact (before j lt).trans_le (H.done j lt)
  case defect_le =>
    obtain eq | tight := eq_or_tight
    · exact .inl ((defect_eq_one hσ).2 fun j hj => (after j hj).trans_eq eq)
    have first_long : σ ≤ len (rowsGram (gramL B) (V * U)) i := ge.trans (low ⟨l, hl, le⟩)
    have first_pos : 0 < len (rowsGram (gramL B) (V * U)) i := hσ.trans_le first_long
    have q_pos : (0 : ℝ) < qs.getD i 1 := mod_cast h.q_pos i
    refine .inr (le_of_mul_le_mul_left ?_ (div_pos first_pos hσ))
    calc _ = defect (len (rowsGram (gramL B) (V * U))) i σ := by
          rw [defect_eq, max_eq_right ((one_le_div hσ).2 first_long)]
      _ ≤ len (rowsGram (gramL B) (V * U)) i / (ℓ * defect (len (rowsGram (gramL B) U)) i ℓ) *
          defect (len (rowsGram (gramL B) U)) i σ := (defect_mem ⟨l, hl, le⟩ σ hσ ge).2
      _ ≤ len (rowsGram (gramL B) (V * U)) i / (qs.getD i 1 * σ / (B.length - i : ℕ)) *
          ∏ j ∈ Ico i.1 qs.length, (qs.getD j 1 : ℝ) / (B.length - j : ℕ) := by rw [tight]; gcongr
      _ = _ := by
          rw [prod_eq_prod_Ico_succ_bot hi]
          field_simp

end

omit h in
/-- The test of line 3 fails. -/
private theorem exists_long (hσ : 0 < σ) {G : Matrix (Fin r) (Fin r) ℚ}
    (fails : ¬∀ j : Fin r, i ≤ j.1 → gsSq G j ≤ σ ^ 2) : ∃ j : Fin r, i ≤ j.1 ∧ σ < len G j := by
  push Not at fails
  obtain ⟨j, hj, long⟩ := fails
  exact ⟨j, hj, (Real.lt_sqrt (mod_cast hσ.le)).2 (mod_cast long)⟩

/-- The return in line 3: the invariant holds at the end. -/
private theorem reached_of_short (H : Reached B σ qs i U)
    (short : ∀ j : Fin B.length, i ≤ j.1 → gsSq (rowsGram (gramL B) U) j ≤ σ ^ 2) (hi : i ≤ qs.length) :
    Reached B σ qs qs.length U := by
  have hσ := h.cast_pos
  have len_le (j : Fin B.length) (hj : i ≤ j) : len (rowsGram (gramL B) U) j ≤ σ :=
    (Real.sqrt_le_left hσ.le).2 (mod_cast short j hj)
  refine
    { det := H.det
      done j _ := ?_
      top j hj := H.top j (hi.trans hj)
      defect_le := .inl ((defect_eq_one hσ).2 fun j hj => len_le j (hi.trans hj)) }
  obtain lt | ge := lt_or_ge j.1 i
  · exact H.done j lt
  · exact (len_le j ge).trans (le_mul_of_one_le_left hσ.le (mod_cast h.q_pos j))

variable {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}

private theorem meets_round (H : Reached B σ qs i U) (hi : i < qs.length) :
    (oneRound (gramL B) σ (qs.getD i 1) i U).Meets ans ok 0 (B.length * (B.length + 2) + 1 + (B.length + 1))
      (Sum.elim (Reached B σ qs (i + 1)) (Reached B σ qs qs.length)) := by
  refine .step_bind (.step_bind (.step_bind ?_))
  split
  · exact .pure (h.reached_of_short H (of_decide_eq_true ‹_›) hi.le)
  rename_i fails
  obtain ⟨j, hj, long⟩ := exists_long h.pos (mt decide_eq_true fails)
  have same := (len_sizeRed (h.posDef_rowsGram H.det)).symm
  refine .map (.step_bind (.bind (c := 0) (c' := 0) meets_sizeRedText fun _ reduced => reduced ▸ .step_bind (.step_bind
    (.bind (c := 0) (c' := 0) (e' := 0) (h.meets_unbal hi hj (same ▸ long) (h.reached_sizeRed H) ?_) fun _ => .step))))
    fun _ => id
  rw [← same, (h.holds hi hj long H).root_eq]
  exact h.isTarget hi hj long H

omit h in
private theorem isStructural_combine (h : Fits B σ qs) (H : Reached B σ qs qs.length U) :
    IsStructural B σ qs (combine B U) := by
  obtain ⟨det, done, -, defect_le⟩ := H
  have q_pos (i) : (0 : ℝ) < qs.getD i 1 := mod_cast h.q_pos i
  have norm_le (j : Fin B.length) : ‖gramSchmidt ℝ (comb U (fam B)) j‖ ≤ qs.getD j 1 * σ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← (h.indep.isGram.comb det.ne_zero).gsSq_eq]
    obtain hj | hj := lt_or_ge j.1 qs.length
    · exact done j hj
    · simpa [hj] using! (defect_eq_one h.cast_pos).1 (by simpa using defect_le) j hj
  have divided : fam (divide qs (combine B U)) =
      (fun j : Fin B.length => (qs.getD j 1 : ℝ)⁻¹ • U.comb (fam B) j) ∘ Fin.cast (by simp [divide]) :=
    funext fun j => (fam_divide ..).trans (congrArg _ (congrFun (fam_combine U) _))
  obtain ⟨indep, latL_eq⟩ := h.indep.combine det
  have pos (q) (hq : q ∈ qs) : 0 < q := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    simpa [hi] using h.q_pos i
  obtain ⟨over, quotient⟩ := latL_eq ▸ over_divide indep (h.le.trans_eq (length_combine _).symm) pos
  refine ⟨indep, latL_eq, length_combine _, ?_, ?_, over, quotient⟩
  · rw [Indep, divided]
    exact ((h.indep.isBasis.comb det).indep.units_smul fun j => .mk0 _ (inv_ne_zero (q_pos j).ne')).comp _
      (Fin.cast_injective _)
  · rw [divided, maxGramSchmidtNorm_comp_cast]
    refine maxGramSchmidtNorm_le h.cast_pos.le fun j => ?_
    rw [Euclid.gramSchmidtVector_rescale fun l : Fin _ => inv_ne_zero (q_pos l).ne', norm_smul,
      Real.norm_of_nonneg (inv_pos.2 (q_pos j)).le]
    exact (inv_mul_le_iff₀ (q_pos j)).2 (norm_le j)

/-- [GINX16] Theorem 4.4, under the second condition; the running time is `feas_structuralText`. -/
theorem meets_structuralText : (structuralText B σ qs).Meets ans ok 0 (qs.length * (B.length + 2) ^ 2 + 1)
    fun Y => ∃ C, IsStructural B σ qs C ∧ divide qs C = Y := by
  have round u i v U (e : List.range qs.length = u ++ i :: v) (H : Reached B σ qs u.length U) :
      (oneRound (gramL B) σ (qs.getD i 1) i U).Meets ans ok 0 (B.length * (B.length + 2) + 1 + (B.length + 1))
        (Sum.elim (Reached B σ qs (u ++ [i]).length) (Reached B σ qs qs.length)) := by
    obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
    simpa only [List.length_append, List.length_singleton] using h.meets_round H lt
  refine .le (.step_bind (.bind (c' := 0) (e' := 0) (.forEachUntil
    (fun u => Reached B σ qs u.length) h.reached_zero round)
    fun U H => .step ⟨_, h.isStructural_combine ?_, rfl⟩)) (by simp)
    (by simpa using Nat.mul_le_mul_left _ (by nlinarith))
  cases U <;> simpa using H

end Fits

/-! ## The running time -/

/-- The basis vectors are short after size reduction. -/
private theorem Reached.quad_sizeRed_le (h : Fits B σ qs) {i U} (H : Reached B σ qs i U) (hi : i < qs.length) (a) :
    quad (gramL B) (RatLat.toQ ((sizeRed (rowsGram (gramL B) U) * U) a)) ≤ B.length * (qs.sum * σ) ^ 2 := by
  have hσ := h.cast_pos
  have reached := h.reached_sizeRed H
  have posDef := h.posDef_rowsGram reached.det
  have reduced : IsSizeReduced (rowsGram (gramL B) (sizeRed (rowsGram (gramL B) U) * U)) := by
    rw [rowsGram_mul]
    exact isSizeReduced_sizeRed (gsSq_ne_zero (h.posDef_rowsGram H.det))
  generalize sizeRed (rowsGram (gramL B) U) * U = W at *
  have le_sum {l} (hl : l < qs.length) : (qs.getD l 1 : ℝ) * σ ≤ qs.sum * σ := by
    gcongr
    exact List.le_sum_of_mem (by simp [hl])
  have len_le (j) : len (rowsGram (gramL B) W) j ≤ qs.sum * σ := by
    obtain hj | hj := lt_or_ge j.1 i
    · exact (reached.done j hj).trans (le_sum (hj.trans hi))
    have one_le : (1 : ℝ) ≤ (B.length - i : ℕ) := mod_cast Nat.sub_pos_of_lt (hi.trans_le h.le)
    calc len (rowsGram (gramL B) W) j ≤ maxGramSchmidtNorm (fam B) := reached.top j hj
      _ ≤ qs.getD i 1 / (B.length - i : ℕ) * σ := (div_le_iff₀ hσ).1 (h.top i hi)
      _ ≤ qs.getD i 1 * σ := by grw [div_le_self (Nat.cast_nonneg _) one_le]
      _ ≤ qs.sum * σ := le_sum hi
  have gsSq_le (j) : gsSq (rowsGram (gramL B) W) j ≤ (qs.sum * σ) ^ 2 := by
    have sq_le := pow_le_pow_left₀ (len_pos posDef j).le (len_le j) 2
    rw [len_sq posDef] at sq_le
    generalize qs.sum = m at sq_le ⊢
    exact_mod_cast sq_le
  exact (rowsGram_apply_self ..).ge.trans (reduced.diag_le_mul posDef gsSq_le a)

variable {Γ : Ctx} {n r s : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {σ : Γ.ι → ℚ} {qs : Γ.ι → List ℕ} {x Q : Γ.ι → ℝ}
  {y : ∀ i, Fin (r i) → ℚ}

/-- The condition of line 4 at `√t`, on squares. -/
private theorem sqrt_mul_defect_le {r s : ℕ} {y : Fin r → ℚ} {t Q : ℚ} (ht : 0 < t) (hQ : (0 : ℝ) ≤ Q) :
    √t * defect (norms y) s √t ≤ Q ↔ t * ∏ l : Fin r with s ≤ l.1, max 1 (y l / t) ≤ Q ^ 2 := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [← Real.sqrt_le_left hQ, Real.sqrt_mul (mod_cast ht.le), Real.sqrt_prod _ fun _ _ => by positivity]
  simp only [Real.sqrt_monotone.map_max, Real.sqrt_one, Real.sqrt_div' _ (Rat.cast_nonneg.2 ht.le), defect, norms]

/-- Line 4 is carried out on rational numbers. -/
private theorem poly_targetPower {Q : Γ.ι → ℚ} {j : ∀ i, Fin (r i)} (hy : Poly Γ y) (hs : Poly Γ s) (hσ : Poly Γ σ)
    (hQ : Poly Γ Q) (pos : ∀ i l, 0 < y i l) (σ_pos : ∀ i, (0 : ℝ) < σ i) (le : ∀ i, s i ≤ j i)
    (big : ∀ i, σ i ≤ norms (y i) (j i)) (top : ∀ i (l : Fin (r i)), s i ≤ l → norms (y i) l ≤ Q i) :
    Poly Γ fun i => targetPower (y i) (s i) (σ i) (Q i) := by
  have places := hy.enum_of_fun
  have spec i := target_spec (fun l => norms_pos (pos i l)) (σ_pos i) (le i) (big i) (top i)
  have nonneg i : (0 : ℝ) ≤ Q i := (norms_nonneg ..).trans (top i _ (le i))
  have test : Poly Γ fun i => target (norms (y i)) (s i) (σ i) (Q i) = σ i := by
    refine .congr_iff (by poly : Poly Γ fun i => σ i ^ 2 * ∏ l with s i ≤ l.1, max 1 (y i l / σ i ^ 2) ≤ Q i ^ 2)
      fun i => ?_
    rw [← sqrt_mul_defect_le (mod_cast pow_pos (σ_pos i) 2) (nonneg i), Rat.cast_pow, Real.sqrt_sq (σ_pos i).le,
      ← LE.le.ge_iff_eq' (spec i).isLeast.1.1, (spec i).le_iff (fun l => norms_pos (pos i l)) (σ_pos i) (le i) (big i),
      and_iff_right le_rfl]
  have long : Poly Γ fun i =>
      ({l | s i ≤ l.1 ∧ target (norms (y i)) (s i) (σ i) (Q i) ≤ norms (y i) l} : Finset (Fin (r i))) := by
    refine .congr (by poly : Poly Γ fun i => ({l | s i ≤ l.1 ∧ σ i ^ 2 ≤ y i l ∧
      y i l * ∏ l' with s i ≤ l'.1, max 1 (y i l' / y i l) ≤ Q i ^ 2} : Finset (Fin (r i)))) fun i =>
        filter_congr fun l _ => and_congr_right fun hl => ?_
    rw [(spec i).le_iff (fun l => norms_pos (pos i l)) (σ_pos i) hl le_rfl, ← sqrt_mul_defect_le (pos i l) (nonneg i),
      norms, Real.le_sqrt (σ_pos i).le (mod_cast (pos i l).le), ← Rat.cast_pow, Rat.cast_le]
  poly [targetPower]

private theorem poly_line_three (hy : Poly Γ y) (hs : Poly Γ s) (hσ : Poly Γ σ) :
    Poly Γ fun i => decide (∀ j : Fin (r i), s i ≤ j.1 → y i j ≤ σ i ^ 2) := by
  have := hy.enum_of_fun
  poly

/-- The target is read from the pair. -/
private theorem rad_root {p : Γ.ι → ℕ × ℚ} (hp : Poly Γ p) (hr : PolyU Γ r) (holds : ∀ i, Holds (r i) (p i) (x i)) :
    PolyRad Γ fun i => root (p i) := by
  have exponent : PolyU Γ fun i => (p i).1 :=
    .of_le hp.fst (hr.un_max (.const (UnaryNumber.mk 2))) fun i => (holds i).lt.le
  refine .congr (.of_pow (n := fun i => 2 * (p i).1) hp.snd (by poly) (fun i => (holds i).pos.le) fun i => ?_)
    fun i => (holds i).root_eq.symm
  have one_le := (holds i).one_le
  exact ⟨by omega, (holds i).pow_eq⟩

derive_poly divide

variable {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {U : ∀ i, Matrix (Fin (B i).length) (Fin (B i).length) ℤ} (hB : Poly Γ B) (hσ : Poly Γ σ) (hq : Poly Γ qs)
  (h : ∀ i, Fits (B i) (σ i) (qs i))
include hB hσ hq h

section
variable (hs : Poly Γ s) (hU : Poly Γ U) (lt : ∀ i, s i < (qs i).length)
include hs hU lt

omit hU in
private theorem poly_line_four (hy : Poly Γ fun i => gsSq (rowsGram (gramL (B i)) (U i)))
    (H : ∀ i, Reached (B i) (σ i) (qs i) (s i) (U i))
    (long : ∀ i, ∃ j : Fin (B i).length, s i ≤ j.1 ∧ σ i < len (rowsGram (gramL (B i)) (U i)) j) :
    Poly Γ fun i => targetPower (gsSq (rowsGram (gramL (B i)) (U i))) (s i) (σ i)
      ((qs i).getD (s i) 1 * σ i / ((B i).length - s i : ℕ)) := by
  choose j hj long using long
  have posDef i := (h i).posDef_rowsGram (H i).det
  exact poly_targetPower hy hs hσ (by poly) (fun i => gsSq_pos (posDef i)) (fun i => (h i).cast_pos) hj
    (fun i => (long i).le) fun i => mod_cast (h i).len_le (lt i) (H i)

variable (hG : Poly Γ fun i => gramL (B i))
include hG

private theorem feas_call (hC : Poly Γ fun i => rowsGram (gramL (B i)) (U i))
    (hy : Poly Γ fun i => gsSq (rowsGram (gramL (B i)) (U i))) (H : ∀ i, Reached (B i) (σ i) (qs i) (s i) (U i))
    (long : ∀ i, ∃ j : Fin (B i).length, s i ≤ j.1 ∧ σ i < len (rowsGram (gramL (B i)) (U i)) j) :
    Feas Γ ans fun i => call (gramL (B i)) (rowsGram (gramL (B i)) (U i)) (gsSq (rowsGram (gramL (B i)) (U i))) (σ i)
      ((qs i).getD (s i) 1) (s i) (U i) := by
  have posDef i := (h i).posDef_rowsGram (H i).det
  have reduced i := (h i).posDef_rowsGram ((h i).reached_sizeRed (H i)).det
  have holds i := have ⟨_, hj, long⟩ := long i; (h i).holds (lt i) hj long (H i)
  have pos i := (holds i).root_eq ▸ (holds i).pos
  unfold call
  keep pair := poly_line_four hB hσ hq h hs lt hy H long
  have rad := rad_root pair hB.un_length holds
  poly
  rintro ⟨⟨⟨_, _, sized⟩, _, out⟩, _, gram⟩
  obtain rfl := sure_sizeRedText _ sized
  obtain rfl := out_step.1 out
  obtain rfl := out_step.1 gram
  exact reduced _

private theorem feas_round (H : ∀ i, Reached (B i) (σ i) (qs i) (s i) (U i)) :
    Feas Γ ans fun i => oneRound (gramL (B i)) (σ i) ((qs i).getD (s i) 1) (s i) (U i) := by
  have posDef i := (h i).posDef_rowsGram (H i).det
  unfold oneRound
  keep hC : Poly Γ fun i => rowsGram (gramL (B i)) (U i) := by poly
  keep hy : Poly Γ fun i => gsSq (rowsGram (gramL (B i)) (U i)) := by poly
  refine (Feas.step _ (poly_line_three hy hs hσ)).bind (.ite Poly.var.eq_true (by poly) (.bind ?_ (by poly)))
  enter done hdone tested, fails
  exact feas_call hB hσ hq h hs hU lt hG hC hy H fun i =>
    Fits.exists_long (h i).pos fun short => fails i ((out_step.1 (tested i)).trans (decide_eq_true short))

end

/-- A basis that a round returns is small, since Algorithm 2 is called on a size-reduced basis. -/
private theorem small_round : Small Γ _ fun i V => ∃ t < (qs i).length, ∃ U, Reached (B i) (σ i) (qs i) t U ∧
    (oneRound (gramL (B i)) (σ i) ((qs i).getD t 1) t U).Out (ans i) (.inl V) := by
  have posDef i := (h i).indep.posDef
  have rows := Small.shortInt (.length hB) (.inv_of_poly (poly_gramL hB)) posDef
    (r := fun i => (B i).length * ((qs i).sum * σ i) ^ 2) (by poly)
  let Called i (p : ℕ × Matrix (Fin (B i).length) (Fin (B i).length) ℤ) := p.1 < (qs i).length ∧
    (∃ j : Fin (B i).length, p.1 ≤ j.1 ∧ σ i < len (rowsGram (gramL (B i)) p.2) j) ∧
    ∃ U, Reached (B i) (σ i) (qs i) p.1 U ∧ p.2 = sizeRed (rowsGram (gramL (B i)) U) * U
  have inputs : Small Γ _ Called := ((Small.nat_le hq.list_length).prod (Small.pi (by poly) rows)).mono
    fun i p ⟨lt, _, U, H, eq⟩ => ⟨lt.le, eq ▸ H.quad_sizeRed_le (h i) lt⟩
  have reached (p : (Γ.ext _ Called).ι) : Reached (B p.1) (σ p.1) (qs p.1) p.2.1.1 p.2.1.2 :=
    have ⟨_, H, eq⟩ := p.2.2.2.2; eq ▸ (h _).reached_sizeRed H
  have holds (p : (Γ.ext _ Called).ι) := have ⟨lt, ⟨_, hj, long⟩, _⟩ := p.2.2; (h _).holds lt hj long (reached p)
  have gram (p : (Γ.ext _ Called).ι) := (h _).posDef_rowsGram (reached p).det
  have pair := poly_line_four hB.weaken hσ.weaken hq.weaken (fun p => h p.1) Poly.var.fst (·.2.2.1) (by poly) reached
    (·.2.2.2.1)
  have call := feas_unbal (Γ := Γ.ext _ Called) (pace := .free) (ans := fun p => ans p.1) (by poly)
    (rad_root pair hB.weaken.un_length holds) Poly.var.fst gram fun p => (holds p).root_eq ▸ (holds p).pos
  refine (inputs.bind (call.small.image (f := fun (p : (Γ.ext _ Called).ι) V => V * p.2.1.2) (by poly))).mono ?_
  rintro i V ⟨t, lt, U, H, out⟩
  replace out := out_step_bind.1 (out_step_bind.1 (out_step_bind.1 out))
  split at out
  · cases out
  rename_i fails
  obtain ⟨_, out, ⟨⟩⟩ := out
  obtain ⟨_, sized, out⟩ := out_step_bind.1 out
  obtain rfl := sure_sizeRedText _ sized
  obtain ⟨W, called, e⟩ := out_step_bind.1 (out_step_bind.1 out)
  have long := Fits.exists_long (h i).pos (mt decide_eq_true fails)
  rw [← gsSq_sizeRed ((h i).posDef_rowsGram H.det)] at called
  rw [← len_sizeRed ((h i).posDef_rowsGram H.det)] at long
  exact ⟨(t, _), ⟨lt, long, U, H, rfl⟩, W, called, out_step.1 e⟩

/-- [GINX16] Theorem 4.4, the running time: polynomial in the sizes of `B`, `σ` and the `q_i`. -/
@[poly] theorem feas_structuralText (hn : PolyU Γ n) : Feas Γ ans fun i => structuralText (B i) (σ i) (qs i) := by
  unfold structuralText
  keep hG := poly_gramL hB
  have start := Poly.matrix_one (R := fun _ => ℤ) (.const 1) hG.enum_of_matrix
  have rounds : Feas Γ ans fun i => forEachUntil (.range (qs i).length) 1 fun t =>
      oneRound (gramL (B i)) (σ i) ((qs i).getD t 1) t := by
    refine .forEachUntil (fun i u U => Reached (B i) (σ i) (qs i) u.length U ∧ (U = 1 ∨ ∃ t < (qs i).length, ∃ U',
      Reached (B i) (σ i) (qs i) t U' ∧ (oneRound (gramL (B i)) (σ i) ((qs i).getD t 1) t U').Out (ans i) (.inl U)))
      (fun i => ⟨(h i).reached_zero, .inl rfl⟩) (fun i u t v U U' e H out => ?_)
      ((start.small.or (small_round hB hσ hq h)).mono fun _ _ ⟨_, _, _, H⟩ => H.2) (by poly) start ?_
    · obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
      exact ⟨by simpa using ((h i).meets_round (ok := ⊤) H.1 lt).sure _ out, .inr ⟨_, lt, U, H.1, out⟩⟩
    · refine feas_round hB.weaken hσ.weaken hq.weaken (fun _ => h _) Poly.var.fst Poly.var.snd ?_ hG.weaken ?_
      · exact fun ⟨_, _, _, _, e, _⟩ => (List.range_eq_append_cons e).2
      · rintro ⟨_, _, _, _, e, H, -⟩
        rwa [← (List.range_eq_append_cons e).1] at H
  poly

end QL.GINX16
