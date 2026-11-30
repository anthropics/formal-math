/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Lattice.Power
import QL.Cited.LS19.Main.PowerPoly

/-! # The graded order `B = ⨁ I ^ i` (LS19, Propositions 14.2, 14.3 and Algorithm 14.5 (iii))

For an invertible lattice `L = L_(I,w)` and a short vector `ν` of `L ^ r`, the ring `Λ / (ν X ^ r - 1)` is a CM-order
with the grading `⨁ I ^ i X ^ i` by `ℤ / r`. If `A` is connected, its roots of unity are homogeneous. -/

public section

namespace QL.LS

open Module Polynomial
open scoped ComplexConjugate ComplexOrder

variable {K B : Type} [CommRing K] [StarRing K] [Algebra ℚ K]
  [CommRing B] [StarRing B] [Algebra ℚ B] [Algebra K B] {r : ℕ}

/-- `B = K[X] / (ν X ^ r - 1)` with `X̄ = 1 / (w X)`; `m` is the basis of the powers of `X`. -/
structure Monomials (w ν : K) (X : B) (m : Basis (Fin r) K B) : Prop where
  apply : ∀ i, m i = X ^ (i : ℕ)
  top : ν • X ^ r = 1
  weight : w • X * star X = 1
  star_smul : ∀ (x : K) (β : B), star (x • β) = star x • star β
  tower : IsScalarTower ℚ K B
  isUnit_top : IsUnit ν
  pos : TotallyPositive w
  period_pos : 0 < r

namespace Monomials

variable {w ν : K} {X : B} {m : Basis (Fin r) K B} (h : Monomials w ν X m)
include h

theorem sum_repr (β : B) : ∑ i, m.repr β i • X ^ (i : ℕ) = β := by
  simpa only [h.apply] using m.sum_repr β

/-- The rule `(x X ^ i) (y X ^ j) = (x y / ν) X ^ (i + j - r)` of Algorithm 14.5 (iii). -/
theorem pow_add_period (j : ℕ) : X ^ (j + r) = Ring.inverse ν • X ^ j := by
  rw [← mul_one (X ^ j), ← h.top, mul_smul_comm, smul_smul, Ring.inverse_mul_cancel _ h.isUnit_top, one_smul, pow_add]

theorem pow_eq_mod (k : ℕ) : X ^ k = Ring.inverse ν ^ (k / r) • m ⟨k % r, Nat.mod_lt _ h.period_pos⟩ := by
  have period : X ^ r = Ring.inverse ν • (1 : B) := by simpa using h.pow_add_period 0
  rw [h.apply, ← congrArg (X ^ ·) (Nat.div_add_mod k r), pow_add, pow_mul, period, smul_pow, one_pow, smul_one_mul]

theorem repr_pow_of_ne {k : ℕ} {j : Fin r} (ne : k % r ≠ j) : m.repr (X ^ k) j = 0 := by
  rw [h.pow_eq_mod, map_smul, m.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
  exact fun e => ne (e ▸ rfl)

private theorem trace_pow {k : ℕ} (ne : ¬r ∣ k) : Algebra.trace K B (X ^ k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace m]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, h.apply, ← pow_add]
  refine h.repr_pow_of_ne fun e => ne ?_
  have congruent : k + j ≡ 0 + j [MOD r] := by rw [Nat.ModEq, e, zero_add, Nat.mod_eq_of_lt j.2]
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' _ congruent)

variable [CMOrder K]

theorem star_eq : star X = (Ring.inverse w * ν) • X ^ (r - 1) := by
  have top : ν • (X ^ (r - 1) * X) = 1 := by rw [← pow_succ, Nat.sub_add_cancel h.period_pos, h.top]
  calc star X = (Ring.inverse w * w * ν) • (X ^ (r - 1) * X) * star X := by
        rw [Ring.inverse_mul_cancel _ h.pos.isUnit, one_mul, top, one_mul]
    _ = (Ring.inverse w * ν) • X ^ (r - 1) * (w • X * star X) := by
        simp only [Algebra.smul_def, map_mul]
        ring
    _ = _ := by rw [h.weight, mul_one]

private theorem trace_pow_mul_star (i j : Fin r) :
    Algebra.trace K B (X ^ (i : ℕ) * star X ^ (j : ℕ)) = if i = j then r * Ring.inverse (w ^ (i : ℕ)) else 0 := by
  split_ifs with e
  · have norm : X * star X = algebraMap K B (Ring.inverse w) := by
      rw [Algebra.algebraMap_eq_smul_one, ← h.weight, smul_mul_assoc, smul_smul,
        Ring.inverse_mul_cancel _ h.pos.isUnit, one_smul]
    rw [← e, ← mul_pow, norm, ← map_pow, Algebra.trace_algebraMap_of_basis m, Ring.inverse_pow, Fintype.card_fin,
      nsmul_eq_mul]
  · rw [h.star_eq, smul_pow, mul_smul_comm, map_smul, ← pow_mul, ← pow_add, h.trace_pow fun dvd => e ?_, smul_zero]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.period_pos.ne'
    have congruent : i + s * j ≡ j + s * j [MOD s + 1] :=
      (Nat.modEq_zero_iff_dvd.2 dvd).trans (Nat.modEq_zero_iff_dvd.2 ⟨j, by ring⟩).symm
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ congruent) i.2 j.2)

/-- The number `β_i β̄_i / w ^ i`. -/
noncomputable abbrev part (_ : Monomials w ν X m) (β : B) (i : Fin r) : K :=
  m.repr β i * star (m.repr β i) * Ring.inverse (w ^ (i : ℕ))

/-- Proof of LS19, Proposition 14.3 (ii): `Tr(β β̄) = r ∑ β_i β̄_i / w ^ i`. -/
private theorem trace_mul_star (β : B) : Algebra.trace K B (β * star β) = r * ∑ i, h.part β i := by
  have expand : β * star β = ∑ i, ∑ j, (m.repr β i * star (m.repr β j)) • (X ^ (i : ℕ) * star X ^ (j : ℕ)) := by
    conv_lhs => rw [← h.sum_repr β]
    simp only [star_sum, h.star_smul, star_pow, Finset.sum_mul_sum, smul_mul_smul_comm]
  simp only [expand, map_sum, map_smul, h.trace_pow_mul_star, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum, mul_left_comm _ (r : K)]

private theorem part_nonneg (β : B) (i : Fin r) (ψ : K →+* ℂ) : 0 ≤ ψ (h.part β i) :=
  map_mul ψ .. ▸ mul_nonneg (map_mul_star_nonneg ψ _) (totallyPositive_iff.1 (h.pos.pow i).inverse ψ).le

private theorem eq_zero_of_parts {β : B} {s : Finset (Fin r)} (zero : ∑ i ∈ s, h.part β i = 0) {i} (hi : i ∈ s) :
    m.repr β i = 0 := by
  have traces := congrArg (Algebra.trace ℚ K) zero
  rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg fun j _ => trace_nonneg_of_map (h.part_nonneg β j)] at traces
  exact by_contra fun ne => (trace_mul_star_mul_pos (h.pos.pow i).inverse ne).ne' (traces i hi)

/-- A nilpotent element `β` has `Tr(β β̄) = 0`. -/
theorem isReduced : IsReduced B := by
  refine ⟨fun β nilpotent => m.ext_elem fun i => ?_⟩
  have zero : Algebra.trace K B (β * star β) = 0 :=
    (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all ..).isNilpotent_mul_right nilpotent)).eq_zero
  rw [h.trace_mul_star, (isUnit_natCast h.period_pos).mul_right_eq_zero] at zero
  simpa using h.eq_zero_of_parts zero (Finset.mem_univ i)

/-- LS19, Propositions 14.2 and 14.3 (iv): if `A` is connected, every root of unity of `B` is homogeneous. The numbers
`ζ_i ζ̄_i / w ^ i` have the sum `1`, so that they are idempotents of `A`. -/
theorem exists_eq_smul_pow (conn : Connected K) {ζ : B} (integral : ∀ i, h.part ζ i ∈ order K)
    (unit : ζ * star ζ = 1) : ∃ i : Fin r, ζ = m.repr ζ i • X ^ (i : ℕ) := by
  have := conn.1
  have sum : ∑ i, h.part ζ i = 1 := (isUnit_natCast h.period_pos).mul_left_cancel (by
    rw [← h.trace_mul_star, unit, ← map_one (algebraMap K B), Algebra.trace_algebraMap_of_basis m]
    simp)
  obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  have one : h.part ζ i = 1 := (conn.2 _ (integral i) (mul_self_of_map_le_one (a := ⟨_, integral i⟩)
    (h.part_nonneg ζ i) fun ψ => by
      rw [← map_one ψ, ← sum, map_sum]
      exact Finset.single_le_sum (fun j _ => h.part_nonneg ζ j ψ) (Finset.mem_univ i))).resolve_left ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), one, add_eq_left] at sum
  refine ⟨i, (h.sum_repr ζ).symm.trans (Finset.sum_eq_single i (fun j _ other => ?_) (by simp))⟩
  rw [h.eq_zero_of_parts sum (Finset.mem_erase.2 ⟨other, Finset.mem_univ j⟩), zero_smul]

/-- The number `ψ(X)` has the absolute value `ψ(w) ^ (-1/2)`, so that `ψ(X̄) = 1 / (ψ(w) ψ(X))` is its conjugate. -/
theorem map_star (short : ν * star ν = w ^ r) (ψ : B →+* ℂ) (β : B) : ψ (star β) = conj (ψ β) := by
  let φ := ψ.comp (algebraMap K B)
  have map_smul (x : K) (γ : B) : ψ (x • γ) = φ x * ψ γ := by rw [Algebra.smul_def, map_mul]; rfl
  obtain ⟨t, t_pos, ht⟩ := h.pos φ
  have top : φ ν * ψ X ^ r = 1 := by rw [← map_pow, ← map_smul, h.top, map_one]
  have norm_top : ‖φ ν‖ ^ 2 = t ^ r := by
    have := map_mul_star φ ν
    rw [short, map_pow, ht] at this
    exact_mod_cast this.symm
  have norm_pow : (t * ‖ψ X‖ ^ 2) ^ r = 1 := by
    rw [mul_pow, ← norm_top, ← pow_mul, mul_comm 2, pow_mul, ← mul_pow, ← norm_pow, ← norm_mul, top, norm_one, one_pow]
  have norm_gen : (t : ℂ) * ψ X * conj (ψ X) = 1 := by
    rw [mul_assoc, Complex.mul_conj']
    exact_mod_cast (pow_eq_one_iff_of_nonneg (by positivity) h.period_pos.ne').1 norm_pow
  have weight : (t : ℂ) * ψ X * ψ (star X) = 1 := by rw [← ht, ← map_smul, ← map_mul, h.weight, map_one]
  have gen : ψ (star X) = conj (ψ X) := by linear_combination ψ (star X) * norm_gen.symm + conj (ψ X) * weight
  rw [← h.sum_repr β]
  simp only [star_sum, h.star_smul, star_pow, map_sum, map_smul, map_mul, map_pow, gen, map_star_eq]

end Monomials

variable [CMOrder K]

/-! ## The order that the routine describes -/

namespace Graded.Is

variable {G : Graded K r} {L : IdealLattice K} {ν : K} (h : G.Is L ν)
include h

theorem linearIndependent : LinearIndependent K G.monomial := Fintype.linearIndependent_iff.2 fun c zero i => by
  have coeff_zero : G.coeff 0 = 0 := by simpa using h.coeff_sum 0
  rw [← h.coeff_sum c, zero, coeff_zero, Pi.zero_apply]

theorem top_le_span : ⊤ ≤ Submodule.span K (Set.range G.monomial) := fun β _ =>
  h.sum_coeff β ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The monomials as a basis. -/
@[expose] noncomputable def basis : Basis (Fin r) K G.carrier := .mk h.linearIndependent h.top_le_span

theorem basis_apply (i) : h.basis i = G.monomial i := Basis.mk_apply ..

theorem repr_basis (β) (i) : h.basis.repr β i = G.coeff β i := by
  conv_lhs => rw [← h.sum_coeff β]
  simp only [← h.basis_apply, Basis.repr_sum_self]

private theorem monomial_eq_pow (two : 2 ≤ r) (i : ℕ) (lt : i < r) : G.monomial ⟨i, lt⟩ = G.monomial ⟨1, two⟩ ^ i := by
  induction i with
  | zero =>
    have neutral (β) : G.monomial ⟨0, lt⟩ * β = β := by
      rw [← h.sum_coeff β, Finset.mul_sum]
      simp [h.mul]
    simpa using neutral 1
  | succ i ih => rw [pow_succ, ← ih (by omega), h.mul, dite_eq_left lt]

/-- The monomials are the powers of the one of degree one. -/
theorem monomials (two : 2 ≤ r) (hL : L.Invertible) (short : (L ^ r).Short ν) :
    Monomials L.weight ν (G.monomial ⟨1, two⟩) h.basis where
  apply i := (h.basis_apply i).trans (h.monomial_eq_pow two i i.2)
  top := by
    have last : r - 1 + 1 = r := by omega
    have wrap := h.mul ⟨r - 1, by omega⟩ ⟨1, two⟩
    rw [dite_eq_right last.not_lt, h.monomial_eq_pow two, h.monomial_eq_pow two (_ - r), ← pow_succ] at wrap
    simp only [last, Nat.sub_self, pow_zero] at wrap
    rw [wrap, smul_smul, Ring.mul_inverse_cancel _ (short.isUnit (hL.pow r)), one_smul]
  weight := by simpa using h.mul_star ⟨1, two⟩
  star_smul := h.star_smul
  tower := .of_algebraMap_eq' (RingHom.ext_rat ..)
  isUnit_top := short.isUnit (hL.pow r)
  pos := hL.pos
  period_pos := by omega

end Graded.Is

/-! ## The construction -/

/-- An invertible lattice `L` with a short vector `ν` of `L ^ r`. -/
structure Grading (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (r : ℕ) where
  /-- The lattice `L = L_(I,w)`. -/
  lat : IdealLattice K
  /-- The short vector `ν` of `L ^ r`. -/
  top : K
  invertible : lat.Invertible
  pos : 0 < r
  short : (lat ^ r).Short top

namespace Grading

variable (g : Grading K r)

/-- The algebra `B_ℚ = K[X] / (X ^ r - 1 / ν)`. -/
@[expose] def Ext : Type := AdjoinRoot (X ^ r - C (Ring.inverse g.top))

noncomputable instance : CommRing g.Ext := inferInstanceAs (CommRing (AdjoinRoot _))

noncomputable instance : Algebra K g.Ext := inferInstanceAs (Algebra K (AdjoinRoot _))

noncomputable instance : Algebra ℚ g.Ext := inferInstanceAs (Algebra ℚ (AdjoinRoot _))

instance : IsScalarTower ℚ K g.Ext := inferInstanceAs (IsScalarTower ℚ K (AdjoinRoot _))

/-- The class of `X`. -/
@[expose] noncomputable def gen : g.Ext := AdjoinRoot.root _

theorem exists_basis : ∃ m : Basis (Fin r) K g.Ext, ∀ i, m i = g.gen ^ (i : ℕ) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have := Module.subsingleton K g.Ext
    exact ⟨.ofRepr (.ofSubsingleton ..), fun _ => Subsingleton.elim ..⟩
  let powers := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (Ring.inverse g.top) g.pos.ne')
  exact ⟨powers.basis.reindex (finCongr natDegree_X_pow_sub_C), fun i =>
    (powers.basis.reindex_apply _ i).trans (powers.basis_eq_pow _)⟩

/-- The basis `1, X, …, X ^ (r - 1)` over `K`. -/
@[expose] noncomputable def monomials : Basis (Fin r) K g.Ext := g.exists_basis.choose

private theorem monomials_apply (i : Fin r) : g.monomials i = g.gen ^ (i : ℕ) := g.exists_basis.choose_spec i

theorem top_mul_star : g.top * star g.top = g.lat.weight ^ r :=
  g.short.mul_star.trans (IdealLattice.weight_pow ..)

private theorem isUnit_top : IsUnit g.top := g.short.isUnit (g.invertible.pow r)

private theorem top_smul_gen_pow : g.top • g.gen ^ r = 1 := by
  have root := AdjoinRoot.eval₂_root (X ^ r - C (Ring.inverse g.top))
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at root
  rw [show g.gen ^ r = algebraMap K g.Ext (Ring.inverse g.top) from root, Algebra.smul_def, ← map_mul,
    Ring.mul_inverse_cancel _ g.isUnit_top, map_one]

/-- The element `X̄ = 1 / (w X)`. -/
@[expose] noncomputable def genBar : g.Ext := Ring.inverse (g.lat.weight • g.gen)

private theorem weight_smul_gen_mul_genBar : g.lat.weight • g.gen * g.genBar = 1 := by
  have unit : IsUnit g.gen :=
    (isUnit_pow_iff g.pos.ne').1 (.of_mul_eq_one_right _ ((Algebra.smul_def ..).symm.trans g.top_smul_gen_pow))
  refine Ring.mul_inverse_cancel _ ?_
  rw [Algebra.smul_def]
  exact (g.invertible.pos.isUnit.map _).mul unit

theorem genBar_pow_period : g.genBar ^ r = algebraMap K g.Ext (star (Ring.inverse g.top)) := by
  have inverse : algebraMap K g.Ext (star g.top) * g.genBar ^ r = 1 := by
    have power := congrArg (· ^ r) g.weight_smul_gen_mul_genBar
    simp only [mul_pow, smul_pow, one_pow, ← top_mul_star, mul_comm g.top, mul_smul, top_smul_gen_pow] at power
    rwa [Algebra.algebraMap_eq_smul_one]
  rw [← one_mul (g.genBar ^ _), ← map_one (algebraMap K g.Ext), ← star_one K,
    ← Ring.mul_inverse_cancel _ g.isUnit_top, star_mul, map_mul, mul_assoc, inverse, mul_one]

/-- The ring homomorphism that extends `x ↦ x̄` by `X ↦ X̄`. -/
@[expose] noncomputable def conjHom : g.Ext →+* g.Ext :=
  AdjoinRoot.lift ((algebraMap K g.Ext).comp (starRingEnd K)) g.genBar (by simp [genBar_pow_period, starRingEnd_apply])

private theorem conjHom_algebraMap (x : K) : g.conjHom (algebraMap K g.Ext x) = algebraMap K g.Ext (star x) :=
  AdjoinRoot.lift_of _

private theorem conjHom_gen : g.conjHom g.gen = g.genBar := AdjoinRoot.lift_root _

private theorem conjHom_genBar : g.conjHom g.genBar = g.gen := by
  have image := congrArg g.conjHom g.weight_smul_gen_mul_genBar
  rw [map_mul, Algebra.smul_def, map_mul, conjHom_algebraMap, g.invertible.pos.star_eq, conjHom_gen, map_one] at image
  have inverse := g.weight_smul_gen_mul_genBar
  rw [Algebra.smul_def] at inverse
  linear_combination g.gen * image - g.conjHom g.genBar * inverse

theorem conjHom_involutive : Function.Involutive g.conjHom := fun β => by
  rw [← g.monomials.sum_repr β]
  simp only [monomials_apply, map_sum, Algebra.smul_def, map_mul, map_pow, conjHom_algebraMap, star_star, conjHom_gen,
    conjHom_genBar]

noncomputable instance : StarRing g.Ext where
  star := g.conjHom
  star_involutive := g.conjHom_involutive
  star_mul _ _ := (map_mul ..).trans (mul_comm ..)
  star_add := map_add _

theorem isMonomials : Monomials g.lat.weight g.top g.gen g.monomials where
  apply := g.monomials_apply
  top := g.top_smul_gen_pow
  weight := (congrArg _ g.conjHom_gen).trans g.weight_smul_gen_mul_genBar
  star_smul x β := by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul']
    exact congrArg (· * star β) (g.conjHom_algebraMap x)
  tower := inferInstance
  isUnit_top := g.isUnit_top
  pos := g.invertible.pos
  period_pos := g.pos

/-! ## The order -/

/-- The group `⨁ I ^ i X ^ i`. -/
@[expose] def pieces : AddSubgroup g.Ext where
  carrier := {β | ∀ i : Fin r, g.monomials.repr β i ∈ g.lat.ideal ^ (i : ℕ)}
  zero_mem' := by simp
  add_mem' hβ hγ i := by simpa using add_mem (hβ i) (hγ i)
  neg_mem' hβ i := by simpa using hβ i

/-- Since `I ^ r = ν A` and `ν X ^ r = 1`, we have `I ^ (k + r) X ^ (k + r) = I ^ k X ^ k`. -/
private theorem smul_pow_mem (k : ℕ) {x : K} (hx : x ∈ g.lat.ideal ^ k) : x • g.gen ^ k ∈ g.pieces := by
  induction k using Nat.strong_induction_on generalizing x with | _ k ih
  rcases lt_or_ge k r with lt | ge
  · intro j
    rw [← g.monomials_apply ⟨k, lt⟩, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with e
    · simpa [← e] using hx
    · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ge
    rw [pow_add, ← IdealLattice.ideal_pow r, g.short.ideal_eq_span (g.invertible.pow _), mul_comm,
      Submodule.mem_span_singleton_mul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [g.isMonomials.pow_add_period, smul_smul, mul_right_comm, Ring.mul_inverse_cancel _ g.isUnit_top, one_mul]
    exact ih j (Nat.lt_add_of_pos_right g.pos) hy

/-- The order `B = ⨁ I ^ i` (LS19, Proposition 14.3 (i)). -/
@[expose] def ring : Subring g.Ext where
  toAddSubgroup := g.pieces
  one_mem' := by simpa using g.smul_pow_mem 0 (x := 1) (by simp)
  mul_mem' {β γ} hβ hγ := by
    rw [← g.isMonomials.sum_repr β, ← g.isMonomials.sum_repr γ, Finset.sum_mul_sum]
    refine g.pieces.sum_mem fun i _ => g.pieces.sum_mem fun j _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
    exact g.smul_pow_mem _ (pow_add g.lat.ideal .. ▸ Submodule.mul_mem_mul (hβ i) (hγ j))

/-- The ideal `I ^ i`. -/
@[expose] def piece (i : Fin r) : Submodule (order K) K := g.lat.ideal ^ (i : ℕ)

theorem full_piece (i : Fin r) : Full (g.piece i) := (g.invertible.pow i).full

/-- The HNF basis of `I ^ i`. -/
@[expose] noncomputable def pieceBasis (i : Fin r) : Basis (Fin (rank K)) ℚ K :=
  have := g.full_piece i
  .mk (v := fracBasis (g.piece i)) linearIndependent_rankBasis_dim span_rat_rankBasis.ge

/-- The basis of `B` that consists of the `x X ^ i`, where `x` runs through the HNF basis of `I ^ i`. -/
@[expose] noncomputable def ringBasis : Basis (Fin (r * rank K)) ℚ g.Ext :=
  ((Pi.basis g.pieceBasis).map (g.monomials.equivFun.symm.restrictScalars ℚ)).reindex
    ((Equiv.sigmaEquivProd ..).trans finProdFinEquiv)

theorem ringBasis_repr (β : g.Ext) (u) :
    g.ringBasis.repr β u = (g.pieceBasis u.divNat).repr (g.monomials.repr β u.divNat) u.modNat := by
  simp [ringBasis, finProdFinEquiv]

theorem ringBasis_apply (u) : g.ringBasis u = g.pieceBasis u.divNat u.modNat • g.monomials u.divNat := by
  simp [ringBasis, finProdFinEquiv, Pi.single_apply]

private theorem mem_pow_iff (i : Fin r) {x : K} :
    x ∈ g.lat.ideal ^ (i : ℕ) ↔ ∀ a, (g.pieceBasis i).repr x a ∈ Set.range (algebraMap ℤ ℚ) := by
  rw [← Basis.mem_span_iff_repr_mem, pieceBasis, Basis.coe_mk, span_rankBasis_dim (fg_grp (g.full_piece i).fg)]
  rfl

/-- LS19, Proposition 14.3 (ii): `B` is a CM-order. -/
noncomputable instance : CMOrder g.Ext where
  rank := r * rank K
  order := g.ring
  basis := g.ringBasis
  mem_order β := by
    simp only [Basis.mem_span_iff_repr_mem, ringBasis_repr]
    refine ⟨fun h u => (g.mem_pow_iff _).1 (h _) _, fun h i => (g.mem_pow_iff i).2 fun a => ?_⟩
    obtain ⟨u, same⟩ := finProdFinEquiv.symm.surjective (i, a)
    cases same
    exact h u
  star_mem β hβ := by
    rw [← g.isMonomials.sum_repr β, star_sum]
    refine g.pieces.sum_mem fun i _ => ?_
    rw [g.isMonomials.star_smul, star_pow, g.isMonomials.star_eq, smul_pow, smul_smul, ← pow_mul, mul_pow, ← mul_assoc,
      Ring.inverse_pow]
    refine g.smul_pow_mem _ ((g.invertible.pow i).star_mul_mem (hβ i) ?_)
    rw [IdealLattice.ideal_pow, ← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel g.pos, pow_mul]
    exact Submodule.pow_mem_pow _ g.short.mem i
  reduced := g.isMonomials.isReduced
  map_star := g.isMonomials.map_star g.top_mul_star

/-- The order `B` as a value. -/
@[expose] noncomputable def graded : Graded K r where
  carrier := g.Ext
  monomial := g.monomials
  coeff β := g.monomials.repr β

theorem is_graded : g.graded.Is g.lat g.top where
  sum_coeff := g.monomials.sum_repr
  coeff_sum := g.monomials.repr_sum_self
  mul i j := by
    change g.monomials i * g.monomials j =
      if h : i + j < r then g.monomials ⟨i + j, h⟩ else Ring.inverse g.top • g.monomials ⟨i + j - r, _⟩
    simp only [monomials_apply, ← pow_add]
    split_ifs with lt
    · rfl
    · rw [← g.isMonomials.pow_add_period, Nat.sub_add_cancel (not_lt.1 lt)]
  star_smul := g.isMonomials.star_smul
  mul_star i := by
    change g.lat.weight ^ (i : ℕ) • (g.monomials i * star (g.monomials i) : g.Ext) = 1
    rw [monomials_apply, star_pow, ← mul_pow, ← smul_pow, ← smul_mul_assoc, g.isMonomials.weight, one_pow]
  mem _ := .rfl

end Grading

open Classical in
/-- The order `B` of LS19, Algorithm 14.5 (iii), if `J` lists the powers of the ideal of an invertible lattice. -/
@[expose] noncomputable def gradedOrder (J : Fin (r + 1) → Submodule (order K) K) (w ν : K) : Graded K r :=
  if h : 0 < r ∧ IdealLattice.Invertible (J 1, w) ∧ IdealLattice.Short (((J 1, w) : IdealLattice K) ^ r) ν then
    Grading.graded ⟨(J 1, w), ν, h.2.1, h.1, h.2.2⟩
  else { carrier := K, monomial := 0, coeff := 0 }

private theorem gradedOrder_eq (g : Grading K r) {J : Fin (r + 1) → Submodule (order K) K}
    (powers : ∀ j, J j = g.lat.ideal ^ (j : ℕ)) : gradedOrder J g.lat.weight g.top = g.graded := by
  obtain ⟨⟨I, w⟩, ν, invertible, pos, short⟩ := g
  obtain rfl : J 1 = I := by rw [powers, Fin.val_one', Nat.mod_eq_of_lt (Nat.succ_lt_succ pos), pow_one]
  exact dite_eq_left ⟨pos, invertible, short⟩

/-- LS19, Proposition 14.3 (i), (ii). -/
theorem gradedOrder_spec {L : IdealLattice K} {ν : K} (pos : 0 < r) (hL : L.Invertible) (short : (L ^ r).Short ν) :
    (gradedOrder (fun i : Fin (r + 1) => L.ideal ^ (i : ℕ)) L.weight ν).Is L ν :=
  gradedOrder_eq ⟨L, ν, hL, pos, short⟩ (fun _ => rfl) ▸ Grading.is_graded _


/-! ## Polynomial time -/

namespace Grading

variable (g : Grading K r)

private theorem pieceBasis_repr (i : Fin r) (x : K) :
    ⇑((g.pieceBasis i).repr x) = latticeCoords (grp (g.piece i)) x := by
  have := g.full_piece i
  conv_lhs => rw [← sum_latticeCoords (X := grp (g.piece i)) x]
  simpa only [pieceBasis, Basis.coe_mk] using! (g.pieceBasis i).repr_sum_self _

private theorem coordQ_eq (β : g.Ext) : coordQ β = fun u : Fin (r * rank K) =>
    latticeCoords (grp (g.piece u.divNat)) (g.monomials.repr β u.divNat) u.modNat :=
  funext fun u => (g.ringBasis_repr β u).trans (congrFun (g.pieceBasis_repr ..) _)

private theorem repr_eq (β : g.Ext) (i : Fin r) : g.monomials.repr β i =
    ∑ a, coordQ β (finProdFinEquiv (i, a)) • fracBasis (g.piece i) a := by
  have := g.full_piece i
  rw [← sum_latticeCoords (X := grp (g.piece i)) (g.monomials.repr β i), coordQ_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨u, same⟩ := finProdFinEquiv.symm.surjective (i, a)
  cases same
  exact congrArg (· • _) (by rw [show finProdFinEquiv (u.divNat, u.modNat) = u from finProdFinEquiv.apply_symm_apply u])

private theorem basisQ_eq (u : Fin (r * rank K)) :
    basisQ g.Ext u = fracBasis (g.piece u.divNat) u.modNat • g.gen ^ (u.divNat : ℕ) := by
  refine (g.ringBasis_apply u).trans ?_
  rw [monomials_apply, pieceBasis, Basis.coe_mk]

private theorem repr_smul_pow (x : K) (k : ℕ) (i : Fin r) :
    g.monomials.repr (x • g.gen ^ k) i = if k % r = i then x * Ring.inverse g.top ^ (k / r) else 0 := by
  simp [g.isMonomials.pow_eq_mod k, Finsupp.single_apply, Fin.ext_iff]

private theorem star_smul_pow (x : K) (k : ℕ) :
    star (x • g.gen ^ k) = (star x * (Ring.inverse g.lat.weight * g.top) ^ k) • g.gen ^ ((r - 1) * k) := by
  rw [g.isMonomials.star_smul, star_pow, g.isMonomials.star_eq, smul_pow, smul_smul, pow_mul]

/-- The matrices of the bases of the ideals `I ^ i`. -/
private noncomputable def pieceMats (i : Fin r) : Matrix (Fin (rank K)) (Fin (rank K)) ℚ :=
  .of fun a => coordQ (fracBasis (g.piece i) a)

private theorem ht_fracBasis {I : Submodule (order K) K} {m : ℕ} (h : ZNear m (grp I) (TableAlg.orderGrp K)) :
    Ht m (Matrix.of fun a => coordQ (fracBasis I a)) := by
  obtain ⟨d, pos, le, tame⟩ := h.coordHt_of_order
  refine ht_iff.2 ⟨d, pos, le, fun a l => ?_⟩
  rw [Matrix.of_apply, fracBasis, rankBasis, padRows, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  exacts [tame _ ⟨_, ⟨_, rfl⟩, l, rfl⟩, by simpa using .zero]

/-- The bases of the ideals `I ^ i` and the elements `ν`, `1 / ν` and `1 / w` have the height `H`. -/
private structure Heights {g : Grading K r} (H : ℕ) : Prop where
  piece : ∀ i, Ht H (g.pieceMats i)
  top : CoHt H g.top
  inverse : CoHt H (Ring.inverse g.top)
  weight : CoHt H (Ring.inverse g.lat.weight)

private theorem heights {b : ℕ} (h : Normalized (2 ^ b) g.lat) :
    g.Heights (39 * gauge K + 2 * ((rank K + 1) * (rank K + r * b + 1))) := by
  have pos := g.pos
  refine ⟨fun i => ?_, (((h.pow r).bounded.tight (h.pow r).invertible g.short.mem (b := rank K) ?_).coHt).mono ?_,
    ((h.pow r).tight_inverse g.short).coHt.mono ?_, h.tight_inverse_weight.coHt.mono ?_⟩
  · refine (ht_fracBasis (h.pow i).near).mono ?_
    grw [i.2.le]
    nlinarith [Nat.zero_le (rank K * (r * b)), Nat.zero_le (rank K * rank K)]
  · exact (g.short.inner_self (h.pow r).invertible).trans_le (mod_cast Nat.lt_two_pow_self.le)
  all_goals nlinarith [Nat.mul_le_mul_right b pos, Nat.zero_le (rank K * (r * b))]

section
variable {g} {H : ℕ}

private theorem Heights.member (h : g.Heights H) (i : Fin r) (a) : CoHt H (fracBasis (g.piece i) a) :=
  HtOn.mono (h.piece i) fun _ ⟨l, same⟩ => ⟨a, l, same⟩

private theorem Heights.monomial (h : g.Heights H) {x : K} {k a : ℕ}
    (hx : CoHt a (x * Ring.inverse g.top ^ (k / r))) :
    CoHt (a + rank K * (2 * H + rank K) + rank K) (x • g.gen ^ k) := by
  have inverse := (h.piece ⟨k % r, Nat.mod_lt _ g.pos⟩).inv
  rw [Fintype.card_fin] at inverse
  refine (HtOn.dot hx inverse ((Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le)).or_one_or_zero.mono ?_
  rintro _ ⟨u, rfl⟩
  simp only [coordQ_eq, repr_smul_pow]
  split_ifs with same
  · refine ⟨_, ⟨_, _, fun j => ⟨j, rfl⟩, fun j => ⟨j, u.modNat, rfl⟩, rfl⟩, .inl ?_⟩
    rw [← show (⟨k % r, Nat.mod_lt _ g.pos⟩ : Fin r) = u.divNat from Fin.ext same]
    rfl
  · exact ⟨_, ⟨_, _, fun j => ⟨j, rfl⟩, fun j => ⟨j, u.modNat, rfl⟩, rfl⟩, .inr (.inr (by simp [latticeCoords]))⟩

/-- A structure constant comes from a product of two members of the bases and at most `r` factors `ν`, `1 / ν` and
`1 / w` each. -/
private theorem Heights.constants (h : g.Heights H) :
    let a := (6 * r + 6) * (H + leafCount (1 : K) + rank K) + rank K * (2 * H + rank K) + rank K
    (∀ u v, CoHt a (basisQ g.Ext u * basisQ g.Ext v)) ∧ ∀ u, CoHt a (star (basisQ g.Ext u)) := by
  have table_le := leafCount_table_le (1 : K)
  have star_le := leafCount_starMat_le (1 : K)
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [basisQ_eq, basisQ_eq, smul_mul_smul_comm, ← pow_add]
    refine h.monomial ((((h.member ..).mul (h.member ..)).mul (h.inverse.pow _)).mono ?_)
    have carry : ((u.divNat : ℕ) + v.divNat) / r ≤ 1 :=
      Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by have := u.divNat.2; have := v.divNat.2; omega))
    grw [carry, table_le, ← Nat.le_add_left 6]
    omega
  · rw [basisQ_eq, star_smul_pow]
    refine h.monomial ((((h.member ..).star.mul ((h.weight.mul h.top).pow _)).mul (h.inverse.pow _)).mono ?_)
    have carry : (r - 1) * u.divNat / r ≤ r :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul (Nat.sub_le ..) u.divNat.2.le)
    grw [carry, u.divNat.2.le, table_le, star_le]
    simp only [mul_add, add_mul, mul_assoc]
    omega

end

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {r : Γ.ι → ℕ} {g : ∀ i, Grading (K i) (r i)}
  (powers : Poly Γ fun i => (g i).piece)
include powers

private theorem poly_coords_smul_pow (inverse : Poly Γ fun i => Ring.inverse (g i).top) {x : ∀ i, K i} {k : Γ.ι → ℕ}
    (hx : Poly Γ x) (hk : PolyU Γ k) :
    Poly Γ fun i => ⇑((basisQ (g i).Ext).repr (x i • (g i).gen ^ k i)) := by
  change Poly Γ fun i => coordQ (x i • (g i).gen ^ k i)
  simp only [coordQ_eq, repr_smul_pow]
  poly

private theorem poly_repr (h1 : Poly Γ fun i => (1 : K i)) {β : ∀ i, (g i).Ext} (hβ : Poly Γ β) :
    Poly Γ fun i j => (g i).monomials.repr (β i) j := by
  simp only [repr_eq]
  poly

private theorem poly_one (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => rank (K i) ^ 3) (hr : PolyU Γ r)
    (weight : Poly Γ fun i => Ring.inverse (g i).lat.weight) (top : Poly Γ fun i => (g i).top) {b : Γ.ι → ℕ}
    (hb : PBd Γ b) (normalized : ∀ i, Normalized (2 ^ b i) (g i).lat) :
    Poly Γ fun i => (1 : (g i).Ext) := by
  have inverse := TableAlg.poly_inverse top h1
  have basis : Poly Γ fun i (u : Fin (r i * rank (K i))) => fracBasis ((g i).piece u.divNat) u.modNat := by poly
  have small : PBd Γ fun i => leafCount (1 : (g i).Ext) := by
    have dim := bd_rank_of_cube hn
    have period := hr.bd
    have order := h1.leafCount
    have constants i := ((g i).heights (normalized i)).constants
    refine bd_one_of_coHt ((period.pow 3).mul hn) (fun i => ?_) ?_ (constants · |>.1) (constants · |>.2)
      (period.mul dim)
    · exact le_of_eq (show r i * rank (K i) * (r i * rank (K i) * (r i * rank (K i))) = _ by ring)
    · poly [gauge]
  refine .resize (poly_one_of_data (.resize ?_ (small.of_le fun _ => leafCount_table_le 1))
    (.resize ?_ (small.of_le fun _ => leafCount_starMat_le 1))) small
  · unfold table
    simp only [basisQ_eq, smul_mul_smul_comm, ← pow_add]
    poly [poly_coords_smul_pow]
  · simp only [starMat, basisQ_eq, star_smul_pow]
    poly [poly_coords_smul_pow]

end Grading

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {r : Γ.ι → ℕ} {L : ∀ i, IdealLattice (K i)} {ν : ∀ i, K i}
  {J : ∀ i, Fin (r i + 1) → Submodule (order (K i)) (K i)} (hJ : Poly Γ J)
  (valid : ∀ i, 0 < r i ∧ (L i).Invertible ∧ (L i ^ r i).Short (ν i) ∧ ∀ j, J i j = (L i).ideal ^ (j : ℕ))
include hJ valid

/-- The gradings from which the routine builds the orders. -/
private def gradings (i : Γ.ι) : Grading (K i) (r i) := ⟨L i, ν i, (valid i).2.1, (valid i).1, (valid i).2.2.1⟩

omit hJ in
private theorem gradedOrder_eq_gradings (i) : gradedOrder (J i) (L i).weight (ν i) = (gradings valid i).graded :=
  gradedOrder_eq (gradings valid i) (valid i).2.2.2

private theorem poly_piece : Poly Γ fun i => (gradings valid i).piece := by
  have period : PolyU Γ r := (by poly : PolyU Γ fun i => r i + 1 - 1)
  have pieces : Poly Γ fun i (j : Fin (r i)) => J i j.castSucc := .resize (by poly)
    ((hJ.leafCount.add hJ.leafCount).of_le fun i => (leafCount_comp_le (Fin.castSucc_injective _) (J i)).trans
      (Nat.add_le_add_right ((leafCount_finRange_mono (Nat.le_succ _)).trans (leafCount_enum_le (J i))) _))
  exact pieces.congr fun i => funext fun j => (valid i).2.2.2 _

theorem poly_gradedOrder_one (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => rank (K i) ^ 3) (hr : PolyU Γ r)
    (weight : Poly Γ fun i => Ring.inverse (L i).weight) (top : Poly Γ ν) {b : Γ.ι → ℕ} (hb : PBd Γ b)
    (one : ∀ i, 1 ∈ (L i).ideal ∧ (L i).inner 1 1 ≤ (2 ^ b i : ℕ)) :
    Poly Γ fun i => (1 : (gradedOrder (J i) (L i).weight (ν i)).carrier) :=
  (Grading.poly_one (poly_piece hJ valid) h1 hn hr weight top hb fun i =>
    ⟨(valid i).2.1, (one i).1, (one i).2⟩).of_enc fun i =>
    (congrArg (fun G : Graded (K i) (r i) => enc (1 : G.carrier)) (gradedOrder_eq_gradings valid i)).symm

theorem poly_gradedOrder_coeff {β : ∀ i, (gradedOrder (J i) (L i).weight (ν i)).carrier} (hβ : Poly Γ β) :
    Poly Γ fun i => (gradedOrder (J i) (L i).weight (ν i)).coeff (β i) := by
  have transport {i} {G G' : Graded (K i) (r i)} (same : G = G') (β : G.carrier) :
      enc β = enc (same ▸ β : G'.carrier) ∧ G'.coeff (same ▸ β) = G.coeff β := by
    subst same
    exact ⟨rfl, rfl⟩
  have h1 : Poly Γ fun i => (1 : K i) := poly_one_of_frac (I := fun i => J i 0) (by poly)
  exact (Grading.poly_repr (poly_piece hJ valid) h1
    (hβ.of_enc fun i => (transport (gradedOrder_eq_gradings valid i) (β i)).1)).congr
      fun i => (transport (gradedOrder_eq_gradings valid i) (β i)).2

end QL.LS
