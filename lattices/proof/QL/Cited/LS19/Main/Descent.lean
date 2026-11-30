/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algebra.Ring.Integers
import QL.Algebra.Ring.Index
import QL.Cited.LS19.Main.Graded
public import QL.Cited.LS19.Main.PowerPoly
import QL.Cited.LS19.Lattice.Exponent
import Mathlib.GroupTheory.IndexNSmul
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Cited.LS19.Lattice.Cyclic
import QL.NumberField.Order.Embeddings

/-! # From a short vector of `L ^ r` to a short vector of `L` (LS19, Algorithm 14.5 and Proposition 14.6) -/

public section

namespace QL.LS

open Module Routines IdealLattice
open scoped Pointwise

/-! ## Degrees of roots of unity -/

section Homogeneous

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B] {X β γ : B} {i j r : ℕ}

/-- `β` is homogeneous of degree `j` modulo `r`. -/
private def Homogeneous (K : Type) [CommRing K] [Algebra K B] (X : B) (j : ℕ) (β : B) : Prop := ∃ x : K, β = x • X ^ j

private theorem Homogeneous.mul (hβ : Homogeneous K X i β) (hγ : Homogeneous K X j γ) :
    Homogeneous K X (i + j) (β * γ) := by
  obtain ⟨x, rfl⟩ := hβ
  obtain ⟨y, rfl⟩ := hγ
  exact ⟨x * y, by rw [smul_mul_smul_comm, pow_add]⟩

private theorem Homogeneous.pow (hβ : Homogeneous K X i β) (k : ℕ) : Homogeneous K X (i * k) (β ^ k) := by
  obtain ⟨x, rfl⟩ := hβ
  exact ⟨x ^ k, by rw [smul_pow, pow_mul]⟩

variable [StarRing K] [Algebra ℚ K] [StarRing B] [Algebra ℚ B] {w ν : K} {m : Basis (Fin r) K B}

private theorem Monomials.repr_eq_zero (h : Monomials w ν X m) (hβ : Homogeneous K X j β) {i : Fin r}
    (ne : j % r ≠ i) : m.repr β i = 0 := by
  obtain ⟨x, rfl⟩ := hβ
  rw [map_smul, Finsupp.smul_apply, h.repr_pow_of_ne ne, smul_zero]

private theorem Monomials.modEq_of_homogeneous (h : Monomials w ν X m) (hi : Homogeneous K X i β)
    (hj : Homogeneous K X j β) (ne : β ≠ 0) : i ≡ j [MOD r] := by
  by_contra incongruent
  refine ne (m.ext_elem fun k => ?_)
  rcases eq_or_ne (i % r) k with same | other
  · simpa using h.repr_eq_zero hj fun e => incongruent (same.trans e.symm)
  · simpa using h.repr_eq_zero hi other

end Homogeneous

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {r : ℕ}

section Roots

variable {G : Graded K r} {L : IdealLattice K} {ν : K} (h : G.Is L ν) (two : 2 ≤ r) (conn : Connected K)
  (hL : L.Invertible) (short : (L ^ r).Short ν)
include h two conn hL short

open Classical in
/-- LS19, Proposition 14.3 (iv): the degree map of step (v) makes sense. -/
private theorem homogeneous_degree {ζ : order G.carrier} (root : IsOfFinOrder ζ) :
    Homogeneous K (G.monomial ⟨1, two⟩) ((List.finRange r).findIdx fun i => G.coeff ζ i ≠ 0) (ζ : G.carrier) := by
  have mono := h.monomials two hL short
  have := conn.1
  have : Nontrivial G.carrier := ⟨_, 0, h.basis.ne_zero ⟨1, two⟩⟩
  have mem i := (h.repr_basis ζ i).symm ▸ (h.mem ζ).1 ζ.2 i
  obtain ⟨i, hi⟩ := mono.exists_eq_smul_pow conn (fun i => (hL.pow i).herm_mem (mem i) (mem i))
    (congrArg Subtype.val (isOfFinOrder_iff_mul_star.1 root))
  have coeff_ne : G.coeff ζ i ≠ 0 :=
    fun zero => root.isUnit.ne_zero (Subtype.ext (by rw [hi, h.repr_basis, zero]; simp))
  have found : (List.finRange r).findIdx (fun i => G.coeff ζ i ≠ 0) < (List.finRange r).length :=
    List.findIdx_lt_length_of_exists ⟨i, List.mem_finRange i, by simpa using coeff_ne⟩
  have at_found := List.findIdx_getElem (w := found)
  by_contra other
  refine of_decide_eq_true at_found
    (h.repr_basis .. ▸ mono.repr_eq_zero ⟨_, hi⟩ fun same => other ⟨h.basis.repr ζ i, ?_⟩)
  rw [Nat.mod_eq_of_lt i.2, List.getElem_finRange, Fin.val_cast] at same
  exact hi.trans (congrArg _ (congrArg _ same))

omit conn in
/-- The short vectors of `L` are the coefficients of the elements `β` of degree one with `β β̄ = 1`, which are the roots
of unity (LS19, Proposition 14.3 (iii): `isOfFinOrder_iff_mul_star`). -/
private theorem short_iff_mul_star {x : K} :
    L.Short x ↔ x • G.monomial ⟨1, two⟩ ∈ order G.carrier ∧
      x • G.monomial ⟨1, two⟩ * star (x • G.monomial ⟨1, two⟩) = 1 := by
  have mono := h.monomials two hL short
  have coeff (i) : G.coeff (x • G.monomial ⟨1, two⟩) i = if ⟨1, two⟩ = i then x else 0 := by
    simp [← h.repr_basis, ← h.basis_apply, Finsupp.single_apply]
  have one : h.basis ⟨0, by omega⟩ = 1 := (mono.apply _).trans (pow_zero _)
  have norm : x • G.monomial ⟨1, two⟩ * star (x • G.monomial ⟨1, two⟩) =
      (x * star x * Ring.inverse L.weight) • (1 : G.carrier) := by
    rw [← mono.weight, h.star_smul, smul_mul_smul_comm, smul_mul_assoc, smul_smul,
      Ring.inverse_mul_cancel_right _ _ hL.pos.isUnit]
  rw [norm, h.mem]
  refine ⟨fun hx => ⟨fun i => ?_, by rw [hx.mul_star, Ring.mul_inverse_cancel _ hL.pos.isUnit, one_smul]⟩,
    fun ⟨mem, unit⟩ => ⟨by simpa [coeff] using mem ⟨1, two⟩, ?_⟩⟩
  · rw [coeff]
    split_ifs with e
    · simpa [← e] using hx.mem
    · exact zero_mem _
  · have quotient : x * star x * Ring.inverse L.weight = 1 := by
      simpa [← one] using congrArg (h.basis.repr · ⟨0, by omega⟩) unit
    rw [← Ring.inverse_mul_cancel_right L.weight (x * star x) hL.pos.isUnit, quotient, one_mul]

omit h conn hL short [StarRing K] [Algebra ℚ K] [CMOrder K] in
/-- A product of powers of homogeneous roots of unity, as in step (v). -/
private theorem homogeneous_prod {deg : order G.carrier → ℕ} {ζ : List (order G.carrier)}
    (roots : ∀ z ∈ ζ, IsOfFinOrder z ∧ Homogeneous K (G.monomial ⟨1, two⟩) (deg z) (z : G.carrier)) (a : List ℤ) :
    let α := (List.zipWith (fun (z : order G.carrier) (a : ℤ) => z ^ (a % r).toNat) ζ a).prod
    ∃ j : ℕ, IsOfFinOrder α ∧ Homogeneous K (G.monomial ⟨1, two⟩) j (α : G.carrier) ∧
      j ≡ (List.zipWith (fun (f : ℤ) (k : ℕ) => f * k) a (ζ.map deg)).sum [ZMOD r] := by
  induction ζ generalizing a with
  | nil => exact ⟨0, .one, ⟨1, by simp⟩, by simp⟩
  | cons z ζ ih =>
    obtain _ | ⟨c, a⟩ := a
    · exact ⟨0, .one, ⟨1, by simp⟩, by simp⟩
    obtain ⟨j, root, homogeneous, congruent⟩ := ih (fun z hz => roots z (.tail _ hz)) a
    obtain ⟨root', homogeneous'⟩ := roots z (.head _)
    refine ⟨_, root'.pow.mul root, (homogeneous'.pow _).mul homogeneous, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), mul_comm]
    exact ((Int.mod_modEq c r).mul_right _).add congruent

variable [Routines]

open Classical in
/-- Step (v): if the degrees of the generators generate `ℤ / r`, the coefficient of `α` is a short vector. -/
private theorem short_coeff {deg : List ℕ}
    (degrees : deg = (unity G.carrier).map fun z : order G.carrier =>
      (List.finRange r).findIdx fun i => G.coeff z i ≠ 0) {found} (bezout : Bezout (r :: deg) found)
    (coprime : found.1 = 1) {α : order G.carrier} (value : α =
      (List.zipWith (fun (z : order G.carrier) (a : ℤ) => z ^ (a % r).toNat) (unity _) found.2.tail).prod) :
    L.Short (∑ i : Fin r, if (i : ℕ) = 1 then G.coeff α i else 0) := by
  have mono := h.monomials two hL short
  have root (z) (hz : z ∈ unity G.carrier) : IsOfFinOrder z := (unity_spec _ z).2 (Submonoid.subset_closure hz)
  obtain ⟨j, finite, homogeneous, congruent⟩ := homogeneous_prod two
    (fun z hz => ⟨root z hz, homogeneous_degree h two conn hL short (root z hz)⟩) found.2.tail
  rw [← value] at finite homogeneous
  have degree_one : j ≡ 1 [MOD r] := by
    obtain ⟨c, a, e⟩ := List.exists_cons_of_length_eq_add_one bezout.length
    have sum := bezout.sum
    rw [e, List.zipWith_cons_cons, List.sum_cons, ← bezout.gcd, coprime] at sum
    rw [e, List.tail_cons, ← degrees] at congruent
    exact Int.natCast_modEq_iff.1 (congruent.trans (Int.modEq_iff_dvd.2 ⟨c, by linear_combination -sum⟩))
  have single : (α : G.carrier) = G.coeff α ⟨1, two⟩ • G.monomial ⟨1, two⟩ := by
    conv_lhs => rw [← h.sum_coeff α]
    refine Finset.sum_eq_single _ (fun i _ ne => ?_) (by simp)
    rw [← h.repr_basis, mono.repr_eq_zero homogeneous fun e => ne (Fin.ext ?_), zero_smul]
    exact e.symm.trans (Eq.trans degree_one (Nat.mod_eq_of_lt two))
  rw [Finset.sum_eq_single ⟨1, two⟩ (fun i _ ne => ite_eq_right fun e => ne (Fin.ext e)) (by simp),
    ite_eq_left rfl, short_iff_mul_star h two hL short, ← single]
  exact ⟨α.2, congrArg Subtype.val (isOfFinOrder_iff_mul_star.1 finite)⟩

open Classical in
/-- Step (v): a short vector gives a root of unity of degree one, so that the degrees generate `ℤ / r`. -/
private theorem gcd_degrees_eq_one {x : K} (hx : L.Short x) :
    (r :: (unity G.carrier).map fun z : order G.carrier => (List.finRange r).findIdx fun i => G.coeff z i ≠ 0).foldr
      Nat.gcd 0 = 1 := by
  set d := List.foldr Nat.gcd 0 _
  have mono := h.monomials two hL short
  have dvd_degree (ζ) (hζ : ζ ∈ Submonoid.closure {z | z ∈ unity G.carrier}) :
      ∃ j, d ∣ j ∧ Homogeneous K (G.monomial ⟨1, two⟩) j (ζ : G.carrier) := by
    induction hζ using Submonoid.closure_induction with
    | mem z hz =>
      exact ⟨_, foldr_gcd_dvd (.tail _ (List.mem_map_of_mem hz)),
        homogeneous_degree h two conn hL short ((unity_spec _ z).2 (Submonoid.subset_closure hz))⟩
    | one => exact ⟨0, dvd_zero d, 1, by simp⟩
    | mul _ _ _ _ ih ih' =>
      obtain ⟨i, dvd, homogeneous⟩ := ih
      obtain ⟨j, dvd', homogeneous'⟩ := ih'
      exact ⟨i + j, dvd_add dvd dvd', homogeneous.mul homogeneous'⟩
  obtain ⟨mem, unit⟩ := (short_iff_mul_star h two hL short).1 hx
  obtain ⟨j, dvd, homogeneous⟩ := dvd_degree ⟨_, mem⟩
    ((unity_spec _ _).1 (isOfFinOrder_iff_mul_star.2 (Subtype.ext unit)))
  have := conn.1
  have : Nontrivial G.carrier := ⟨_, 0, h.basis.ne_zero ⟨1, two⟩⟩
  have degree_one : j ≡ 1 [MOD r] :=
      mono.modEq_of_homogeneous homogeneous ⟨x, by simp⟩ (left_ne_zero_of_mul_eq_one unit)
  exact Nat.dvd_one.1 ((degree_one.dvd_iff (foldr_gcd_dvd (.head _))).1 dvd)

end Roots

/-! ## The ideals `I ^ i` -/

section Powers

variable {L : IdealLattice K} {ε e : K} (hL : L.Invertible) (gen : Generates (twoIdeal K) L.ideal ε)
include hL gen

/-- LS19, Lemma 10.8 (i) for `m = 2 ^ (n + 1)`: the index `q = (L : A ε)` is finite. -/
private theorem index_ne_zero : (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup ≠ 0 :=
  Generates.relIndex_ne_zero (m := 2 ^ (rank K + 1)) (by simpa [twoIdeal] using gen) (fg_grp hL.fg)
    (Nat.one_lt_two_pow (by omega))

omit hL gen in
private theorem index_mul_mem {x : K} (hx : x ∈ L.ideal) :
    (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup • x ∈ Submodule.span (order K) {ε} :=
  AddSubgroup.nsmul_relIndex_mem (Submodule.span (order K) {ε}).toAddSubgroup (K := L.ideal.toAddSubgroup) hx

private theorem isUnit_of_generates : IsUnit ε :=
  Generates.isUnit hL (good_span_natCast (m := 2 ^ (rank K + 1)) (Nat.one_lt_two_pow (by omega)))
    (by simpa [twoIdeal] using gen)

/-- A denominator `d` of `ε⁻¹ L` gives `d L ⊆ ε A`. -/
private theorem index_le {b : ℕ} (h : Normalized (2 ^ b) (L.scale (Ring.inverse ε))) :
    (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup ≤ 2 ^ (b * rank K * rank K) := by
  obtain ⟨d, pos, le, up, -⟩ := h.near
  have multiple : L.ideal.toAddSubgroup.map (nsmulAddMonoidHom d) ≤ (Submodule.span (order K) {ε}).toAddSubgroup := by
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨_, up _ (mem_smul_iff.2 ⟨x, hx, rfl⟩)⟩, ?_⟩
    simp only [Subring.smul_def, smul_eq_mul, nsmulAddMonoidHom_apply, nsmul_eq_mul]
    linear_combination d * x * Ring.inverse_mul_cancel _ (isUnit_of_generates hL gen)
  have : Module.Finite ℤ L.ideal.toAddSubgroup.toIntSubmodule := .of_fg (fg_grp hL.fg)
  have : IsAddTorsionFree K := .of_module_rat K
  have index := AddSubgroup.relIndex_map_nsmul d L.ideal.toAddSubgroup
  refine (AddSubgroup.relIndex_le_of_le_left multiple (index ▸ pow_ne_zero _ pos.ne')).trans ?_
  rw [index, pow_mul]
  exact (Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (by positivity) (finrank_le_qdim (grp L.ideal)))

private theorem one_le_scale : 1 ≤ (L.scale (Ring.inverse ε)).ideal :=
  Submodule.one_le.2 (mem_smul_iff.2 ⟨ε, gen.mem, Ring.inverse_mul_cancel _ (isUnit_of_generates hL gen)⟩)

private theorem index_smul_le
    {q : ℕ} (hq : q = (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup) :
    Ideal.span {(q : order K)} • (L.scale (Ring.inverse ε)).ideal ≤ 1 := by
  rw [Submodule.ideal_span_singleton_smul]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hq ▸ index_mul_mem (ε := ε) hx)
  refine Submodule.mem_one.2 ⟨a, ?_⟩
  change (a : K) = q * (Ring.inverse ε * x)
  rw [mul_left_comm, ← nsmul_eq_mul, ← ha, Subring.smul_def, smul_eq_mul, mul_left_comm,
    Ring.inverse_mul_cancel _ (isUnit_of_generates hL gen), mul_one]

/-- LS17, proof of Proposition 19.2: `I ^ i = A + A β ^ i`, because `q ^ i I ^ i ⊆ A ⊆ I ^ i` and `β ^ i` generates
`I ^ i` modulo `q ^ i`. -/
private theorem pow_eq_sup
    {q : ℕ} (hq : q = (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup)
    (he : Generates (.span {(q : order K)}) L.ideal e) (i : ℕ) :
    1 ⊔ .span _ {(e * Ring.inverse ε) ^ i} = (L.scale (Ring.inverse ε)).ideal ^ i := by
  have power := ((mul_comm e _ ▸ generates_scale he (Ring.inverse ε)).pow i).pow_ideal i
  refine le_antisymm
    (sup_le (one_le_pow_of_one_le' (one_le_scale hL gen) i) ((Submodule.span_singleton_le_iff_mem ..).2 power.mem))
    (power.le.trans ?_)
  rw [sup_comm, ← smul_pow]
  exact sup_le_sup_right (pow_le_one' (index_smul_le hL gen hq) i) _

end Powers

variable {S : Interface} {ans : AllowedAnswers S} {L : IdealLattice K} {ε : K} {s : order K}

theorem cardQuot_twoIdeal_ne_zero : (twoIdeal K).cardQuot ≠ 0 :=
  have ⟨_, hq, mem⟩ := contains_twoIdeal (K := K)
  cardQuot_ne_zero hq.1 mem

/-- The hypotheses of Algorithm 14.5, for `r ≥ 2`: Algorithm 18.1 calls it with primes. -/
structure Descends (L : IdealLattice K) (r : ℕ) (ε : K) (s : order K) : Prop where
  connected : Connected K
  invertible : L.Invertible
  two_le : 2 ≤ r
  generates : Generates (twoIdeal K) L.ideal ε
  short : (L ^ r).ShortMod (twoIdeal K) (s * ε ^ r)

/-- What step (i) provides: `J` lists the powers of the ideal of `I`, and `s + 𝔟 I ^ r` contains a short vector. -/
structure Prepared (I : IdealLattice K) (J : Fin (r + 1) → Submodule (order K) K) (w : K) (s : order K) :
    Prop where
  pos : 0 < r
  invertible : I.Invertible
  powers : ∀ j, J j = I.ideal ^ (j : ℕ)
  weight : w = I.weight ^ r
  short : (I ^ r).ShortMod (twoIdeal K) s

namespace Prepared

variable {I : IdealLattice K} {J : Fin (r + 1) → Submodule (order K) K} {w : K} (h : Prepared I J w s)
include h

private theorem top_eq : (J (.last r), w) = I ^ r := Prod.ext (h.powers _) h.weight

/-- Step (ii) finds the short vector `ν` of `L_(I ^ r, w ^ r)`. -/
private theorem sure_top [Routines] :
    (shortIn (J (.last r), w) (twoIdeal K) s).Sure ans fun ν => (I ^ r).Short (ν.getD 0) := by
  have invertible := h.invertible.pow r
  obtain ⟨ν, short, mem⟩ := h.short
  rw [h.top_eq]
  intro found out
  rwa [(sure_shortIn invertible cardQuot_twoIdeal_ne_zero _ found out).2 invertible.long_twoIdeal ν mem
    (short.inner_self invertible)]

private theorem is_graded [Routines] {ν : K} (short : (I ^ r).Short ν) : (graded J I.weight ν).Is I ν :=
  funext h.powers ▸ graded_spec h.pos h.invertible short

end Prepared

namespace Descends

variable (h : Descends L r ε s)
include h

private theorem isUnit : IsUnit ε := isUnit_of_generates h.invertible h.generates

private theorem invertible_scale : (L.scale (Ring.inverse ε)).Invertible := h.invertible.scale h.isUnit.ringInverse

private theorem finite_index {q : ℕ}
    (hq : q = (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup) :
    (Ideal.span {(q : order K)}).cardQuot ≠ 0 :=
  cardQuot_ne_zero (hq ▸ (index_ne_zero h.invertible h.generates).pos) (Ideal.mem_span_singleton_self _)

private theorem sup_span_pow [Routines] {q : ℕ}
    (hq : q = (Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup) (i : ℕ) :
    1 ⊔ .span _ {((generator (.span {(q : order K)}) L.ideal).getD 0 * Ring.inverse ε) ^ i} =
      (L.scale (Ring.inverse ε)).ideal ^ i :=
  pow_eq_sup h.invertible h.generates hq (generates_generator h.invertible (h.finite_index hq)) i

private theorem prepared {I : IdealLattice K} (hI : I = L.scale (Ring.inverse ε)) {w : K} (hw : w = I.weight ^ r)
    {J : Fin (r + 1) → Submodule (order K) K} (hJ : ∀ j, J j = I.ideal ^ (j : ℕ)) : Prepared I J w s := by
  subst hI
  refine ⟨zero_lt_two.trans_le h.two_le, h.invertible_scale, hJ, hw, ?_⟩
  have short := h.short.scale (Ring.inverse ε ^ r)
  rwa [← scale_pow, mul_left_comm, ← mul_pow, Ring.inverse_mul_cancel _ h.isUnit, one_pow, mul_one] at short

/-- The last line of step (v): from the short vector `α` of `L_(I,w)` to `t`. -/
private theorem shortMod_divide [Routines] {α : K} (short : (L.scale (Ring.inverse ε)).Short α) :
    L.ShortMod (twoIdeal K) (divide (twoIdeal K • (L.scale (Ring.inverse ε)).ideal) 1 α * ε) := by
  have one := generates_scale h.generates (Ring.inverse ε)
  rw [Ring.inverse_mul_cancel _ h.isUnit] at one
  obtain ⟨a, ha⟩ := one.exists_sub_mem short.mem
  have quotient := divide_spec (e := 1) (y := α) (fg_smul (twoIdeal K) h.invertible_scale.fg)
    ⟨a, by simpa [Subring.smul_def] using neg_mem ha⟩
  rw [← shortMod_scale_iff h.isUnit.ringInverse, mul_left_comm, Ring.inverse_mul_cancel _ h.isUnit]
  exact ⟨α, short, by simpa using neg_mem quotient⟩

end Descends

/-- LS19, Proposition 14.6: Algorithm 14.5 is correct. -/
theorem sure_descend [Routines] (h : Descends L r ε s) : (descend (twoIdeal K) L r ε s).Sure ans fun o =>
    (∀ t ∈ o, L.ShortMod (twoIdeal K) (t * ε)) ∧ ((∃ z, L.Short z) → o.isSome) := by
  have prepared := h.prepared rfl rfl fun j => h.sup_span_pow rfl j
  walk [descend, degreeOne, sure_bezout]
  all_goals have short := prepared.sure_top ν hν
  · refine ⟨nofun, fun ⟨z, hz⟩ => absurd (hfound.gcd.trans ?_) ‹_›⟩
    exact gcd_degrees_eq_one (prepared.is_graded short) h.two_le h.connected h.invertible_scale short (hz.scale _)
  · refine ⟨fun t ht => Option.some.inj ht ▸ h.shortMod_divide ?_, fun _ => rfl⟩
    exact short_coeff (prepared.is_graded short) h.two_le h.connected h.invertible_scale short rfl hfound
      (not_not.1 ‹_›) rfl

/-- The number `t` is reduced modulo `2 ^ (n + 1)`. -/
theorem sure_descend_lt [Routines] [Fast] (h : Descends L r ε s) :
    (descend (twoIdeal K) L r ε s).Sure ans fun o => ∀ t ∈ o, ∀ i, |(basisZ K).repr t i| < (2 ^ (rank K + 1) : ℕ) := by
  walk [descend, degreeOne]
  rintro _ ⟨⟩
  refine Fast.divide_lt _ (fg_smul _ h.invertible_scale.fg) (by positivity) ?_
  have one := Submodule.one_le.1 (one_le_scale h.invertible h.generates)
  simpa [Subring.smul_def] using! Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (2 ^ (rank K + 1))) one

/-! ## Polynomial time -/

section Time

variable {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, CMOrder (K i)]
  {L : ∀ i, IdealLattice (K i)} {r : Γ.ι → ℕ} {ε : ∀ i, K i} {s : ∀ i, order (K i)}

theorem poly_twoIdeal (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => twoIdeal (K i) := by
  have dim := (enum_rank h1).un
  exact .resize_small (by poly [twoIdeal]) (small_ideal h1 dim.un_succ.bd) fun _ => contains_twoIdeal

private theorem polyU_residue {a : Γ.ι → ℤ} (ha : Poly Γ a) (hr : PolyU Γ r) (pos : ∀ i, 0 < r i) :
    PolyU Γ fun i => (a i % r i).toNat :=
  .of_le (by poly) hr fun i => Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 (pos i))).le

private theorem poly_prod_pow {ζ : ∀ i, List (order (K i))} {a : Γ.ι → List ℤ} (h1 : Poly Γ fun i => (1 : K i))
    (hζ : Poly Γ ζ) (ha : Poly Γ a) (hr : PolyU Γ r) (pos : ∀ i, 0 < r i) (fin : ∀ i, ∀ z ∈ ζ i, IsOfFinOrder z) :
    Poly Γ fun i => (List.zipWith (fun (z : order (K i)) (a : ℤ) => z ^ (a % r i).toNat) (ζ i) (a i)).prod := by
  have roots : Small Γ (fun i => order (K i)) fun _ => IsOfFinOrder :=
    (small_of_trace_le h1 (enum_rank h1).un.toPoly).of_leafCount_le fun i z hz => ⟨z, ⟨z.2, by
      rw [← coe_star, ← Subring.coe_mul, isOfFinOrder_iff_mul_star.1 hz, Subring.coe_one, trace_one_eq_rank]⟩, le_rfl⟩
  refine .resize_small (.list_prod (poly_one_order h1) (.list_zipWith hζ ha
    (Poly.var.fst.ring_pow (polyU_residue Poly.var.snd hr.weaken fun p => pos p.1)))) roots fun i => ?_
  refine List.prod_induction _ (fun _ _ => .mul) .one fun z hz => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  exact List.getElem_zipWith .. ▸ (fin i _ (List.getElem_mem _)).pow

section
variable {G : ∀ i, Graded (K i) (r i)} (one : Poly Γ fun i => (1 : (G i).carrier))
  (coeff : Poly (Γ.all fun i => (G i).carrier) fun p => (G p.1).coeff p.2.1) (hr : PolyU Γ r)
  {ζ : ∀ i, List (order (G i).carrier)} (hζ : Poly Γ ζ) (h𝔟 : Poly Γ fun i => twoIdeal (K i))

include coeff hr hζ in
open Classical in
attribute [local poly high] Poly.not in
private theorem poly_degrees : Poly Γ fun i => (ζ i).map fun z : order (G i).carrier =>
    (List.finRange (r i)).findIdx fun j => (G i).coeff z j ≠ 0 := by
  refine hζ.list_map ?_
  enter z hz mem
  have coeffs : Poly Γ fun i => (G i).coeff (z i) := by poly
  poly
  have value := (coeffs.weaken (P := fun i j => j ∈ List.finRange (r i))).app .var
  exact .eq value value.ring_one_of.ring_zero

include coeff hr h𝔟 in
private theorem poly_divide [Routines] [Fast] (hL : Poly Γ L) (fg : ∀ i, (L i).ideal.FG) {α : ∀ i, order (G i).carrier}
    (hα : Poly Γ α) :
    Poly Γ fun i => divide (twoIdeal (K i) • (L i).ideal) 1
      (∑ j : Fin (r i), if (j : ℕ) = 1 then (G i).coeff (α i) j else 0) := by
  have h1 := poly_one_of_idealLattice hL
  have coeffs : Poly Γ fun i => (G i).coeff (α i) := by poly
  exact Fast.divide (poly_ideal_smul .self h𝔟 (poly_ideal hL) fg) h1 (by poly)
    fun i => fg_smul _ (fg i)

include one coeff hr h𝔟 in
private theorem feas_degreeOne [Routines] [Fast] (hL : Poly Γ L) (pos : ∀ i, 0 < r i) (fg : ∀ i, (L i).ideal.FG) :
    Feas Γ (pace := pace) ans fun i => degreeOne (twoIdeal (K i)) (G i) (L i) := by
  simp only [degreeOne, Alg.bind_eq]
  keep one
  keep ζ := Fast.unity one
  keep degrees := poly_degrees coeff hr ζ
  refine (feas_bezout (hr.toPoly.cons degrees)).bind (.ite (Poly.var.fst.eq (.const 1)).not (.pure .none) ?_)
  enter found hfound out, coprime
  keep α := poly_prod_pow one ζ (by poly) hr pos fun _ z hz => (unity_spec _ z).2 (Submonoid.subset_closure hz)
  exact .step _ (poly_divide coeff hr h𝔟 hL fg α).some

end

/-- Steps (ii) to (v). -/
private theorem feas_prepared [Routines] [Fast] {J : ∀ i, Fin (r i + 1) → Submodule (order (K i)) (K i)} {w : ∀ i, K i}
    (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => rank (K i) ^ 3) (h𝔟 : Poly Γ fun i => twoIdeal (K i))
    (hL : Poly Γ L) (hJ : Poly Γ J) (hw : Poly Γ w) (hs : Poly Γ s) (hr : PolyU Γ r)
    (h : ∀ i, Prepared (L i) (J i) (w i) (s i)) {b : Γ.ι → ℕ} (hb : PBd Γ b)
    (normalized : ∀ i, Normalized (2 ^ b i) (L i)) :
    Feas Γ (pace := pace) ans fun i => shortIn (J i (.last (r i)), w i) (twoIdeal (K i)) (s i) >>= fun ν =>
      degreeOne (twoIdeal (K i)) (graded (J i) (L i).weight (ν.getD 0)) (L i) := by
  have dim := bd_rank_of_cube hn
  have top : Poly Γ fun i => J i (.last (r i)) := by poly
  have invertible i : IdealLattice.Invertible (J i (.last (r i)), w i) := (h i).top_eq ▸ (h i).invertible.pow _
  refine .bind (feas_shortIn h1 (poly_idealLattice top hw (TableAlg.poly_inverse hw h1)) h𝔟 (poly_coe hs)
    invertible fun _ => cardQuot_twoIdeal_ne_zero) ?_
  refine feas_degreeOne (Fast.graded_one h1.weaken hn.weaken hr.weaken hJ.weaken (poly_inverse_weight hL).weaken ?_
    hb.weaken (fun p => ⟨(normalized _).one_mem, (normalized _).inner_le⟩) fun p => ?_)
    (Fast.graded_coeff hJ.weaken⁺ .var fun p => ?_) hr.weaken h𝔟.weaken hL.weaken (fun p => (h p.1).pos)
    fun p => (h p.1).invertible.fg
  · refine (Poly.var.option_getD (poly_zero_like h1).weaken).resize_small
      (small_tight_of_cube h1 hn (dim.mul (dim.add (dim.add (dim.mul (dim.add (hr.bd.mul hb))))))).weaken fun p => ?_
    have short := (h p.1).sure_top _ p.2.2
    have power := (normalized p.1).pow (r p.1)
    exact power.bounded.tight power.invertible short.mem
      ((short.inner_self power.invertible).trans_le (mod_cast Nat.lt_two_pow_self.le))
  · exact ⟨(h p.1).pos, (h p.1).invertible, (h p.1).sure_top _ p.2.2, (h p.1).powers⟩
  · exact ⟨(h p.1.1).pos, (h p.1.1).invertible, (h p.1.1).sure_top _ p.1.2.2, (h p.1.1).powers⟩

/-- The powers of a lattice in which `1` is short. -/
private theorem small_powers (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => rank (K i) ^ 3) (hr : PBd Γ r)
    {b : Γ.ι → ℕ} (hb : PBd Γ b) (h : ∀ i, Normalized (2 ^ b i) (L i)) :
    (Small Γ (fun i => Submodule (order (K i)) (K i)) fun i J => ∃ k ≤ r i, J = (L i).ideal ^ k) ∧
      Small Γ K fun i w => w = (L i).weight ^ r i := by
  have small := small_normalized_of_cube h1 hn ((bd_rank_of_cube hn).add (hr.mul hb))
  have power i (k : ℕ) (le : k ≤ r i) := ((h i).pow k).mono
    (Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (Nat.mul_le_mul_right (b i) le) _))
  exact ⟨small.of_leafCount_le fun i _ ⟨k, le, e⟩ => ⟨_, power i k le, e ▸ Nat.le_add_right ..⟩,
    small.of_leafCount_le fun i _ e => ⟨_, power i _ le_rfl, e ▸ (Nat.le_add_right ..).trans (Nat.le_add_left ..)⟩⟩

private theorem poly_sup_span_pow {β : ∀ i, K i} (hβ : Poly Γ β) (hr : PolyU Γ r) : Poly Γ fun i (j : Fin (r i + 1)) =>
    (1 ⊔ .span _ {β i ^ (j : ℕ)} : Submodule (order (K i)) (K i)) := by
  have whole := poly_frac_one hβ.ring_one_of
  refine .lam (by poly) (poly_module_sup whole.weaken (poly_frac_span ?_)
    (fun _ => fg_one) fun _ => Submodule.fg_span_singleton _)
  poly

/-- LS19, Proposition 14.6: the time is polynomial in `r` and the length of the input. The hypotheses `h1`, `hn` and
`length` follow from `hL` and `hε`; they are handed down to keep the degree of the time bound low. -/
theorem feas_descend [Routines] [Fast] (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => rank (K i) ^ 3)
    (h𝔟 : Poly Γ fun i => twoIdeal (K i)) (hL : Poly Γ L) (hr : PolyU Γ r) (hε : Poly Γ ε) (hs : Poly Γ s)
    (h : ∀ i, Descends (L i) (r i) (ε i) (s i)) {b : Γ.ι → ℕ} (hb : PBd Γ b)
    (length : ∀ i, (L i).inner (ε i) (ε i) ≤ (2 ^ b i : ℕ)) :
    Feas Γ (pace := pace) ans fun i => descend (twoIdeal (K i)) (L i) (r i) (ε i) (s i) := by
  have fg (i) : (L i).ideal.FG := (h i).invertible.fg
  have reduced :
      Small Γ (fun i => order (K i)) fun i t => ∀ j, |(basisZ (K i)).repr t j| < (2 ^ (rank (K i) + 1) : ℕ) :=
    (small_coHt h1 (enum_rank h1).un.un_succ.bd).of_leafCount_le fun i t ht =>
      ⟨t, coHt_of_repr fun j => mod_cast (ht j).le, le_rfl⟩
  refine .resize_sure ?_ reduced.option fun i => sure_descend_lt (h i)
  simp only [descend, Alg.bind_eq]
  have normalized i := normalized_scale (h i).invertible (h i).isUnit (h i).generates.mem (length i)
  have dim := bd_rank_of_cube hn
  have bits := (hb.mul dim).mul dim
  obtain ⟨ideals, weights⟩ := small_powers h1 hn hr.bd hb normalized
  have index i := index_le (h i).invertible (h i).generates (normalized i)
  refine .step_let ((poly_module_relIndex (poly_frac_span hε) (poly_ideal hL)
    (fun _ => Submodule.fg_span_singleton _) fg).resize_small (.nat_le_two_pow bits) index) ?_
  enter q hq isIndex
  refine .step_let (poly_generator_getD h1 hn (poly_ideal_span ((poly_one_order h1).ring_natCast hq)) hL
    (h · |>.invertible) (fun i => (h i).finite_index (isIndex i)) (bits.mul dim) fun i => ?_) ?_
  · rw [cardQuot_span_natCast, finrank_order, isIndex, pow_mul]
    exact Nat.pow_le_pow_left (index i) _
  enter e he isGenerator
  have powers i j := (isGenerator i).symm ▸ (h i).sup_span_pow (isIndex i) j
  keep inverse := TableAlg.poly_inverse hε h1
  keep I := (poly_scale_inverse hL hε inverse (fun i => (h i).isUnit) fg).resize_small
    (small_normalized_of_cube h1 hn hb) normalized
  keep w := ((poly_weight I).ring_pow hr).resize_small weights fun _ => rfl
  keep β := he.ring_mul inverse
  keep J := (poly_sup_span_pow β hr).resize_small (.pi (.fin (Poly.un_succ hr)) ideals) fun i j =>
    ⟨_, Nat.lt_succ_iff.1 j.2, powers i j⟩
  exact (feas_prepared (ans := ans) h1 hn h𝔟 I J w hs hr (fun i => (h i).prepared rfl rfl (powers i ·)) hb
    normalized :)

end Time

end QL.LS
