/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Main.Component
public import QL.Cited.LS19.Unity.Basic
public import QL.Cited.LS19.Main.Graded
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import QL.Num.Prime.Totient

/-! # Generators of the group of roots of unity of a CM-order (the task of LS19, Proposition 14.4)

In a domain the roots of unity are read off the primitive idempotents of `K[X] / (X ^ r - 1)`; they form a cyclic
group. In general one takes the roots of unity of the domains `e A` that lie in `A`. -/

public section

namespace QL.LS

open Module Unity
open scoped Classical

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The order `A[X] / (X ^ r - 1)`. -/
@[expose] noncomputable def cyclicOrder (r : ℕ) : Graded K r := gradedOrder (fun _ => 1) 1 1

/-- The roots of unity of `A`, if `A` is a domain. -/
@[expose] noncomputable def domainUnity : List K :=
  let candidates := (List.range (periodBound K)).flatMap fun r =>
    (fieldIdems (cyclicOrder K (r + 2)).carrier).map fun ε => (r + 2 : ℕ) * (cyclicOrder K (r + 2)).coeff ε 1
  (candidates.filter fun ζ => ζ ∈ order K ∧ ζ * star ζ = 1).dedup

/-- A generator of the group of roots of unity of `A`, if `A` is a domain. -/
@[expose] noncomputable def domainGen : K :=
  ((domainUnity K).find? fun g => ∀ ζ ∈ domainUnity K, ∃ j < (domainUnity K).length, g ^ j = ζ).getD 1

/-- The generators of the groups `μ(e A)`, for the primitive idempotents `e` of `A_ℚ`. -/
@[expose] noncomputable def cyclicParts (i : Fin (fieldIdems K).length) : Cyclic K :=
  let e := Idem.of ((fieldIdems K).get i)
  ⟨e, Corner.extend e (domainGen (Corner e)), (domainUnity (Corner e)).length⟩

/-- Generators of `μ(A)`. -/
@[expose] noncomputable def unityGens : List (order K) :=
  List.ofFn fun j => toOrder (root (cyclicParts K) (zgen (exponents (cyclicParts K)) j))

variable {K} {ζ : K}

/-! ## Domains -/

theorem cyclicOrder_is {r : ℕ} (pos : 0 < r) : (cyclicOrder K r).Is 1 1 := by
  simpa [cyclicOrder] using
    gradedOrder_spec pos (IdealLattice.Invertible.one (K := K)) (by simpa using IdealLattice.short_one)

section Domain

variable [IsDomain (order K)]

/-- The roots of unity form a cyclic group of order at most `2 n²`. -/
private theorem exists_cyclic : ∃ (g : K) (w : ℕ), 0 < w ∧ w ≤ periodBound K ∧ orderOf g = w ∧
    ∀ ζ, ζ ∈ order K ∧ ζ * star ζ = 1 ↔ ∃ j < w, g ^ j = ζ := by
  have : CharZero (order K) := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ _)
  let H := CommGroup.torsion (order K)ˣ
  let f : H →* order K := (Units.coeHom _).comp H.subtype
  have inj : Function.Injective f := Units.val_injective.comp Subtype.val_injective
  have fin (u : H) : IsOfFinOrder (f u) := Units.isOfFinOrder_val.2 u.2
  have : Finite H := by
    have := (finite_norm_le (K := K) 1).to_subtype
    exact .of_injective (β := {a : order K | ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ 1})
      (fun u => ⟨f u, fun ψ => ((ψ.comp (order K).subtype).toMonoidHom.isOfFinOrder (fin u)).norm_eq_one.le⟩)
      fun _ _ e => inj (congrArg Subtype.val e)
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := H)
  have pos : 0 < orderOf g := orderOf_pos g
  have order_eq : orderOf (f g) = orderOf g := orderOf_injective f inj g
  refine ⟨f g, _, pos, ?_,
    (orderOf_injective (order K).subtype.toMonoidHom Subtype.val_injective _).trans order_eq,
    fun ζ => ⟨fun ⟨mem, norm⟩ => ?_, ?_⟩⟩
  · have totient : (orderOf g).totient ≤ rank K :=
      ((order_eq ▸ IsPrimitiveRoot.orderOf (f g)).totient_le_degree_minpoly.trans
      (minpoly.natDegree_le _)).trans_eq ((finrank_eq_card_basis (basisZ K)).trans (Fintype.card_fin _))
    exact (Nat.le_two_mul_totient_sq pos).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left totient 2))
  · have finite : IsOfFinOrder (⟨ζ, mem⟩ : order K) := isOfFinOrder_iff_mul_star.2 (Subtype.ext norm)
    obtain ⟨j, hj⟩ := hg ⟨finite.isUnit.unit, Units.isOfFinOrder_val.1 finite⟩
    refine ⟨_, Nat.mod_lt j pos, ?_⟩
    rw [← Subring.coe_pow, ← map_pow, pow_mod_orderOf, show g ^ j = _ from hj]
    rfl
  · rintro ⟨j, -, rfl⟩
    exact ⟨pow_mem (f g).2 j, congrArg Subtype.val (isOfFinOrder_iff_mul_star.1 (fin g).pow)⟩

private theorem idem_eq {c : K} (idem : c * c = c) : c = 0 ∨ c = 1 := by
  obtain ⟨d, pos, mem⟩ := exists_den c
  have zero : (⟨_, mem⟩ : order K) * (⟨_, mem⟩ - d) = 0 := Subtype.ext (by push_cast; linear_combination d * d * idem)
  simpa [Subtype.ext_iff, sub_eq_zero, (isUnit_natCast (K := K) pos).mul_right_eq_zero,
    (isUnit_natCast (K := K) pos).mul_eq_left] using zero

/-- If `ζ ^ r = 1`, then `(1 / r) ∑ (ζ X) ^ i` is a primitive idempotent of `K[X] / (X ^ r - 1)`. -/
private theorem Monomials.isPrimIdem {B : Type} [CommRing B] [StarRing B] [Algebra ℚ B] [Algebra K B] {r : ℕ} {X : B}
    {m : Basis (Fin r) K B} (h : Monomials 1 1 X m) (root : ζ ^ r = 1) :
    IsPrimIdem ((r : ℚ)⁻¹ • ∑ i : Fin r, ζ ^ (i : ℕ) • m i) := by
  have pos := h.period_pos
  set s := ∑ i : Fin r, ζ ^ (i : ℕ) • m i with hs
  have first : m.repr s ⟨0, pos⟩ = 1 := by simp [hs, Finsupp.single_apply]
  have fixed : ζ • X * s = s := by
    have period : (ζ • X) ^ r = 1 := by rw [smul_pow, root, h.top]
    have geom := mul_geom_sum (ζ • X) r
    rw [period, sub_self, sub_mul, one_mul, sub_eq_zero, Finset.sum_range] at geom
    simpa only [hs, h.apply, smul_pow] using geom
  have power (k : ℕ) : (ζ • X) ^ k * s = s := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, fixed, ih]
  have scalar (f : B) : ∃ c : K, f * s = c • s := by
    refine ⟨∑ i, m.repr f i * ζ ^ ((r - 1) * i), ?_⟩
    conv_lhs => rw [← h.sum_repr f, Finset.sum_mul]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← power i, smul_pow, ← smul_mul_assoc, smul_smul, mul_assoc, ← pow_add, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel pos, pow_mul, root, one_pow, mul_one]
  have ne : (r : ℚ) ≠ 0 := by positivity
  refine ⟨?_, fun zero => ?_, fun f idem => ?_⟩
  · have square : s * s = (r : ℚ) • s := by
      nth_rw 1 [hs, Finset.sum_mul]
      simp only [h.apply, ← smul_pow, power, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
    rw [IsIdempotentElem, smul_mul_smul_comm, square, smul_smul, mul_assoc, inv_mul_cancel₀ ne, mul_one]
  · rw [smul_eq_zero_iff_right (inv_ne_zero ne)] at zero
    exact zero_ne_one (Subtype.ext (by simpa [zero] using first) : (0 : order K) = 1)
  · obtain ⟨c, hc⟩ := scalar f
    have twice : (c * c) • s = c • s := by rw [mul_smul, ← hc, ← mul_smul_comm, ← hc, ← mul_assoc, idem.eq]
    rw [mul_smul_comm, hc]
    exact (idem_eq (by simpa [first] using congrArg (m.repr · ⟨0, pos⟩) twice)).imp (by simp [·]) (by simp [·])

theorem mem_domainUnity : ζ ∈ domainUnity K ↔ ζ ∈ order K ∧ ζ * star ζ = 1 := by
  simp only [domainUnity, List.mem_dedup, List.mem_filter, List.mem_map, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq]
  refine and_iff_right_of_imp fun unit => ?_
  obtain ⟨g, w, pos, le, rfl, powers⟩ := exists_cyclic (K := K)
  obtain ⟨j, -, rfl⟩ := (powers ζ).1 unit
  have root : (g ^ j) ^ (orderOf g - 2 + 2) = 1 := by
    obtain one | two : orderOf g = 1 ∨ 2 ≤ orderOf g := by omega
    · simp [orderOf_eq_one_iff.1 one]
    · rw [Nat.sub_add_cancel two, pow_right_comm, pow_orderOf_eq_one, one_pow]
  have is := cyclicOrder_is (K := K) (orderOf g - 2).succ.succ_pos
  have mono := is.monomials le_add_self .one (by simpa using IdealLattice.short_one)
  refine ⟨orderOf g - 2, by omega, _, (mem_iff_isPrimIdem (fun _ => isPrimIdem_of_mem) sum_fieldIdems _).2
    (mono.isPrimIdem root), ?_⟩
  rw [← is.repr_basis, map_rat_smul, Finsupp.smul_apply, Basis.repr_sum_self, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity), Fin.val_one, pow_one]

/-- `g` generates the list `l` of roots of unity. -/
private structure GeneratesList (g : K) (l : List K) : Prop where
  orderOf_eq : orderOf g = l.length
  pos : 0 < l.length
  le : l.length ≤ periodBound K
  mem : g ∈ order K
  powers : ∀ ζ ∈ l, ∃ j < l.length, g ^ j = ζ

private theorem domainGen_spec : GeneratesList (domainGen K) (domainUnity K) := by
  obtain ⟨g, w, pos, le, rfl, powers⟩ := exists_cyclic (K := K)
  simp only [← mem_domainUnity] at powers
  have length : (domainUnity K).length = orderOf g := by
    have nodup : ((List.range (orderOf g)).map (g ^ ·)).Nodup := List.nodup_range.map_on fun i hi j hj =>
      pow_injOn_Iio_orderOf (List.mem_range.1 hi) (List.mem_range.1 hj)
    simpa using ((List.perm_ext_iff_of_nodup (l₁ := domainUnity K) (List.nodup_dedup _) nodup).2 fun ζ =>
      (powers ζ).trans (by simp)).length_eq
  have g_mem : g ∈ domainUnity K := (powers g).2 ⟨1 % orderOf g, Nat.mod_lt _ pos, by simp⟩
  obtain ⟨γ, found⟩ : ∃ γ, (domainUnity K).find?
      (fun g => ∀ ζ ∈ domainUnity K, ∃ j < (domainUnity K).length, g ^ j = ζ) = some γ :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨g, g_mem, decide_eq_true fun ζ hζ => length ▸ (powers ζ).1 hζ⟩)
  have γ_mem : γ ∈ domainUnity K := List.mem_of_find?_eq_some found
  have generates := List.find?_some found
  rw [decide_eq_true_eq] at generates
  obtain ⟨k, -, hk⟩ := (powers γ).1 γ_mem
  obtain ⟨i, -, hi⟩ := generates g g_mem
  rw [domainGen, found, Option.getD_some]
  refine ⟨?_, length ▸ pos, length ▸ le, (mem_domainUnity.1 γ_mem).1, generates⟩
  exact length ▸ Nat.dvd_antisymm (hk ▸ orderOf_pow_dvd k) (by simpa only [hi] using orderOf_pow_dvd (x := γ) i)

end Domain

/-! ## The general case -/

private theorem isDomain_part {e : Idem K} (he : e.1 ∈ fieldIdems K) : IsDomain (order (Corner e)) := by
  have : Nontrivial (order (Corner e)) := ⟨1, 0, fun same => (isPrimIdem_of_mem he).ne_zero (by
    simpa using congrArg (fun y : order (Corner e) => Corner.incl e y) same)⟩
  have : NoZeroDivisors (order (Corner e)) := ⟨fun {y z} zero => by
    obtain ⟨_, a, ha, rfl⟩ := y
    obtain ⟨_, b, hb, rfl⟩ := z
    have zero_iff (x : K) : Corner.proj e x = 0 ↔ e * x = 0 := by
      rw [← map_zero (Corner.proj e), Corner.proj_eq_proj, mul_zero]
    simpa only [Subtype.ext_iff, Subring.coe_zero, RingHom.coe_coe, zero_iff] using
      mul_eq_zero_of_mem he ha hb ((zero_iff _).1 ((map_mul ..).trans (congrArg Subtype.val zero)))⟩
  exact NoZeroDivisors.to_isDomain _

private theorem coe_of_get (i) : (Idem.of ((fieldIdems K).get i)).1 = (fieldIdems K).get i :=
  Idem.coe_of (isPrimIdem_of_mem (List.get_mem ..)).idem

private theorem of_get_mem (i) : (Idem.of ((fieldIdems K).get i)).1 ∈ fieldIdems K := by
  rw [coe_of_get]
  exact List.get_mem ..

instance (i) : IsDomain (order (Corner (Idem.of ((fieldIdems K).get i)))) :=
  isDomain_part (of_get_mem i)

theorem model_cyclicParts : Model (cyclicParts K) where
  complete := by simpa only [cyclicParts, coe_of_get] using complete_fieldIdems
  gen_mem i := by
    obtain ⟨a, ha, e⟩ := Corner.mem_order_part.1 (domainGen_spec (K := Corner (Idem.of ((fieldIdems K).get i)))).mem
    exact ⟨a, ha, Corner.proj_eq_proj.1 (e.trans (Corner.proj_extend _).symm)⟩
  idem_mul_gen i j ne :=
    Corner.mul_extend (by simpa only [cyclicParts, coe_of_get] using complete_fieldIdems.ortho ne) _
  orderOf_gen i := (orderOf_injective _ Corner.extend_injective _).trans domainGen_spec.orderOf_eq
  pos _ := domainGen_spec.pos
  le _ := domainGen_spec.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left Corner.rank_le 2))

private theorem exists_root (mem : ζ ∈ order K) (norm : ζ * star ζ = 1) : ∃ x, root (cyclicParts K) x = ζ := by
  have component (i) := domainGen_spec.powers (Corner.proj (Idem.of ((fieldIdems K).get i)) ζ)
    (mem_domainUnity.2 ⟨Corner.mem_order_part.2 ⟨ζ, mem, rfl⟩, by rw [Corner.star_proj, ← map_mul, norm, map_one]⟩)
  choose j lt hj using component
  refine ⟨fun i => j i, ext_fieldIdems fun e he => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem he
  rw [← coe_of_get]
  refine (model_cyclicParts.idem_mul_root i _).trans (Corner.proj_eq_proj.1 ?_)
  rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt (b := (cyclicParts K i).period) (lt i), map_pow, ← hj]
  exact congrArg (· ^ j i) (Corner.proj_extend _)

/-- LS19, Proposition 14.4: the list generates the group of roots of unity. The defining relations are not computed;
Algorithm 14.5 does not read them. -/
theorem isOfFinOrder_iff_mem_closure (ζ : order K) : IsOfFinOrder ζ ↔ ζ ∈ Submonoid.closure {x | x ∈ unityGens K} := by
  have model := model_cyclicParts (K := K)
  have coe_gen (j) := coe_toOrder (model.mem_exponents.1 ((isBasis_zgen (Submodule.FG.of_finite)).mem j))
  have coe_iff {a : order K} : IsOfFinOrder (a : K) ↔ IsOfFinOrder a :=
    Function.Injective.isOfFinOrder_iff (f := (order K).subtype.toMonoidHom) Subtype.val_injective
  refine ⟨fun fin => ?_, fun mem => ?_⟩
  · obtain ⟨x, hx⟩ := exists_root ζ.2 (congrArg Subtype.val (isOfFinOrder_iff_mul_star.1 fin))
    have image : Set.range (fun j => root (cyclicParts K) (zgen (exponents (cyclicParts K)) j)) =
        (order K).subtype.toMonoidHom '' {x | x ∈ unityGens K} := by
      simp only [unityGens, List.mem_ofFn', Set.ofPred_mem_eq, ← Set.range_comp]
      exact congrArg _ (funext fun j => (coe_gen j).symm)
    obtain ⟨ζ', mem, same⟩ := (MonoidHom.map_mclosure ..).ge
      (image ▸ model.root_mem_closure (model.mem_exponents.2 (hx ▸ ζ.2)))
    exact Subtype.ext (same.trans hx) ▸ mem
  · induction mem using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      exact coe_iff.1 ((coe_gen j).symm ▸ model.isOfFinOrder_root _)
    | one => exact .one
    | mul _ _ _ _ ha hb => exact ha.mul hb

end QL.LS
