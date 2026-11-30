/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Trace
public import QL.Algo.Field.Order.Atoms
public import QL.Data.Basic.Grow
public import QL.Algebra.Ring.Corner

/-! # The primitive idempotents of `A_ℚ` and of `A` (the task of LS19, Proposition 18.5)

Those of `A_ℚ` are the atoms, divided by the discriminant. A primitive idempotent of `A` is the sum of those of `A_ℚ`
that cannot be separated from a given one by an element of `A`. -/

public section

namespace QL.LS

open Module

/-! ## The CM-order `e A` of an idempotent `e` of `A_ℚ` (LS19, Lemma 4.10)

The ring `e K`, with the unit element `e`, is held as the quotient `K / (1 - e)`. -/

section

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

namespace Corner

open QL.Corner

variable (e : Idem K)

instance : Star (Corner e) := ⟨fun y => proj e (star (incl e y))⟩

@[simp] theorem star_proj {e : Idem K} (x : K) : star (proj e x) = proj e (star x) := by
  change proj e (star (incl e (proj e x))) = _
  simp [star_eq_of_idem e.2]

instance : StarRing (Corner e) where
  star_involutive := proj_surjective.forall.2 fun x => by simp
  star_mul := proj_surjective.forall₂.2 fun x y => by rw [← map_mul, star_proj, star_mul, map_mul, star_proj, star_proj]
  star_add := proj_surjective.forall₂.2 fun x y => by rw [← map_add, star_proj, star_add, map_add, star_proj, star_proj]

/-- The group `e A ⊆ K`. -/
@[expose] noncomputable def lattice : Submodule ℤ K := .span ℤ (Set.range fun i => e * basisQ K i)

theorem fg_lattice : (lattice e).FG := Submodule.fg_span (Set.finite_range _)

variable {e}

theorem mem_lattice {x : K} : x ∈ lattice e ↔ ∃ a ∈ order K, e * a = x := by
  simp only [CMOrder.mem_order]
  rw [lattice, show (fun i => e * basisQ K i) = LinearMap.mulLeft ℤ e.1 ∘ basisQ K from rfl, Set.range_comp,
    ← Submodule.map_span]
  rfl

private theorem incl_proj_zgen (j) : incl e (proj e (zgen (lattice e) j)) = zgen (lattice e) j := by
  obtain ⟨a, -, ha⟩ := mem_lattice.1 ((isBasis_zgen (fg_lattice e)).mem j)
  rw [incl_proj, ← ha, ← mul_assoc, e.2.eq]

private theorem mem_span_iff {y : Corner e} :
    y ∈ Submodule.span ℤ (Set.range fun j => proj e (zgen (lattice e) j)) ↔ ∃ a ∈ order K, proj e a = y := by
  have image := map_eq_span_zgen (fg_lattice e) (proj e : K →+* Corner e).toAddMonoidHom.toIntLinearMap
  refine (Submodule.ext_iff.1 image y).symm.trans
    ⟨?_, fun ⟨a, ha, e⟩ => ⟨_, mem_lattice.2 ⟨a, ha, rfl⟩, by simpa using e⟩⟩
  rintro ⟨_, hx, rfl⟩
  obtain ⟨a, ha, rfl⟩ := mem_lattice.1 hx
  exact ⟨a, ha, by simp⟩

private theorem linearIndependent_proj : LinearIndependent ℚ fun j => proj e (zgen (lattice e) j) := by
  refine .of_comp (incl e) ?_
  simp only [Function.comp_def, incl_proj_zgen]
  exact (isBasis_zBasis (fg_lattice e)).indep

private theorem top_le_span : ⊤ ≤ Submodule.span ℚ (Set.range fun j => proj e (zgen (lattice e) j)) := by
  refine proj_surjective.forall.2 fun x _ => ?_
  obtain ⟨d, pos, mem⟩ := exists_den x
  have multiple : (d : ℚ) • proj e x ∈ Submodule.span ℤ (Set.range fun j => proj e (zgen (lattice e) j)) :=
    mem_span_iff.2 ⟨_, mem, by simp [Algebra.smul_def]⟩
  exact (Submodule.smul_mem_iff _ (by positivity)).1 (Submodule.span_le_restrictScalars ℤ ℚ _ multiple)

/-- The basis of `e K` that comes from the HNF basis of `e A`. -/
@[expose] noncomputable def basis (e : Idem K) : Basis (Fin (finrank ℤ (lattice e))) ℚ (Corner e) :=
  .mk (v := fun j => proj e (zgen (lattice e) j)) (by exact linearIndependent_proj) (by exact top_le_span)

variable (e) in
/-- LS19, Lemma 4.10 (i): `e A` is a CM-order. -/
noncomputable instance : CMOrder (Corner e) where
  rank := finrank ℤ (lattice e)
  order := (order K).map (proj e : K →+* Corner e)
  basis := basis e
  mem_order y := by
    rw [basis, Basis.coe_mk, mem_span_iff]
    rfl
  star_mem := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, CMOrder.star_mem a ha, (star_proj a).symm⟩
  reduced := inferInstance
  map_star ψ := proj_surjective.forall.2 fun x => by
    rw [star_proj]
    exact map_star_eq (ψ.comp (proj e : K →+* Corner e)) x

theorem mem_order_part {y : Corner e} : y ∈ order (Corner e) ↔ ∃ a ∈ order K, proj e a = y := .rfl

theorem basisQ_eq (j) : basisQ (Corner e) j = proj e (zgen (lattice e) j) :=
  Basis.mk_apply linearIndependent_proj top_le_span j

theorem incl_basisQ (j) : incl e (basisQ (Corner e) j) = zgen (lattice e) j := by rw [basisQ_eq, incl_proj_zgen]

theorem rank_le : rank (Corner e) ≤ rank K := by
  rw [← finrank_rat, ← finrank_rat]
  exact LinearMap.finrank_le_finrank_of_injective incl_injective

end Corner

end

/-! ## The lists of idempotents -/

open scoped Classical

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The primitive idempotents of `A_ℚ`. -/
@[expose] noncomputable def fieldIdems : List K :=
  (atoms (tab (basisZ K))).map fun η => (disc (tab (basisZ K)) : ℚ)⁻¹ • (el (basisZ K) η : K)

variable {K} in
/-- Some element of `A` is `1` on the components in `l` and `0` on the component `e`. -/
@[expose] def Separated (l : List K) (e : K) : Prop := l.sum ∈ Submodule.span (order K) {l.sum + e}

variable {K} in
/-- The components that cannot be separated from `e`. -/
@[expose] noncomputable def connectedTo (e : K) : List K :=
  saturate (fun l e' => e' ∈ l ∨ Separated l e') (fun _ => fieldIdems K) (fieldIdems K).length [e]

variable {K} in
/-- `x` as an element of `A`, if it lies there. -/
@[expose] noncomputable def toOrder (x : K) : order K := if h : x ∈ order K then ⟨x, h⟩ else 0

/-- The primitive idempotents of `A`. -/
@[expose]
noncomputable def primitiveIdems : List (order K) := ((fieldIdems K).map fun e => toOrder (connectedTo e).sum).dedup

variable {K} {e e' x : K}

theorem coe_toOrder (h : x ∈ order K) : (toOrder x : K) = x := by rw [toOrder, dite_eq_left h]

/-! ### The idempotents of `A_ℚ` -/

private theorem disc_cast_ne : (disc (tab (basisZ K)) : ℚ) ≠ 0 := Int.cast_ne_zero.2 disc_ne_zero

theorem isPrimIdem_of_mem (he : e ∈ fieldIdems K) : IsPrimIdem e := by
  obtain ⟨η, hη, rfl⟩ := List.mem_map.1 he
  exact (mem_atoms.1 hη).isPrimIdem exists_den disc_ne_zero

/-- The ring `e A` has no zero divisors. -/
theorem mul_eq_zero_of_mem (he : e ∈ fieldIdems K) {a b : K} (ha : a ∈ order K) (hb : b ∈ order K)
    (zero : e * (a * b) = 0) : e * a = 0 ∨ e * b = 0 := by
  obtain ⟨η, hη, rfl⟩ := List.mem_map.1 he
  have mem_iff (c : order K) : c ∈ Ideal.torsionOf _ _ (el (basisZ K) η) ↔
      (disc (tab (basisZ K)) : ℚ)⁻¹ • (el (basisZ K) η : K) * c = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (inv_ne_zero disc_cast_ne), mul_comm]
    exact Subtype.ext_iff
  simpa only [mem_iff] using (mem_atoms.1 hη).prime.mem_or_mem (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) ((mem_iff _).2 zero)

theorem nodup_fieldIdems : (fieldIdems K).Nodup :=
  (nodup_atoms _).map fun _ _ h => (el (basisZ K)).injective (Subtype.ext (smul_right_injective K
    (inv_ne_zero disc_cast_ne) h))

theorem sum_fieldIdems : (fieldIdems K).sum = 1 := sum_smul_atoms _

theorem complete_fieldIdems : CompleteOrthogonalIdempotents (fieldIdems K).get where
  idem _ := (isPrimIdem_of_mem (List.get_mem ..)).idem
  ortho _ _ ne := (isPrimIdem_of_mem (List.get_mem ..)).mul_eq_zero (isPrimIdem_of_mem (List.get_mem ..))
    (nodup_fieldIdems.get_inj_iff.not.2 ne)
  complete := (Fin.sum_univ_fun_getElem _ id).trans (by simpa using sum_fieldIdems)

/-- Elements are equal if all their components are. -/
theorem ext_fieldIdems {x y : K} (h : ∀ e ∈ fieldIdems K, e * x = e * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← sum_fieldIdems, ← List.map_id (fieldIdems K), ← List.sum_map_mul_right,
    ← List.sum_map_mul_right]
  exact congrArg _ (List.map_congr_left h)

/-! ### The idempotents of `A` -/

/-- An idempotent of `A` is `0` or `1` on each component. -/
private theorem mul_eq_zero_or_self (he : e ∈ fieldIdems K) {g : order K} (hg : g * g = g) : e * g = 0 ∨ e * g = e :=
  mul_comm e g ▸ (isPrimIdem_of_mem he).prim g (congrArg Subtype.val hg)

private theorem mul_sum {l : List K} (nodup : l.Nodup) (sub : l ⊆ fieldIdems K) (he : e ∈ fieldIdems K) :
    e * l.sum = if e ∈ l then e else 0 :=
  (isPrimIdem_of_mem he).mul_sum nodup fun _ h => isPrimIdem_of_mem (sub h)

private theorem separated_iff {l : List K} (nodup : l.Nodup) (sub : l ⊆ fieldIdems K) (he : e ∈ fieldIdems K)
    (new : e ∉ l) : Separated l e ↔ ∃ a ∈ order K, a * l.sum = l.sum ∧ a * e = 0 := by
  have orth : e * l.sum = 0 := by simpa [new] using mul_sum nodup sub he
  rw [Separated, Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, mem, fixes, kills⟩ => ⟨⟨a, mem⟩, ?_⟩⟩
  all_goals rw [Subring.smul_def, smul_eq_mul] at *
  · have kills : a * e = 0 := by linear_combination e * ha - a * (isPrimIdem_of_mem he).idem.eq + (1 - a) * orth
    exact ⟨a, a.2, by linear_combination ha - kills, kills⟩
  · linear_combination fixes + kills

private theorem self_mem_connectedTo : e ∈ connectedTo e := prefix_saturate.subset (by simp)

section
variable (he : e ∈ fieldIdems K)
include he

private theorem connectedTo_spec : (connectedTo e).Nodup ∧ connectedTo e ⊆ fieldIdems K ∧
    ∀ g : order K, g * g = g → e * g = e → g * (connectedTo e).sum = (connectedTo e).sum := by
  refine saturate_induction (P := fun l => l.Nodup ∧ l ⊆ fieldIdems K ∧
    ∀ g : order K, g * g = g → e * g = e → g * l.sum = l.sum) (by simp [he, mul_comm]) ?_
  rintro l ⟨nodup, sub, fixed⟩ c hc new
  rw [not_or] at new
  refine ⟨by simpa [List.nodup_append, nodup] using fun a ha (same : a = c) => new.1 (same ▸ ha), by simp [sub, hc],
    fun g hg above => ?_⟩
  have on_c : c * g = c := (mul_eq_zero_or_self hc hg).resolve_left fun kills =>
    new.2 ((separated_iff nodup sub hc new.1).2 ⟨g, g.2, fixed g hg above, (mul_comm ..).trans kills⟩)
  rw [List.sum_append, List.sum_singleton, mul_add, fixed g hg above, mul_comm, on_c]

private theorem separated_of_notMem (he' : e' ∈ fieldIdems K) (new : e' ∉ connectedTo e) :
    Separated (connectedTo e) e' := by
  obtain ⟨nodup, sub, -⟩ := connectedTo_spec he
  have short := (nodup.subperm sub).length_le
  unfold connectedTo at short new ⊢
  obtain long | closed :=
    length_saturate_or (old := fun l e' => e' ∈ l ∨ Separated l e') (cands := fun _ => fieldIdems K)
    (T := [e]) (n := (fieldIdems K).length)
  · simp [long] at short
  · exact (closed e' he').resolve_left new

private theorem sum_connectedTo_mem : (connectedTo e).sum ∈ order K := by
  obtain ⟨nodup, sub, -⟩ := connectedTo_spec he
  choose! a mem fixes kills using fun e' (he' : e' ∈ fieldIdems K ∧ e' ∉ connectedTo e) =>
    (separated_iff nodup sub he'.1 he'.2).1 (separated_of_notMem he he'.1 he'.2)
  let others := (fieldIdems K).toFinset.filter (· ∉ connectedTo e)
  have mem_others {c} : c ∈ others ↔ c ∈ fieldIdems K ∧ c ∉ connectedTo e := by simp [others]
  have fixed : (∏ c ∈ others, a c) * (connectedTo e).sum = (connectedTo e).sum :=
    Finset.prod_induction a (fun z => z * (connectedTo e).sum = (connectedTo e).sum)
      (fun x y hx hy => by rw [mul_assoc, hy, hx]) (one_mul _) fun c hc => fixes c (mem_others.1 hc)
  have product : (connectedTo e).sum = ∏ c ∈ others, a c := ext_fieldIdems fun c hc => by
    by_cases inside : c ∈ connectedTo e
    · have on_c : c * (connectedTo e).sum = c := by simpa [inside] using mul_sum nodup sub hc
      linear_combination -c * fixed + (∏ c ∈ others, a c) * on_c
    · rw [mul_sum nodup sub hc, ite_eq_right inside, ← Finset.mul_prod_erase _ _ (mem_others.2 ⟨hc, inside⟩),
        ← mul_assoc, mul_comm c, kills c ⟨hc, inside⟩, zero_mul]
  exact product ▸ prod_mem fun c hc => mem c (mem_others.1 hc)

private theorem mul_sum_connectedTo : e * (connectedTo e).sum = e := by
  obtain ⟨nodup, sub, -⟩ := connectedTo_spec he
  simpa [self_mem_connectedTo] using mul_sum nodup sub he

/-- The sum of the components that cannot be separated from `e` is a primitive idempotent of `A`. -/
private theorem primitive_connectedTo {f : order K} (hf : f = toOrder (connectedTo e).sum) : IsPrimIdem f := by
  obtain ⟨nodup, sub, least⟩ := connectedTo_spec he
  have coe_f : (f : K) = (connectedTo e).sum := hf ▸ coe_toOrder (sum_connectedTo_mem he)
  refine ⟨Subtype.ext (ext_fieldIdems fun c hc => ?_), fun zero => (isPrimIdem_of_mem he).ne_zero ?_, fun g hg => ?_⟩
  · rw [Subring.coe_mul, coe_f, ← mul_assoc, mul_sum nodup sub hc]
    split_ifs with inside
    exacts [by simpa [inside] using mul_sum nodup sub hc, zero_mul _]
  · rw [← mul_sum_connectedTo he, ← coe_f, zero, Subring.coe_zero, mul_zero]
  rw [← coe_f] at least
  refine (mul_eq_zero_or_self he hg).imp (fun kills => Subtype.ext ?_) fun fixes => Subtype.ext (least g hg fixes)
  have := least (1 - g) hg.one_sub (by push_cast; linear_combination -kills)
  push_cast at this ⊢
  linear_combination -this

end

theorem nodup_primitiveIdems : (primitiveIdems K).Nodup := List.nodup_dedup _

private theorem sum_eq_one {l : List (order K)} (nodup : l.Nodup) (prim : ∀ f ∈ l, IsPrimIdem f)
    (all : ∀ e ∈ fieldIdems K, toOrder (connectedTo e).sum ∈ l) : l.sum = 1 := by
  refine Subtype.ext (ext_fieldIdems fun e he => ?_)
  obtain ⟨f, hf⟩ : ∃ f, f = toOrder (connectedTo e).sum := ⟨_, rfl⟩
  have primitive := primitive_connectedTo he hf
  have below : e * f = e := by rw [hf, coe_toOrder (sum_connectedTo_mem he), mul_sum_connectedTo he]
  have on_sum : f * l.sum = f := (primitive.mul_sum nodup prim).trans (ite_eq_left (hf ▸ all e he))
  rw [← below, mul_assoc, ← Subring.coe_mul, on_sum, Subring.coe_one, mul_one]

/-- Primitive idempotents in the words of the paper. -/
theorem isPrimIdem_iff {R : Type} [CommRing R] {f : R} :
    IsPrimIdem f ↔ f ≠ 0 ∧ f * f = f ∧ ∀ g, g * g = g → f * g = 0 ∨ f * g = f :=
  ⟨fun h => ⟨h.ne_zero, h.idem, fun g hg => mul_comm g f ▸ h.prim g hg⟩,
    fun h => ⟨h.2.1, h.1, fun g hg => mul_comm f g ▸ h.2.2 g hg⟩⟩

theorem mem_primitiveIdems {f : order K} :
    f ∈ primitiveIdems K ↔ f ≠ 0 ∧ f * f = f ∧ ∀ g, g * g = g → f * g = 0 ∨ f * g = f := by
  have prim (g) (hg : g ∈ primitiveIdems K) : IsPrimIdem g :=
    have ⟨_, he, same⟩ := List.mem_map.1 (List.mem_dedup.1 hg)
    primitive_connectedTo he same.symm
  exact (mem_iff_isPrimIdem prim (sum_eq_one nodup_primitiveIdems prim fun e he =>
    List.mem_dedup.2 (List.mem_map_of_mem he)) f).trans isPrimIdem_iff

/-- The primitive idempotents of `A` have the sum `1` (LS19, proof of Lemma 4.10). -/
theorem sum_eq_one_of_primitive {l : List (order K)} (nodup : l.Nodup)
    (mem : ∀ f, f ∈ l ↔ f ≠ 0 ∧ f * f = f ∧ ∀ g, g * g = g → f * g = 0 ∨ f * g = f) : l.sum = 1 :=
  sum_eq_one nodup (fun f hf => isPrimIdem_iff.2 ((mem f).1 hf)) fun _ he =>
    (mem _).2 (isPrimIdem_iff.1 (primitive_connectedTo he rfl))

end QL.LS
