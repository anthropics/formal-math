/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Field.Order.TablePoly
import Mathlib.Algebra.Algebra.ZMod
public import QL.Algo.Field.Order.Table
public import QL.Algebra.Ring.Idempotent

/-! # The primitive idempotents of `A / p A` (for the task of LS19, Theorem 16.1)

An element `x` with `x ^ p = x` of a ring of characteristic `p` splits the ring into the parts on which `x` is one of
`0, …, p - 1`. Splitting `A / p A` by generators of the group of all such `x` gives the primitive idempotents. -/

public section

namespace QL.LS

open Matrix Module

variable {n : ℕ}

/-- The elements with `x ^ p ^ n ∈ L`, for an ideal `L` that contains `p`: the radical of `L`. -/
@[expose] noncomputable def radLat (t : Tab n n) (p : ℕ) (L : Submodule ℤ (Vec n)) : Submodule ℤ (Vec n) :=
  L.comap ((of fun k => powV t p (Pi.single k 1) (p ^ n))ᵀ : Mat n n).mulVecLin

/-- The elements with `x ^ p ≡ x` modulo `p`. -/
@[expose] noncomputable def fixedLat (t : Tab n n) (p : ℕ) : Submodule ℤ (Vec n) :=
  (colSpan ((p : ℤ) • (1 : Mat n n))).comap ((of fun k => powV t p (Pi.single k 1) p)ᵀ - 1 : Mat n n).mulVecLin

/-- The part of the idempotent `e` on which `v` has the value `c`. -/
@[expose] noncomputable def valuePart (t : Tab n n) (p : ℕ) (v e : Vec n) (c : ℕ) : Vec n :=
  modV p (mulV t e (oneV t - powV t p (v - (c : ℤ) • oneV t) (p - 1)))

/-- The idempotents in `l` are split according to the value of `v`. -/
@[expose] noncomputable def splitBy (t : Tab n n) (p : ℕ) (l : List (Vec n)) (v : Vec n) : List (Vec n) :=
  ((l.flatMap fun e => (List.range p).map (valuePart t p v e)).filter (· ≠ 0)).take n

/-- The primitive idempotents of `A / p A`. -/
@[expose] noncomputable def idems (t : Tab n n) (p : ℕ) : List (Vec n) :=
  (List.ofFn (zgen (fixedLat t p))).foldl (splitBy t p) [modV p (oneV t)]

/-! ## Idempotents in characteristic `p` -/

section CharP

open Polynomial

variable {B : Type} [CommRing B] {α : Type} {ψ : α → B} {l : List α}

/-- Orthogonal idempotents with the sum one. -/
private structure Splits (ψ : α → B) (l : List α) : Prop where
  sq : ∀ e ∈ l, ψ e * ψ e = ψ e
  orth : l.Pairwise fun e e' => ψ e * ψ e' = 0
  sum : (l.map ψ).sum = 1

private theorem Splits.filter (h : Splits ψ l) {q : α → Bool} (hq : ∀ e, ¬q e → ψ e = 0) : Splits ψ (l.filter q) := by
  refine ⟨fun e he => h.sq e (List.mem_of_mem_filter he), h.orth.filter _, ?_⟩
  rw [← h.sum]
  clear h
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : q a <;> simp [ha, ih, hq a]

/-- The idempotent of the part of the ring on which `x` has the value `c`, if `x ^ p = x`. -/
private def indicator (p : ℕ) (x : B) (c : ℕ) : B := 1 - (x - c) ^ (p - 1)

variable {p : ℕ} [hp : Fact p.Prime] [CharP B p] {x : B}

private theorem indicator_zmod (a : ZMod p) (c : ℕ) : indicator p a c = if a = c then 1 else 0 := by
  split_ifs with h
  · simp [indicator, h, Nat.sub_ne_zero_of_lt hp.out.one_lt]
  · rw [indicator, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 h), sub_self]

omit [CharP B p] in
/-- An identity that holds at all points of `𝔽_p` holds modulo `X ^ p - X`. -/
private theorem aeval_eq [Algebra (ZMod p) B] (h : x ^ p = x) {f g : (ZMod p)[X]} (same : ∀ a, f.eval a = g.eval a) :
    aeval x f = aeval x g := by
  have degree := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.out.one_lt
  have monic : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by simpa using hp.out.one_lt)
  have rest : (f - g) %ₘ (X ^ p - X) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun a => ?_) ?_
    · rw [← coe_aeval_eq_eval, aeval_modByMonic_eq_self_of_root (by simp)]
      simp [same]
    · exact (natDegree_modByMonic_lt _ monic fun one => hp.out.ne_zero (by simpa [one] using degree.symm)).trans_eq
        (degree.trans (ZMod.card p).symm)
  rw [← sub_eq_zero, ← map_sub, ← aeval_modByMonic_eq_self_of_root (q := X ^ p - X) (by simp [h]), rest, map_zero]

/-- The elements `indicator p x c` for `c < p` split the ring, and `x` is `c` on the part number `c`. -/
private theorem indicator_spec (h : x ^ p = x) : (∀ c, x * indicator p x c = c * indicator p x c) ∧
    (∀ c, indicator p x c * indicator p x c = indicator p x c) ∧
    (∀ c < p, ∀ c' < p, c ≠ c' → indicator p x c * indicator p x c' = 0) ∧
    ∑ c ∈ Finset.range p, indicator p x c = 1 := by
  let _ := ZMod.algebra B p
  let q (c : ℕ) : (ZMod p)[X] := indicator p X c
  have image (c) : aeval x (q c) = indicator p x c := by simp [q, indicator]
  have value (a : ZMod p) (c) : (q c).eval a = if a = c then 1 else 0 := by simp [q, ← indicator_zmod, indicator]
  have cast_eq {a : ZMod p} {c : ℕ} (lt : c < p) : a = c ↔ a.val = c :=
    ⟨fun e => e ▸ ZMod.val_cast_of_lt lt, fun e => e ▸ (ZMod.natCast_zmod_val a).symm⟩
  refine ⟨fun c => ?_, fun c => ?_, fun c lt c' lt' ne => ?_, ?_⟩
  · simpa [image] using aeval_eq h (f := (X : (ZMod p)[X]) * q c) (g := C (c : ZMod p) * q c)
      (by simp +contextual [value])
  · simpa [image] using aeval_eq h (f := q c * q c) (g := q c) (by simp [value])
  · simpa [image] using aeval_eq h (f := q c * q c') (g := 0)
      (by simp +contextual [value, cast_eq lt, cast_eq lt', ne.symm])
  · simpa [image] using aeval_eq h (f := ∑ c ∈ Finset.range p, q c) (g := 1) fun a => by
      rw [eval_finsetSum, Finset.sum_congr rfl fun c hc => (value a c).trans
        (if_congr (cast_eq (Finset.mem_range.1 hc)) rfl rfl)]
      simp [a.val_lt]

/-- Integers that are prime to `p` are not zero divisors. -/
private theorem dvd_of_intCast_mul {a : ℤ} (h : a * x = 0) (hx : x ≠ 0) : (p : ℤ) ∣ a :=
  by_contra fun ha => hx (((CharP.isUnit_intCast_iff hp.out).2 ha).mul_right_eq_zero.1 h)

private theorem Splits.flatMap (h : Splits ψ l) (hx : x ^ p = x) {g : α → ℕ → α}
    (hg : ∀ e c, ψ (g e c) = ψ e * indicator p x c) : Splits ψ (l.flatMap fun e => (List.range p).map (g e)) := by
  obtain ⟨-, idem, orth', sum⟩ := indicator_spec hx
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, he'⟩ := List.mem_flatMap.1 he
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 he'
    rw [hg, mul_mul_mul_comm, h.sq u hu, idem]
  · refine List.pairwise_flatMap.2 ⟨fun e _ => List.pairwise_map.2 ?_, h.orth.imp fun {e e'} orth u hu v hv => ?_⟩
    · refine List.nodup_range.pairwise_of_forall_ne fun c hc c' hc' ne => ?_
      rw [hg, hg, mul_mul_mul_comm, orth' c (List.mem_range.1 hc) c' (List.mem_range.1 hc') ne, mul_zero]
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hv
      rw [hg, hg, mul_mul_mul_comm, orth, zero_mul]
  · have sum_parts (e) : (((List.range p).map (g e)).map ψ).sum = ψ e := by
      rw [List.map_map, ← mul_one (ψ e), ← sum, Finset.mul_sum]
      simp only [← hg]
      rfl
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← h.sum]
    exact congrArg _ (List.map_congr_left fun e _ => sum_parts e)

variable (p) in
include hp in
/-- Nonzero orthogonal idempotents are linearly independent modulo `p`. -/
private theorem Splits.length_le {ψ : Vec n →+ B} {l : List (Vec n)} (h : Splits ψ l) (ne : ∀ e ∈ l, ψ e ≠ 0) :
    l.length ≤ n := by
  classical
  let _ := ZMod.algebra B p
  have independent := OrthogonalIdempotents.linearIndependent (F := ZMod p) (ε := fun j => ψ (l.get j))
    ⟨fun j => h.sq _ (l.get_mem j), fun k j hk => hk.lt_or_gt.elim (List.pairwise_iff_get.1 h.orth k j) fun lt =>
      (mul_comm ..).trans (List.pairwise_iff_get.1 h.orth j k lt)⟩
    fun j => ne _ (l.get_mem j)
  have inside (x) : ψ x ∈ Submodule.span (ZMod p) (Set.range fun i => ψ (Pi.single i 1)) := by
    rw [pi_eq_sum_univ' x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range.2 ⟨i, by congr⟩)) _
  simpa using (linearIndependent_le_span_aux' _ independent _ (Set.range_subset_iff.2 fun _ => inside _)).trans
    (Fintype.card_range_le _)

variable (p) in
include hp in
/-- An idempotent that acts on `e` as a scalar acts as zero or one. -/
private theorem mul_eq_zero_or_self {e f : B} {c : ℤ} (he : e ≠ 0) (hf : f * f = f) (h : e * f = c * e) :
    e * f = 0 ∨ e * f = e := by
  have killed : ((c * (c - 1) : ℤ) : B) * e = 0 := by
    push_cast
    linear_combination e * hf - (f + c - 1) * h
  rcases (Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd (dvd_of_intCast_mul (p := p) killed he) with dvd | dvd
  · left
    rw [h, (CharP.intCast_eq_zero_iff B p c).2 dvd, zero_mul]
  · have c_eq : (c : B) - 1 = 0 := mod_cast (CharP.intCast_eq_zero_iff B p _).2 dvd
    right
    linear_combination h + e * c_eq

end CharP

/-! ## The classes of vectors modulo `p` -/

variable {A : Type} [CommRing A] {b : Basis (Fin n) ℤ A} {p : ℕ}

/-- The class modulo `p`. -/
private noncomputable def cls (b : Basis (Fin n) ℤ A) (p : ℕ) : Vec n →+ A ⧸ Ideal.span {(p : A)} :=
  (Ideal.Quotient.mk _ : A →+* _).toAddMonoidHom.comp (el b).toAddMonoidHom

private theorem cls_apply (x : Vec n) : cls b p x = Ideal.Quotient.mk _ (el b x) := rfl

theorem mk_eq {u v : A} :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) u = Ideal.Quotient.mk _ v ↔ (p : A) ∣ u - v :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem mk_eq_zero {u : A} : Ideal.Quotient.mk (Ideal.span {(p : A)}) u = 0 ↔ (p : A) ∣ u :=
  Ideal.Quotient.eq_zero_iff_dvd ..

private theorem cls_eq_zero {x : Vec n} : cls b p x = 0 ↔ ∀ i, (p : ℤ) ∣ x i :=
  mk_eq_zero.trans (by simpa using dvd_el_iff (b := b) (x := x) (D := p))

private theorem cls_modV (x : Vec n) : cls b p (modV p x) = cls b p x := mk_eq.2 (dvd_el_modV p)

private theorem cls_mulV (x y : Vec n) : cls b p (mulV (tab b) x y) = cls b p x * cls b p y := by
  simp only [cls_apply, el_mulV, map_mul]

private theorem charP [Nontrivial A] (b : Basis (Fin n) ℤ A) [hp : Fact p.Prime] :
    CharP (A ⧸ Ideal.span {(p : A)}) p := by
  refine CharP.quotient A p fun unit => ?_
  obtain ⟨i⟩ := b.index_nonempty
  have dvd_one : (p : ℤ) ∣ 1 := by
    simpa using (cls_eq_zero (b := b) (x := Pi.single i 1)).1 (mk_eq_zero.2 unit.dvd) i
  exact hp.out.not_dvd_one (mod_cast dvd_one)

/-- The elements that act on `e` as integers, modulo `p`. -/
private noncomputable def scalars (b : Basis (Fin n) ℤ A) (p : ℕ) (e : Vec n) : Submodule ℤ (Vec n) :=
  (ℤ ∙ cls b p e).comap (LinearMap.mulLeft ℤ (cls b p e) ∘ₗ (cls b p).toIntLinearMap)

private theorem mem_scalars {e v : Vec n} : v ∈ scalars b p e ↔ ∃ c : ℤ, cls b p e * cls b p v = c * cls b p e := by
  simp [scalars, Submodule.mem_span_singleton, eq_comm]

private theorem scalars_le {e e' : Vec n} (dvd : cls b p e' ∣ cls b p e) : scalars b p e' ≤ scalars b p e := by
  obtain ⟨w, hw⟩ := dvd
  simp only [SetLike.le_def, mem_scalars]
  exact fun v ⟨c, hc⟩ => ⟨c, by rw [hw]; linear_combination w * hc⟩

variable [IsReduced A]

private theorem cls_oneV : cls b p (oneV (tab b)) = 1 := by simp only [cls_apply, el_oneV, map_one]

private theorem cls_powV (x : Vec n) (k : ℕ) : cls b p (powV (tab b) p x k) = cls b p x ^ k := by
  rw [cls_apply, mk_eq.2 (dvd_el_powV p k), map_pow, cls_apply]

private theorem cls_valuePart (v e : Vec n) (c : ℕ) :
    cls b p (valuePart (tab b) p v e c) = cls b p e * indicator p (cls b p v) c := by
  rw [valuePart, cls_modV, cls_mulV, map_sub, cls_powV, map_sub, map_zsmul, cls_oneV, zsmul_one, Int.cast_natCast,
    indicator]

/-! ## The computed idempotents are primitive -/

variable [Nontrivial A]

omit [IsReduced A] [Nontrivial A] in
private theorem mem_colSpan_iff {x : Vec n} : x ∈ colSpan ((p : ℤ) • (1 : Mat n n)) ↔ cls b p x = 0 := by
  simp only [cls_eq_zero, colSpan, LinearMap.mem_range, mulVecLin_apply, one_mulVec, smul_mulVec]
  refine ⟨fun ⟨y, hy⟩ i => ⟨y i, (congrFun hy i).symm⟩, fun dvd => ?_⟩
  choose y hy using dvd
  exact ⟨y, (funext hy).symm⟩

/-- The powers of the Frobenius map are computed on the basis. -/
private theorem cls_frobenius [hp : Fact p.Prime] (m : ℕ) (x : Vec n) :
    cls b p ((of fun k => powV (tab b) p (Pi.single k 1) (p ^ m))ᵀ *ᵥ x) = cls b p x ^ p ^ m := by
  have := charP (p := p) b
  rw [← iterateFrobenius_def]
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp only [mulVec_transpose, vecMul_eq_sum, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun k _ => congrArg _ ((cls_powV _ _).trans (by congr 2))

omit [Nontrivial A] in
theorem mem_radLat (hp : p.Prime) {J : Ideal A} (mem : (p : A) ∈ J) {L : Submodule ℤ (Vec n)}
    (hL : ∀ y, y ∈ L ↔ el b y ∈ J) {x : Vec n} : x ∈ radLat (tab b) p L ↔ el b x ^ p ^ n ∈ J := by
  have := Fact.mk hp
  rw [radLat, Submodule.mem_comap, hL]
  nontriviality A
  have power := J.mem_of_dvd (mk_eq.1 ((cls_frobenius (b := b) n x).trans
    (map_pow (Ideal.Quotient.mk _) (el b x) _).symm)) mem
  exact (J.sub_mem_iff_left power).symm.trans (iff_of_eq (congrArg (· ∈ J) (sub_sub_cancel ..)))

private theorem mem_fixedLat [hp : Fact p.Prime] {x : Vec n} : x ∈ fixedLat (tab b) p ↔ cls b p x ^ p = cls b p x := by
  have image := cls_frobenius (b := b) (p := p) 1 x
  rw [pow_one] at image
  rw [fixedLat, Submodule.mem_comap, mem_colSpan_iff (b := b), mulVecLin_apply, sub_mulVec, one_mulVec, map_sub,
    image, sub_eq_zero]

private theorem splitBy_spec [hp : Fact p.Prime] {l : List (Vec n)} (h : Splits (cls b p) l) {v : Vec n}
    (hv : v ∈ fixedLat (tab b) p) :
    Splits (cls b p) (splitBy (tab b) p l v) ∧ ∀ e ∈ splitBy (tab b) p l v,
      cls b p e ≠ 0 ∧ v ∈ scalars b p e ∧ ∃ e' ∈ l, cls b p e' ∣ cls b p e := by
  have := charP (p := p) b
  rw [mem_fixedLat] at hv
  set parts := (l.flatMap fun e => (List.range p).map (valuePart (tab b) p v e)).filter (· ≠ 0) with parts_def
  have splits : Splits (cls b p) parts :=
    (h.flatMap hv (cls_valuePart v)).filter fun e he => by rw [show e = 0 by simpa using he, map_zero]
  have each : ∀ e ∈ parts, cls b p e ≠ 0 ∧ v ∈ scalars b p e ∧ ∃ e' ∈ l, cls b p e' ∣ cls b p e := by
    intro e he
    obtain ⟨mem, ne⟩ := List.mem_filter.1 he
    obtain ⟨u, hu, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 mem
    refine ⟨fun cls_eq => of_decide_eq_true ne (funext fun i => ?_), mem_scalars.2 ⟨c, ?_⟩, u, hu, _,
      cls_valuePart v u c⟩
    · exact Int.emod_eq_zero_of_dvd (cls_eq_zero.1 ((cls_modV _).symm.trans cls_eq) i)
    · rw [cls_valuePart, Int.cast_natCast]
      linear_combination cls b p u * (indicator_spec hv).1 c
  have few : parts.length ≤ n := splits.length_le p fun e he => (each e he).1
  rw [splitBy, ← parts_def, List.take_of_length_le few]
  exact ⟨splits, each⟩

private theorem foldl_spec [hp : Fact p.Prime] (vs : List (Vec n)) (hv : ∀ v ∈ vs, v ∈ fixedLat (tab b) p) :
    Splits (cls b p) (vs.foldl (splitBy (tab b) p) [modV p (oneV (tab b))]) ∧
      ∀ e ∈ vs.foldl (splitBy (tab b) p) [modV p (oneV (tab b))], cls b p e ≠ 0 ∧ ∀ v ∈ vs, v ∈ scalars b p e := by
  have := charP (p := p) b
  have := CharP.nontrivial_of_char_ne_one (R := A ⧸ Ideal.span {(p : A)}) hp.out.ne_one
  induction vs using List.reverseRecOn with
  | nil =>
    have one : cls b p (modV p (oneV (tab b))) = 1 := by rw [cls_modV, cls_oneV]
    exact ⟨⟨by simp [one], by simp, by simp [one]⟩, by simp [one]⟩
  | append_singleton vs v ih =>
    obtain ⟨splits, old⟩ := ih fun u hu => hv u (by simp [hu])
    obtain ⟨splits', new⟩ := splitBy_spec splits (hv v (by simp))
    rw [List.foldl_append]
    refine ⟨splits', fun e he => ?_⟩
    obtain ⟨ne, acts, e', he', dvd⟩ := new e he
    refine ⟨ne, fun u hu => ?_⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact scalars_le dvd ((old e' he').2 u hu)
    · exact List.mem_singleton.1 hu ▸ acts

private theorem idems_spec [Fact p.Prime] : Splits (cls b p) (idems (tab b) p) ∧
    ∀ e ∈ idems (tab b) p, cls b p e ≠ 0 ∧ fixedLat (tab b) p ≤ scalars b p e := by
  have span_eq := span_ofFn_zgen (X := fixedLat (tab b) p) .of_finite
  obtain ⟨splits, each⟩ := foldl_spec (b := b) (p := p) _ fun v hv => span_eq.le (Submodule.subset_span hv)
  exact ⟨splits, fun e he => ⟨(each e he).1, span_eq.ge.trans (Submodule.span_le.2 (each e he).2)⟩⟩

theorem isPrimIdem_idems (hp : p.Prime) {e} (he : e ∈ idems (tab b) p) :
    IsPrimIdem (Ideal.Quotient.mk (.span {(p : A)}) (el b e)) := by
  have := Fact.mk hp
  have := charP (p := p) b
  obtain ⟨splits, each⟩ := idems_spec (b := b) (p := p)
  obtain ⟨ne, acts⟩ := each e he
  refine ⟨splits.sq e he, ne, fun f idem => ?_⟩
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective.comp (el b).surjective) f
  obtain ⟨c, hc⟩ := mem_scalars.1 (acts (mem_fixedLat.2 (IsIdempotentElem.pow_eq idem hp.ne_zero)))
  rw [mul_comm]
  exact mul_eq_zero_or_self p ne idem hc

theorem sum_idems (hp : p.Prime) : (p : A) ∣ ((idems (tab b) p).map (el b)).sum - 1 := by
  have := Fact.mk hp
  rw [← mk_eq, map_list_sum, List.map_map]
  exact (idems_spec (b := b) (p := p)).1.sum

/-! ## Size and time -/

/-- The lists that occur are short, and their entries are reduced. -/
private theorem foldl_splitBy_small (t : Tab n n) (hp : p ≠ 0) (vs : List (Vec n)) :
    (vs.foldl (splitBy t p) [modV p (oneV t)]).length ≤ n + 1 ∧
      ∀ x ∈ vs.foldl (splitBy t p) [modV p (oneV t)], ∀ j, |x j| ≤ p := by
  induction vs using List.reverseRecOn with
  | nil => simpa using abs_modV_le hp _
  | append_singleton vs v =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, splitBy]
    refine ⟨(List.length_take_le ..).trans (Nat.le_succ _), fun x hx => ?_⟩
    obtain ⟨e, -, he⟩ := List.mem_flatMap.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
    exact abs_modV_le hp _

theorem length_idems (t : Tab n n) (p : ℕ) : (idems t p).length ≤ n + 1 := by
  refine List.foldlRecOn (motive := fun l : List (Vec n) => l.length ≤ n + 1) _ _ (by simp) fun l _ v _ => ?_
  exact (List.length_take_le ..).trans n.le_succ

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {t : ∀ i, Tab (n i) (n i)}

private theorem poly_frobenius {k : Γ.ι → ℕ} (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i)) (hp : Poly Γ p)
    (hk : Poly Γ k) (h0 : ∀ i, p i ≠ 0) (ne : ∀ i, k i ≠ 0) :
    Poly Γ fun i => (of fun j => powV (t i) (p i) (Pi.single j 1) (k i))ᵀ :=
  have hn := ht.enum_of_fun
  .resize_small (by poly) (.matrix hn hn (.int_abs_le hp.int_natCast) (bd_matCells ht)) fun i j k =>
    abs_powV_le (t i) (h0 i) (ne i) _ j

theorem poly_radLat {L : ∀ i, Submodule ℤ (Vec (n i))} (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i))
    (hp : Poly Γ p) (h0 : ∀ i, p i ≠ 0) (hL : Poly Γ L) : Poly Γ fun i => radLat (t i) (p i) (L i) :=
  .int_comap_mulVecLin ht.enum_of_fun (poly_frobenius ht one hp (hp.nat_pow ht.enum_of_fun.un) h0
    fun i => pow_ne_zero _ (h0 i)) hL

/-- The prime is given in unary and in binary. -/
@[poly] theorem poly_idems_of_digits (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i)) (hp : PolyU Γ p)
    (prime : Poly Γ p) (h0 : ∀ i, p i ≠ 0) : Poly Γ fun i => idems (t i) (p i) := by
  have vectors : Small Γ (fun i => Vec (n i)) fun i x => ∀ j, |x j| ≤ p i :=
    .pi ht.enum_of_fun (.int_abs_le prime.int_natCast)
  have small : Small Γ (fun i => List (Vec (n i))) fun i l => l.length ≤ n i + 1 ∧ ∀ x ∈ l, ∀ j, |x j| ≤ p i :=
    vectors.list (by poly)
  have basis : Poly Γ fun i => List.ofFn (zgen (fixedLat (t i) (p i))) := by
    have frobenius := poly_frobenius ht one prime prime h0 h0
    have map := (frobenius.matrix_sub ((Poly.const 1).matrix_one ht.enum_of_fun)).resize_shape frobenius
      (.int_abs_le (prime.int_natCast.int_add (.const 1))) (fun i j k => (abs_sub ..).trans (add_le_add
        (abs_powV_le (t i) (h0 i) (h0 i) _ j) (by rw [one_apply]; split <;> simp))) (bd_matCells ht)
    have lattice : Poly Γ fun i => fixedLat (t i) (p i) := .int_comap_mulVecLin ht.enum_of_fun map
      (poly_colSpan_smul ht prime.int_natCast fun i => mod_cast (h0 i).bot_lt)
    refine .resize_small lattice.zgen_list small fun i => ⟨?_, List.forall_mem_ofFn_iff.2 fun k => ?_⟩
    · exact List.length_ofFn.trans_le (((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℤ)).trans (n i).le_succ)
    · refine abs_zgen_le (mod_cast (h0 i).bot_lt) (fun z => ?_) k
      exact Submodule.mem_comap.2 (map_smul (mulVecLin _) _ z ▸ smul_mem_colSpan ..)
  poly [idems, splitBy, valuePart]
  refine small.mono ?_
  rintro i _ ⟨vs, -, -, rfl⟩
  exact foldl_splitBy_small (t i) (h0 i) vs

theorem poly_idems (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i)) (hp : PolyU Γ p) (h0 : ∀ i, p i ≠ 0) :
    Poly Γ fun i => idems (t i) (p i) :=
  poly_idems_of_digits ht one hp hp.toPoly h0

end QL.LS
