/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Chain
public import QL.LinAlg.Smith.Rectangular
import QL.LinAlg.Hermite.Algorithm
import QL.Num.Bits.Basic
public import QLStatement.P01.Lemmas.Five.Rings
public import QL.LinAlg.Canonical.Solve

/-! # Bases that are adapted to a subgroup `2𝔯 ⊆ 𝔮 ⊆ 𝔯`; strings of bits (Definition 35.4)

Only the additive groups matter here. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

variable {M : Type} [AddCommGroup M] {D : ℕ}

/-- `2𝔯 ⊆ 𝔮 ⊆ 𝔯`, and `𝔯` has rank `D`. -/
structure Adaptable (D : ℕ) (r q : Submodule ℤ M) : Prop where
  fg : r.FG
  rank : Module.finrank ℤ r = D
  le : q ≤ r
  two : (2 : ℤ) • r ≤ q

/-! ## The strings -/

/-- The number `a_t` in the string `b`: the sum of the `2^i` over the places `(t, i)` that hold the bit `1`. -/
@[expose] def bitsNum (κ : ℕ) (ε : Fin D → ℕ) {n : ℕ} (b : F2.V n) (t : Fin D) : ℕ :=
  ∑ k : Fin n, (places κ ε)[k.1]?.elim 0 fun p => if p.1 = t then (b k).val * 2 ^ p.2 else 0

/-- The string with the bit `β p` at the place `p`. -/
private def strOf (l : List (Fin D × ℕ)) (n : ℕ) (β : Fin D × ℕ → ZMod 2) : F2.V n := fun k => l[k.1]?.elim 0 β

theorem mem_places {κ : ℕ} {ε : Fin D → ℕ} {p : Fin D × ℕ} : p ∈ places κ ε ↔ p.2 < κ + 1 - ε p.1 := by
  obtain ⟨t, i⟩ := p
  simp [places]

private theorem nodup_places (κ : ℕ) (ε : Fin D → ℕ) : (places κ ε).Nodup :=
  List.nodup_flatMap.2 ⟨fun t _ => List.nodup_range.map fun _ _ h => (Prod.ext_iff.1 h).2,
    (List.nodup_finRange D).imp fun h => by simp [Function.onFun, List.disjoint_left, h.symm]⟩

private theorem exists_strOf {l : List (Fin D × ℕ)} (hl : l.Nodup) (b : F2.V l.length) :
    ∃ β, b = strOf l _ β :=
  ⟨Function.extend l.get b 0, funext fun k => by
    simpa [strOf] using ((List.nodup_iff_injective_get.1 hl).extend_apply b 0 k).symm⟩

/-- The number with the binary digits `c 0, …, c (w - 1)`. -/
private def num (w : ℕ) (c : ℕ → ZMod 2) : ℤ := ∑ i ∈ Finset.range w, (c i).val * 2 ^ i

private theorem num_eq (w : ℕ) (c : ℕ → ZMod 2) : num w c = (Nat.ofBits fun i : Fin w => c i = 1 : ℕ) := by
  have value : ∀ u : ZMod 2, u.val = (decide (u = 1)).toNat := by decide
  simp [num, Nat.ofBits_eq_sum, Finset.sum_range, value]

private theorem digit_num {w j : ℕ} (hj : j < w) (c : ℕ → ZMod 2) : ((num w c / 2 ^ j : ℤ) : ZMod 2) = c j := by
  have same : ∀ u v : ZMod 2, (u = 1 ↔ v = 1) → u = v := by decide
  have bit : Nat.ofBits (fun i : Fin w => c i = 1) / 2 ^ j % 2 = 1 ↔ c j = 1 :=
    decide_eq_decide.1 (Nat.testBit_eq_decide_div_mod_eq.symm.trans (Nat.testBit_ofBits_lt _ j hj))
  rw [← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd] at bit
  rw [num_eq]
  exact_mod_cast same _ _ bit

private theorem dvd_num_sub (w : ℕ) (a : ℤ) : 2 ^ w ∣ num w (fun i => (a / 2 ^ i : ℤ)) - a := by
  suffices num w (fun i => (a / 2 ^ i : ℤ)) = a - 2 ^ w * (a / 2 ^ w) from ⟨-(a / 2 ^ w), by rw [this]; ring⟩
  induction w with
  | zero => simp [num]
  | succ w ih =>
    rw [num, Finset.sum_range_succ, ← num, ih, ZMod.val_intCast, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity),
      Int.emod_def]
    push_cast
    ring

/-- Definition 35.4: the string `b` stands for the element `∑ t, a_t ε_t x_t`. -/
theorem ofBits_eq_sum (κ : ℕ) (x : Fin D → M) (ε : Fin D → ℕ) {n : ℕ} (b : F2.V n) :
    ofBits κ x ε b = ∑ t, (bitsNum κ ε b t * ε t) • x t := by
  simp only [ofBits, bitsNum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases (places κ ε)[k.1]? <;> simp [ite_smul]

private theorem bitsNum_strOf (κ : ℕ) (ε : Fin D → ℕ) (β : Fin D × ℕ → ZMod 2) (t) :
    bitsNum κ ε (strOf (places κ ε) (places κ ε).length β) t = num (κ + 1 - ε t) fun i => β (t, i) := by
  have e := Fin.sum_univ_fun_getElem (places κ ε) fun p => if p.1 = t then (β p).val * 2 ^ p.2 else 0
  simp only [bitsNum, strOf, Fin.is_lt, List.getElem?_eq_getElem, Option.elim_some, e]
  rw [← List.sum_toFinset _ (nodup_places κ ε), ← Finset.sum_filter, num]
  norm_cast
  refine Finset.sum_nbij' (·.2) (t, ·) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [mem_places]
  rintro _ _ h rfl
  exact h

private theorem ofBits_strOf (κ : ℕ) (x : Fin D → M) (ε : Fin D → ℕ) (β : Fin D × ℕ → ZMod 2) :
    ofBits κ x ε (strOf (places κ ε) (places κ ε).length β) =
      latticePoint x fun t => ε t * num (κ + 1 - ε t) fun i => β (t, i) := by
  simp only [ofBits_eq_sum, latticePoint_apply, ← natCast_zsmul, Nat.cast_mul, bitsNum_strOf, mul_comm]

/-- Definition 35.4: the bit at the place `(t, i)` is the binary digit `i` of `a_t`. -/
theorem digit_bitsNum {κ n : ℕ} {ε : Fin D → ℕ} (hn : n = (places κ ε).length) (b : F2.V n) (k : Fin n) {t i}
    (hk : (places κ ε)[k.1]? = some (t, i)) : ((bitsNum κ ε b t / 2 ^ i : ℕ) : ZMod 2) = b k := by
  subst hn
  obtain ⟨β, rfl⟩ := exists_strOf (nodup_places κ ε) b
  have := digit_num (mem_places.1 (List.mem_of_getElem? hk)) fun i => β (t, i)
  rw [← bitsNum_strOf] at this
  rw [strOf, hk]
  exact_mod_cast this

namespace Adapted

variable {r q : Submodule ℤ M} {x : Fin D → M} {ε : Fin D → ℕ} (h : Adapted r q x ε) {κ n : ℕ}
include h

omit h in
private theorem latPoint_eps (z : Fin D → ℤ) : latticePoint
    (fun t => ε t • x t) z = latticePoint x fun t => ε t * z t := by
  simp [latticePoint_apply, mul_comm, mul_smul]

private theorem mem_r {X : M} : X ∈ r ↔ ∃ z, latticePoint x z = X := h.span ▸ mem_span_iff_latticePoint

private theorem inj : Function.Injective (latticePoint x) := h.indep.fintypeLinearCombination_injective

private theorem latticePoint_mem {z : Fin D → ℤ} : latticePoint x z ∈ q ↔ ∀ t, (ε t : ℤ) ∣ z t := by
  rw [← h.span_smul, mem_span_iff_latticePoint]
  refine ⟨fun ⟨y, hy⟩ t => ⟨y t, (congrFun (h.inj ((latPoint_eps y).symm.trans hy)) t).symm⟩, fun e => ?_⟩
  choose y hy using e
  exact ⟨y, (latPoint_eps y).trans (congrArg _ (funext hy).symm)⟩

private theorem latPoint_mem_smul {z : Fin D → ℤ} {c : ℤ} : latticePoint x z ∈ c • r ↔ ∀ t, c ∣ z t := by
  refine ⟨fun ⟨Y, hY, e⟩ t => ?_, fun e => ?_⟩
  · obtain ⟨y, rfl⟩ := h.mem_r.1 hY
    exact ⟨y t, (congrFun (h.inj ((map_smul _ c y).trans e)) t).symm⟩
  · choose y hy using e
    exact ⟨_, h.mem_r.2 ⟨y, rfl⟩, (map_smul _ c y).symm.trans (congrArg _ (funext hy).symm)⟩

private theorem eps_pos (t) : (0 : ℤ) < ε t := by rcases h.eps t with e | e <;> simp [e]

private theorem eps_mul (hκ : 1 ≤ κ) (t) : ε t * 2 ^ (κ + 1 - ε t) = 2 ^ κ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  rcases h.eps t with e | e <;> simp [e, pow_succ']

private theorem two_pow_div (hκ : 1 ≤ κ) (t) : 2 ^ κ / ε t = 2 ^ (κ + 1 - ε t) := by
  rw [← h.eps_mul hκ t, Nat.mul_div_cancel_left _ (mod_cast h.eps_pos t)]

private theorem eps_mul' (hκ : 1 ≤ κ) (t) : (2 : ℤ) ^ κ = ε t * 2 ^ (κ + 1 - ε t) := mod_cast (h.eps_mul hκ t).symm

theorem le : q ≤ r := by
  intro X hX
  obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 (h.span_smul.ge hX)
  exact h.mem_r.2 ⟨_, (latPoint_eps z).symm⟩

theorem smul_mem (t) : ε t • x t ∈ q := h.span_smul.le (Submodule.subset_span ⟨t, rfl⟩)

theorem sum_mem (a : Fin D → ℕ) : ∑ t, (a t * ε t) • x t ∈ q :=
  q.sum_mem fun t _ => mul_smul (a t) _ (x t) ▸ nsmul_mem (h.smul_mem t) _

theorem two_le : (2 : ℤ) • r ≤ q := by
  intro X hX
  obtain ⟨z, rfl⟩ := h.mem_r.1 (Submodule.smul_le_self_of_tower _ _ hX)
  refine h.latticePoint_mem.2 fun t => .trans ?_ (h.latPoint_mem_smul.1 hX t)
  rcases h.eps t with e | e <;> simp [e]

theorem finrank_eq : Module.finrank ℤ r = D := by
  rw [← h.span, finrank_span_eq_card h.indep, Fintype.card_fin]

theorem intSolve_latticePoint (z : Fin D → ℤ) : intSolve x (latticePoint x z) = z :=
  h.inj (latticePoint_intSolve (mem_span_iff_latticePoint.2 ⟨z, rfl⟩))

/-- `2^D₂ = [𝔯 : 𝔮]`, where `D₂` is the number of the `t` with `ε_t = 2`. -/
theorem dimTwo_eq : dimTwo r q = (Finset.univ.filter fun t => ε t = 2).card := by
  rw [show r = LinearMap.range (latticePoint x) from Submodule.ext fun _ => h.mem_r]
  refine dimTwo_range _ _ fun z => h.latticePoint_mem.trans (forall_congr' fun t => ?_)
  rcases h.eps t with e | e <;> simp [e]

/-- `D₂ ≤ D`, as Theorem 36.3 asks. -/
theorem dimTwo_le : dimTwo r q ≤ D :=
  h.dimTwo_eq.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin D))

/-- The strings have `κ D - D₂` bits. -/
theorem length_places (hκ : 1 ≤ κ) : (places κ ε).length = κ * D - dimTwo r q := by
  have e : ∑ t, (κ + 1 - ε t + if ε t = 2 then 1 else 0) = ∑ _ : Fin D, κ :=
    Finset.sum_congr rfl fun t _ => by rcases h.eps t with e | e <;> simp [e]; omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← h.dimTwo_eq, Fin.sum_const, smul_eq_mul, mul_comm] at e
  simp [← e, places, Fin.sum_univ_def]

theorem ofBits_mem (b : F2.V n) : ofBits κ x ε b ∈ q := ofBits_eq_sum κ x ε b ▸ h.sum_mem _

/-- `0 ≤ a_t < 2^κ/ε_t` -/
theorem bitsNum_lt (hκ : 1 ≤ κ) (hn : n = (places κ ε).length) (b : F2.V n) (t) : bitsNum κ ε b t < 2 ^ κ / ε t := by
  subst hn
  obtain ⟨β, rfl⟩ := exists_strOf (nodup_places κ ε) b
  rw [h.two_pow_div hκ, Nat.cast_injective ((bitsNum_strOf ..).trans (num_eq ..))]
  exact Nat.ofBits_lt_two_pow _

theorem ofBits_toBits (hκ : 1 ≤ κ) (hn : n = (places κ ε).length) {X : M} (hX : X ∈ q) :
    ofBits κ x ε (toBits κ x ε n X) - X ∈ (2 : ℤ) ^ κ • r := by
  subst hn
  obtain ⟨z, rfl⟩ := h.mem_r.1 (h.le hX)
  rw [toBits, h.intSolve_latticePoint]
  refine (congrArg (· - _ ∈ _) (ofBits_strOf κ x ε _)).mpr
    (map_sub (latticePoint x) _ _ ▸ h.latPoint_mem_smul.2 fun t => ?_)
  obtain ⟨a, ha⟩ := h.latticePoint_mem.1 hX t
  simp only [Pi.sub_apply, ha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.mul_ediv_mul_of_pos _ _ (h.eps_pos _),
    ← mul_sub, h.eps_mul' hκ t]
  exact mul_dvd_mul_left _ (dvd_num_sub _ a)

/-- Numbers `0 ≤ a_t < 2^κ/ε_t` are determined by the class of `∑ t, a_t ε_t x_t` modulo `2^κ 𝔯`. -/
private theorem digits_unique (hκ : 1 ≤ κ) {a a' : Fin D → ℕ} (ha : ∀ t, a t < 2 ^ κ / ε t)
    (ha' : ∀ t, a' t < 2 ^ κ / ε t) (e : ∑ t, (a t * ε t) • x t - ∑ t, (a' t * ε t) • x t ∈ (2 : ℤ) ^ κ • r) :
    a = a' := funext fun t => by
  have coords (a : Fin D → ℕ) : ∑ t, (a t * ε t) • x t = latticePoint x fun t => ε t * a t := by
    simp [latticePoint_apply, ← natCast_zsmul, mul_comm]
  rw [coords, coords, ← map_sub, h.latPoint_mem_smul] at e
  have dvd := e t
  rw [Pi.sub_apply, ← mul_sub, h.eps_mul' hκ t, mul_dvd_mul_iff_left (h.eps_pos t).ne'] at dvd
  exact (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (mod_cast dvd)) (h.two_pow_div hκ t ▸ ha' t)
    (h.two_pow_div hκ t ▸ ha t)).symm

/-- Every class of `𝔮` modulo `2^κ 𝔯` has exactly one representative `∑ t, a_t ε_t x_t` with `0 ≤ a_t < 2^κ/ε_t`. -/
theorem existsUnique_digits (hκ : 1 ≤ κ) {X : M} (hX : X ∈ q) :
    ∃! a : Fin D → ℕ, (∀ t, a t < 2 ^ κ / ε t) ∧ ∑ t, (a t * ε t) • x t - X ∈ (2 : ℤ) ^ κ • r :=
  existsUnique_of_exists_of_unique ⟨_, h.bitsNum_lt hκ rfl _, ofBits_eq_sum κ x ε _ ▸ h.ofBits_toBits hκ rfl hX⟩
    fun _ _ ha ha' => h.digits_unique hκ ha.1 ha'.1 (sub_sub_sub_cancel_right _ _ X ▸ sub_mem ha.2 ha'.2)

/-- Distinct strings stand for distinct classes. -/
theorem eq_of_ofBits_sub_mem (hκ : 1 ≤ κ) (hn : n = (places κ ε).length) {b b' : F2.V n}
    (e : ofBits κ x ε b - ofBits κ x ε b' ∈ (2 : ℤ) ^ κ • r) : b = b' := funext fun k => by
  rw [ofBits_eq_sum, ofBits_eq_sum] at e
  have place := List.getElem?_eq_getElem (k.2.trans_eq hn)
  rw [← digit_bitsNum hn b k place, ← digit_bitsNum hn b' k place,
    h.digits_unique hκ (h.bitsNum_lt hκ hn b) (h.bitsNum_lt hκ hn b') e]

end Adapted

/-! ## The computation of an adapted basis from a Smith normal form (after Definition 35.4) -/

private theorem span_latPoint (y : Fin D → M) (A : Matrix (Fin D) (Fin D) ℤ) :
    Submodule.span ℤ (Set.range fun t => latticePoint y (A t)) = (rowSpan A).map (latticePoint y) := by
  rw [rowSpan, Submodule.map_span, ← Set.range_comp]; rfl

/-- PAPER. After Definition 35.4: let `A = U T V` be a Smith normal form of the matrix of a basis of `𝔮` with respect to
a basis `y` of `𝔯`. As `2𝔯 ⊆ 𝔮`, the rows of `V` give the `x_t`, the diagonal of `T` the `ε_t`. -/
theorem adapted_of_isSmith {r q : Submodule ℤ M} {y : Fin D → M} {U T V : Matrix (Fin D) (Fin D) ℤ}
    (indep : LinearIndependent ℤ y) (span : Submodule.span ℤ (Set.range y) = r)
    (span' : Submodule.span ℤ (Set.range fun t => latticePoint y ((U * T * V) t)) = q) (two : (2 : ℤ) • r ≤ q)
    (hU : IsUnit U.det) (hT : IsSmith T) (hV : IsUnit V.det) :
    Adapted r q (fun t => latticePoint y (V t)) fun t => (T t t).toNat := by
  have hV' := (isUnit_iff_isUnit_det _).2 hV
  have h₁ : LinearIndependent ℤ fun t => latticePoint y (V t) := (linearIndependent_rows_of_isUnit hV').map' _
    (LinearMap.ker_eq_bot.2 indep.fintypeLinearCombination_injective)
  have h₂ : Submodule.span ℤ (Set.range fun t => latticePoint y (V t)) = r := by
    rw [span_latPoint, (Submodule.eq_top_iff' (p := rowSpan V)).2 fun v =>
      Matrix.mem_span_row.2 (vecMul_surjective_iff_isUnit.2 hV' v), Submodule.map_top, Fintype.range_linearCombination,
        span]
  have h₃ : Submodule.span ℤ (Set.range fun t => T t t • latticePoint y (V t)) = q := by
    rw [← span', span_latPoint, Matrix.mul_assoc, show rowSpan (U * _) = rowSpan _ from span_row_mul_of_isUnit hU _,
      ← span_latPoint]
    congr 2 with t
    rw [← map_smul]
    refine congrArg _ (funext fun s => (Finset.sum_eq_single (f := fun k => T t k * V k s) t (fun k _ hk => ?_)
      (absurd (Finset.mem_univ _))).symm)
    rw [hT.zero t k (Fin.val_ne_of_ne hk.symm), zero_mul]
  refine ⟨h₁, h₂, fun t => ?_, .trans ?_ h₃⟩
  · obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h₃.ge (two
      (Submodule.smul_mem_pointwise_smul _ (2 : ℤ) _ (h₂.le (Submodule.subset_span ⟨t, rfl⟩)))))
    have e := h₁.fintypeLinearCombination_injective (a₁ := fun s => z s * T s s) (a₂ := Pi.single t 2)
      (by simpa [Fintype.linearCombination_apply, mul_smul, Pi.single_apply] using hz)
    have d : T t t ∣ 2 := Dvd.intro_left (z t) (by simpa using congrFun e t)
    have := Int.le_of_dvd two_pos d
    have := hT.nonneg t t
    have : T t t ≠ 0 := fun h => by simp [h] at d
    omega
  · congr 2 with t
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hT.nonneg t t)]

variable [ZGen M] [LawfulZGen M]

/-- The elements `x_t` for the groups `𝔮 ⊆ 𝔯`. -/
@[expose] noncomputable def adaptedBasis [∀ r ν, (smithTask r ν).Method] (D : ℕ) (r q : Submodule ℤ M) : Fin D → M :=
  basisFrom r (smithOf D r q)

/-- The numbers `ε_t` for the groups `𝔮 ⊆ 𝔯`. -/
@[expose] noncomputable def adaptedEps [∀ r ν, (smithTask r ν).Method] (D : ℕ) (r q : Submodule ℤ M) : Fin D → ℕ :=
  epsFrom (smithOf D r q)

namespace Adaptable

variable {r q : Submodule ℤ M} (h : Adaptable D r q)
include h

private theorem indep : LinearIndependent ℤ (rankBasis D r) := linearIndependent_rankBasis h.fg h.rank

private theorem span : Submodule.span ℤ (Set.range (rankBasis D r)) = r := span_rankBasis h.fg h.rank.le

theorem finrank_lower : Module.finrank ℤ q = D := by
  have := Module.Finite.iff_fg.2 h.fg
  refine ((Submodule.finrank_mono h.le).trans_eq h.rank).antisymm ?_
  have := Module.Finite.iff_fg.2 (h.fg.of_le h.le)
  have hy (t) : (2 : ℤ) • rankBasis D r t ∈ q := h.two (Submodule.smul_mem_pointwise_smul _ _ _ (rankBasis_mem h.fg t))
  have : LinearIndependent ℤ fun t => (⟨_, hy t⟩ : q) := .of_comp q.subtype (Fintype.linearIndependent_iff.2
    fun g hg t => by
      simpa using Fintype.linearIndependent_iff.1 h.indep (fun t => g t * 2) (by simpa [mul_smul] using hg) t)
  simpa using this.fintype_card_le_finrank

private theorem lower : Adaptable D q q :=
  ⟨h.fg.of_le h.le, h.finrank_lower, le_rfl, Submodule.smul_le_self_of_tower ..⟩

theorem latPoint_relMat (t) : latticePoint (rankBasis D r) (relMat D r q t) = rankBasis D q t :=
  latticePoint_intSolve (h.span.ge (h.le (rankBasis_mem h.lower.fg t)))

/-- After Definition 35.4: elements `x_t` and numbers `ε_t` as in the definition exist, and are computed from the Smith
normal form, whichever method finds it. -/
theorem adapted [method : ∀ r ν, (smithTask r ν).Method] : Adapted r q (adaptedBasis D r q) (adaptedEps D r q) := by
  obtain ⟨hU, hT, hV, e⟩ := (method D D).spec (relMat D r q) trivial
  refine adapted_of_isSmith h.indep h.span (.trans ?_ h.lower.span) h.two hU hT hV
  congr 2 with t
  rw [smithOf, Common.Search.run, e, h.latPoint_relMat]

/-- The determinant is the product of the `ε_t`, up to the sign. -/
private theorem abs_det_relMat : |(relMat D r q).det| = 2 ^ dimTwo r q := by
  obtain ⟨hU, hT, hV, e⟩ := smith_spec (relMat D r q)
  have diag : (smith (relMat D r q)).2.1 = diagonal fun t => (adaptedEps D r q t : ℤ) := by
    ext s t
    obtain rfl | ne := eq_or_ne s t
    · rw [diagonal_apply_eq, adaptedEps, epsFrom, smithOf, run_smithTask, Int.toNat_of_nonneg (hT.nonneg ..)]
    · rw [diagonal_apply_ne _ ne, hT.zero s t (Fin.val_ne_of_ne ne)]
  have eps (t) : (adaptedEps D r q t : ℤ) = 2 ^ if adaptedEps D r q t = 2 then 1 else 0 := by
    rcases h.adapted.eps t with e | e <;> simp [e]
  conv_lhs => rw [← e, det_mul, det_mul, abs_mul, abs_mul, Int.isUnit_iff_abs_eq.1 hU, Int.isUnit_iff_abs_eq.1 hV]
  rw [one_mul, mul_one, diag, det_diagonal, Finset.prod_congr rfl fun t _ => eps t, Finset.prod_pow_eq_pow_sum,
    h.adapted.dimTwo_eq, Finset.card_filter, abs_of_pos (by positivity)]

private theorem det_relMat_ne : (relMat D r q).det ≠ 0 :=
  abs_pos.1 (h.abs_det_relMat ▸ by positivity)

theorem vol_relMat_le : Smith.gramDet (relMat D r q) ≤ 2 ^ (2 * D) := by
  have dim : dimTwo r q ≤ D := h.adapted.dimTwo_le
  rw [Smith.gramDet_eq_sq_det h.det_relMat_ne, ← sq_abs, h.abs_det_relMat, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-! ## The elements `X_(j,t)` from a Hermite normal form (Step 3 of the proof of Theorem 36.3) -/

theorem spanGens_mem {μ : ℕ} (t : Fin μ) : spanGens D μ r q t ∈ r := by
  rw [spanGens, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.filter _ (List.finRange D))[t.1]? with
  | none => exact zero_mem _
  | some s => exact rankBasis_mem h.fg s

/-- The diagonal entries are positive, and their product is the index. -/
private theorem card_pivots_le : (Finset.univ.filter fun s => hnf (relMat D r q) s s ≠ 1).card ≤ dimTwo r q := by
  have ne := h.det_relMat_ne
  have form := isHNF_hnf (M := relMat D r q) (linearIndependent_rows_of_det_ne_zero ne)
  have entry (s) : (2 : ℤ) ^ (if hnf (relMat D r q) s s ≠ 1 then 1 else 0) ≤ hnf (relMat D r q) s s := by
    have : 0 < hnf (relMat D r q) s s := (isHNF_iff_id.1 form).pos s
    split <;> omega
  rw [← pow_le_pow_iff_right₀ (one_lt_two (α := ℤ)), Finset.card_filter, ← Finset.prod_pow_eq_pow_sum,
    ← h.abs_det_relMat, ← det_hnf ne, form.det_eq_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun s _ => entry s

/-- A row with the diagonal entry `1` expresses a member of the basis, modulo `𝔮`, by the later ones. -/
private theorem rankBasis_mem_sup {A : Submodule ℤ M} (pivots : ∀ s, hnf (relMat D r q) s s ≠ 1 → rankBasis D r s ∈ A)
    (s : Fin D) : rankBasis D r s ∈ A ⊔ q := by
  have indep : LinearIndependent ℤ (relMat D r q).row := linearIndependent_rows_of_det_ne_zero h.det_relMat_ne
  have form := isHNF_iff_id.1 (isHNF_hnf indep)
  have rows : Submodule.span ℤ (Set.range fun t => latticePoint (rankBasis D r) (hnf (relMat D r q) t)) = q := by
    rw [span_latPoint, rowSpan_hnf indep, ← span_latPoint, funext h.latPoint_relMat, h.lower.span]
  induction s using WellFoundedGT.induction with | ind s later =>
  by_cases one : hnf (relMat D r q) s s = 1
  · have row : latticePoint (rankBasis D r) (hnf (relMat D r q) s) ∈ A ⊔ q :=
      Submodule.mem_sup_right (rows.le (Submodule.subset_span ⟨s, rfl⟩))
    rw [latticePoint_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), one, one_smul] at row
    refine ((A ⊔ q).add_mem_iff_left (sum_mem fun t ht => ?_)).1 row
    obtain lt | gt := (Finset.ne_of_mem_erase ht).lt_or_gt
    · rw [form.zero s t lt, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (later t gt)
  · exact Submodule.mem_sup_left (pivots s one)

theorem span_spanGens {μ : ℕ} (hμ : dimTwo r q ≤ μ) : Submodule.span ℤ (Set.range (spanGens D μ r q)) ⊔ q = r := by
  refine le_antisymm (sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 h.spanGens_mem)) h.le)
    (h.span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2
      (h.rankBasis_mem_sup fun s pivot => Submodule.subset_span ?_))))
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (l := (List.finRange D).filter fun s => hnf (relMat D r q) s s ≠ 1)
    (a := s) (by simpa using pivot)
  refine ⟨⟨k, hk.trans_le (h.card_pivots_le.trans hμ)⟩, ?_⟩
  rw [spanGens, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, e]
  rfl

end Adaptable

end QL.Pair
