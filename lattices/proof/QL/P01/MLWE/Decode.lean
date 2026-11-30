/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MLWE.Lattice
public import QL.P01.MLWE.Rounded
public import QL.P01.MLWE.EndNumbers
public import QL.P01.MLWE.Basis
import QL.P01.Decode.Lattice.VJ
import QL.P01.Decode.Radius
public import QL.Algo.Lattice.Given.Filtration
import QL.LinAlg.Form.Rational

/-! # Decodable instances and the algorithm of Corollary 12.2

The probabilistic half of Theorems C and 9.1: except with the stated probability the lattice has no dense
sublattice and `(s, e)` lies within the radius. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open Euclid

section

open Real MeasureTheory ProbabilityTheory

/-- `nd_min(Λ_A^ω) > γ₀ ϱ` and `‖(s, e)‖_ω ≤ ϱ`. -/
structure Decodable {n q d m : ℕ} [NeZero n] (ω γ₀ ϱ : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n) : Prop where
  sparse : ENNReal.ofReal (γ₀ * ϱ) < extendedMinNormalizedDet (latA ω A)
  short : normW ω s e ≤ ϱ

variable {a q d m : ℕ} [NeZero q]

section
variable (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω γ₀ η ϱ t₀ : ℝ} (hω : 1 ≤ ω) (hη : 0 < η) (ht : IsT0 a q t₀)
  (hl : LargeModulus (2 ^ a) q d m ω t₀)
include hd hm hq hω hη ht hl

/-- `nd_min(Λ_A^ω) > e^(-η) nd(Λ_A^ω)` for most `A`. -/
theorem prob_ndMin_le_nd : (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real
    {A | extendedMinNormalizedDet (latA ω A) ≤ .ofReal (exp (-η) * normalizedDet (latA ω A))} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ)) := by
  have hω0 : 0 < ω := one_pos.trans_le hω
  refine le_trans (measureReal_mono ?_) (almost hd hm hq hω ht hl hη)
  intro A hA ⟨_, lt_first, _⟩
  have hM := isModLat_latA (NeZero.ne q) hω0.ne' A
  have ne_bot : latA ω A ≠ ⊥ := mt hM.isLat.rk_eq_zero_iff.2 (hM.rk_eq ▸ by simp; omega)
  rw [Set.mem_ofPred_eq, ← hM.isLat.ndj_one ne_bot, nd_latA (by omega) (NeZero.ne q) hω0] at hA
  exact ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).2 lt_first).not_ge hA

/-- Proof of Theorem C (a), the lattice. -/
theorem prob_ndMin_le (hϱ : IsRadius q d m ω γ₀ η ϱ) :
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | extendedMinNormalizedDet (latA ω A) ≤
      ENNReal.ofReal (γ₀ * ϱ)} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) := by
  have radius_lt : γ₀ * ϱ < exp (-(η / 5)) * lamq d m q ω :=
    hϱ.ge.trans_lt (mul_lt_mul_of_pos_right (exp_lt_exp.2 (by linarith)) (lamq_pos (NeZero.ne q) (by positivity)))
  refine le_trans (measureReal_mono fun A hA => le_trans hA (ENNReal.ofReal_le_ofReal ?_))
    (prob_ndMin_le_nd hd hm hq hω (by positivity) ht hl)
  exact nd_latA (by omega) (NeZero.ne q) (one_pos.trans_le hω) A ▸ radius_lt.le

end

omit [NeZero q] in
/-- PAPER. Overview (decoding and Module-LWE), on Proposition 12.7 for `ω = 1`: `nd_min(Λ_A) > e^(-η) nd(Λ_A)`, except
for a fraction of at most `12 (3/2)^k log(2q) e^(-η n)` of the matrices `A`. -/
theorem card_ndMin_le_nd (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {η t₀ : ℝ} (hη : 0 < η) (ht : IsT0 a q t₀)
    (hl : LargeModulus (2 ^ a) q d m 1 t₀) :
    (Nat.card {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q) | ¬.ofReal (exp (-η) * normalizedDet (latA 1 A)) <
      extendedMinNormalizedDet (latA 1 A)} /
      Nat.card (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) : ℝ) ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ)) := by
  have : NeZero q := ⟨by omega⟩
  simpa only [← unif_real, not_lt] using prob_ndMin_le_nd hd hm hq le_rfl hη ht hl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : ErrParams}
  {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)} {s : Ω → Fin d → Negacyclic ℤ (2 ^ a)}
  {e : Ω → Fin m → Negacyclic ℤ (2 ^ a)} {γ₀ η ϱ t₀ : ℝ}

private theorem prob_not_decodable_le (ht : IsT0 a q t₀) (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω : ℝ} (hω : 1 ≤ ω)
    (hη : 0 < η) (hA : HasLaw A (unif _) P) (hl : LargeModulus (2 ^ a) q d m ω t₀)
    (hϱ : IsRadius q d m ω γ₀ η ϱ) {b : ℝ} (h : P.real {x | ϱ ≤ normW ω (s x) (e x)} ≤ b) :
    P.real {x | ¬Decodable ω γ₀ ϱ (A x) (s x) (e x)} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) + b := by
  refine le_trans (measureReal_mono fun x hx => ?_) ((measureReal_union_le _ _).trans (add_le_add
    ((hA.measureReal_eq .of_discrete).trans_le (prob_ndMin_le hd hm hq hω hη ht hl hϱ)) h))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
  exact hx ⟨hn.1, hn.2.le⟩

/-- Theorem C (a), the probability. -/
theorem prob_not_decodable (ht : IsT0 a q t₀) (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) (hγ : 1 < γ₀)
    (hη : 0 < η) (hA : HasLaw A (unif _) P) (h : IndepCoef P E s e)
    (hl : LargeModulus (2 ^ a) q d m E.ω t₀) (hϱ : IsRadius q d m E.ω γ₀ η ϱ)
    (hr : SmallRate (2 ^ a) q d m E γ₀ η) :
    P.real {x | ¬Decodable E.ω γ₀ ϱ (A x) (s x) (e x)} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
        exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / E.B₀ ^ 4) + pZero P E s e := by
  rw [add_assoc]
  exact prob_not_decodable_le ht hd hm hq E.scaling.one_le hη hA hl hϱ
    (prob_radius_le_normW h (by omega) (NeZero.ne q) (by positivity) hη hr hϱ)

/-- Theorem C (c), the probability; `e` is the paper's `e'`. -/
theorem prob_not_decodable_rounded (hd : 1 ≤ d) (hm : 1 ≤ m) (ha : 1 ≤ a) (hq : q.Prime)
    (hγ : 1 < γ₀) (hη : 0 < η) (hA : HasLaw A (unif _) P) {χ : ZMod q → ℤ} (h : RoundedHyp P E χ A s e)
    (hl : LargeModulus (2 ^ a) q d m E.ω (tZero (2 ^ a))) (hϱ : IsRadius q d m E.ω γ₀ η ϱ)
    (hr : SmallRate (2 ^ a) q d m E γ₀ η) :
    P.real {x | ¬Decodable E.ω γ₀ ϱ (A x) (s x) (roundedErr χ (A x) (s x) (e x))} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
        2 * exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / (2 * E.B₀ ^ 4)) + P.real {x | s x = 0} := by
  rw [add_assoc]
  exact prob_not_decodable_le (isT0_tZero hq.ne_zero) hd hm hq.two_le E.scaling.one_le hη hA hl hϱ
    (prob_radius_le_normW_rounded ha hq hA h (by omega) (by positivity) hη hr hϱ)

/-- The count of the trusted statements: for all tables `A` but a fraction `2^(-n / probK η)`, `nd_min(Λ_A) > γ₀ ϱ`. -/
theorem count_ndMin_le {D a q : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) {η : ℚ} (hη : 0 < η)
    (ha : fromN (D + m) η ≤ 2 ^ a) (hq : 2 ≤ q) (hqa : (7 * a + 20) ^ (3 * (D + m)) ≤ q) (hL : q.log2 ≤ 2 ^ a)
    (hϱ : IsRadius q D m 1 γ₀ η ϱ) (p : (Fin (m * D) → Fin (2 ^ a) → Fin q) → Prop)
    (hp : ∀ A, p A → extendedMinNormalizedDet (latA 1 (matOfRows (D := D) q (.of fun i t => ((A i t : ℕ) : ℤ)))) ≤
      .ofReal (γ₀ * ϱ)) :
    2 ^ 2 ^ a * Nat.card {A // p A} ^ probK η ≤ (q ^ (m * D * 2 ^ a)) ^ probK η :=
  have : NeZero q := ⟨by omega⟩
  count_le hη ha hq hL (prob_ndMin_le hD hm hq le_rfl (by exact_mod_cast hη) (isT0_tZero (NeZero.ne q))
    (largeModulus_of_pow_le hD hm ((Nat.pow_le_pow_iff_right one_lt_two).1 (le_of_max_le_left ha)) hqa) hϱ) p hp

end

/-! The list of the solutions of small norm (Corollary 12.2), and what it holds at a decodable instance (proof of
Theorem C (a)). -/

section

/-- `l` is the list of all solutions of norm at most `ϱ`. -/
structure IsList {n q d m : ℕ} [NeZero n] (ω ϱ : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (u : Fin m → NegacyclicMod n q)
    (l : List (Sol n d m)) : Prop where
  nodup : l.Nodup
  mem : ∀ p, p ∈ l ↔ IsSolution A u p.1 p.2 ∧ normW ω p.1 p.2 ≤ ϱ

variable {q d m : ℕ} {ω γ₀ ϱ : ℝ}

/-- The points near the target give the solutions of small norm. -/
theorem isList_map {n : ℕ} [NeZero n] [NeZero q] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)}
    {u : Fin m → NegacyclicMod n q} {l : List (Fin ((d + m) * n) → ℤ)} (h : l.Nodup)
    (hl : ∀ x, x ∈ l ↔ ‖realize ω A (target d u) - realize ω A fun i => (x i : ℚ)‖ ≤ ϱ) :
    IsList ω ϱ A u (l.map (solutionOf (basisQ A) u)) := by
  have hb := bijOn_solutionOf A u
  refine ⟨h.map (Set.injOn_univ.1 hb.injOn), fun p => List.mem_map.trans ⟨?_, fun hp => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hb.mapsTo trivial, norm_target_sub A u x ▸ (hl x).1 hx⟩
  · obtain ⟨x, -, rfl⟩ := hb.surjOn hp.1
    exact ⟨x, (hl x).2 ((norm_target_sub A u x).trans_le hp.2), rfl⟩

variable {a : ℕ} {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)} {l : List (Sol (2 ^ a) d m)}
  {s : Fin d → Negacyclic ℤ (2 ^ a)} {e : Fin m → Negacyclic ℤ (2 ^ a)}

/-- At a decodable instance the list contains `(s, e)`; for `γ₀ > 2` it is `(s, e)` alone. -/
theorem Decodable.list (h : Decodable ω γ₀ ϱ A s e) (hl : IsList ω ϱ A (sample A s e) l)
    (short : (l.length : ℝ) ≤ (1 + 2 / decodingRatio (leastListIndex γ₀)) ^ (leastListIndex γ₀ - 1)) :
    (s, e) ∈ l ∧ (2 < γ₀ → l = [(s, e)]) := by
  have mem : (s, e) ∈ l := (hl.mem _).2 ⟨rfl, h.short⟩
  refine ⟨mem, fun two_lt => ?_⟩
  rw [leastJ_eq_one two_lt, Nat.sub_self, pow_zero, Nat.cast_le_one] at short
  match l, mem, short with
  | [_], mem, _ => rw [List.mem_singleton.1 mem]

end

/-! ## `Λ_A^ω` as an input of algorithms. -/

section

open Matrix

variable {n q d m : ℕ} [NeZero n] {ω : ℝ} {ωsq : ℚ}

/-- The vectors of the basis of `Λ_A^ω` that the input holds. -/
@[expose] noncomputable def vecsA (ω : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (l : Fin ((d + m) * n)) :
    EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) := realize ω A (Pi.single l 1)

variable (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))

theorem pt_vecsA (x : Fin ((d + m) * n) → ℚ) : rationalPoint (vecsA ω A) x = realize ω A x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [pt_apply, vecsA, map_smul, Rat.cast_smul_eq_qsmul]

theorem latPoint_vecsA (x : Fin ((d + m) * n) → ℤ) : latticePoint (vecsA ω A) x = realize ω A fun l => (x l : ℚ) := by
  rw [← pt_intCast, pt_vecsA]
  rfl

theorem realizes_givenA [NeZero q] (hω : ω ≠ 0) (h : ω ^ 2 = ωsq) :
    (givenA (basisQ A) ωsq).Realizes (vecsA ω A) (latA ω A) (zetaVec _ n) :=
  have gram_eq : gram ℝ (vecsA ω A) = (gramA (basisQ A) ωsq).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [gram_apply, vecsA, inner_realize A h]
  have pos : 0 < ωsq := by exact_mod_cast (pow_pos (abs_pos.2 hω) 2).trans_eq ((sq_abs ω).trans h)
  { gram_eq
    linearIndependent := linearIndependent_of_posDef_gram (𝕜 := ℝ) (gram_eq ▸
      Matrix.posDef_map_ratCast_iff.2 (posDef_gramA A pos))
    lat_eq := by
      ext y
      simp [latOf, -Fintype.range_linearCombination, mem_latA_iff, latPoint_vecsA]
    zeta x := by rw [pt_vecsA, pt_vecsA, ← realize_zetaMat]; rfl }

end

/-! Corollary 12.2 (solutions of small norm from canonical filtrations) and the algorithm of Theorem C (a), as
algorithms with a filtration oracle. -/

/-- The list of all solutions of norm at most `ϱ`, or the basis of a sublattice `W ≠ 0` with `nd W ≤ c`. -/
@[expose] def IsAnswer {n q d m : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (u : Fin m → NegacyclicMod n q) (ω ϱ c : ℝ) :
    Answer n d m → Prop :=
  Sum.elim (IsList ω ϱ A u) fun l => ∃ W, l = basisPairs (basisQ A) W ∧ W ≠ ⊥ ∧ normalizedDet (latOf (vecsA ω A) W) ≤ c

section
variable {a q d m J : ℕ} [NeZero q] {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)}
  {u : Fin m → NegacyclicMod (2 ^ a) q} {ω ϱ : ℝ} {ωsq R : ℚ} (hω : ω ≠ 0) (hsq : ω ^ 2 = ωsq) (hϱ : 0 < ϱ)
  (hR : ϱ ^ 2 = R) (hJ : 1 ≤ J)
include hω hsq hϱ hR hJ

/-- Corollary 12.2, the outputs. -/
theorem solutions_sure : (solutions A u ωsq J R).Sure filtAns (IsAnswer A u ω ϱ (decodingRatio J * ϱ)) := by
  refine .step_bind (.step_bind (.step_bind
    ((decode_sure ((realizes_givenA A hω hsq).decodeData (isModLat_latA (NeZero.ne q) hω A) hJ hϱ hR)).bind ?_)))
  rintro (l | W) h
  · exact .step (isList_map h.1 fun x => by rw [h.2, pt_vecsA, latPoint_vecsA])
  · exact .step ⟨W, rfl, h⟩

/-- Corollary 12.2: if `v_J ϱ < nd_min`, the list is returned, and it is short. -/
theorem solutions_list (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet (latA ω A)) :
    (solutions A u ωsq J R).Sure filtAns fun y =>
    ∃ l, y = .inl l ∧ IsList ω ϱ A u l ∧ (l.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1) := by
  refine .step_bind (.step_bind (.step_bind
    ((decode_list ((realizes_givenA A hω hsq).decodeData (isModLat_latA (NeZero.ne q) hω A) hJ hϱ hR) hmin).bind ?_)))
  rintro _ ⟨l, rfl, near, short⟩
  exact .step ⟨_, rfl, isList_map near.1 fun x => by rw [near.2, pt_vecsA, latPoint_vecsA], by rwa [List.length_map]⟩

/-- Corollary 12.2, the queries. -/
theorem solutions_asks : (solutions A u ωsq J R).Asks filtAns (IsDecodingQuery (2 ^ a) (d + m) J) :=
  .step_bind (.step_bind (.step_bind ((decode_asks ((realizes_givenA A hω hsq).decodeData
    (isModLat_latA (NeZero.ne q) hω A) hJ hϱ hR)).bind fun _ _ => .step)))

end

/-- The hypotheses of Theorem C on the numbers. -/
structure Numbers (d m q : ℕ) (ω : ℝ) (ωsq γ₀ η : ℚ) : Prop where
  one_le_d : 1 ≤ d
  one_le_m : 1 ≤ m
  two_le : 2 ≤ q
  one_le : 1 ≤ ω
  sq : ω ^ 2 = ωsq
  one_lt : 1 < γ₀
  pos : 0 < η
  le_one : η ≤ 1

namespace Numbers

variable {d m q : ℕ} {ω : ℝ} {ωsq γ₀ η : ℚ} (h : Numbers d m q ω ωsq γ₀ η)
include h

theorem isRadius : IsRadius q d m ω γ₀ η √(radiusSq q d m ωsq γ₀ η) :=
  isRadius_radiusSq (by have := h.one_le_d; omega) (by have := h.two_le; omega) h.one_le h.sq
    (one_pos.trans h.one_lt) h.pos h.le_one

theorem one_lt_cast : (1 : ℝ) < γ₀ := by exact_mod_cast h.one_lt

theorem ne_zero : ω ≠ 0 := (one_pos.trans_le h.one_le).ne'

theorem radius_pos : 0 < √(radiusSq q d m ωsq γ₀ η) :=
  h.isRadius.pos (by have := h.two_le; omega) (one_pos.trans_le h.one_le) (one_pos.trans h.one_lt_cast)

theorem radius_sq : √(radiusSq q d m ωsq γ₀ η) ^ 2 = radiusSq q d m ωsq γ₀ η :=
  Real.sq_sqrt (Real.sqrt_pos.1 h.radius_pos).le

end Numbers

end QL.MLWE

namespace QL.ModuleLattices.Numbers

open MLWE Real

variable (x : Numbers)

theorem numbers : MLWE.Numbers x.d x.m x.q x.ω x.ωsq x.γ₀ x.η :=
  have one_le : (1 : ℝ) ≤ x.ωsq := mod_cast x.one_le
  { x with one_le := one_le_sqrt.2 one_le, sq := sq_sqrt (zero_le_one.trans one_le) }

theorem hasRadius : x.HasRadius √(radiusSq x.q x.d x.m x.ωsq x.γ₀ x.η) :=
  ⟨x.numbers.isRadius.le, x.numbers.isRadius.ge⟩

end QL.ModuleLattices.Numbers

namespace QL.MLWE

open Euclid

instance : radiusTask.Method where
  out p := radiusSq p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  spec := by rintro _ - x rfl; exact x.hasRadius

variable {a q d m : ℕ} [NeZero q] {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)}
  {u : Fin m → NegacyclicMod (2 ^ a) q} {ω : ℝ} {ωsq γ₀ η : ℚ} (h : Numbers d m q ω ωsq γ₀ η)
include h

omit [NeZero q] in
/-- The algorithm of Corollary 12.2 is executed for `J` and `ϱ`. -/
private theorem sure_of_solutions
    {P} (H : (solutions A u ωsq (leastListIndex γ₀) (radiusSq q d m ωsq γ₀ η)).Sure filtAns P) :
    (listDecode A u ωsq γ₀ η).Sure filtAns P := (sure_searchJ h.one_lt).bind fun _ e => .step_bind (e ▸ H)

/-- Theorem C (a), the outputs. -/
theorem listDecode_sure : (listDecode A u ωsq γ₀ η).Sure filtAns
    (IsAnswer A u ω √(radiusSq q d m ωsq γ₀ η) (γ₀ * √(radiusSq q d m ωsq γ₀ η))) := by
  refine sure_of_solutions h
    ((solutions_sure h.ne_zero h.sq h.radius_pos h.radius_sq (one_le_leastJ h.one_lt_cast)).mono ?_)
  rintro (l | l) hy
  exacts [hy, hy.imp fun _ => .imp_right (.imp_right fun le =>
    le.trans (mul_lt_mul_of_pos_right (vJ_leastJ_lt h.one_lt_cast) h.radius_pos).le)]

theorem listDecode_list (hmin : .ofReal (γ₀ * √(radiusSq q d m ωsq γ₀ η)) < extendedMinNormalizedDet (latA ω A)) :
    (listDecode A u ωsq γ₀ η).Sure filtAns fun y => ∃ l, y = .inl l ∧ IsList ω √(radiusSq q d m ωsq γ₀ η) A u l ∧
      (l.length : ℝ) ≤ (1 + 2 / decodingRatio (leastListIndex γ₀)) ^ (leastListIndex γ₀ - 1) := by
  refine sure_of_solutions h
    (solutions_list h.ne_zero h.sq h.radius_pos h.radius_sq (one_le_leastJ h.one_lt_cast) (hmin.trans_le' ?_))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (vJ_leastJ_lt h.one_lt_cast).le h.radius_pos.le)

theorem listDecode_asks :
    (listDecode A u ωsq γ₀ η).Asks filtAns (IsDecodingQuery (2 ^ a) (d + m) (leastListIndex γ₀)) :=
  asks_searchJ.bind fun _ o => .step_bind ((sure_searchJ h.one_lt _ o).symm ▸
    solutions_asks h.ne_zero h.sq h.radius_pos h.radius_sq (one_le_leastJ h.one_lt_cast))

end QL.MLWE
