/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LM09.Embed
public import QL.Algo.Lattice.Basis.Poly
import QL.Data.Arith.Primes
import QL.Cited.GMSS99.Svp
import Mathlib.NumberTheory.Bertrand
import QL.Algo.Lattice.Basis.Babai
import QL.Algo.Lattice.Data.Size
import QL.Lattice.Euclid.Short.Minima
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Reduce
import QL.Data.Number.Root
import QL.Data.Matrix.Det

/-! # [LM09]: the cosets of Theorem 2, the text of Lemma 3, queries and decoders in polynomial time -/

public section

namespace QL.LM09

open Matrix Common GMSS99 Euclid

/-! ## [LM09], the proof of Theorem 2: one of the cosets is an instance at the distance `λ₁` -/

section Coset

variable {d n p : ℕ} {B : RatMatrix d n} {w : RatVector d} {γ : ℝ}

theorem nextPrime_spec (g : ℕ) : (nextPrime g).Prime ∧ g < nextPrime g ∧ nextPrime g ≤ 2 * g + 2 := by
  obtain ⟨q, hq, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul (g + 1) g.succ_ne_zero
  unfold nextPrime
  cases h : (List.range (2 * g + 3)).find? fun p => g < p ∧ p.Prime with
  | none => simpa [hq, show g < q by omega] using List.find?_eq_none.1 h q (List.mem_range.2 (by omega))
  | some r =>
    obtain ⟨above, prime⟩ : g < r ∧ r.Prime := by simpa using List.find?_some h
    exact ⟨prime, above, Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_find?_eq_some h))⟩

theorem uncoset_mem {x v} (h : uncoset (coset B p x) v = some w) : toSpace w ∈ latticeOf B ∧ w ≠ 0 := by
  obtain ⟨⟨mem, ne⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  refine ⟨?_, sub_ne_zero.2 ne⟩
  rw [map_sub toSpace]
  exact sub_mem (latP_scaleCol_le B x.1 p (mem_latP_iff_qlat.2 mem))
    (mem_latP.2 ⟨_, (mulVec_ratV_single B x.1 x.2).symm⟩)

theorem isBasis_coset (h : HasIndependentColumns B) (hp : p ≠ 0) (x) : HasIndependentColumns (coset B p x).1 :=
  isBasis_scaleCol h (mod_cast hp)

section
variable {x : Fin n → ℤ} {i : Fin n}

/-- The sublattice consists of the vectors whose `i`-th coordinate is a multiple of `p`. -/
private theorem mem_sublattice :
    toSpace w ∈ latticeOf (scaleCol B i p) ↔ ∃ z, (p : ℤ) ∣ z i ∧ B *ᵥ ratV z = w :=
  mem_latP_iff_qlat.trans (mem_qlat_scaleCol (k := p))

/-- If `p` divides `x_i + j`, then `B x + j b_i` lies in the sublattice. -/
private theorem distTo_scaleCol_le {j : ℕ} (dvd : (p : ℤ) ∣ x i + j) :
    Metric.infDist (toSpace ((j : ℚ) • B.col i)) (latticeOf (scaleCol B i p)) ≤
      ‖toSpace (B *ᵥ ratV x)‖ := by
  have mem : toSpace (B *ᵥ ratV x + (j : ℚ) • B.col i) ∈ latticeOf (scaleCol B i p) :=
    mem_sublattice.2 ⟨x + Pi.single i j, by rwa [Pi.add_apply, Pi.single_eq_same], by rw [← mulVec_add_col,
    Int.cast_natCast]⟩
  exact (distanceTo_le mem _).trans_eq (by rw [map_add toSpace, add_sub_cancel_right])

/-- The sublattice has no short vector. -/
private theorem lt_lam_scaleCol (ne : toSpace (B *ᵥ ratV x) ≠ 0)
    (shortest : ‖toSpace (B *ᵥ ratV x)‖ = successiveMinimum (latticeOf B) 1) (h : HasIndependentColumns B)
    (hp : p.Prime) (lt : γ < p) (gap : γ * successiveMinimum (latticeOf B) 1 < successiveMinimum (latticeOf B) 2)
    (hi : ¬(p : ℤ) ∣ x i) :
    γ * successiveMinimum (latticeOf B) 1 < successiveMinimum (latticeOf (scaleCol B i p)) 1 := by
  have pos : 0 < successiveMinimum (latticeOf B) 1 := shortest ▸ norm_pos_iff.2 ne
  obtain ⟨w, mem, w_ne, norm_eq⟩ := (isBasis_scaleCol h (Nat.cast_ne_zero.2 hp.ne_zero)).exists_shortest i.pos
  obtain ⟨z, dvd, rfl⟩ := mem_sublattice.1 mem
  rw [← norm_eq]
  by_contra! short
  obtain ⟨k, multiple⟩ :=
    exists_zsmul_of_lt_lam_two (mulVec_mem_latP B x) ne shortest.le (mulVec_mem_latP _ _) (short.trans_lt gap)
  obtain rfl : z = k • x := eq_zsmul_of_pt_eq h multiple
  have k_ne : k ≠ 0 := fun zero => w_ne (by simp [zero])
  have p_dvd : (p : ℤ) ∣ k := ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd dvd).resolve_right hi
  have p_le : (p : ℝ) ≤ |(k : ℝ)| := mod_cast Int.le_of_dvd (abs_pos.2 k_ne) ((dvd_abs ..).2 p_dvd)
  refine short.not_gt ?_
  calc γ * successiveMinimum (latticeOf B) 1 < |(k : ℝ)| * successiveMinimum (latticeOf B) 1 := by
        gcongr; exact lt.trans_le p_le
    _ = _ := by rw [multiple, norm_zsmul ℝ, shortest, Real.norm_eq_abs]

end

/-- From [LM09] Theorem 2: one of the pairs `(Λ', x)` satisfies `dist(x, Λ') = λ₁(Λ) < λ₁(Λ') / γ`. -/
theorem exists_near_coset (hγ : 0 < γ) (hp : p.Prime) (lt : γ < p) (hB : (uSVPIn n γ d).IsInstance B) : ∃ x ∈ pairs n p,
    Metric.infDist (toSpace (coset B p x).2) (latticeOf (coset B p x).1) = successiveMinimum (latticeOf B) 1 ∧
      successiveMinimum (latticeOf B) 1 < successiveMinimum (latticeOf (coset B p x).1) 1 / γ ∧
        0 < successiveMinimum (latticeOf B) 1 := by
  obtain ⟨h, gap⟩ := hB
  have two_le : 2 ≤ n := not_lt.1 fun lt => by
    rw [lam_of_rk_lt (isLat_latP B) (h.rk_latP.trans_lt lt)] at gap
    exact gap.not_ge (mul_nonneg hγ.le (lam_nonneg ..))
  obtain ⟨u, hu, ne, shortest⟩ := h.exists_shortest (by omega)
  obtain ⟨x, rfl⟩ := mem_latP.1 hu
  obtain ⟨i, hi⟩ := exists_not_dvd_of_shortest (p := 2) le_rfl hp.one_lt ne shortest
  have p_pos : (0 : ℤ) < p := mod_cast hp.pos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -x i % p := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ p_pos.ne')⟩
  have j_lt : j < p := mod_cast hj.trans_lt (Int.emod_lt_of_pos _ p_pos)
  have dvd : (p : ℤ) ∣ x i + j := by
    rw [hj, Int.emod_def]
    exact ⟨-(-x i / p), by ring⟩
  have not_dvd : ¬(p : ℤ) ∣ j := fun e => hi ((dvd_add_left e).1 dvd)
  have j_ne : j ≠ 0 := fun zero => not_dvd (by simp [zero])
  have near := (distTo_scaleCol_le dvd).trans_eq shortest
  have far := lt_lam_scaleCol (toSpace_eq_zero.not.2 ne) shortest h hp lt gap hi
  refine ⟨(i, j), ?_, near.antisymm (le_distanceTo_iff.2 fun y hy => ?_), (lt_div_iff₀' hγ).2 far,
    shortest ▸ norm_pos_iff.2 (toSpace_eq_zero.not.2 ne)⟩
  · simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range, true_and]
    exact ⟨i, j - 1, by omega, by congr 1; omega⟩
  obtain ⟨v, rfl⟩ := exists_pt_of_mem hy
  obtain ⟨z, z_dvd, rfl⟩ := mem_sublattice.1 hy
  have coords : B *ᵥ ratV z - (j : ℚ) • B.col i = B *ᵥ ratV (z + Pi.single i (-j : ℤ)) := by
    simpa [sub_eq_add_neg] using mulVec_add_col B z i (-j)
  have diff_ne : B *ᵥ ratV z - (j : ℚ) • B.col i ≠ 0 := by
    rw [coords, Ne, h.mulVec_ratV_eq_zero]
    exact fun zero => not_dvd (z_dvd.trans (dvd_of_eq (by simpa [add_neg_eq_zero] using congrFun zero i)))
  rw [← map_sub toSpace]
  exact lam_one_le (coords ▸ mulVec_mem_latP B _) (toSpace_eq_zero.not.2 diff_ne)

/-- [LM09] Theorem 2: one of the queries is an instance, and its solutions give a shortest vector. -/
theorem exists_good_coset (hγ : 0 < γ) (hp : p.Prime) (lt : γ < p) (hB : (uSVPIn n γ d).IsInstance B) : ∃ x ∈ pairs n p,
    (BDDIn n (1 / γ) d).IsInstance (coset B p x) ∧ ∀ v, (BDDIn n (1 / γ) d).IsSolution (coset B p x) v →
      ∃ w ∈ uncoset (coset B p x) v, (uSVPIn n γ d).IsSolution B w := by
  obtain ⟨x, hx, near, far, pos⟩ := exists_near_coset hγ hp lt hB
  refine ⟨x, hx, ⟨isBasis_coset hB.1 hp.ne_zero _, near.trans_lt (far.trans_eq (by ring))⟩, fun v hv => ?_⟩
  have ne : v ≠ (coset B p x).2 := fun same => pos.not_ge (near ▸ (distanceTo_le hv.1 _).trans_eq (by simp [same]))
  have kept : uncoset (coset B p x) v = some (v - (coset B p x).2) :=
    ite_eq_left (show _ ∧ _ from ⟨mem_latP_iff_qlat.1 hv.1, ne⟩)
  refine ⟨_, kept, (uncoset_mem kept).1, (uncoset_mem kept).2, ?_⟩
  rw [map_sub toSpace, one_mul]
  exact hv.2.trans ((one_mul _).trans_le near.le)

theorem length_pairs (n p : ℕ) : (pairs n p).length = n * (p - 1) := by
  simp [pairs, List.length_flatMap]

end Coset

/-! ## [LM09], Lemma 3: the text makes no call, stops, and returns `approx` -/

section Estimate

variable {d n : ℕ} {B : RatMatrix d n} {t : RatVector d} {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}

theorem meets_prepare (h : HasIndependentColumns B) :
    Alg.Meets ans ok (prepare B) 0 (lllRounds (colGram B)) (· = frameOf B) :=
  (meets_lllText h.posDef).bind (c' := 0) (e' := 0) fun _ reduced =>
    .step_bind (.step_bind (.step_bind (.step_bind (.pure (reduced ▸ rfl)))))

theorem sure_prepare (h : HasIndependentColumns B) : (prepare B).Sure ans (· = frameOf B) :=
  (meets_prepare (ok := ⊤) h).sure

private theorem out_rounds {z} : (Alg.forEach (LLL.below n n) 0 fun i v =>
    Alg.step [86, 2] (planeRound (frameOf B).2.1 ((frameOf B).2.2 *ᵥ t) v i)).Out ans z ↔
      z = nearestPlane (colGram (lllOf B)) (coords (lllOf B) t) :=
  coords_eq_dualOf (lllOf B) t ▸ Alg.out_forEach_step.trans (Eq.congr_right (foldl_planeRound _))

theorem meets_planeOn : Alg.Meets ans ok (planeOn (frameOf B) t) 0 (n + 1) (· = babai (lllOf B) t) := by
  have rounds : Alg.Meets ans ok (Alg.forEach (LLL.below n n) 0 fun i v =>
      Alg.step [86, 2] (planeRound (frameOf B).2.1 ((frameOf B).2.2 *ᵥ t) v i)) 0 (n + 1) fun _ => True :=
    (Alg.Meets.forEach (c := 0) (e := 0) (fun _ _ => True) trivial fun _ _ _ _ _ _ => .step trivial).le (by simp)
      (by simp [LLL.below])
  refine .step_bind ((rounds.and fun _ => out_rounds.1).bind (c' := 0) (e' := 0) fun z nearest => .step ?_)
  rw [nearest.2]
  rfl

theorem meets_estimateOn : Alg.Meets ans ok (estimateOn (frameOf B) t) 0 (n + 1) (· = approx B t) :=
  meets_planeOn.bind (c' := 0) (e' := 0) fun _ near => .step_bind (.step (near ▸ rfl))

end Estimate

/-! ## [LM09]: the queries and decoders are computed in polynomial time -/

variable {Γ : Ctx} {d n p N : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} {t : ∀ i, RatVector (d i)} {a r μ : Γ.ι → ℚ}

derive_poly guesses

theorem small_guess (ha : Poly Γ a) (hr : Poly Γ r) (hN : PolyU Γ N) :
    Small Γ (fun _ => ℚ) fun i δ => δ ∈ guesses (a i) (r i) (N i) := by
  refine ((Small.nat_le hN.toPoly).image (f := fun i j => a i / r i ^ j) (by poly)).mono fun i δ mem => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
  exact ⟨j, Nat.lt_succ_iff.1 (List.mem_range.1 hj), rfl⟩

@[poly] theorem polyU_nextPrime (hp : PolyU Γ p) : PolyU Γ fun i => nextPrime (p i) := by
  refine .of_le ?_ (n := fun i => 2 * p i + 2) (by poly) fun i => (nextPrime_spec _).2.2
  poly [nextPrime]

derive_poly pairs given (hn : PolyFin Γ n)
derive_poly shifts

theorem small_shift (hn : PolyU Γ n) (ha : Poly Γ a) (ht : Poly Γ t) :
    Small Γ (fun i => RatVector (d i)) fun i s => s ∈ shifts (n i) (a i) (t i) := by
  have hd := ht.enum_of_fun
  have choice := (small_guess ha (.const 2) ((hd.un.un_add hn).un_succ)).prod hd.small
  refine ((choice.image (f := fun i c => t i - Pi.single c.2 c.1) (by poly)).or
    (choice.image (f := fun i c => t i + Pi.single c.2 c.1) (by poly))).mono fun i s mem => ?_
  simp only [shifts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨δ, guess, j, -, e⟩ := mem
  exact e.imp (fun e => ⟨(δ, j), ⟨guess, trivial⟩, e⟩) fun e => ⟨(δ, j), ⟨guess, trivial⟩, e⟩

theorem small_radius (hd : PolyU Γ d) (hn : PolyU Γ n) (ha : Poly Γ a) :
    Small Γ (fun _ => ℚ) fun i μ => μ ∈ radii (d i) (n i) (a i) :=
  (small_guess ha (by poly) (hd.un_mul hn)).mono fun _ _ mem => (List.mem_filter.1 mem).1

derive_poly radii

variable (hn : PolyFin Γ n) (hB : Poly Γ B)
include hn hB

@[poly] theorem poly_embed (ht : Poly Γ t) (hμ : Poly Γ μ) : Poly Γ fun i => embed (B i) (t i) (μ i) :=
  ((hB.rows.fun_map₂ ht (Poly.var.fst.fin_snoc Poly.var.snd)).fin_snoc
    ((Poly.pi_zero hn (.const 0)).fin_snoc hμ)).matrix_of

derive_poly coset

section
omit hn
variable (lattice : Poly Γ fun i => qlat (B i))
include lattice

theorem poly_member {v : ∀ i, RatVector (d i)} (hv : Poly Γ v) : Poly Γ fun i => member (B i) (v i) := by
  have test := poly_mem_qlat_of hB lattice hv
  poly [member]

theorem poly_unembed {w : ∀ i, RatVector (d i + 1)} (ht : Poly Γ t) (hw : Poly Γ w) :
    Poly Γ fun i => unembed (B i) (t i) (w i) := by
  have hd : PolyU Γ d := hB.enum_of_matrix.un
  exact poly_member hB lattice (by poly)

end

theorem poly_uncoset {v : ∀ i, RatVector (d i)} (ht : Poly Γ t) (hv : Poly Γ v) :
    Poly Γ fun i => uncoset (B i, t i) (v i) := by
  have test := poly_mem_qlat_of hB (poly_qlat hn hB) hv
  simp only [uncoset]
  poly

variable (h : ∀ i, HasIndependentColumns (B i)) (ht : Poly Γ t)
include h ht

@[poly] theorem poly_near : Poly Γ fun i => babai (lllOf (B i)) (t i) :=
  poly_babai hn (poly_lllOf hn hB h) (fun i => (h i).isBasis_lllOf) ht

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

omit ht in
theorem brisk_prepare : Brisk Γ ans fun i => prepare (B i) := by
  have basis i := (h i).isBasis_lllOf
  unfold prepare
  keep U : Poly Γ fun i => lllRat (colGram (B i)) :=
    feas_lllText (poly_colGram hn hB) fun i => (h i).posDef, fun i => sure_lllText (h i).posDef
  have product : Poly Γ fun i => B i * (lllRat (colGram (B i)))ᵀ.map ((↑) : ℤ → ℚ) := by poly
  keep reduced : Poly Γ fun i => lllOf (B i) := product
  keep gram : Poly Γ fun i => colGram (lllOf (B i)) := poly_colGram hn reduced
  keep μ : Poly Γ fun i => of (gsMu (colGram (lllOf (B i)))) :=
    gram.gsMu_fun fun i => gsSq_ne_zero (basis i).posDef
  have dual : Poly Γ fun i => lllOf (B i) * (colGram (lllOf (B i)))⁻¹ :=
    .matrix_mul (.const 1) hn reduced gram.matrix_inv
  exact .bind (.step _ (.transpose hn dual)) (.pure (reduced.weaken.mk (μ.weaken.mk .var)))

theorem brisk_planeOn (frame : Poly Γ fun i => frameOf (B i)) :
    Brisk Γ ans fun i => planeOn (frameOf (B i)) (t i) := by
  have dim := ht.enum_of_fun
  have basis i := (h i).isBasis_lllOf
  have near := (poly_near hn hB h ht).small
  unfold planeOn
  keep c : Poly Γ fun i => (frameOf (B i)).2.2 *ᵥ t i :=
    (poly_coords_of_dual (B := fun i => lllOf (B i)) hn.un.bd frame.snd.snd ht).congr fun _ => coords_eq_dualOf ..
  have rounds : Brisk Γ ans fun i => Alg.forEach (LLL.below (n i) (n i)) 0 fun j v =>
      .step [86, 2] (planeRound (frameOf (B i)).2.1 ((frameOf (B i)).2.2 *ᵥ t i) v j) := by
    have μ := frame.snd.fst
    have states := small_planeRounds (poly_colGram hn frame.fst) (fun i => gsSq_ne_zero (basis i).posDef) c
    poly [planeRound]
    exact states.mono fun i y ⟨u, v, split, o⟩ => ⟨u, v, split, Alg.out_forEach_step.1 o⟩
  have reduced := frame.fst
  refine .bind rounds (.step _ (.resize_small (by poly) near.weaken fun p => ?_))
  rw [out_rounds.1 p.2.2]
  rfl

/-- [LM09] Lemma 3, the running time on a prepared lattice. -/
theorem brisk_estimateOn (frame : Poly Γ fun i => frameOf (B i)) :
    Brisk Γ ans fun i => estimateOn (frameOf (B i)) (t i) := by
  have dim := ht.enum_of_fun
  exact .bind (brisk_planeOn hn hB h ht frame) (.bind (.step _ (by poly)) (.step _ (by poly)))

end QL.LM09
